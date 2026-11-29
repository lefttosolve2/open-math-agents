import OMAReductions.R_oeis_a146123_R1
import Mathlib

namespace OeisA146123R1H2

open Finset OMA.S_oeis_a146123


abbrev Pt (n : ℕ) := Fin n × Fin n

def winSet (n r t : ℕ) : Finset (Pt n) :=
  univ.filter fun p : Pt n =>
    r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)

def rowSet (n : ℕ) (s : Finset (Pt n)) (i t : ℕ) : Finset (Pt n) :=
  s.filter fun p => p.1.val = i ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)

def GoodNb (n : ℕ) (s : Finset (Pt n)) : Prop :=
  ∀ p : Pt n, ∃ q : Pt n, Adj p q ∧ (q ∈ s ↔ p ∈ s)

def ValidH2 (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ t ≤ 3, (winSet n 0 t ∩ s).card = 4 ∧
    ∀ i < 3, (rowSet n s i t).card = (rowSet n s (i + (n - 3)) t).card) ∧
  GoodNb n s

def ValidFull (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ r ≤ 3, ∀ t ≤ 3, (winSet n r t ∩ s).card = 4) ∧ GoodNb n s

private lemma winSet_shift {n : ℕ} (_hn : 4 ≤ n) (s : Finset (Pt n)) (r t : ℕ) :
    (winSet n (r + 1) t ∩ s).card + (rowSet n s r t).card =
    (winSet n r t ∩ s).card + (rowSet n s (r + (n - 3)) t).card := by
  let mid := s.filter fun p : Pt n =>
    r < p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)
  have h1 : winSet n r t ∩ s = mid ∪ rowSet n s r t := by
    ext p
    simp only [winSet, rowSet, mid, mem_inter, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩
      by_cases heq : p.1.val = r
      · exact Or.inr ⟨hps, heq, ht1, ht2⟩
      · exact Or.inl ⟨hps, by omega, hr2, ht1, ht2⟩
    · rintro (⟨hps, hr1, hr2, ht1, ht2⟩ | ⟨hps, rfl, ht1, ht2⟩)
      · exact ⟨⟨by omega, hr2, ht1, ht2⟩, hps⟩
      · exact ⟨⟨le_rfl, by omega, ht1, ht2⟩, hps⟩
  have h2 : winSet n (r + 1) t ∩ s = mid ∪ rowSet n s (r + (n - 3)) t := by
    ext p
    simp only [winSet, rowSet, mid, mem_inter, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩
      by_cases heq : p.1.val = r + (n - 3)
      · exact Or.inr ⟨hps, heq, ht1, ht2⟩
      · exact Or.inl ⟨hps, by omega, by omega, ht1, ht2⟩
    · rintro (⟨hps, hr1, hr2, ht1, ht2⟩ | ⟨hps, heq, ht1, ht2⟩)
      · exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
      · exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
  have hd1 : Disjoint mid (rowSet n s r t) := by
    rw [disjoint_left]; intro p hp1 hp2
    simp only [mid, rowSet, mem_filter] at hp1 hp2; omega
  have hd2 : Disjoint mid (rowSet n s (r + (n - 3)) t) := by
    rw [disjoint_left]; intro p hp1 hp2
    simp only [mid, rowSet, mem_filter] at hp1 hp2; omega
  rw [h1, h2, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
  omega

lemma validH2_iff_validFull {n : ℕ} (hn : 4 ≤ n) (s : Finset (Pt n)) :
    ValidH2 n s ↔ ValidFull n s := by
  constructor
  · rintro ⟨hw, hg⟩
    refine ⟨fun r hr t ht => ?_, hg⟩
    obtain ⟨h0, hrow⟩ := hw t ht
    induction r with
    | zero => exact h0
    | succ r ih =>
      have hsh := winSet_shift hn s r t
      rw [ih (by omega), hrow r (by omega)] at hsh
      omega
  · rintro ⟨hw, hg⟩
    refine ⟨fun t ht => ⟨hw 0 (by omega) t ht, fun i hi => ?_⟩, hg⟩
    have hsh := winSet_shift hn s i t
    rw [hw (i + 1) (by omega) t ht, hw i (by omega) t ht] at hsh
    omega

/-! ### Symmetry operations and the no-noncorner-isolated-zero theorem for `7 ≤ n` -/

def IsCorner (n : ℕ) (p : Pt n) : Prop :=
  (p.1.val = 0 ∨ p.1.val = n - 1) ∧ (p.2.val = 0 ∨ p.2.val = n - 1)

def ValidOnesCorners (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ r ≤ 3, ∀ t ≤ 3, (winSet n r t ∩ s).card = 4) ∧
  (∀ p ∈ s, ∃ q ∈ s, Adj p q) ∧
  (∀ p : Pt n, IsCorner n p → p ∉ s → ∃ q : Pt n, Adj p q ∧ q ∉ s)

private def revFin {n : ℕ} (x : Fin n) : Fin n :=
  ⟨n - 1 - x.val, by omega⟩

private lemma revFin_involutive {n : ℕ} (x : Fin n) : revFin (revFin x) = x := by
  ext; simp [revFin]; omega

private def flipRPt {n : ℕ} (p : Pt n) : Pt n := (revFin p.1, p.2)
private def flipCPt {n : ℕ} (p : Pt n) : Pt n := (p.1, revFin p.2)
def swapPt {n : ℕ} (p : Pt n) : Pt n := (p.2, p.1)

def mapBoard {n : ℕ} (f : Pt n ≃ Pt n) (s : Finset (Pt n)) : Finset (Pt n) :=
  s.map f.toEmbedding

private def flipREquiv (n : ℕ) : Pt n ≃ Pt n where
  toFun := flipRPt
  invFun := flipRPt
  left_inv p := by ext <;> simp [flipRPt, revFin_involutive]
  right_inv p := by ext <;> simp [flipRPt, revFin_involutive]

private def flipCEquiv (n : ℕ) : Pt n ≃ Pt n where
  toFun := flipCPt
  invFun := flipCPt
  left_inv p := by ext <;> simp [flipCPt, revFin_involutive]
  right_inv p := by ext <;> simp [flipCPt, revFin_involutive]

def swapEquiv (n : ℕ) : Pt n ≃ Pt n where
  toFun := swapPt
  invFun := swapPt
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

private lemma adj_flipR {n : ℕ} {p q : Pt n} : Adj (flipRPt p) (flipRPt q) ↔ Adj p q := by
  have hp := p.1.isLt; have hq := q.1.isLt
  constructor <;> intro h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · refine Or.inl ⟨?_, h2⟩
      have := congrArg revFin h1; simpa [flipRPt, revFin_involutive] using this
    · simp only [flipRPt, revFin] at h1 h2; exact Or.inr ⟨h1, Or.inr (by omega)⟩
    · simp only [flipRPt, revFin] at h1 h2; exact Or.inr ⟨h1, Or.inl (by omega)⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨by simp [flipRPt, h1], h2⟩
    · exact Or.inr ⟨h1, Or.inr (by simp [flipRPt, revFin]; omega)⟩
    · exact Or.inr ⟨h1, Or.inl (by simp [flipRPt, revFin]; omega)⟩

private lemma adj_flipC {n : ℕ} {p q : Pt n} : Adj (flipCPt p) (flipCPt q) ↔ Adj p q := by
  have hp := p.2.isLt; have hq := q.2.isLt
  constructor <;> intro h
  · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · simp only [flipCPt, revFin] at h1 h2; exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · simp only [flipCPt, revFin] at h1 h2; exact Or.inl ⟨h1, Or.inl (by omega)⟩
    · refine Or.inr ⟨?_, h2⟩
      have := congrArg revFin h1; simpa [flipCPt, revFin_involutive] using this
  · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Or.inr (by simp [flipCPt, revFin]; omega)⟩
    · exact Or.inl ⟨h1, Or.inl (by simp [flipCPt, revFin]; omega)⟩
    · exact Or.inr ⟨by simp [flipCPt, h1], h2⟩

private lemma adj_swap {n : ℕ} {p q : Pt n} : Adj (swapPt p) (swapPt q) ↔ Adj p q := by
  unfold Adj swapPt; exact Or.comm

private lemma validOnesCorners_flipR {n : ℕ} (hn : 4 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) : ValidOnesCorners n (mapBoard (flipREquiv n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : winSet n r t ∩ mapBoard (flipREquiv n) s =
        mapBoard (flipREquiv n) (winSet n (3 - r) t ∩ s) := by
      ext p
      simp only [winSet, mapBoard, flipREquiv, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv]
      have hp := p.1.isLt
      simp only [flipRPt, revFin]
      constructor <;> rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩ <;>
        exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
    rw [hbij, mapBoard, card_map]
    exact hs.1 (3 - r) (by omega) t ht
  · intro p hp
    simp only [mapBoard, mem_map_equiv, flipREquiv, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (flipRPt p) hp
    refine ⟨flipRPt q, ?_, ?_⟩
    · simp [mapBoard, flipREquiv, flipRPt, revFin_involutive, hqs]
    · rw [← adj_flipR] at hadj; simpa [flipRPt, revFin_involutive] using hadj
  · intro p hcor hp
    have hcor' : IsCorner n (flipRPt p) := by
      have := p.1.isLt; simp only [IsCorner, flipRPt, revFin] at hcor ⊢; omega
    have hp' : flipRPt p ∉ s := by simpa [mapBoard, flipREquiv] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (flipRPt p) hcor' hp'
    refine ⟨flipRPt q, ?_, ?_⟩
    · rw [← adj_flipR] at hadj; simpa [flipRPt, revFin_involutive] using hadj
    · simpa [mapBoard, flipREquiv, flipRPt, revFin_involutive] using hq

private lemma validOnesCorners_flipC {n : ℕ} (hn : 4 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) : ValidOnesCorners n (mapBoard (flipCEquiv n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : winSet n r t ∩ mapBoard (flipCEquiv n) s =
        mapBoard (flipCEquiv n) (winSet n r (3 - t) ∩ s) := by
      ext p
      simp only [winSet, mapBoard, flipCEquiv, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv]
      have hp := p.2.isLt
      simp only [flipCPt, revFin]
      constructor <;> rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩ <;>
        exact ⟨⟨hr1, hr2, by omega, by omega⟩, hps⟩
    rw [hbij, mapBoard, card_map]
    exact hs.1 r hr (3 - t) (by omega)
  · intro p hp
    simp only [mapBoard, mem_map_equiv, flipCEquiv, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (flipCPt p) hp
    refine ⟨flipCPt q, ?_, ?_⟩
    · simp [mapBoard, flipCEquiv, flipCPt, revFin_involutive, hqs]
    · rw [← adj_flipC] at hadj; simpa [flipCPt, revFin_involutive] using hadj
  · intro p hcor hp
    have hcor' : IsCorner n (flipCPt p) := by
      have := p.2.isLt; simp only [IsCorner, flipCPt, revFin] at hcor ⊢; omega
    have hp' : flipCPt p ∉ s := by simpa [mapBoard, flipCEquiv] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (flipCPt p) hcor' hp'
    refine ⟨flipCPt q, ?_, ?_⟩
    · rw [← adj_flipC] at hadj; simpa [flipCPt, revFin_involutive] using hadj
    · simpa [mapBoard, flipCEquiv, flipCPt, revFin_involutive] using hq

lemma validOnesCorners_swap {n : ℕ} {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) : ValidOnesCorners n (mapBoard (swapEquiv n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : winSet n r t ∩ mapBoard (swapEquiv n) s =
        mapBoard (swapEquiv n) (winSet n t r ∩ s) := by
      ext p
      simp only [winSet, mapBoard, swapEquiv, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv, swapPt]
      tauto
    rw [hbij, mapBoard, card_map]
    exact hs.1 t ht r hr
  · intro p hp
    simp only [mapBoard, mem_map_equiv, swapEquiv, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (swapPt p) hp
    refine ⟨swapPt q, ?_, ?_⟩
    · simp [mapBoard, swapEquiv, swapPt, hqs]
    · exact adj_swap.mp (by simpa [swapPt] using hadj)
  · intro p hcor hp
    have hcor' : IsCorner n (swapPt p) := hcor.symm
    have hp' : swapPt p ∉ s := by simpa [mapBoard, swapEquiv] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (swapPt p) hcor' hp'
    refine ⟨swapPt q, adj_swap.mp (by simpa [swapPt] using hadj), ?_⟩
    simpa [mapBoard, swapEquiv, swapPt] using hq

private lemma no_interior_iso_zero_base {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 2 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n)
    (hp0 : ((⟨i, by omega⟩, ⟨j, by omega⟩) : Pt n) ∉ s)
    (hall : ∀ q : Pt n, Adj (⟨i, by omega⟩, ⟨j, by omega⟩) q → q ∈ s) : False := by
  let pU : Pt n := (⟨i - 1, by omega⟩, ⟨j, by omega⟩)
  let pD : Pt n := (⟨i + 1, by omega⟩, ⟨j, by omega⟩)
  let pL : Pt n := (⟨i, by omega⟩, ⟨j - 1, by omega⟩)
  let pR : Pt n := (⟨i, by omega⟩, ⟨j + 1, by omega⟩)
  have hU : pU ∈ s := hall pU (Or.inr ⟨rfl, Or.inr (by simp [pU]; omega)⟩)
  have hD : pD ∈ s := hall pD (Or.inr ⟨rfl, Or.inl (by simp [pD])⟩)
  have hL : pL ∈ s := hall pL (Or.inl ⟨rfl, Or.inr (by simp [pL]; omega)⟩)
  have hR : pR ∈ s := hall pR (Or.inl ⟨rfl, Or.inl (by simp [pR])⟩)
  let r := min 3 (i - 1)
  let t := min 3 (j - 1)
  let four : Finset (Pt n) := {pU, pD, pL, pR}
  have hcard4 : four.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, pD, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, pU, pD, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
  have hsub : four ⊆ winSet n r t ∩ s := by
    intro x hx
    simp only [four, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by assumption⟩ <;>
      simp only [pU, pD, pL, pR, r, t] <;> omega
  have heq : winSet n r t ∩ s = four :=
    (eq_of_subset_of_card_le hsub (by rw [hs.1 r (by omega) t (by omega), hcard4])).symm
  obtain ⟨q, hqs, hadj⟩ := hs.2.1 pD hD
  have hqp : q.1.val ≠ i ∨ q.2.val ≠ j := by
    by_contra hc; push Not at hc
    have : q = (⟨i, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
    exact hp0 (this ▸ hqs)
  have hq_adj : (q.1.val = i + 1 ∧ (q.2.val + 1 = j ∨ j + 1 = q.2.val)) ∨
      (q.2.val = j ∧ (i + 1 + 1 = q.1.val ∨ q.1.val + 1 = i + 1)) := by
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      simp only [pD, Fin.ext_iff] at h1 h2 <;> omega
  have hqw : q ∈ winSet n r t := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [r, t]; omega
  have hqf : q ∈ four := heq ▸ mem_inter.mpr ⟨hqw, hqs⟩
  simp only [four, mem_insert, mem_singleton] at hqf
  rcases hqf with rfl | rfl | rfl | rfl <;>
    simp only [pU, pD, pL, pR] at hqp hq_adj <;> omega

private lemma no_interior_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) {p : Pt n}
    (hi : 0 < p.1.val ∧ p.1.val < n - 1) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hij : p.1.val + 1 < n ∧ p.2.val + 1 < n := by omega
  by_cases hi2 : p.1.val + 2 < n
  · exact no_interior_iso_zero_base hn hs (i := p.1.val) (j := p.2.val)
      hi.1 hi2 hj.1 hij.2 hps hall
  · have hs' := validOnesCorners_flipR (by omega) hs
    have hp0' : flipRPt p ∉ mapBoard (flipREquiv n) s := by
      simpa [mapBoard, flipREquiv, flipRPt, revFin_involutive] using hps
    have hall' : ∀ q : Pt n, Adj (flipRPt p) q → q ∈ mapBoard (flipREquiv n) s := by
      intro q hadj
      have hadj0 : Adj p (flipRPt q) := by
        rw [← adj_flipR]; simpa [flipRPt, revFin_involutive] using hadj
      simpa [mapBoard, flipREquiv, flipRPt, revFin_involutive] using hall (flipRPt q) hadj0
    exact no_interior_iso_zero_base hn hs'
      (i := n - 1 - p.1.val) (j := p.2.val)
      (by omega) (by omega) hj.1 hij.2
      (by simpa [flipRPt, revFin] using hp0')
      (by simpa [flipRPt, revFin] using hall')

private lemma no_top_edge_iso_zero_base {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 2 < n)
    (hp0 : ((⟨0, by omega⟩, ⟨j, by omega⟩) : Pt n) ∉ s)
    (hall : ∀ q : Pt n, Adj (⟨0, by omega⟩, ⟨j, by omega⟩) q → q ∈ s) : False := by
  let qL : Pt n := (⟨0, by omega⟩, ⟨j - 1, by omega⟩)
  let qR : Pt n := (⟨0, by omega⟩, ⟨j + 1, by omega⟩)
  let qD : Pt n := (⟨1, by omega⟩, ⟨j, by omega⟩)
  have hL : qL ∈ s := hall qL (Or.inl ⟨rfl, Or.inr (by simp [qL]; omega)⟩)
  have hR : qR ∈ s := hall qR (Or.inl ⟨rfl, Or.inl (by simp [qR])⟩)
  have hD : qD ∈ s := hall qD (Or.inr ⟨rfl, Or.inl (by simp [qD])⟩)
  let t := min 3 (j - 1)
  obtain ⟨z, hzs, hadjR⟩ := hs.2.1 qR hR
  have hzp : z.1.val ≠ 0 ∨ z.2.val ≠ j := by
    by_contra hc; push Not at hc
    have : z = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
    exact hp0 (this ▸ hzs)
  have hz_cases : (z.1.val = 0 ∧ z.2.val = j + 2) ∨ (z.1.val = 1 ∧ z.2.val = j + 1) := by
    rcases hadjR with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      simp only [qR, Fin.ext_iff] at h1 h2 <;> omega
  let four : Finset (Pt n) := {qL, qR, qD, z}
  have hcard4 : four.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, qD, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, qR, qD, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, qL, qR, qD, Prod.ext_iff, Fin.ext_iff]; omega
  have hsub : four ⊆ winSet n 0 t ∩ s := by
    intro x hx
    simp only [four, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qL, t]; omega⟩, hL⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qR, t]; omega⟩, hR⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qD, t]; omega⟩, hD⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t]; omega⟩, hzs⟩
  have heq : winSet n 0 t ∩ s = four :=
    (eq_of_subset_of_card_le hsub (by rw [hs.1 0 (by omega) t (by omega), hcard4])).symm
  rcases hz_cases with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · obtain ⟨w, hws, hadjD⟩ := hs.2.1 qD hD
    have hwp : w.1.val ≠ 0 ∨ w.2.val ≠ j := by
      by_contra hc; push Not at hc
      have : w = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
      exact hp0 (this ▸ hws)
    have hw_adj : (w.1.val = 1 ∧ (w.2.val + 1 = j ∨ j + 1 = w.2.val)) ∨
        (w.2.val = j ∧ (1 + 1 = w.1.val ∨ w.1.val + 1 = 1)) := by
      rcases hadjD with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        simp only [qD, Fin.ext_iff] at h1 h2 <;> omega
    have hww : w ∈ winSet n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
    have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
    simp only [four, mem_insert, mem_singleton] at hwf
    rcases hwf with rfl | rfl | rfl | rfl <;>
      (try simp only [qL, qR, qD] at hwp hw_adj) <;> omega
  · obtain ⟨w, hws, hadjL⟩ := hs.2.1 qL hL
    have hwp : w.1.val ≠ 0 ∨ w.2.val ≠ j := by
      by_contra hc; push Not at hc
      have : w = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
      exact hp0 (this ▸ hws)
    have hw_adj : (w.1.val = 0 ∧ (w.2.val + 1 = j - 1 ∨ j - 1 + 1 = w.2.val)) ∨
        (w.2.val = j - 1 ∧ (0 + 1 = w.1.val ∨ w.1.val + 1 = 0)) := by
      rcases hadjL with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        simp only [qL, Fin.ext_iff] at h1 h2 <;> omega
    by_cases hj_ge2 : 2 ≤ j
    · have hw_coord : w.1.val = 0 ∧ w.2.val = j - 2 := by
        by_contra hnot
        have hww : w ∈ winSet n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
        have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
        simp only [four, mem_insert, mem_singleton] at hwf
        rcases hwf with rfl | rfl | rfl | rfl <;>
          (try simp only [qL, qR, qD] at hwp hw_adj hnot) <;> omega
      let t2 := min 3 (j - 2)
      let five : Finset (Pt n) := insert w four
      have hw_not_four : w ∉ four := by
        simp only [four, mem_insert, mem_singleton, qL, qR, qD, Prod.ext_iff, Fin.ext_iff]
        omega
      have hcard5 : five.card = 5 := by rw [card_insert_of_notMem hw_not_four, hcard4]
      have hsub5 : five ⊆ winSet n 0 t2 ∩ s := by
        intro x hx
        simp only [five, four, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t2]; omega⟩, hws⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qL, t2]; omega⟩, hL⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qR, t2]; omega⟩, hR⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qD, t2]; omega⟩, hD⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t2]; omega⟩, hzs⟩
      have hle := card_le_card hsub5
      rw [hcard5, hs.1 0 (by omega) t2 (by omega)] at hle
      omega
    · have hww : w ∈ winSet n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
      have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
      simp only [four, mem_insert, mem_singleton] at hwf
      rcases hwf with rfl | rfl | rfl | rfl <;>
        (try simp only [qL, qR, qD] at hwp hw_adj) <;> omega

private lemma no_top_edge_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) {p : Pt n}
    (hi0 : p.1.val = 0) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  have hp2 := p.2.isLt
  have hp_eq : p = (⟨0, by omega⟩, ⟨p.2.val, hp2⟩) := by ext <;> simp [hi0]
  by_cases hj2 : p.2.val + 2 < n
  · exact no_top_edge_iso_zero_base hn hs (by omega) hj2
      (hp_eq ▸ hps) (fun q hq => hall q (hp_eq.symm ▸ hq))
  · have hs' := validOnesCorners_flipC (by omega) hs
    have hp0' : flipCPt p ∉ mapBoard (flipCEquiv n) s := by
      simpa [mapBoard, flipCEquiv, flipCPt, revFin_involutive] using hps
    have hall' : ∀ q : Pt n, Adj (flipCPt p) q → q ∈ mapBoard (flipCEquiv n) s := by
      intro q hadj
      have hadj0 : Adj p (flipCPt q) := by
        rw [← adj_flipC]; simpa [flipCPt, revFin_involutive] using hadj
      simpa [mapBoard, flipCEquiv, flipCPt, revFin_involutive] using hall (flipCPt q) hadj0
    have hfp : flipCPt p = (⟨0, by omega⟩, ⟨n - 1 - p.2.val, by omega⟩) := by
      ext <;> simp [flipCPt, revFin, hi0]
    exact no_top_edge_iso_zero_base hn hs'
      (j := n - 1 - p.2.val) (by omega) (by omega)
      (hfp ▸ hp0') (fun q hq => hall' q (hfp.symm ▸ hq))

private lemma no_horiz_edge_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : ValidOnesCorners n s) {p : Pt n}
    (hi : p.1.val = 0 ∨ p.1.val = n - 1) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  rcases hi with hi0 | hin1
  · exact no_top_edge_iso_zero hn hs hi0 hj hps hall
  · have hs' := validOnesCorners_flipR (by omega) hs
    have hp0' : flipRPt p ∉ mapBoard (flipREquiv n) s := by
      simpa [mapBoard, flipREquiv, flipRPt, revFin_involutive] using hps
    have hall' : ∀ q : Pt n, Adj (flipRPt p) q → q ∈ mapBoard (flipREquiv n) s := by
      intro q hadj
      have hadj0 : Adj p (flipRPt q) := by
        rw [← adj_flipR]; simpa [flipRPt, revFin_involutive] using hadj
      simpa [mapBoard, flipREquiv, flipRPt, revFin_involutive] using hall (flipRPt q) hadj0
    exact no_top_edge_iso_zero hn hs'
      (by simp [flipRPt, revFin, hin1]) (by simpa [flipRPt] using hj) hp0' hall'

lemma validFull_iff_onesCorners {n : ℕ} (hn : 7 ≤ n) (s : Finset (Pt n)) :
    ValidFull n s ↔ ValidOnesCorners n s := by
  constructor
  · rintro ⟨hw, hg⟩
    refine ⟨hw, fun p hp => ?_, fun p _ hp => ?_⟩
    · obtain ⟨q, hadj, hiff⟩ := hg p; exact ⟨q, hiff.mpr hp, hadj⟩
    · obtain ⟨q, hadj, hiff⟩ := hg p; exact ⟨q, hadj, fun hq => hp (hiff.mp hq)⟩
  · rintro hs
    refine ⟨hs.1, fun p => ?_⟩
    by_cases hps : p ∈ s
    · obtain ⟨q, hqs, hadj⟩ := hs.2.1 p hps
      exact ⟨q, hadj, iff_of_true hqs hps⟩
    · by_cases hcor : IsCorner n p
      · obtain ⟨q, hadj, hq⟩ := hs.2.2 p hcor hps
        exact ⟨q, hadj, iff_of_false hq hps⟩
      · by_contra hno
        have hall : ∀ q : Pt n, Adj p q → q ∈ s := by
          intro q hadj; by_contra hq; exact hno ⟨q, hadj, iff_of_false hq hps⟩
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        by_cases hi_in : 0 < p.1.val ∧ p.1.val < n - 1
        · by_cases hj_in : 0 < p.2.val ∧ p.2.val < n - 1
          · exact no_interior_iso_zero hn hs hi_in hj_in hps hall
          · have hs' := validOnesCorners_swap hs
            have hp0' : swapPt p ∉ mapBoard (swapEquiv n) s := by
              simpa [mapBoard, swapEquiv, swapPt] using hps
            have hall' : ∀ q : Pt n, Adj (swapPt p) q → q ∈ mapBoard (swapEquiv n) s := by
              intro q hadj
              have hadj0 : Adj p (swapPt q) := adj_swap.mp (by simpa [swapPt] using hadj)
              simpa [mapBoard, swapEquiv, swapPt] using hall (swapPt q) hadj0
            exact no_horiz_edge_iso_zero hn hs'
              (by simp [swapPt]; omega) (by simpa [swapPt] using hi_in) hp0' hall'
        · have hj_in : 0 < p.2.val ∧ p.2.val < n - 1 := by
            simp only [IsCorner] at hcor; omega
          exact no_horiz_edge_iso_zero hn hs (by omega) hj_in hps hall

/-! ### Active middle row/column bound `k + l ≤ 8` -/

def midRows (n : ℕ) (s : Finset (Pt n)) : Finset (Fin (n - 6)) :=
  univ.filter fun u : Fin (n - 6) => ∃ j : Fin n, (⟨3 + u.val, by omega⟩, j) ∈ s

def midCols (n : ℕ) (s : Finset (Pt n)) : Finset (Fin (n - 6)) :=
  univ.filter fun v : Fin (n - 6) => ∃ i : Fin n, (i, ⟨3 + v.val, by omega⟩) ∈ s

lemma active_sum_le_eight {n : ℕ} (hn : 6 ≤ n) {s : Finset (Pt n)}
    (hw : ∀ r ≤ 3, ∀ t ≤ 3, (winSet n r t ∩ s).card = 4) :
    (midRows n s).card + (midCols n s).card ≤ 8 := by
  let wtR (i : Fin n) : ℕ := if 3 ≤ i.val ∧ i.val < n - 3 then 2 else 1
  let wtC (j : Fin n) : ℕ := if 3 ≤ j.val ∧ j.val < n - 3 then 2 else 1
  have hwt_sum : ∑ p ∈ s, wtR p.1 * wtC p.2 = 16 := by
    have h00 := hw 0 (by omega) 0 (by omega)
    have h03 := hw 0 (by omega) 3 (by omega)
    have h30 := hw 3 (by omega) 0 (by omega)
    have h33 := hw 3 (by omega) 3 (by omega)
    have hcard_ind (r t : ℕ) : (winSet n r t ∩ s).card =
        ∑ p ∈ s, if p ∈ winSet n r t then 1 else 0 := by
      rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    rw [hcard_ind] at h00 h03 h30 h33
    have hpt (p : Pt n) : wtR p.1 * wtC p.2 =
        (if p ∈ winSet n 0 0 then 1 else 0) + (if p ∈ winSet n 0 3 then 1 else 0) +
        (if p ∈ winSet n 3 0 then 1 else 0) + (if p ∈ winSet n 3 3 then 1 else 0) := by
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      simp only [wtR, wtC, winSet, mem_filter, mem_univ, true_and]
      by_cases hr1 : p.1.val < n - 3 <;> by_cases hr2 : 3 ≤ p.1.val <;>
        by_cases hc1 : p.2.val < n - 3 <;> by_cases hc2 : 3 ≤ p.2.val <;>
        simp [hr1, hr2, hc1, hc2, show 3 + (n - 3) = n by omega] <;> omega
    calc ∑ p ∈ s, wtR p.1 * wtC p.2
      _ = ∑ p ∈ s, ((if p ∈ winSet n 0 0 then 1 else 0) + (if p ∈ winSet n 0 3 then 1 else 0) +
            (if p ∈ winSet n 3 0 then 1 else 0) + (if p ∈ winSet n 3 3 then 1 else 0)) :=
          sum_congr rfl fun p _ => hpt p
      _ = (∑ p ∈ s, if p ∈ winSet n 0 0 then 1 else 0) +
          (∑ p ∈ s, if p ∈ winSet n 0 3 then 1 else 0) +
          (∑ p ∈ s, if p ∈ winSet n 3 0 then 1 else 0) +
          (∑ p ∈ s, if p ∈ winSet n 3 3 then 1 else 0) := by
          simp only [sum_add_distrib]
      _ = 16 := by omega
  let sMidR := s.filter fun p => 3 ≤ p.1.val ∧ p.1.val < n - 3
  let sMidC := s.filter fun p => 3 ≤ p.2.val ∧ p.2.val < n - 3
  have hcardR : (midRows n s).card ≤ sMidR.card := by
    by_cases hm6 : n = 6
    · subst hm6; simp [midRows]
    · let f : Pt n → Fin (n - 6) := fun p =>
        if _ : 3 ≤ p.1.val ∧ p.1.val < n - 3 then ⟨p.1.val - 3, by omega⟩ else ⟨0, by omega⟩
      have f_surj : midRows n s ⊆ sMidR.image f := by
        intro u hu
        have hu_lt := u.isLt
        simp only [midRows, mem_filter, mem_univ, true_and] at hu
        obtain ⟨j, hj⟩ := hu
        refine mem_image.mpr ⟨(⟨3 + u.val, by omega⟩, j), ?_, ?_⟩
        · simp only [sMidR, mem_filter]; exact ⟨hj, by omega, by omega⟩
        · ext; simp [f, show 3 ≤ 3 + u.val ∧ 3 + u.val < n - 3 by omega]
      exact (card_le_card f_surj).trans card_image_le
  have hcardC : (midCols n s).card ≤ sMidC.card := by
    by_cases hm6 : n = 6
    · subst hm6; simp [midCols]
    · let f : Pt n → Fin (n - 6) := fun p =>
        if _ : 3 ≤ p.2.val ∧ p.2.val < n - 3 then ⟨p.2.val - 3, by omega⟩ else ⟨0, by omega⟩
      have f_surj : midCols n s ⊆ sMidC.image f := by
        intro v hv
        have hv_lt := v.isLt
        simp only [midCols, mem_filter, mem_univ, true_and] at hv
        obtain ⟨i, hi⟩ := hv
        refine mem_image.mpr ⟨(i, ⟨3 + v.val, by omega⟩), ?_, ?_⟩
        · simp only [sMidC, mem_filter]; exact ⟨hi, by omega, by omega⟩
        · ext; simp [f, show 3 ≤ 3 + v.val ∧ 3 + v.val < n - 3 by omega]
      exact (card_le_card f_surj).trans card_image_le
  have hineq : 2 * sMidR.card + 2 * sMidC.card ≤ ∑ p ∈ s, wtR p.1 * wtC p.2 := by
    have h1 : 2 * sMidR.card = ∑ p ∈ s, if 3 ≤ p.1.val ∧ p.1.val < n - 3 then 2 else 0 := by
      simp only [sMidR, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]
    have h2 : 2 * sMidC.card = ∑ p ∈ s, if 3 ≤ p.2.val ∧ p.2.val < n - 3 then 2 else 0 := by
      simp only [sMidC, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]
    rw [h1, h2, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    simp only [wtR, wtC]
    split_ifs <;> omega
  omega


/-! ### Axis lifting via `liftVal : ℕ → ℕ` and gap vectors -/

def liftVal (n k : ℕ) (e : Fin k ↪o Fin (n - 6)) (x : ℕ) : ℕ :=
  if hx1 : x < 3 then x
  else if hx2 : x < 3 + k then 3 + (e ⟨x - 3, by omega⟩).val
  else n - 3 + (x - (3 + k))

lemma liftVal_lt {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) {x : ℕ} (hx : x < 6 + k) :
    liftVal n k e x < n := by
  unfold liftVal
  split_ifs with h1 h2
  · omega
  · have := (e ⟨x - 3, by omega⟩).isLt; omega
  · omega

def liftCoord (n k : ℕ) (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) : Fin n :=
  ⟨liftVal n k e x.val, liftVal_lt hn e x.isLt⟩

lemma liftVal_strictMono {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6))
    {a b : ℕ} (hab : a < b) (hb : b < 6 + k) :
    liftVal n k e a < liftVal n k e b := by
  unfold liftVal
  split_ifs with ha1 hb1 hb2 ha2
  · omega
  · omega
  · omega
  · omega
  · have hlt : (⟨a - 3, by omega⟩ : Fin k) < ⟨b - 3, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have := e.strictMono hlt
    simp only [Fin.lt_def] at this; omega
  · have := (e ⟨a - 3, by omega⟩).isLt; omega
  · omega
  · omega
  · omega

lemma liftCoord_strictMono {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) :
    StrictMono (liftCoord n k hn e) :=
  fun _ b hab => liftVal_strictMono hn e hab b.isLt

def liftEmb (n k : ℕ) (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) : Fin (6 + k) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (liftCoord n k hn e) (liftCoord_strictMono hn e)

def seamGapNat (m k : ℕ) (e : Fin k ↪o Fin m) (g : ℕ) : ℕ :=
  (if h : g < k then (e ⟨g, h⟩).val else m) -
  (if _ : g = 0 then 0 else if h1 : g - 1 < k then (e ⟨g - 1, h1⟩).val + 1 else 0)

def seamGap (m k : ℕ) (e : Fin k ↪o Fin m) (g : Fin (k + 1)) : ℕ :=
  seamGapNat m k e g.val

lemma liftCoord_consec_iff {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6))
    (x y : Fin (6 + k)) :
    (liftCoord n k hn e x).val + 1 = (liftCoord n k hn e y).val ↔
      x.val + 1 = y.val ∧
        (∀ g : Fin (k + 1), x.val = 2 + g.val → seamGap (n - 6) k e g = 0) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [liftCoord]
  constructor
  · intro hcon
    have hxy : x.val < y.val := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · rw [heq] at hcon; omega
      · have := liftVal_strictMono hn e hlt hx; omega
    have hxy1 : x.val + 1 = y.val := by
      by_contra hne
      have h1 := liftVal_strictMono hn e (show x.val < x.val + 1 by omega) (by omega)
      have h2 := liftVal_strictMono hn e (show x.val + 1 < y.val by omega) hy
      omega
    refine ⟨hxy1, fun g hxg => ?_⟩
    have hg := g.isLt
    simp only [seamGap, seamGapNat]
    by_cases hg0 : g.val = 0
    · by_cases hgk : g.val < k
      · have hy_val : liftVal n k e y.val = 3 + (e ⟨g.val, hgk⟩).val := by
          unfold liftVal
          rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
        have hx_val : liftVal n k e x.val = 2 := by
          unfold liftVal; rw [dif_pos (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_pos hgk, dif_pos hg0]
        omega
      · have hy_val : liftVal n k e y.val = n - 3 := by
          unfold liftVal; rw [dif_neg (by omega), dif_neg (by omega)]; omega
        have hx_val : liftVal n k e x.val = 2 := by
          unfold liftVal; rw [dif_pos (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_neg hgk, dif_pos hg0]
        omega
    · have hg1k : g.val - 1 < k := by omega
      have hx_val : liftVal n k e x.val = 3 + (e ⟨g.val - 1, hg1k⟩).val := by
        unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
      by_cases hgk : g.val < k
      · have hy_val : liftVal n k e y.val = 3 + (e ⟨g.val, hgk⟩).val := by
          unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
        rw [hx_val, hy_val] at hcon
        rw [dif_pos hgk, dif_neg hg0, dif_pos hg1k]
        omega
      · have hy_val : liftVal n k e y.val = n - 3 := by
          unfold liftVal; rw [dif_neg (by omega), dif_neg (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_neg hgk, dif_neg hg0, dif_pos hg1k]
        omega
  · rintro ⟨hxy1, hgap⟩
    by_cases hx01 : x.val < 2
    · unfold liftVal; rw [dif_pos (by omega), dif_pos (by omega)]; omega
    · by_cases hx_hi : 3 + k ≤ x.val
      · unfold liftVal
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; omega
      · let g : Fin (k + 1) := ⟨x.val - 2, by omega⟩
        have hg0_eq := hgap g (by simp [g]; omega)
        simp only [seamGap, seamGapNat, g] at hg0_eq
        by_cases hg0 : x.val - 2 = 0
        · have hx_val : liftVal n k e x.val = 2 := by
            unfold liftVal; rw [dif_pos (by omega)]; omega
          rw [hx_val]
          by_cases hgk : x.val - 2 < k
          · rw [dif_pos hgk, dif_pos hg0] at hg0_eq
            have hy_val : liftVal n k e y.val = 3 + (e ⟨x.val - 2, hgk⟩).val := by
              unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
              exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
            rw [hy_val]; omega
          · rw [dif_neg hgk, dif_pos hg0] at hg0_eq
            have hy_val : liftVal n k e y.val = n - 3 := by
              unfold liftVal; rw [dif_neg (by omega), dif_neg (by omega)]; omega
            rw [hy_val]; omega
        · have hg1k : x.val - 2 - 1 < k := by omega
          have hx_val : liftVal n k e x.val = 3 + (e ⟨x.val - 2 - 1, hg1k⟩).val := by
            unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
            exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
          rw [hx_val]
          by_cases hgk : x.val - 2 < k
          · rw [dif_pos hgk, dif_neg hg0, dif_pos hg1k] at hg0_eq
            have hmono : (e ⟨x.val - 2 - 1, hg1k⟩).val < (e ⟨x.val - 2, hgk⟩).val :=
              e.strictMono (by simp [Fin.lt_def]; omega)
            have hy_val : liftVal n k e y.val = 3 + (e ⟨x.val - 2, hgk⟩).val := by
              unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
              exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
            rw [hy_val]; omega
          · rw [dif_neg hgk, dif_neg hg0, dif_pos hg1k] at hg0_eq
            have he_lt := (e ⟨x.val - 2 - 1, hg1k⟩).isLt
            have hy_val : liftVal n k e y.val = n - 3 := by
              unfold liftVal; rw [dif_neg (by omega), dif_neg (by omega)]; omega
            rw [hy_val]; omega

/-! ### Bijection between `Fin k ↪o Fin m` and gap vectors -/

def gapCoordVal {k : ℕ} (g : Fin (k + 1) → ℕ) (u : ℕ) : ℕ :=
  u + ∑ i : Fin (k + 1), if i.val ≤ u then g i else 0

lemma gapCoordVal_lt {m k : ℕ} (_hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) {u : ℕ} (hu : u < k) :
    gapCoordVal g u < m := by
  unfold gapCoordVal
  have hsub : ∑ i : Fin (k + 1), (if i.val ≤ u then g i else 0) ≤ ∑ i, g i :=
    sum_le_sum fun i _ => by split_ifs <;> omega
  omega

lemma gapCoordVal_strictMono {k : ℕ} (g : Fin (k + 1) → ℕ) {a b : ℕ} (hab : a < b) :
    gapCoordVal g a < gapCoordVal g b := by
  unfold gapCoordVal
  have hle : ∑ i : Fin (k + 1), (if i.val ≤ a then g i else 0) ≤
      ∑ i : Fin (k + 1), (if i.val ≤ b then g i else 0) :=
    sum_le_sum fun i _ => by split_ifs <;> omega
  omega

def embOfGaps {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ) (hg : ∑ i, g i = m - k) :
    Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun u : Fin k => ⟨gapCoordVal g u.val, gapCoordVal_lt hkm g hg u.isLt⟩)
    (fun _ _ hab => gapCoordVal_strictMono g hab)

@[simp] lemma embOfGaps_val {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) (u : Fin k) :
    (embOfGaps hkm g hg u).val = gapCoordVal g u.val := rfl

private lemma emb_id_le {m k : ℕ} (e : Fin k ↪o Fin m) :
    ∀ r (hr : r < k), r ≤ (e ⟨r, hr⟩).val := by
  intro r
  induction r with
  | zero => intro _; omega
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 : (e ⟨r, by omega⟩).val < (e ⟨r + 1, hr⟩).val :=
      e.strictMono (by simp [Fin.lt_def])
    omega

lemma seamGap_sum {m k : ℕ} (e : Fin k ↪o Fin m) :
    ∑ i : Fin (k + 1), seamGap m k e i = m - k := by
  have hkm : k ≤ m := by
    have := Fintype.card_le_of_injective e e.injective; simpa using this
  unfold seamGap
  rw [Fin.sum_univ_eq_sum_range (seamGapNat m k e)]
  suffices htel : ∀ r ≤ k,
      (∑ t ∈ range (r + 1), seamGapNat m k e t) =
        (if hr : r < k then (e ⟨r, hr⟩).val else m) - r by
    simpa [Nat.lt_irrefl] using htel k le_rfl
  intro r hr
  induction r with
  | zero =>
    simp [seamGapNat]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    have hrk : r < k := by omega
    have hle_r : r ≤ (e ⟨r, hrk⟩).val := emb_id_le e r hrk
    rw [dif_pos hrk]
    unfold seamGapNat
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hrk]
    by_cases hr1k : r + 1 < k
    · rw [dif_pos hr1k]
      have hlt : (e ⟨r, hrk⟩).val < (e ⟨r + 1, hr1k⟩).val :=
        e.strictMono (by simp [Fin.lt_def])
      omega
    · rw [dif_neg hr1k]
      have hlt := (e ⟨r, hrk⟩).isLt
      omega

lemma seamGap_embOfGaps {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) :
    seamGap m k (embOfGaps hkm g hg) = g := by
  ext x
  have hx := x.isLt
  simp only [seamGap, seamGapNat, embOfGaps_val]
  by_cases hx0 : x.val = 0
  · by_cases hxk : x.val < k
    · rw [dif_pos hxk, dif_pos hx0, tsub_zero]
      simp only [gapCoordVal, hx0, zero_add]
      have hsum0 : (∑ i : Fin (k + 1), if i.val ≤ 0 then g i else 0) = g ⟨0, by omega⟩ := by
        rw [← sum_filter]
        have hf : univ.filter (fun i : Fin (k + 1) => i.val ≤ 0) = {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hf, sum_singleton]
      rw [hsum0]; exact congrArg g (Fin.ext hx0.symm)
    · rw [dif_neg hxk, dif_pos hx0, tsub_zero]
      have hk0 : k = 0 := by omega
      subst hk0
      have hsum0 : g ⟨0, by omega⟩ = m := by simpa [Fin.sum_univ_one] using hg
      rw [← hsum0]; exact congrArg g (Fin.ext hx0.symm)
  · have hx1k : x.val - 1 < k := by omega
    by_cases hxk : x.val < k
    · rw [dif_pos hxk, dif_neg hx0, dif_pos hx1k]
      simp only [gapCoordVal]
      have hdiff : (∑ i : Fin (k + 1), if i.val ≤ x.val then g i else 0) =
          (∑ i : Fin (k + 1), if i.val ≤ x.val - 1 then g i else 0) + g x := by
        have hpt : ∀ i : Fin (k + 1),
            (if i.val ≤ x.val then g i else 0) =
              (if i.val ≤ x.val - 1 then g i else 0) + (if i = x then g x else 0) := by
          intro i
          by_cases hix : i = x
          · subst hix; simp [show ¬ i.val ≤ i.val - 1 by omega]
          · have hne_v : i.val ≠ x.val := fun h => hix (Fin.ext h)
            simp [hix]; split_ifs <;> omega
        simp_rw [hpt]; rw [sum_add_distrib, sum_ite_eq' univ x]; simp
      rw [hdiff]; omega
    · rw [dif_neg hxk, dif_neg hx0, dif_pos hx1k]
      simp only [gapCoordVal]
      have hall : (∑ i : Fin (k + 1), if i.val ≤ x.val - 1 then g i else 0) + g x = m - k := by
        rw [← hg]
        have hpt : ∀ i : Fin (k + 1),
            g i = (if i.val ≤ x.val - 1 then g i else 0) + (if i = x then g x else 0) := by
          intro i
          by_cases hix : i = x
          · subst hix; simp [show ¬ i.val ≤ i.val - 1 by omega]
          · have hi_lt := i.isLt
            have hne_v : i.val ≠ x.val := fun h => hix (Fin.ext h)
            simp [hix, show i.val ≤ x.val - 1 by omega]
        conv_rhs => rw [sum_congr rfl fun i _ => hpt i]
        rw [sum_add_distrib, sum_ite_eq' univ x]; simp
      omega

lemma embOfGaps_seamGap {m k : ℕ} (hkm : k ≤ m) (e : Fin k ↪o Fin m) :
    embOfGaps hkm (seamGap m k e) (seamGap_sum e) = e := by
  ext u
  rw [embOfGaps_val]
  suffices hpref : ∀ r (hr : r < k), gapCoordVal (seamGap m k e) r = (e ⟨r, hr⟩).val from
    hpref u.val u.isLt
  intro r hr
  unfold gapCoordVal
  induction r with
  | zero =>
    have hsum0 : (∑ i : Fin (k + 1), if i.val ≤ 0 then seamGap m k e i else 0) =
        seamGap m k e ⟨0, by omega⟩ := by
      rw [← sum_filter]
      have hf : univ.filter (fun i : Fin (k + 1) => i.val ≤ 0) = {⟨0, by omega⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [hf, sum_singleton]
    rw [hsum0]
    simp [seamGap, seamGapNat, hr]
  | succ r ih =>
    let idx1 : Fin (k + 1) := ⟨r + 1, by omega⟩
    have hsplit : (∑ i : Fin (k + 1), if i.val ≤ r + 1 then seamGap m k e i else 0) =
        (∑ i : Fin (k + 1), if i.val ≤ r then seamGap m k e i else 0) +
          seamGap m k e idx1 := by
      have hpt : ∀ i : Fin (k + 1),
          (if i.val ≤ r + 1 then seamGap m k e i else 0) =
            (if i.val ≤ r then seamGap m k e i else 0) +
              (if i = idx1 then seamGap m k e idx1 else 0) := by
        intro i
        by_cases hix : i = idx1
        · subst hix; simp [idx1]
        · have hne : i.val ≠ r + 1 := fun h => hix (Fin.ext h)
          simp [hix]; split_ifs <;> omega
      simp_rw [hpt]; rw [sum_add_distrib, sum_ite_eq' univ idx1]; simp
    rw [hsplit]
    have ih0 := ih (by omega)
    have hlt : (e ⟨r, by omega⟩).val < (e ⟨r + 1, hr⟩).val :=
      e.strictMono (by simp [Fin.lt_def])
    have hsg : seamGap m k e idx1 = (e ⟨r + 1, hr⟩).val - ((e ⟨r, by omega⟩).val + 1) := by
      simp [seamGap, seamGapNat, idx1, hr, show r < k by omega]
    rw [hsg]; omega

/-! ### Stars-and-bars count `waysFormula` via bounded vectors `Fin r → Fin (B + 1)` -/

def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private lemma binom_lt : ∀ {n k : ℕ}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    rw [binom, binom_lt (by omega), binom_lt (by omega)]

private lemma binom_self : ∀ n : ℕ, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp [binom, binom_self n, binom_lt (Nat.lt_succ_self n)]

def waysFormula (S z : ℕ) : ℕ :=
  match z with
  | 0 => if S = 0 then 1 else 0
  | zp + 1 => if S < zp + 1 then 0 else binom (S - 1) zp

private lemma filter_succ_card {r : ℕ} (P : Fin (r + 1) → Bool) :
    (univ.filter fun i : Fin (r + 1) => P i = true).card =
      (if P 0 = true then 1 else 0) + (univ.filter fun i : Fin r => P i.succ = true).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, Fin.sum_univ_succ]

lemma posVec_card (r S : ℕ) (P : Fin r → Bool) :
    Nat.card { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i } =
      waysFormula S (univ.filter fun i => P i = true).card := by
  -- First note every such subtype is Finite via embedding into Fin r → Fin (S + 1)
  have mkFin : ∀ {n T : ℕ} (Q : Fin n → Bool),
      Finite { g : Fin n → ℕ // (∑ i, g i = T) ∧ ∀ i, decide (0 < g i) = Q i } := by
    intro n T Q
    refine Finite.of_injective
      (f := fun (x : { g : Fin n → ℕ // (∑ i, g i = T) ∧ ∀ i, decide (0 < g i) = Q i })
          (i : Fin n) => (⟨x.1 i, by
            have := single_le_sum (f := x.1) (fun _ _ => Nat.zero_le _) (mem_univ i)
            omega⟩ : Fin (T + 1))) ?_
    intro x y hxy
    ext i
    exact congrArg Fin.val (congrFun hxy i)
  suffices hind : ∀ tot r S (h : r + S ≤ tot) (P : Fin r → Bool),
      Nat.card { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i } =
        waysFormula S (univ.filter fun i => P i = true).card from
    hind (r + S) r S le_rfl P
  intro tot
  induction tot with
  | zero =>
    intro r S h P
    have hr0 : r = 0 := by omega
    have hS0 : S = 0 := by omega
    subst hr0 hS0
    simp only [waysFormula, filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), card_empty, ↓reduceIte]
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩, fun ⟨g, _⟩ => Subtype.ext ?_⟩
    ext i; exact Fin.elim0 i
  | succ tot ih =>
    intro r S h P
    cases r with
    | zero =>
      simp only [waysFormula, filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), card_empty]
      split_ifs with hS0
      · subst hS0
        rw [Nat.card_eq_one_iff_exists]
        refine ⟨⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩, fun ⟨g, _⟩ => Subtype.ext ?_⟩
        ext i; exact Fin.elim0 i
      · rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨g, hg, _⟩ => hS0 ?_⟩
        simpa using hg.symm
    | succ r =>
      let P' : Fin r → Bool := fun i => P i.succ
      have hcard_base := filter_succ_card P
      by_cases hP0 : P 0 = true
      · have hcardP : (univ.filter fun i : Fin (r + 1) => P i = true).card =
            (univ.filter fun i : Fin r => P' i = true).card + 1 := by
          rw [hcard_base, if_pos hP0, add_comm]
        cases S with
        | zero =>
          rw [hcardP]
          set z' := (univ.filter fun i : Fin r => P' i = true).card
          have hwf : waysFormula 0 (z' + 1) = 0 := by simp [waysFormula]
          rw [hwf, Nat.card_eq_zero]
          refine Or.inl ⟨fun ⟨g, hg, hp⟩ => ?_⟩
          have hg0 : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
          have hle : g 0 ≤ ∑ i : Fin (r + 1), g i :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
          omega
        | succ S =>
          let T := { g : Fin (r + 1) → ℕ // (∑ i, g i = S + 1) ∧ ∀ i, decide (0 < g i) = P i }
          let T1 := { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P' i }
          let T2 := { g : Fin (r + 1) → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i }
          have : Finite T1 := mkFin P'
          have : Finite T2 := mkFin P
          have hequiv : T ≃ T1 ⊕ T2 :=
            { toFun := fun ⟨g, hsum, hp⟩ =>
                if hg1 : g 0 = 1 then
                  Sum.inl ⟨fun i => g i.succ, by
                    rw [Fin.sum_univ_succ, hg1] at hsum
                    change ∑ i : Fin r, g i.succ = S; omega,
                    fun i => hp i.succ⟩
                else
                  Sum.inr ⟨Fin.cons (g 0 - 1) (fun i => g i.succ), by
                    have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                    rw [Fin.sum_univ_succ] at hsum ⊢
                    simp only [Fin.cons_zero, Fin.cons_succ]
                    change g 0 - 1 + ∑ i : Fin r, g i.succ = S; omega,
                    fun i => by
                      have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                      cases i using Fin.cases with
                      | zero => simp [Fin.cons_zero, hP0]; omega
                      | succ j => simpa [Fin.cons_succ] using hp j.succ⟩
              invFun := fun s => match s with
                | Sum.inl ⟨g', hsum', hp'⟩ =>
                  ⟨Fin.cons 1 g', by rw [Fin.sum_univ_succ]; simp [hsum']; omega, fun i => by
                    cases i using Fin.cases with
                    | zero => simp [hP0]
                    | succ j => simpa using hp' j⟩
                | Sum.inr ⟨g'', hsum'', hp''⟩ =>
                  ⟨Fin.cons (g'' 0 + 1) (fun i => g'' i.succ), by
                    rw [Fin.sum_univ_succ] at hsum'' ⊢
                    simp only [Fin.cons_zero, Fin.cons_succ]
                    change g'' 0 + 1 + ∑ i : Fin r, g'' i.succ = S + 1; omega, fun i => by
                    cases i using Fin.cases with
                    | zero => simp [hP0]
                    | succ j => simpa using hp'' j.succ⟩
              left_inv := fun ⟨g, hsum, hp⟩ => by
                have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                dsimp only
                split_ifs with hg1
                · ext i; cases i using Fin.cases <;> simp [hg1]
                · ext i; cases i using Fin.cases <;> simp; omega
              right_inv := fun s => by
                rcases s with ⟨g', hsum', hp'⟩ | ⟨g'', hsum'', hp''⟩
                · dsimp only
                  simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceDIte]
                · have hg0_pos : 0 < g'' 0 := of_decide_eq_true ((hp'' 0).trans hP0)
                  have hne1 : g'' 0 + 1 ≠ 1 := by omega
                  dsimp only
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  rw [dif_neg hne1]
                  congr 1; ext i; cases i using Fin.cases <;> simp }
          have hcard_sum : Nat.card T = Nat.card T1 + Nat.card T2 := by
            rw [Nat.card_congr hequiv, Nat.card_sum]
          change Nat.card T = _
          rw [hcard_sum, ih r S (by omega) P', ih (r + 1) S (by omega) P, hcardP]
          set z' := (univ.filter fun i : Fin r => P' i = true).card
          cases z' with
          | zero =>
            cases S with
            | zero => simp [waysFormula, binom]
            | succ S' => simp [waysFormula, binom]
          | succ zp =>
            cases S with
            | zero => simp [waysFormula]
            | succ S' =>
              simp only [waysFormula, Nat.add_sub_cancel]
              by_cases h1 : S' + 1 < zp + 1
              · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
              · by_cases h2 : S' = zp
                · subst h2
                  simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one, add_zero, binom_self]
                · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
                  simp [binom]
      · have hP0_f : P 0 = false := eq_false_of_ne_true hP0
        have hcardP : (univ.filter fun i : Fin (r + 1) => P i = true).card =
            (univ.filter fun i : Fin r => P' i = true).card := by
          rw [hcard_base, if_neg hP0, zero_add]
        let T := { g : Fin (r + 1) → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i }
        let T1 := { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P' i }
        have hequiv : T ≃ T1 :=
          { toFun := fun ⟨g, hsum, hp⟩ =>
              ⟨fun i => g i.succ, by
                have hg0 : g 0 = 0 := by have := (hp 0).trans hP0_f; simpa using this
                rw [Fin.sum_univ_succ, hg0, zero_add] at hsum; exact hsum,
                fun i => hp i.succ⟩
            invFun := fun ⟨g', hsum', hp'⟩ =>
              ⟨Fin.cons 0 g', by rw [Fin.sum_univ_succ]; simp [hsum'], fun i => by
                cases i using Fin.cases with
                | zero => simp [hP0_f]
                | succ j => simpa using hp' j⟩
            left_inv := fun ⟨g, hsum, hp⟩ => by
              have hg0 : g 0 = 0 := by have := (hp 0).trans hP0_f; simpa using this
              ext i; cases i using Fin.cases <;> simp [hg0]
            right_inv := fun ⟨g', _, _⟩ => by ext i; simp }
        change Nat.card T = _
        rw [Nat.card_congr hequiv, ih r S (by omega) P', hcardP]


def M8 : Nat := 0x8888888888888888
def M3 : Nat := 0x3333333333333333
def TARGET16 : Nat := 0x4444444444444444
def MASK64 : Nat := 0xFFFFFFFFFFFFFFFF

def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | p + 1 => k (p + 1)

def revForceNats : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    match x with
    | 0 => revForceNats xs (0 :: acc)
    | p + 1 => revForceNats xs ((p + 1) :: acc)

def withNatList {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  match revForceNats (revForceNats xs []) [] with
  | [] => k []
  | h :: t => k (h :: t)

def revForcePairs : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (a, b) :: xs, acc =>
    withNat a fun a1 =>
    withNat b fun b1 =>
    revForcePairs xs ((a1, b1) :: acc)

def withPairList {α : Type} (xs : List (Nat × Nat)) (k : List (Nat × Nat) → α) : α :=
  match revForcePairs (revForcePairs xs []) [] with
  | [] => k []
  | h :: t => k (h :: t)

def pop64 (x : Nat) : Nat :=
  let x1 := x - ((x >>> 1) &&& 0x5555555555555555)
  let x2 := (x1 &&& 0x3333333333333333) + ((x1 >>> 2) &&& 0x3333333333333333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F0F0F0F0F
  ((x3 * 0x0101010101010101) >>> 56) &&& 0xFF

def pop128 (x : Nat) : Nat :=
  match Nat.beq (x >>> 64) 0 with
  | true => pop64 x
  | false => pop64 (x &&& MASK64) + pop64 (x >>> 64)

def ctz64 (x : Nat) : Nat :=
  let n0 := match Nat.beq (x &&& 0xFFFFFFFF) 0 with | true => 32 | false => 0
  let x1 := x >>> n0
  let n1 := match Nat.beq (x1 &&& 0xFFFF) 0 with | true => 16 | false => 0
  let x2 := x1 >>> n1
  let n2 := match Nat.beq (x2 &&& 0xFF) 0 with | true => 8 | false => 0
  let x3 := x2 >>> n2
  let n3 := match Nat.beq (x3 &&& 0xF) 0 with | true => 4 | false => 0
  let x4 := x3 >>> n3
  let n4 := match Nat.beq (x4 &&& 3) 0 with | true => 2 | false => 0
  let x5 := x4 >>> n4
  let n5 := match Nat.beq (x5 &&& 1) 0 with | true => 1 | false => 0
  n0 + n1 + n2 + n3 + n4 + n5

def ctz128 (x : Nat) : Nat :=
  let lo := x &&& MASK64
  match Nat.beq lo 0 with
  | false => ctz64 lo
  | true => 64 + ctz64 (x >>> 64)

inductive ArrTree (α : Type) where
  | leaf : α → ArrTree α
  | node : ArrTree α → ArrTree α → ArrTree α

def ArrTree.get {α : Type} (dflt : α) : Nat → ArrTree α → Nat → α
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => dflt
  | d + 1, .node l r, idx =>
    match Nat.beq (idx &&& 1) 0 with
    | true => ArrTree.get dflt d l (idx >>> 1)
    | false => ArrTree.get dflt d r (idx >>> 1)

def buildArrTree {α : Type} (f : Nat → α) : Nat → Nat → Nat → ArrTree α
  | 0, base, _ => .leaf (f base)
  | d + 1, base, stride =>
    .node (buildArrTree f d base (stride * 2)) (buildArrTree f d (base + stride) (stride * 2))

def strictArrTree {v : Type} (dflt : v) (fv : v → Bool × v) : ArrTree v → Bool × ArrTree v
  | .leaf val =>
    match fv val with
    | (true, val1) => (true, .leaf val1)
    | (false, _) => (false, .leaf dflt)
  | .node l r =>
    match strictArrTree dflt fv l with
    | (false, _) => (false, .leaf dflt)
    | (true, l1) =>
      match strictArrTree dflt fv r with
      | (false, _) => (false, .leaf dflt)
      | (true, r1) => (true, .node l1 r1)

def withStrictArrTree {v α : Type} (dflt : v) (fv : v → Bool × v) (t : ArrTree v) (k : ArrTree v → α) : α :=
  match strictArrTree dflt fv t with
  | (true, t1) => k t1
  | (false, _) => k (.leaf dflt)

def fvNat (x : Nat) : Bool × Nat :=
  match x with | 0 => (true, 0) | p + 1 => (true, p + 1)

def fvPair (p : Nat × Nat) : Bool × (Nat × Nat) :=
  match p with
  | (a, b) =>
    withNat a fun a1 =>
    withNat b fun b1 =>
    (true, (a1, b1))

@[simp] lemma withNat_eq {α : Type} (x : Nat) (k : Nat → α) : withNat x k = k x := by
  cases x <;> rfl

lemma revForceNats_eq (xs acc : List Nat) : revForceNats xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [revForceNats, ih]

@[simp] lemma withNatList_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    withNatList xs k = k xs := by
  unfold withNatList; rw [revForceNats_eq, revForceNats_eq]; simp; cases xs <;> rfl

lemma revForcePairs_eq (xs acc : List (Nat × Nat)) : revForcePairs xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a, b⟩; simp [revForcePairs, ih]

@[simp] lemma withPairList_eq {α : Type} (xs : List (Nat × Nat)) (k : List (Nat × Nat) → α) :
    withPairList xs k = k xs := by
  unfold withPairList; rw [revForcePairs_eq, revForcePairs_eq]; simp; cases xs <;> rfl

lemma strictArrTree_id {v : Type} (dflt : v) (fv : v → Bool × v)
    (hfv : ∀ x, fv x = (true, x)) (t : ArrTree v) :
    strictArrTree dflt fv t = (true, t) := by
  induction t with
  | leaf val => simp [strictArrTree, hfv]
  | node l r ihl ihr => simp [strictArrTree, ihl, ihr]

@[simp] lemma fvNat_eq (x : Nat) : fvNat x = (true, x) := by cases x <;> rfl
@[simp] lemma fvPair_eq (p : Nat × Nat) : fvPair p = (true, p) := by rcases p with ⟨a, b⟩; simp [fvPair]

@[simp] lemma withStrictArrTree_nat {α : Type} (t : ArrTree Nat) (k : ArrTree Nat → α) :
    withStrictArrTree 0 fvNat t k = k t := by
  simp [withStrictArrTree, strictArrTree_id 0 fvNat fvNat_eq]

@[simp] lemma withStrictArrTree_pair {α : Type} (t : ArrTree (Nat × Nat)) (k : ArrTree (Nat × Nat) → α) :
    withStrictArrTree (0, 0) fvPair t k = k t := by
  simp [withStrictArrTree, strictArrTree_id (0, 0) fvPair fvPair_eq]

lemma ArrTree.get_buildArrTree {α : Type} (dflt : α) (f : Nat → α) (d base stride idx : Nat)
    (hidx : idx < 2 ^ d) :
    ArrTree.get dflt d (buildArrTree f d base stride) idx = f (base + idx * stride) := by
  induction d generalizing base stride idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simp [buildArrTree, ArrTree.get]
  | succ d ih =>
    simp only [buildArrTree, ArrTree.get]
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow _ 1]
    by_cases hm0 : idx % 2 = 0
    · have hidx_eq : idx = 2 * (idx / 2) := by omega
      simp only [hm0, show Nat.beq 0 0 = true from rfl]
      rw [ih base (stride * 2) (idx / 2) hdiv]; congr 1
      conv_rhs => rw [hidx_eq]
      ring
    · have hm1 : idx % 2 = 1 := by omega
      have hidx_eq : idx = 2 * (idx / 2) + 1 := by omega
      simp only [hm1, show Nat.beq 1 0 = false from rfl]
      rw [ih (base + stride) (stride * 2) (idx / 2) hdiv]; congr 1
      conv_rhs => rw [hidx_eq]
      ring

/-! ### Bitwise lemmas: `testBit` of `lo + 2^k * hi`, `lsb_spec`, and `pop128_eq` -/

lemma testBit_add_mul_two_pow {lo hi k : ℕ} (hlo : lo < 2 ^ k) (j : ℕ) :
    (lo + 2 ^ k * hi).testBit j = if j < k then lo.testBit j else hi.testBit (j - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j < k
  · rw [if_pos hjk]
    have hpow : 2 ^ k * hi = 2 ^ j * (2 ^ (k - j) * hi) := by
      rw [← mul_assoc, ← pow_add, show j + (k - j) = k by omega]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have hmod : (lo / 2 ^ j + 2 ^ (k - j) * hi) % 2 = (lo / 2 ^ j) % 2 := by
      have hk1 : 2 ^ (k - j) * hi = 2 * (2 ^ (k - j - 1) * hi) := by
        conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, pow_succ', mul_assoc]
      rw [hk1, Nat.add_mul_mod_self_left]
    rw [hmod]
  · rw [if_neg hjk]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, show k + (j - k) = j by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo, zero_add]

lemma ctz128_two_pow : ∀ q : Fin 128, ctz128 (1 <<< q.val) = q.val := by
  decide +kernel

private lemma exists_two_pow_mul_odd : ∀ x : ℕ, x ≠ 0 → ∃ q m : ℕ, x = 2 ^ q * (2 * m + 1) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx0
    by_cases hm : x % 2 = 1
    · exact ⟨0, x / 2, by omega⟩
    · have hdiv0 : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < x := by omega
      obtain ⟨q, m, hqm⟩ := ih (x / 2) hdiv_lt hdiv0
      refine ⟨q + 1, m, ?_⟩
      calc x = 2 * (x / 2) := by omega
        _ = 2 * (2 ^ q * (2 * m + 1)) := by rw [hqm]
        _ = 2 ^ (q + 1) * (2 * m + 1) := by ring

lemma lsb_spec {av : ℕ} (hav0 : av ≠ 0) (hav : av < 2 ^ 128) :
    let prev := av &&& (av - 1)
    let lsb := av - prev
    let q := ctz128 lsb
    q < 128 ∧ lsb = 1 <<< q ∧ av.testBit q = true ∧ prev = av ^^^ (1 <<< q) ∧ prev < av := by
  obtain ⟨q, m, hqm⟩ := exists_two_pow_mul_odd av hav0
  have hq128 : q < 128 := by
    by_contra hge
    have hpow : 2 ^ 128 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have hle : 2 ^ q * 1 ≤ 2 ^ q * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith
  have hpow_pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hav_split : av = 2 ^ q + 2 ^ (q + 1) * m := by rw [hqm, Nat.pow_succ]; ring
  have hav1_split : av - 1 = (2 ^ q - 1) + 2 ^ (q + 1) * m := by omega
  have hprev_eq : av &&& (av - 1) = 2 ^ (q + 1) * m := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, hav1_split, hav_split,
      testBit_add_mul_two_pow (by rw [Nat.pow_succ]; omega),
      testBit_add_mul_two_pow (by rw [Nat.pow_succ]; omega),
      show 2 ^ (q + 1) * m = 0 + 2 ^ (q + 1) * m by omega,
      testBit_add_mul_two_pow (Nat.two_pow_pos (q + 1))]
    by_cases hj : j < q + 1
    · simp only [hj, ↓reduceIte, Nat.zero_testBit]
      by_cases hjq : j = q
      · subst hjq; rw [Nat.testBit_lt_two_pow (by omega : 2 ^ j - 1 < 2 ^ j), Bool.and_false]
      · have h2j : (2 ^ q).testBit j = false := by
          rw [← Nat.one_shiftLeft, Nat.testBit_shiftLeft]; simp [show ¬ q ≤ j by omega]
        rw [h2j, Bool.false_and]
    · simp [hj]
  have hlsb_eq : av - (av &&& (av - 1)) = 1 <<< q := by
    rw [hprev_eq, Nat.one_shiftLeft]; omega
  have hctz : ctz128 (av - (av &&& (av - 1))) = q := by
    rw [hlsb_eq]; exact ctz128_two_pow ⟨q, hq128⟩
  have htb_q : av.testBit q = true := by
    rw [hav_split, testBit_add_mul_two_pow (by rw [Nat.pow_succ]; omega)]
    simp [Nat.testBit_two_pow_self]
  have hxor : 2 ^ (q + 1) * m = av ^^^ (1 <<< q) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, hav_split,
      testBit_add_mul_two_pow (by rw [Nat.pow_succ]; omega),
      show 2 ^ (q + 1) * m = 0 + 2 ^ (q + 1) * m by omega,
      testBit_add_mul_two_pow (Nat.two_pow_pos (q + 1)),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hj : j < q + 1
    · simp only [hj, ↓reduceIte, Nat.zero_testBit]
      by_cases hjq : j = q <;> simp [hjq]
    · have hne : q ≠ j := by omega
      simp [hj, hne]
  dsimp only
  rw [hctz, hlsb_eq, hprev_eq, ← hxor]
  exact ⟨hq128, rfl, htb_q, rfl, by omega⟩

/-! ### `pop64` and `pop128` via fast byte decomposition (`linarith` + `ring`) -/

def bitCard (N x : ℕ) : ℕ :=
  ((range N).filter fun i => x.testBit i = true).card

lemma bitCard_split {N1 N2 x : ℕ} :
    bitCard (N1 + N2) x = bitCard N1 (x % 2 ^ N1) + bitCard N2 (x / 2 ^ N1) := by
  unfold bitCard
  have hsplit : range (N1 + N2) = range N1 ∪ (range N2).map (addLeftEmbedding N1) := by
    ext i; simp only [mem_range, mem_union, mem_map, addLeftEmbedding_apply]
    exact ⟨fun hi => if h1 : i < N1 then Or.inl h1 else Or.inr ⟨i - N1, by omega, by omega⟩,
      by rintro (h1 | ⟨j, hj, rfl⟩) <;> omega⟩
  have hdisj : Disjoint (range N1) ((range N2).map (addLeftEmbedding N1)) := by
    rw [disjoint_left]; intro i hi1 hi2
    simp only [mem_range, mem_map, addLeftEmbedding_apply] at hi1 hi2
    obtain ⟨j, _, rfl⟩ := hi2; omega
  rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
  congr 1
  · congr 1; ext i; simp only [mem_filter, mem_range, and_congr_right_iff]
    intro hi; rw [Nat.testBit_mod_two_pow]; simp [hi]
  · rw [filter_map, card_map]; congr 1; ext j
    simp only [mem_filter, mem_range, Function.comp_apply, addLeftEmbedding_apply, and_congr_right_iff]
    intro _; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, add_comm]

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private lemma byteAt_pack8 {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (_h7 : b7 < 256) (j : ℕ) :
    (pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit j =
      if j < 8 then b0.testBit j
      else if j < 16 then b1.testBit (j - 8)
      else if j < 24 then b2.testBit (j - 16)
      else if j < 32 then b3.testBit (j - 24)
      else if j < 40 then b4.testBit (j - 32)
      else if j < 48 then b5.testBit (j - 40)
      else if j < 56 then b6.testBit (j - 48)
      else b7.testBit (j - 56) := by
  unfold pack8
  have p8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  simp only [p8]
  by_cases h_8 : j < 8
  · rw [if_pos h_8, testBit_add_mul_two_pow h0, if_pos h_8]
  · rw [if_neg h_8, testBit_add_mul_two_pow h0, if_neg h_8]
    by_cases h_16 : j < 16
    · rw [if_pos h_16, testBit_add_mul_two_pow h1, if_pos (by omega)]
    · rw [if_neg h_16, testBit_add_mul_two_pow h1, if_neg (by omega)]
      by_cases h_24 : j < 24
      · rw [if_pos h_24, testBit_add_mul_two_pow h2, if_pos (by omega)]; congr 1
      · rw [if_neg h_24, testBit_add_mul_two_pow h2, if_neg (by omega)]
        by_cases h_32 : j < 32
        · rw [if_pos h_32, testBit_add_mul_two_pow h3, if_pos (by omega)]; congr 1
        · rw [if_neg h_32, testBit_add_mul_two_pow h3, if_neg (by omega)]
          by_cases h_40 : j < 40
          · rw [if_pos h_40, testBit_add_mul_two_pow h4, if_pos (by omega)]; congr 1
          · rw [if_neg h_40, testBit_add_mul_two_pow h4, if_neg (by omega)]
            by_cases h_48 : j < 48
            · rw [if_pos h_48, testBit_add_mul_two_pow h5, if_pos (by omega)]; congr 1
            · rw [if_neg h_48, testBit_add_mul_two_pow h5, if_neg (by omega)]
              by_cases h_56 : j < 56
              · rw [if_pos h_56, testBit_add_mul_two_pow h6, if_pos (by omega)]; congr 1
              · rw [if_neg h_56, testBit_add_mul_two_pow h6, if_neg (by omega)]; congr 1

private lemma shr_and_pack8 {s m b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hs : s ≤ 4) (hm : m < 2 ^ (8 - s))
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7) >>> s) &&& pack8 m m m m m m m m =
      pack8 ((b0 >>> s) &&& m) ((b1 >>> s) &&& m) ((b2 >>> s) &&& m) ((b3 >>> s) &&& m)
            ((b4 >>> s) &&& m) ((b5 >>> s) &&& m) ((b6 >>> s) &&& m) ((b7 >>> s) &&& m) := by
  have hm256 : m < 256 := lt_of_lt_of_le hm (by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 - s ≤ 8 by omega)
    norm_num at this; exact this)
  have hc (b : ℕ) : (b >>> s) &&& m < 256 := lt_of_le_of_lt Nat.and_le_right hm256
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    byteAt_pack8 h0 h1 h2 h3 h4 h5 h6 h7 (s + j),
    byteAt_pack8 hm256 hm256 hm256 hm256 hm256 hm256 hm256 hm256 j,
    byteAt_pack8 (hc b0) (hc b1) (hc b2) (hc b3) (hc b4) (hc b5) (hc b6) (hc b7) j]
  have hm_hi (k : ℕ) (hk : 8 - s ≤ k) : m.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk))
  by_cases hj8 : j < 8
  · by_cases htop : 8 - s ≤ j
    · simp [hj8, hm_hi j htop, Nat.testBit_and]
    · simp [hj8, show s + j < 8 by omega, Nat.testBit_and, Nat.testBit_shiftRight]
  · by_cases hj16 : j < 16
    · by_cases htop : 8 - s ≤ j - 8
      · simp [hj8, hj16, hm_hi (j - 8) htop, Nat.testBit_and]
      · simp [hj8, hj16, show ¬ s + j < 8 by omega, show s + j < 16 by omega,
          Nat.testBit_and, Nat.testBit_shiftRight, show s + (j - 8) = s + j - 8 by omega]
    · by_cases hj24 : j < 24
      · by_cases htop : 8 - s ≤ j - 16
        · simp [hj8, hj16, hj24, hm_hi (j - 16) htop, Nat.testBit_and]
        · simp [hj8, hj16, hj24, show ¬ s + j < 8 by omega, show ¬ s + j < 16 by omega,
            show s + j < 24 by omega, Nat.testBit_and, Nat.testBit_shiftRight,
            show s + (j - 16) = s + j - 16 by omega]
      · by_cases hj32 : j < 32
        · by_cases htop : 8 - s ≤ j - 24
          · simp [hj8, hj16, hj24, hj32, hm_hi (j - 24) htop, Nat.testBit_and]
          · simp [hj8, hj16, hj24, hj32, show ¬ s + j < 8 by omega, show ¬ s + j < 16 by omega,
              show ¬ s + j < 24 by omega, show s + j < 32 by omega, Nat.testBit_and,
              Nat.testBit_shiftRight, show s + (j - 24) = s + j - 24 by omega]
        · by_cases hj40 : j < 40
          · by_cases htop : 8 - s ≤ j - 32
            · simp [hj8, hj16, hj24, hj32, hj40, hm_hi (j - 32) htop, Nat.testBit_and]
            · simp [hj8, hj16, hj24, hj32, hj40, show ¬ s + j < 8 by omega,
                show ¬ s + j < 16 by omega, show ¬ s + j < 24 by omega, show ¬ s + j < 32 by omega,
                show s + j < 40 by omega, Nat.testBit_and, Nat.testBit_shiftRight,
                show s + (j - 32) = s + j - 32 by omega]
          · by_cases hj48 : j < 48
            · by_cases htop : 8 - s ≤ j - 40
              · simp [hj8, hj16, hj24, hj32, hj40, hj48, hm_hi (j - 40) htop, Nat.testBit_and]
              · simp [hj8, hj16, hj24, hj32, hj40, hj48, show ¬ s + j < 8 by omega,
                  show ¬ s + j < 16 by omega, show ¬ s + j < 24 by omega, show ¬ s + j < 32 by omega,
                  show ¬ s + j < 40 by omega, show s + j < 48 by omega, Nat.testBit_and,
                  Nat.testBit_shiftRight, show s + (j - 40) = s + j - 40 by omega]
            · by_cases hj56 : j < 56
              · by_cases htop : 8 - s ≤ j - 48
                · simp [hj8, hj16, hj24, hj32, hj40, hj48, hj56, hm_hi (j - 48) htop, Nat.testBit_and]
                · simp [hj8, hj16, hj24, hj32, hj40, hj48, hj56, show ¬ s + j < 8 by omega,
                    show ¬ s + j < 16 by omega, show ¬ s + j < 24 by omega, show ¬ s + j < 32 by omega,
                    show ¬ s + j < 40 by omega, show ¬ s + j < 48 by omega, show s + j < 56 by omega,
                    Nat.testBit_and, Nat.testBit_shiftRight, show s + (j - 48) = s + j - 48 by omega]
              · by_cases htop : 8 - s ≤ j - 56
                · simp [hj8, hj16, hj24, hj32, hj40, hj48, hj56, hm_hi (j - 56) htop, Nat.testBit_and]
                · simp [hj8, hj16, hj24, hj32, hj40, hj48, hj56, show ¬ s + j < 8 by omega,
                    show ¬ s + j < 16 by omega, show ¬ s + j < 24 by omega, show ¬ s + j < 32 by omega,
                    show ¬ s + j < 40 by omega, show ¬ s + j < 48 by omega, show ¬ s + j < 56 by omega,
                    Nat.testBit_and, Nat.testBit_shiftRight, show s + (j - 56) = s + j - 56 by omega]

private def eOfByte (b : ℕ) : ℕ :=
  let d := b - ((b >>> 1) &&& 0x55)
  (d &&& 0x33) + ((d >>> 2) &&& 0x33)

private lemma byte_swar_spec : ∀ b : Fin 256,
    let c := (b.val >>> 1) &&& 0x55
    let d := b.val - c
    let e := eOfByte b.val
    c ≤ b.val ∧ d < 256 ∧ e < 256 ∧ e / 16 ≤ 4 ∧ e % 16 ≤ 4 ∧
      ((e &&& 0x0F) + ((e >>> 4) &&& 0x0F)) = bitCard 8 b.val ∧ bitCard 8 b.val ≤ 8 := by
  decide +kernel

private lemma e_pair_spec : ∀ (b : Fin 256) (eh_lo : Fin 5),
    let e := eOfByte b.val
    let v := e + (e / 16) + eh_lo.val * 16
    v < 256 ∧ (v &&& 0x0F) = (e &&& 0x0F) + ((e >>> 4) &&& 0x0F) := by
  decide +kernel

private lemma pack8_decomp (x : ℕ) (hx : x < 2 ^ 64) :
    x = pack8 (x % 256) ((x / 256) % 256) ((x / 256 ^ 2) % 256) ((x / 256 ^ 3) % 256)
              ((x / 256 ^ 4) % 256) ((x / 256 ^ 5) % 256) ((x / 256 ^ 6) % 256) ((x / 256 ^ 7) % 256) := by
  have htop : x / 256 ^ 7 < 256 := Nat.div_lt_of_lt_mul (by norm_num at hx ⊢; exact hx)
  have h0 := (Nat.mod_add_div x 256).symm
  have h1 := (Nat.mod_add_div (x / 256) 256).symm
  have h2 := (Nat.mod_add_div (x / 256 ^ 2) 256).symm
  have h3 := (Nat.mod_add_div (x / 256 ^ 3) 256).symm
  have h4 := (Nat.mod_add_div (x / 256 ^ 4) 256).symm
  have h5 := (Nat.mod_add_div (x / 256 ^ 5) 256).symm
  have h6 := (Nat.mod_add_div (x / 256 ^ 6) 256).symm
  simp only [Nat.div_div_eq_div_mul] at h1 h2 h3 h4 h5 h6
  unfold pack8
  rw [Nat.mod_eq_of_lt htop]
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  linarith

private lemma pack8_sub {b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : ℕ}
    (h0 : c0 ≤ b0) (h1 : c1 ≤ b1) (h2 : c2 ≤ b2) (h3 : c3 ≤ b3)
    (h4 : c4 ≤ b4) (h5 : c5 ≤ b5) (h6 : c6 ≤ b6) (h7 : c7 ≤ b7) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 - pack8 c0 c1 c2 c3 c4 c5 c6 c7 =
      pack8 (b0 - c0) (b1 - c1) (b2 - c2) (b3 - c3) (b4 - c4) (b5 - c5) (b6 - c6) (b7 - c7) := by
  apply Nat.sub_eq_of_eq_add
  unfold pack8
  zify [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma pack8_shr4 {e0 e1 e2 e3 e4 e5 e6 e7 : ℕ} :
    (pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4 =
      pack8 (e0 / 16 + (e1 % 16) * 16) (e1 / 16 + (e2 % 16) * 16)
            (e2 / 16 + (e3 % 16) * 16) (e3 / 16 + (e4 % 16) * 16)
            (e4 / 16 + (e5 % 16) * 16) (e5 / 16 + (e6 % 16) * 16)
            (e6 / 16 + (e7 % 16) * 16) (e7 / 16) := by
  rw [Nat.shiftRight_eq_div_pow]
  have e_split (e : ℕ) : e = e % 16 + 16 * (e / 16) := (Nat.mod_add_div e 16).symm
  have hlt16 : e0 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
  have hrew : pack8 e0 e1 e2 e3 e4 e5 e6 e7 =
      e0 % 16 + 2 ^ 4 * pack8 (e0 / 16 + (e1 % 16) * 16) (e1 / 16 + (e2 % 16) * 16)
        (e2 / 16 + (e3 % 16) * 16) (e3 / 16 + (e4 % 16) * 16)
        (e4 / 16 + (e5 % 16) * 16) (e5 / 16 + (e6 % 16) * 16)
        (e6 / 16 + (e7 % 16) * 16) (e7 / 16) := by
    unfold pack8
    have := e_split e0; have := e_split e1; have := e_split e2; have := e_split e3
    have := e_split e4; have := e_split e5; have := e_split e6; have := e_split e7
    linarith
  rw [hrew, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt16, zero_add]

private lemma pack8_mul_sum {p0 p1 p2 p3 p4 p5 p6 p7 : ℕ}
    (h0 : p0 ≤ 8) (h1 : p1 ≤ 8) (h2 : p2 ≤ 8) (h3 : p3 ≤ 8)
    (h4 : p4 ≤ 8) (h5 : p5 ≤ 8) (h6 : p6 ≤ 8) (h7 : p7 ≤ 8) :
    (((pack8 p0 p1 p2 p3 p4 p5 p6 p7) * 0x0101010101010101) >>> 56) &&& 0xFF =
      p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 := by
  rw [Nat.shiftRight_eq_div_pow, show (0xFF : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  let S := p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7
  let rem := p0 + 256 * (p0 + p1) + 256 ^ 2 * (p0 + p1 + p2) +
    256 ^ 3 * (p0 + p1 + p2 + p3) + 256 ^ 4 * (p0 + p1 + p2 + p3 + p4) +
    256 ^ 5 * (p0 + p1 + p2 + p3 + p4 + p5) + 256 ^ 6 * (p0 + p1 + p2 + p3 + p4 + p5 + p6)
  let hi := (p1 + p2 + p3 + p4 + p5 + p6 + p7) + 256 * (p2 + p3 + p4 + p5 + p6 + p7) +
    256 ^ 2 * (p3 + p4 + p5 + p6 + p7) + 256 ^ 3 * (p4 + p5 + p6 + p7) +
    256 ^ 4 * (p5 + p6 + p7) + 256 ^ 5 * (p6 + p7) + 256 ^ 6 * p7
  have hprod : (pack8 p0 p1 p2 p3 p4 p5 p6 p7) * 0x0101010101010101 =
      rem + 2 ^ 56 * (S + 256 * hi) := by
    unfold pack8 rem S hi; ring
  have hrem_lt : rem < 2 ^ 56 := by unfold rem; linarith
  have hS_lt : S < 2 ^ 8 := by unfold S; linarith
  rw [hprod, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add,
    show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS_lt]

lemma pop64_eq {x : ℕ} (hx : x < 2 ^ 64) : pop64 x = bitCard 64 x := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 256 ^ 2) % 256; let b3 := (x / 256 ^ 3) % 256
  let b4 := (x / 256 ^ 4) % 256; let b5 := (x / 256 ^ 5) % 256
  let b6 := (x / 256 ^ 6) % 256; let b7 := (x / 256 ^ 7) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hb4 : b4 < 256 := Nat.mod_lt _ (by decide)
  have hb5 : b5 < 256 := Nat.mod_lt _ (by decide)
  have hb6 : b6 < 256 := Nat.mod_lt _ (by decide)
  have hb7 : b7 < 256 := Nat.mod_lt _ (by decide)
  have hx_pack : x = pack8 b0 b1 b2 b3 b4 b5 b6 b7 := pack8_decomp x hx
  have s0 := byte_swar_spec ⟨b0, hb0⟩; have s1 := byte_swar_spec ⟨b1, hb1⟩
  have s2 := byte_swar_spec ⟨b2, hb2⟩; have s3 := byte_swar_spec ⟨b3, hb3⟩
  have s4 := byte_swar_spec ⟨b4, hb4⟩; have s5 := byte_swar_spec ⟨b5, hb5⟩
  have s6 := byte_swar_spec ⟨b6, hb6⟩; have s7 := byte_swar_spec ⟨b7, hb7⟩
  dsimp only at s0 s1 s2 s3 s4 s5 s6 s7
  unfold pop64
  have hm55 : (0x5555555555555555 : ℕ) = pack8 0x55 0x55 0x55 0x55 0x55 0x55 0x55 0x55 := by decide
  have hm33 : (0x3333333333333333 : ℕ) = pack8 0x33 0x33 0x33 0x33 0x33 0x33 0x33 0x33 := by decide
  have hm0F : (0x0F0F0F0F0F0F0F0F : ℕ) = pack8 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F := by decide
  have step1 : (x >>> 1) &&& 0x5555555555555555 =
      pack8 ((b0 >>> 1) &&& 0x55) ((b1 >>> 1) &&& 0x55) ((b2 >>> 1) &&& 0x55) ((b3 >>> 1) &&& 0x55)
            ((b4 >>> 1) &&& 0x55) ((b5 >>> 1) &&& 0x55) ((b6 >>> 1) &&& 0x55) ((b7 >>> 1) &&& 0x55) := by
    rw [hx_pack, hm55]
    exact shr_and_pack8 (by decide) (by decide) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  let d0 := b0 - ((b0 >>> 1) &&& 0x55); let d1 := b1 - ((b1 >>> 1) &&& 0x55)
  let d2 := b2 - ((b2 >>> 1) &&& 0x55); let d3 := b3 - ((b3 >>> 1) &&& 0x55)
  let d4 := b4 - ((b4 >>> 1) &&& 0x55); let d5 := b5 - ((b5 >>> 1) &&& 0x55)
  let d6 := b6 - ((b6 >>> 1) &&& 0x55); let d7 := b7 - ((b7 >>> 1) &&& 0x55)
  have hx1 : x - ((x >>> 1) &&& 0x5555555555555555) = pack8 d0 d1 d2 d3 d4 d5 d6 d7 := by
    rw [step1, hx_pack]
    exact pack8_sub s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1
  have step2a : (pack8 d0 d1 d2 d3 d4 d5 d6 d7) &&& 0x3333333333333333 =
      pack8 (d0 &&& 0x33) (d1 &&& 0x33) (d2 &&& 0x33) (d3 &&& 0x33)
            (d4 &&& 0x33) (d5 &&& 0x33) (d6 &&& 0x33) (d7 &&& 0x33) := by
    rw [hm33]
    have h := shr_and_pack8 (s := 0) (m := 0x33) (by decide) (by decide)
      s0.2.1 s1.2.1 s2.2.1 s3.2.1 s4.2.1 s5.2.1 s6.2.1 s7.2.1
    simpa [Nat.shiftRight_zero] using h
  have step2b : ((pack8 d0 d1 d2 d3 d4 d5 d6 d7) >>> 2) &&& 0x3333333333333333 =
      pack8 ((d0 >>> 2) &&& 0x33) ((d1 >>> 2) &&& 0x33) ((d2 >>> 2) &&& 0x33) ((d3 >>> 2) &&& 0x33)
            ((d4 >>> 2) &&& 0x33) ((d5 >>> 2) &&& 0x33) ((d6 >>> 2) &&& 0x33) ((d7 >>> 2) &&& 0x33) := by
    rw [hm33]
    exact shr_and_pack8 (by decide) (by decide)
      s0.2.1 s1.2.1 s2.2.1 s3.2.1 s4.2.1 s5.2.1 s6.2.1 s7.2.1
  let e0 := eOfByte b0; let e1 := eOfByte b1; let e2 := eOfByte b2; let e3 := eOfByte b3
  let e4 := eOfByte b4; let e5 := eOfByte b5; let e6 := eOfByte b6; let e7 := eOfByte b7
  have hx2 : ((x - ((x >>> 1) &&& 0x5555555555555555)) &&& 0x3333333333333333) +
      (((x - ((x >>> 1) &&& 0x5555555555555555)) >>> 2) &&& 0x3333333333333333) =
      pack8 e0 e1 e2 e3 e4 e5 e6 e7 := by
    rw [hx1, step2a, step2b]
    unfold pack8 e0 e1 e2 e3 e4 e5 e6 e7 eOfByte d0 d1 d2 d3 d4 d5 d6 d7; ring
  have hshr4 : (pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4 = _ := pack8_shr4
  have n0 := e_pair_spec ⟨b0, hb0⟩ ⟨e1 % 16, Nat.lt_succ_of_le s1.2.2.2.2.1⟩
  have n1 := e_pair_spec ⟨b1, hb1⟩ ⟨e2 % 16, Nat.lt_succ_of_le s2.2.2.2.2.1⟩
  have n2 := e_pair_spec ⟨b2, hb2⟩ ⟨e3 % 16, Nat.lt_succ_of_le s3.2.2.2.2.1⟩
  have n3 := e_pair_spec ⟨b3, hb3⟩ ⟨e4 % 16, Nat.lt_succ_of_le s4.2.2.2.2.1⟩
  have n4 := e_pair_spec ⟨b4, hb4⟩ ⟨e5 % 16, Nat.lt_succ_of_le s5.2.2.2.2.1⟩
  have n5 := e_pair_spec ⟨b5, hb5⟩ ⟨e6 % 16, Nat.lt_succ_of_le s6.2.2.2.2.1⟩
  have n6 := e_pair_spec ⟨b6, hb6⟩ ⟨e7 % 16, Nat.lt_succ_of_le s7.2.2.2.2.1⟩
  have n7 := e_pair_spec ⟨b7, hb7⟩ ⟨0, by decide⟩
  dsimp only at n0 n1 n2 n3 n4 n5 n6 n7
  rw [zero_mul, add_zero] at n7
  let v0 := e0 + e0 / 16 + (e1 % 16) * 16
  let v1 := e1 + e1 / 16 + (e2 % 16) * 16
  let v2 := e2 + e2 / 16 + (e3 % 16) * 16
  let v3 := e3 + e3 / 16 + (e4 % 16) * 16
  let v4 := e4 + e4 / 16 + (e5 % 16) * 16
  let v5 := e5 + e5 / 16 + (e6 % 16) * 16
  let v6 := e6 + e6 / 16 + (e7 % 16) * 16
  let v7 := e7 + e7 / 16
  have hx2_sum : pack8 e0 e1 e2 e3 e4 e5 e6 e7 + ((pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4) =
      pack8 v0 v1 v2 v3 v4 v5 v6 v7 := by
    rw [hshr4]; unfold pack8 v0 v1 v2 v3 v4 v5 v6 v7; ring
  have hx3 : (pack8 v0 v1 v2 v3 v4 v5 v6 v7) &&& 0x0F0F0F0F0F0F0F0F =
      pack8 (bitCard 8 b0) (bitCard 8 b1) (bitCard 8 b2) (bitCard 8 b3)
            (bitCard 8 b4) (bitCard 8 b5) (bitCard 8 b6) (bitCard 8 b7) := by
    rw [hm0F]
    have h := shr_and_pack8 (s := 0) (m := 0x0F) (by decide) (by decide)
      n0.1 n1.1 n2.1 n3.1 n4.1 n5.1 n6.1 n7.1
    simp only [Nat.shiftRight_zero] at h
    rw [h, n0.2, n1.2, n2.2, n3.2, n4.2, n5.2, n6.2, n7.2,
      s0.2.2.2.2.2.1, s1.2.2.2.2.2.1, s2.2.2.2.2.2.1, s3.2.2.2.2.2.1,
      s4.2.2.2.2.2.1, s5.2.2.2.2.2.1, s6.2.2.2.2.2.1, s7.2.2.2.2.2.1]
  have hbit64 : bitCard 64 x =
      bitCard 8 b0 + bitCard 8 b1 + bitCard 8 b2 + bitCard 8 b3 +
      bitCard 8 b4 + bitCard 8 b5 + bitCard 8 b6 + bitCard 8 b7 := by
    rw [show (64 : ℕ) = 8 + 56 by rfl, bitCard_split,
      show (56 : ℕ) = 8 + 48 by rfl, bitCard_split,
      show (48 : ℕ) = 8 + 40 by rfl, bitCard_split,
      show (40 : ℕ) = 8 + 32 by rfl, bitCard_split,
      show (32 : ℕ) = 8 + 24 by rfl, bitCard_split,
      show (24 : ℕ) = 8 + 16 by rfl, bitCard_split,
      show (16 : ℕ) = 8 + 8 by rfl, bitCard_split]
    have e_b0 : x % 2 ^ 8 = b0 := rfl
    have e_b1 : (x / 2 ^ 8) % 2 ^ 8 = b1 := rfl
    have e_b2 : ((x / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b2 := by simp [b2, Nat.div_div_eq_div_mul]
    have e_b3 : (((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b3 := by simp [b3, Nat.div_div_eq_div_mul]
    have e_b4 : ((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b4 := by simp [b4, Nat.div_div_eq_div_mul]
    have e_b5 : (((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b5 := by simp [b5, Nat.div_div_eq_div_mul]
    have e_b6 : ((((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b6 := by simp [b6, Nat.div_div_eq_div_mul]
    have e_b7 : ((((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8 = b7 := by
      simp only [b7, Nat.div_div_eq_div_mul]
      have htop : x / 256 ^ 7 < 256 := Nat.div_lt_of_lt_mul (by norm_num at hx ⊢; exact hx)
      rw [show ((((((2 ^ 8 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 : ℕ) = 256 ^ 7 by norm_num,
        Nat.mod_eq_of_lt htop]
    rw [e_b0, e_b1, e_b2, e_b3, e_b4, e_b5, e_b6, e_b7]
    ac_rfl
  dsimp only
  rw [hx2, hx2_sum, hx3, hbit64]
  exact pack8_mul_sum s0.2.2.2.2.2.2 s1.2.2.2.2.2.2 s2.2.2.2.2.2.2 s3.2.2.2.2.2.2
    s4.2.2.2.2.2.2 s5.2.2.2.2.2.2 s6.2.2.2.2.2.2 s7.2.2.2.2.2.2

lemma pop128_eq {N x : ℕ} (hN : N ≤ 128) (hx : x < 2 ^ N) :
    pop128 x = bitCard N x := by
  have hx128 : x < 2 ^ 128 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hN)
  have hcard128 : bitCard 128 x = bitCard N x := by
    have hsplit : 128 = N + (128 - N) := by omega
    rw [hsplit, bitCard_split, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
    have hz : bitCard (128 - N) 0 = 0 := by simp [bitCard]
    omega
  rw [← hcard128, show (128 : ℕ) = 64 + 64 by rfl, bitCard_split]
  unfold pop128
  have hsh : x >>> 64 = x / 2 ^ 64 := Nat.shiftRight_eq_div_pow x 64
  have hlo : x &&& MASK64 = x % 2 ^ 64 := by
    rw [show MASK64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  cases hbeq : Nat.beq (x >>> 64) 0 with
  | true =>
    have hdiv0 : x / 2 ^ 64 = 0 := by rw [← hsh]; exact Nat.eq_of_beq_eq_true hbeq
    have hx64 : x < 2 ^ 64 := by
      by_contra hge
      have := Nat.div_pos (not_lt.mp hge) (Nat.two_pow_pos 64)
      omega
    dsimp only
    rw [pop64_eq hx64, Nat.mod_eq_of_lt hx64, hdiv0]
    have hz : bitCard 64 0 = 0 := by simp [bitCard]
    omega
  | false =>
    have hdiv_lt : x / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hx128)
    dsimp only
    rw [hlo, hsh, pop64_eq (Nat.mod_lt x (by positivity)), pop64_eq hdiv_lt]


def MASK128 : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

/-! ### Grid mask builders and SWAR search definitions -/

def mkRowMaskGo (w row : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | c + 1, j, acc => mkRowMaskGo w row c (j + 1) (acc ||| (1 <<< (row * w + j)))

def mkColMaskGo (w col : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | r + 1, i, acc => mkColMaskGo w col r (i + 1) (acc ||| (1 <<< (i * w + col)))

def mkWinMaskR (w r0 c0 cLen : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rk + 1, i, acc =>
    let rowBits := mkRowMaskGo w i cLen c0 0
    mkWinMaskR w r0 c0 cLen rk (i + 1) (acc ||| rowBits)

def cellWincGoC (k l i j r0 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | ck + 1, c0, acc =>
    let acc1 := match Nat.ble c0 j && Nat.blt j (c0 + 3 + l) with
      | true => acc ||| (1 <<< ((r0 * 4 + c0) * 4))
      | false => acc
    cellWincGoC k l i j r0 ck (c0 + 1) acc1

def cellWincGoR (k l i j : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rk + 1, r0, acc =>
    let acc1 := match Nat.ble r0 i && Nat.blt i (r0 + 3 + k) with
      | true => cellWincGoC k l i j r0 4 0 acc
      | false => acc
    cellWincGoR k l i j rk (r0 + 1) acc1

def cellEntry (l k q : Nat) : Nat × Nat :=
  let h := 6 + k
  let w := 6 + l
  match Nat.blt q (h * w) with
  | false => (0, 0)
  | true =>
    let i := q / w
    let j := q % w
    let wq := cellWincGoR k l i j 4 0 0
    let bU := match Nat.blt 0 i with | true => 1 <<< ((i - 1) * w + j) | false => 0
    let bD := match Nat.blt (i + 1) h with | true => 1 <<< ((i + 1) * w + j) | false => 0
    let bL := match Nat.blt 0 j with | true => 1 <<< (i * w + (j - 1)) | false => 0
    let bR := match Nat.blt (j + 1) w with | true => 1 <<< (i * w + (j + 1)) | false => 0
    (wq, bU ||| bD ||| bL ||| bR)

def mkNotRightMask (h w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => mkNotRightMask h w i (acc ||| mkRowMaskGo w i (w - 1) 0 0)

def mkAllowDownOne (h w allM rgap : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cut => allM ^^^ cut
  | gk + 1, g, cut =>
    let cut1 := match Nat.beq ((rgap >>> g) &&& 1) 1 with
      | true => cut ||| mkRowMaskGo w (2 + g) w 0 0
      | false => cut
    mkAllowDownOne h w allM rgap gk (g + 1) cut1

def mkAllowDownList (h w k allM : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | rg + 1, acc =>
    let zr := pop64 rg
    let ad := mkAllowDownOne h w allM rg (k + 1) 0 0
    mkAllowDownList h w k allM rg ((zr, ad) :: acc)

def mkAllowRightOne (h w notR cgap : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cut => notR &&& (notR ^^^ (notR &&& cut))
  | gk + 1, g, cut =>
    let cut1 := match Nat.beq ((cgap >>> g) &&& 1) 1 with
      | true => cut ||| mkColMaskGo w (2 + g) h 0 0
      | false => cut
    mkAllowRightOne h w notR cgap gk (g + 1) cut1

def mkAllowRightList (h w l notR : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | cg + 1, acc =>
    let zc := pop64 cg
    let ar := mkAllowRightOne h w notR cg (l + 1) 0 0
    mkAllowRightList h w l notR cg ((zc, ar) :: acc)

def mkReqRows (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rk + 1, i => mkRowMaskGo w i w 0 0 :: mkReqRows w rk (i + 1)

def mkReqCols (h w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | ck + 1, j => mkColMaskGo w j h 0 0 :: mkReqCols h w ck (j + 1)

def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

def mkWinListGo (w k l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | wk + 1, wi =>
    let r0 := wi / 4
    let c0 := wi % 4
    (wi * 4, mkWinMaskR w r0 c0 (3 + l) (3 + k) r0 0) :: mkWinListGo w k l wk (wi + 1)

structure SWARCtx where
  h : Nat
  w : Nat
  allMask : Nat
  notRight6 : Nat
  mode6 : Bool
  cellTree : ArrTree (Nat × Nat)
  winTree : ArrTree Nat
  winList : List (Nat × Nat)
  reqMasks : List Nat
  allowR : List (Nat × Nat)
  allowD : List (Nat × Nat)

def withSWARCtx {α : Type} (l k : Nat) (mode6 : Bool) (cont : SWARCtx → α) : α :=
  withNat (6 + k) fun h =>
  withNat (6 + l) fun w =>
  withNat ((1 <<< (h * w)) - 1) fun allM =>
  withNat (mkNotRightMask h w h 0) fun notR =>
  withStrictArrTree (0, 0) fvPair (buildArrTree (cellEntry l k) 7 0 1) fun cTree =>
  let winFn := fun wi => mkWinMaskR w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0
  withStrictArrTree 0 fvNat (buildArrTree winFn 4 0 1) fun wTree =>
  withPairList (mkWinListGo w k l 16 0) fun wList =>
  withNatList (appendL (mkReqRows w k 3) (mkReqCols h w l 3)) fun rList =>
  withPairList (mkAllowRightList h w l notR (1 <<< (l + 1)) []) fun arList =>
  withPairList (mkAllowDownList h w k allM (1 <<< (k + 1)) []) fun adList =>
  cont {
    h := h, w := w, allMask := allM, notRight6 := notR, mode6 := mode6,
    cellTree := cTree, winTree := wTree, winList := wList, reqMasks := rList,
    allowR := arList, allowD := adList
  }

def forbidHit4 : Nat → Nat → ArrTree Nat → Nat → Nat
  | 0, _, _, nf => nf
  | fuel + 1, hit4, winTree, nf =>
    match Nat.beq hit4 0 with
    | true => nf
    | false =>
      let prev := hit4 &&& (hit4 - 1)
      let lsb := hit4 - prev
      let wi := ctz64 lsb >>> 2
      withNat (nf ||| ArrTree.get 0 4 winTree wi) fun nf1 =>
      forbidHit4 fuel prev winTree nf1

def addCell {α : Type} (ctx : SWARCtx) (chosen forb wsum isoMask q lsb : Nat)
    (cont : Nat → Nat → Nat → Nat → α) : α :=
  let (wq, nbm_q) := ArrTree.get (0, 0) 7 ctx.cellTree q
  withNat (wsum + wq) fun nw =>
  let hit4 := nw &&& TARGET16 &&& (TARGET16 ^^^ (wsum &&& TARGET16))
  withNat (forbidHit4 16 hit4 ctx.winTree (forb ||| lsb)) fun nf =>
  let addIso := match Nat.beq (chosen &&& nbm_q) 0 with | true => lsb | false => 0
  withNat ((isoMask &&& (ctx.allMask ^^^ nbm_q)) ||| addIso) fun niso =>
  withNat (chosen ||| lsb) fun nc =>
  cont nc nf nw niso

def findIsoSWAR (ctx : SWARCtx) (notForb : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, bestAv, bestLen => (bestAv, bestLen)
  | fuel + 1, tmp, bestAv, bestLen =>
    match Nat.beq tmp 0 with
    | true => (bestAv, bestLen)
    | false =>
      let prev := tmp &&& (tmp - 1)
      let p := ctz128 (tmp - prev)
      let (_, nbm_p) := ArrTree.get (0, 0) 7 ctx.cellTree p
      withNat (nbm_p &&& notForb) fun av =>
      match Nat.beq av 0 with
      | true => (0, 0)
      | false =>
        match Nat.beq (av &&& (av - 1)) 0 with
        | true => (av, 1)
        | false =>
          withNat (pop128 av) fun c =>
          match Nat.blt c bestLen with
          | true => findIsoSWAR ctx notForb fuel prev av c
          | false => findIsoSWAR ctx notForb fuel prev bestAv bestLen

def findReqSWAR (chosen notForb : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], bestAv, bestTake => (bestAv, bestTake)
  | rm :: rest, bestAv, bestTake =>
    match Nat.beq (chosen &&& rm) 0 with
    | false => findReqSWAR chosen notForb rest bestAv bestTake
    | true =>
      withNat (rm &&& notForb) fun av =>
      match Nat.beq av 0 with
      | true => (0, 0)
      | false =>
        match Nat.beq (av &&& (av - 1)) 0 with
        | true => (av, 1)
        | false =>
          withNat (pop128 av) fun c =>
          match Nat.blt c bestTake with
          | true => findReqSWAR chosen notForb rest av c
          | false => findReqSWAR chosen notForb rest bestAv bestTake

def findWinSWAR (notForb wsum : Nat) : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], bestAv, bestTake => (bestAv, bestTake)
  | (sh, wm) :: rest, bestAv, bestTake =>
    let cnt := (wsum >>> sh) &&& 15
    match Nat.blt cnt 4 with
    | false => findWinSWAR notForb wsum rest bestAv bestTake
    | true =>
      let need := 4 - cnt
      withNat (wm &&& notForb) fun av =>
      withNat (pop128 av) fun c =>
      match Nat.blt c need with
      | true => (0, 0)
      | false =>
        withNat (c - need + 1) fun tk =>
        match Nat.beq tk 1 with
        | true => (av, 1)
        | false =>
          match Nat.blt tk bestTake with
          | true => findWinSWAR notForb wsum rest av tk
          | false => findWinSWAR notForb wsum rest bestAv bestTake

def checkReqAll (chosen : Nat) : List Nat → Bool
  | [] => true
  | rm :: rest =>
    match Nat.beq (chosen &&& rm) 0 with
    | true => false
    | false => checkReqAll chosen rest

def checkCorners (h w chosen : Nat) : Bool :=
  let c0 := !(Nat.beq (chosen &&& 1) 0 && Nat.beq ((chosen >>> 1) &&& 1) 1 && Nat.beq ((chosen >>> w) &&& 1) 1)
  let c1 := !(Nat.beq ((chosen >>> (w - 1)) &&& 1) 0 && Nat.beq ((chosen >>> (w - 2)) &&& 1) 1 && Nat.beq ((chosen >>> (2 * w - 1)) &&& 1) 1)
  let c2 := !(Nat.beq ((chosen >>> ((h - 1) * w)) &&& 1) 0 && Nat.beq ((chosen >>> ((h - 1) * w + 1)) &&& 1) 1 && Nat.beq ((chosen >>> ((h - 2) * w)) &&& 1) 1)
  let c3 := !(Nat.beq ((chosen >>> (h * w - 1)) &&& 1) 0 && Nat.beq ((chosen >>> (h * w - 2)) &&& 1) 1 && Nat.beq ((chosen >>> ((h - 1) * w - 1)) &&& 1) 1)
  c0 && c1 && c2 && c3

def evalAllowD (w vpBase needV zc : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (zr, ad) :: rest, acc =>
    let vp := vpBase &&& ad
    let hasV := vp ||| (vp <<< w)
    match Nat.beq (needV &&& (needV ^^^ (needV &&& hasV))) 0 with
    | false => evalAllowD w vpBase needV zc rest acc
    | true =>
      match acc + (1 <<< (128 * (zr * 6 + zc))) with
      | 0 => evalAllowD w vpBase needV zc rest 0
      | p + 1 => evalAllowD w vpBase needV zc rest (p + 1)

def evalAllowR (w chosen vpBase hpBase : Nat) (allowD : List (Nat × Nat)) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (zc, ar) :: rest, acc =>
    let hp := hpBase &&& ar
    let hasH := hp ||| (hp <<< 1)
    withNat (chosen &&& (chosen ^^^ (chosen &&& hasH))) fun needV =>
    withNat (evalAllowD w vpBase needV zc allowD acc) fun acc1 =>
    evalAllowR w chosen vpBase hpBase allowD rest acc1

def evalLeaf (ctx : SWARCtx) (chosen acc : Nat) : Nat :=
  match ctx.mode6 with
  | true =>
    let comp := ctx.allMask ^^^ chosen
    let vp := comp &&& (comp >>> 6)
    let hp := comp &&& (comp >>> 1) &&& ctx.notRight6
    let hasNb := vp ||| (vp <<< 6) ||| hp ||| (hp <<< 1)
    match Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
    | true => match acc + 1 with | 0 => 0 | p + 1 => p + 1
    | false => acc
  | false =>
    withNat (chosen &&& (chosen >>> ctx.w)) fun vpBase =>
    withNat (chosen &&& (chosen >>> 1)) fun hpBase =>
    evalAllowR ctx.w chosen vpBase hpBase ctx.allowD ctx.allowR acc

def branchBits (ctx : SWARCtx) (step : Nat → Nat → Nat → Nat → Nat → Nat)
    (chosen wsum isoMask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, av, fcur, acc =>
    match Nat.beq av 0 with
    | true => acc
    | false =>
      let prev := av &&& (av - 1)
      withNat (av - prev) fun lsb =>
      let q := ctz128 lsb
      addCell ctx chosen fcur wsum isoMask q lsb fun nc nf nw niso =>
      withNat (step nc nf nw niso acc) fun acc1 =>
      withNat (fcur ||| lsb) fun nfcur =>
      branchBits ctx step chosen wsum isoMask k prev nfcur acc1

def swarSearch (ctx : SWARCtx) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | fuel + 1, chosen, forb, wsum, isoMask, acc =>
    withNat (ctx.allMask ^^^ forb) fun notForb =>
    match Nat.beq isoMask 0 with
    | false =>
      match findIsoSWAR ctx notForb 16 isoMask 0 999 with
      | (_, 0) => acc
      | (bAv, bLen) => branchBits ctx (swarSearch ctx fuel) chosen wsum isoMask bLen bAv forb acc
    | true =>
      match Nat.beq wsum TARGET16 with
      | true =>
        match checkReqAll chosen ctx.reqMasks && checkCorners ctx.h ctx.w chosen with
        | true => evalLeaf ctx chosen acc
        | false => acc
      | false =>
        match findReqSWAR chosen notForb ctx.reqMasks 0 999 with
        | (_, 0) => acc
        | (av1, 1) => branchBits ctx (swarSearch ctx fuel) chosen wsum isoMask 1 av1 forb acc
        | (avR, tkR) =>
          match findWinSWAR notForb wsum ctx.winList avR tkR with
          | (_, 0) => acc
          | (bAv, bTk) => branchBits ctx (swarSearch ctx fuel) chosen wsum isoMask bTk bAv forb acc

def count6Fast : Nat :=
  withSWARCtx 0 0 true fun ctx =>
  swarSearch ctx 128 0 0 0 0 0

def klPacked (l k : Nat) : Nat :=
  withSWARCtx l k false fun ctx =>
  swarSearch ctx 128 0 0 0 0 0

/-! ### Generic slot packing `packSlots W M f` -/

def packSlots (W M : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ m ∈ range M, f m * 2 ^ (W * m)

lemma packSlots_zero (W M : ℕ) : packSlots W M (fun _ => 0) = 0 := by
  simp [packSlots]

lemma packSlots_add (W M : ℕ) (f g : ℕ → ℕ) :
    packSlots W M f + packSlots W M g = packSlots W M (fun m => f m + g m) := by
  simp only [packSlots, ← sum_add_distrib, add_mul]

lemma packSlots_sum {ι : Type*} (W M : ℕ) (s : Finset ι) (g : ι → ℕ → ℕ) :
    (∑ x ∈ s, packSlots W M (g x)) = packSlots W M (fun m => ∑ x ∈ s, g x m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packSlots]
  | insert a s ha ih =>
    rw [sum_insert ha, ih, packSlots_add]
    congr 1; ext m; rw [sum_insert ha]

lemma packSlots_lt {W M : ℕ} {f : ℕ → ℕ} (hf : ∀ m < M, f m < 2 ^ W) :
    packSlots W M f < 2 ^ (W * M) := by
  induction M with
  | zero => simp [packSlots]
  | succ M ih =>
    rw [packSlots, sum_range_succ, mul_add, mul_one, pow_add]
    have ih0 := ih (fun m hm => hf m (by omega))
    have hfM := hf M (Nat.lt_succ_self M)
    calc packSlots W M f + f M * 2 ^ (W * M)
      _ < 2 ^ (W * M) + f M * 2 ^ (W * M) := by omega
      _ = (1 + f M) * 2 ^ (W * M) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (W * M) * 2 ^ W := mul_comm _ _

lemma extract_packSlots {W M : ℕ} {f : ℕ → ℕ} (hf : ∀ m < M, f m < 2 ^ W)
    {idx : ℕ} (hidx : idx < M) :
    ((packSlots W M f >>> (W * idx)) &&& (2 ^ W - 1)) = f idx := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  induction M with
  | zero => omega
  | succ M ih =>
    have hlo : packSlots W M f < 2 ^ (W * M) := packSlots_lt (fun m hm => hf m (by omega))
    rw [packSlots, sum_range_succ]
    change (packSlots W M f + f M * 2 ^ (W * M)) / 2 ^ (W * idx) % 2 ^ W = f idx
    by_cases heq : idx = M
    · subst heq
      rw [mul_comm (f idx), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlo, zero_add, Nat.mod_eq_of_lt (hf idx hidx)]
    · have hlt : idx < M := by omega
      have hpow : f M * 2 ^ (W * M) = 2 ^ (W * idx) * (2 ^ W * (2 ^ (W * (M - idx - 1)) * f M)) := by
        have hexp : W * idx + (W + W * (M - idx - 1)) = W * M := by
          have : idx + 1 + (M - idx - 1) = M := by omega
          calc W * idx + (W + W * (M - idx - 1))
            _ = W * (idx + 1 + (M - idx - 1)) := by ring
            _ = W * M := by rw [this]
        calc f M * 2 ^ (W * M)
          _ = f M * 2 ^ (W * idx + (W + W * (M - idx - 1))) := by rw [hexp]
          _ = 2 ^ (W * idx) * (2 ^ W * (2 ^ (W * (M - idx - 1)) * f M)) := by
              simp only [pow_add]; ring
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact ih (fun m hm => hf m (by omega)) hlt

lemma testBit_packSlots4 {f : ℕ → ℕ} (hf : ∀ m < 16, f m < 16) (b : ℕ) :
    (packSlots 4 16 f).testBit b = (decide (b < 64) && (f (b / 4)).testBit (b % 4)) := by
  by_cases hb : b < 64
  · have hlt16 : b / 4 < 16 := by omega
    have hr4 : b % 4 < 4 := Nat.mod_lt _ (by decide)
    have hb_eq : b = 4 * (b / 4) + b % 4 := by omega
    have hex := extract_packSlots (W := 4) (M := 16) (by simpa using hf) hlt16
    rw [decide_eq_true hb, Bool.true_and, ← hex]
    conv_lhs => rw [hb_eq, ← Nat.testBit_shiftRight]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr4, Bool.true_and]
  · rw [decide_eq_false hb, Bool.false_and]
    have hlt64 : packSlots 4 16 f < 2 ^ 64 := by
      simpa using packSlots_lt (W := 4) (M := 16) (by simpa using hf)
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by omega) (by omega)))

lemma target16_eq_packSlots : TARGET16 = packSlots 4 16 (fun _ => 4) := by decide

@[simp] lemma nat_blt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · symm; exact decide_eq_false (fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h)
  · symm; exact decide_eq_true (Nat.blt_eq.mp h)

@[simp] lemma nat_ble_eq (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · symm; exact decide_eq_false (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
  · symm; exact decide_eq_true (Nat.ble_eq.mp h)

/-! ### BitCard helper lemmas -/

lemma bitCard_le (N x : ℕ) : bitCard N x ≤ N :=
  (card_filter_le _ _).trans (by simp)

lemma bitCard_zero (N : ℕ) : bitCard N 0 = 0 := by simp [bitCard]

lemma bitCard_xor_bit {N x q : ℕ} (hq : q < N) (hxq : x.testBit q = true) :
    bitCard N x = bitCard N (x ^^^ (1 <<< q)) + 1 := by
  unfold bitCard
  have hmem : q ∈ (range N).filter (fun i => x.testBit i = true) :=
    mem_filter.mpr ⟨mem_range.mpr hq, hxq⟩
  have herase : ((range N).filter fun i => (x ^^^ (1 <<< q)).testBit i = true) =
      ((range N).filter fun i => x.testBit i = true).erase q := by
    ext i
    simp only [mem_filter, mem_erase, mem_range, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hiq : i = q
    · subst hiq; simp [hq, hxq]
    · have hqi : q ≠ i := fun h => hiq h.symm
      simp [hiq, hqi]
  rw [herase, card_erase_of_mem hmem]
  have hpos : 0 < ((range N).filter fun i => x.testBit i = true).card := card_pos.mpr ⟨q, hmem⟩
  omega

lemma bitCard_or_bit {N x q : ℕ} (hq : q < N) (hxq : x.testBit q = false) :
    bitCard N (x ||| (1 <<< q)) = bitCard N x + 1 := by
  have htop : (x ||| (1 <<< q)).testBit q = true := by
    simp [Nat.testBit_or, Nat.one_shiftLeft]
  have hxor : (x ||| (1 <<< q)) ^^^ (1 <<< q) = x := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hiq : q = i
    · subst hiq; simp [hxq]
    · simp [hiq]
  rw [bitCard_xor_bit hq htop, hxor]

lemma bitCard_disjoint_or {N a b : ℕ} (hab : a &&& b = 0) :
    bitCard N (a ||| b) = bitCard N a + bitCard N b := by
  unfold bitCard
  have hdisj : Disjoint ((range N).filter fun i => a.testBit i = true)
      ((range N).filter fun i => b.testBit i = true) := by
    rw [disjoint_left]; intro i ha hb
    simp only [mem_filter] at ha hb
    have h0 : (a &&& b).testBit i = false := by rw [hab]; simp
    rw [Nat.testBit_and, ha.2, hb.2] at h0; cases h0
  rw [← card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [mem_filter, mem_union, mem_range, Nat.testBit_or, Bool.or_eq_true]
  tauto

lemma bitCard_mono {N a b : ℕ} (hsub : ∀ i < N, a.testBit i = true → b.testBit i = true) :
    bitCard N a ≤ bitCard N b := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1, hsub i hi.1 hi.2⟩

lemma eq_of_submask_of_bitCard_eq {N a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (hsub : ∀ i < N, a.testBit i = true → b.testBit i = true)
    (hcard : bitCard N b ≤ bitCard N a) : a = b := by
  have hfsub : ((range N).filter fun i => a.testBit i = true) ⊆
      ((range N).filter fun i => b.testBit i = true) := by
    intro i hi; simp only [mem_filter, mem_range] at hi ⊢; exact ⟨hi.1, hsub i hi.1 hi.2⟩
  have hfeq := eq_of_subset_of_card_le hfsub hcard
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < N
  · have hiff := Finset.ext_iff.mp hfeq i
    simp only [mem_filter, mem_range, hi, true_and] at hiff
    cases ha_i : a.testBit i <;> cases hb_i : b.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma lt_two_pow_of_testBit {N x : ℕ} (h : ∀ i, N ≤ i → x.testBit i = false) : x < 2 ^ N := by
  by_contra hge
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  have hx0 : x ≠ 0 := by omega
  have hlog : N ≤ Nat.log2 x := (Nat.le_log2 hx0).mpr (not_lt.mp hge)
  have htb := Nat.testBit_log2 hx0
  rw [h (Nat.log2 x) hlog] at htb
  cases htb

/-! ### Grid mask `testBit` characterizations -/

lemma testBit_mkRowMaskGo (w row c j acc p : ℕ) :
    (mkRowMaskGo w row c j acc).testBit p =
      (acc.testBit p || decide (row * w + j ≤ p ∧ p < row * w + j + c)) := by
  induction c generalizing j acc with
  | zero => simp [mkRowMaskGo]
  | succ c ih =>
    simp only [mkRowMaskGo, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    congr 1
    rw [← Bool.decide_or]
    exact decide_eq_decide.mpr (by omega)

lemma testBit_mkColMaskGo (w col r i acc p : ℕ) :
    (mkColMaskGo w col r i acc).testBit p = true ↔
      acc.testBit p = true ∨ ∃ u, i ≤ u ∧ u < i + r ∧ p = u * w + col := by
  induction r generalizing i acc with
  | zero =>
    simp only [mkColMaskGo]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨u, _, _, _⟩; omega)⟩
  | succ r ih =>
    simp only [mkColMaskGo, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (h | ⟨u, hu1, hu2, rfl⟩)
      · exact ⟨i, le_rfl, by omega, h.symm⟩
      · exact ⟨u, by omega, by omega, rfl⟩
    · rintro ⟨u, hu1, hu2, rfl⟩
      by_cases hui : u = i
      · subst hui; exact Or.inl rfl
      · exact Or.inr ⟨u, by omega, by omega, rfl⟩

lemma testBit_mkWinMaskR (w r0 c0 cLen rk i acc p : ℕ) :
    (mkWinMaskR w r0 c0 cLen rk i acc).testBit p = true ↔
      acc.testBit p = true ∨
        ∃ u, i ≤ u ∧ u < i + rk ∧ u * w + c0 ≤ p ∧ p < u * w + c0 + cLen := by
  induction rk generalizing i acc with
  | zero =>
    simp only [mkWinMaskR]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨u, _, _, _⟩; omega)⟩
  | succ rk ih =>
    simp only [mkWinMaskR, ih, Nat.testBit_or, testBit_mkRowMaskGo, Nat.zero_testBit,
      Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨u, hu1, hu2, h1, h2⟩)
      · exact ⟨i, le_rfl, by omega, h1, h2⟩
      · exact ⟨u, by omega, by omega, h1, h2⟩
    · rintro ⟨u, hu1, hu2, h1, h2⟩
      by_cases hui : u = i
      · subst hui; exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨u, by omega, by omega, h1, h2⟩

def inSkelWin (k l wi i j : ℕ) : Prop :=
  wi / 4 ≤ i ∧ i < wi / 4 + 3 + k ∧ wi % 4 ≤ j ∧ j < wi % 4 + 3 + l

instance (k l wi i j : ℕ) : Decidable (inSkelWin k l wi i j) := by
  unfold inSkelWin; infer_instance

lemma testBit_winMask {k l wi p : ℕ} (_hwi : wi < 16) :
    let w := 6 + l
    let h := 6 + k
    (mkWinMaskR w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0).testBit p =
      decide (p < h * w ∧ inSkelWin k l wi (p / w) (p % w)) := by
  intro w h
  rw [Bool.eq_iff_iff, testBit_mkWinMaskR, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu1, hu2, hp1, hp2⟩
    have hc_le : wi % 4 + (3 + l) ≤ w := by omega
    have hw_pos : 0 < w := by omega
    have hdiv : p / w = u := by
      have h1 : u * w ≤ p := by omega
      have h2 : p < w * (u + 1) := by
        have : p < (u + 1) * w := by rw [add_mul, one_mul]; omega
        linarith
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2))
        ((Nat.le_div_iff_mul_le hw_pos).mpr h1)
    have hmod : p % w = p - u * w := by have := Nat.div_add_mod p w; rw [hdiv, mul_comm w u] at this; omega
    have hu_h : u < h := by omega
    rw [hdiv, hmod]
    refine ⟨?_, hu1, by omega, by omega, by omega⟩
    have : (u + 1) * w ≤ h * w := Nat.mul_le_mul_right w hu_h
    rw [add_mul, one_mul] at this; omega
  · rintro ⟨hp_lt, hr1, hr2, hc1, hc2⟩
    refine ⟨p / w, hr1, by omega, ?_, ?_⟩
    · have := Nat.div_add_mod p w; linarith
    · have := Nat.div_add_mod p w; linarith

lemma winMask_lt {k l wi : ℕ} (hwi : wi < 16) :
    mkWinMaskR (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0 < 2 ^ ((6 + k) * (6 + l)) := by
  apply lt_two_pow_of_testBit; intro p hp
  rw [testBit_winMask hwi]
  exact decide_eq_false (by omega)

private lemma testBit_cellWincGoC (k l i j r0 ck c0 acc b : ℕ) :
    (cellWincGoC k l i j r0 ck c0 acc).testBit b = true ↔
      acc.testBit b = true ∨
        ∃ c, c0 ≤ c ∧ c < c0 + ck ∧ c ≤ j ∧ j < c + 3 + l ∧ b = (r0 * 4 + c) * 4 := by
  induction ck generalizing c0 acc with
  | zero =>
    simp only [cellWincGoC]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨c, _, _, _⟩; omega)⟩
  | succ ck ih =>
    unfold cellWincGoC
    simp only [nat_ble_eq, nat_blt_eq, ← Bool.decide_and]
    by_cases hj : c0 ≤ j ∧ j < c0 + 3 + l
    · simp only [decide_eq_true hj, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (h | ⟨c, hc1, hc2, hc3, hc4, rfl⟩)
        · exact ⟨c0, le_rfl, by omega, hj.1, hj.2, h.symm⟩
        · exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩
        by_cases hcc0 : c = c0
        · subst hcc0; exact Or.inl rfl
        · exact Or.inr ⟨c, by omega, by omega, hc3, hc4, rfl⟩
    · simp only [decide_eq_false hj, ih]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩; exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩
        have hne : c ≠ c0 := fun h => hj (h ▸ ⟨hc3, hc4⟩)
        exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩

private lemma testBit_cellWincGoR (k l i j rk r0 acc b : ℕ) :
    (cellWincGoR k l i j rk r0 acc).testBit b = true ↔
      acc.testBit b = true ∨
        ∃ r c, r0 ≤ r ∧ r < r0 + rk ∧ r ≤ i ∧ i < r + 3 + k ∧
          c < 4 ∧ c ≤ j ∧ j < c + 3 + l ∧ b = (r * 4 + c) * 4 := by
  induction rk generalizing r0 acc with
  | zero =>
    simp only [cellWincGoR]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨r, _, _, _, _⟩; omega)⟩
  | succ rk ih =>
    unfold cellWincGoR
    simp only [nat_ble_eq, nat_blt_eq, ← Bool.decide_and]
    by_cases hi : r0 ≤ i ∧ i < r0 + 3 + k
    · simp only [decide_eq_true hi, ih, testBit_cellWincGoC, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨c, _, hc2, hc3, hc4, rfl⟩ | ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩)
        · exact ⟨r0, c, le_rfl, by omega, hi.1, hi.2, by omega, hc3, hc4, rfl⟩
        · exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        by_cases hrr0 : r = r0
        · subst hrr0; exact Or.inl ⟨c, Nat.zero_le _, by omega, hc3, hc4, rfl⟩
        · exact Or.inr ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
    · simp only [decide_eq_false hi, ih]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        have hne : r ≠ r0 := fun h => hi (h ▸ ⟨hr3, hr4⟩)
        exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩

lemma cellWinc_eq_packSlots (k l i j : ℕ) :
    cellWincGoR k l i j 4 0 0 =
      packSlots 4 16 (fun wi => if inSkelWin k l wi i j then 1 else 0) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Bool.eq_iff_iff, testBit_cellWincGoR, testBit_packSlots4 (fun m _ => by split_ifs <;> omega)]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hb : b < 64
  · by_cases hmod : b % 4 = 0
    · have h1 : (if inSkelWin k l (b / 4) i j then 1 else 0).testBit (b % 4) =
          decide (inSkelWin k l (b / 4) i j) := by
        rw [hmod]; split_ifs with h <;> simp [h]
      rw [h1, decide_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, c, _, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        have hdiv : (r * 4 + c) * 4 / 4 = r * 4 + c := by omega
        rw [hdiv]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · rintro ⟨_, hw⟩
        exact ⟨b / 4 / 4, b / 4 % 4, Nat.zero_le _, by omega, hw.1, hw.2.1, by omega, hw.2.2.1, hw.2.2.2, by omega⟩
    · have h0 : (if inSkelWin k l (b / 4) i j then 1 else 0).testBit (b % 4) = false := by
        have hr : b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        rcases hr with h | h | h <;> rw [h] <;> split_ifs <;> decide
      simp only [h0, Bool.false_eq_true, and_false, iff_false]
      rintro ⟨r, c, _, _, _, _, _, _, _, rfl⟩; omega
  · simp only [hb, false_and, iff_false]
    rintro ⟨r, c, _, hr2, _, _, hc2, _, _, rfl⟩; omega

def GridAdj (w q p : ℕ) : Prop :=
  (q / w = p / w ∧ (q % w + 1 = p % w ∨ p % w + 1 = q % w)) ∨
  (q % w = p % w ∧ (q / w + 1 = p / w ∨ p / w + 1 = q / w))

instance (w q p : ℕ) : Decidable (GridAdj w q p) := by unfold GridAdj; infer_instance

lemma GridAdj_symm {w q p : ℕ} : GridAdj w q p ↔ GridAdj w p q := by
  unfold GridAdj; tauto

lemma GridAdj_irrefl (w q : ℕ) : ¬ GridAdj w q q := by
  unfold GridAdj; omega

lemma cellEntry_spec {l k q : ℕ} (hq : q < (6 + k) * (6 + l)) :
    let h := 6 + k
    let w := 6 + l
    (cellEntry l k q).1 = packSlots 4 16 (fun wi => if inSkelWin k l wi (q / w) (q % w) then 1 else 0) ∧
    (cellEntry l k q).2 < 2 ^ (h * w) ∧
    ∀ p, ((cellEntry l k q).2).testBit p = decide (p < h * w ∧ GridAdj w q p) := by
  intro h w
  unfold cellEntry
  dsimp only
  have hlt_b : Nat.blt q ((6 + k) * (6 + l)) = true := Nat.blt_eq.mpr hq
  rw [hlt_b]
  dsimp only
  have htb : ∀ p, ((match Nat.blt 0 (q / w) with | true => 1 <<< ((q / w - 1) * w + q % w) | false => 0) |||
      (match Nat.blt (q / w + 1) h with | true => 1 <<< ((q / w + 1) * w + q % w) | false => 0) |||
      (match Nat.blt 0 (q % w) with | true => 1 <<< (q / w * w + (q % w - 1)) | false => 0) |||
      (match Nat.blt (q % w + 1) w with | true => 1 <<< (q / w * w + (q % w + 1)) | false => 0)).testBit p =
      decide (p < h * w ∧ GridAdj w q p) := by
    intro p
    have hw_pos : 0 < w := by omega
    have hqw_lt : q / w < h := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
    have hqm_lt : q % w < w := Nat.mod_lt q hw_pos
    simp only [nat_blt_eq, Nat.testBit_or]
    have b1 : (match decide (0 < q / w) with | true => 1 <<< ((q / w - 1) * w + q % w) | false => 0).testBit p =
        decide (0 < q / w ∧ p = (q / w - 1) * w + q % w) := by
      by_cases h1 : 0 < q / w <;> simp [h1, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b2 : (match decide (q / w + 1 < h) with | true => 1 <<< ((q / w + 1) * w + q % w) | false => 0).testBit p =
        decide (q / w + 1 < h ∧ p = (q / w + 1) * w + q % w) := by
      by_cases h2 : q / w + 1 < h <;> simp [h2, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b3 : (match decide (0 < q % w) with | true => 1 <<< (q / w * w + (q % w - 1)) | false => 0).testBit p =
        decide (0 < q % w ∧ p = q / w * w + (q % w - 1)) := by
      by_cases h3 : 0 < q % w <;> simp [h3, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b4 : (match decide (q % w + 1 < w) with | true => 1 <<< (q / w * w + (q % w + 1)) | false => 0).testBit p =
        decide (q % w + 1 < w ∧ p = q / w * w + (q % w + 1)) := by
      by_cases h4 : q % w + 1 < w <;> simp [h4, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    rw [b1, b2, b3, b4]
    simp only [← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · have coord (u v : ℕ) (hv : v < w) : (u * w + v) / w = u ∧ (u * w + v) % w = v :=
        ⟨by rw [mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hv, add_zero],
         by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]⟩
      rintro (((⟨h1, rfl⟩ | ⟨h2, rfl⟩) | ⟨h3, rfl⟩) | ⟨h4, rfl⟩)
      · obtain ⟨hd, hm⟩ := coord (q / w - 1) (q % w) hqm_lt
        refine ⟨?_, Or.inr ⟨hm.symm, Or.inr (by omega)⟩⟩
        have : (q / w - 1 + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w + 1) (q % w) hqm_lt
        refine ⟨?_, Or.inr ⟨hm.symm, Or.inl (by omega)⟩⟩
        have : (q / w + 1 + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w) (q % w - 1) (by omega)
        refine ⟨?_, Or.inl ⟨hd.symm, Or.inr (by omega)⟩⟩
        have : (q / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w) (q % w + 1) h4
        refine ⟨?_, Or.inl ⟨hd.symm, Or.inl (by omega)⟩⟩
        have : (q / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
    · rintro ⟨hp_lt, hadj⟩
      have hp_eq : p = p / w * w + p % w := by have := Nat.div_add_mod p w; linarith
      have hpw_lt : p / w < h := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp_lt)
      have hpm_lt : p % w < w := Nat.mod_lt p hw_pos
      rcases hadj with ⟨hdr, hmc | hmc⟩ | ⟨hmc, hdr | hdr⟩
      · exact Or.inr ⟨by omega, by conv_lhs => rw [hp_eq, ← hdr, ← hmc]⟩
      · exact Or.inl (Or.inr ⟨by rw [← hmc]; exact Nat.succ_pos _, by rw [← hmc, Nat.add_sub_cancel, hdr, ← hp_eq]⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, by conv_lhs => rw [hp_eq, ← hdr, ← hmc]⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨by rw [← hdr]; exact Nat.succ_pos _, by rw [← hdr, Nat.add_sub_cancel, hmc, ← hp_eq]⟩))
  exact ⟨cellWinc_eq_packSlots k l (q / w) (q % w),
    lt_two_pow_of_testBit (fun p hp => by rw [htb p]; exact decide_eq_false (by omega)),
    htb⟩

/-! ### Pure `SWARCtx` and `swarSearch_sound` -/

def pureCtx (l k : Nat) (mode6 : Bool) : SWARCtx :=
  let h := 6 + k
  let w := 6 + l
  let allM := (1 <<< (h * w)) - 1
  let notR := mkNotRightMask h w h 0
  let winFn := fun wi => mkWinMaskR w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0
  { h := h, w := w, allMask := allM, notRight6 := notR, mode6 := mode6,
    cellTree := buildArrTree (cellEntry l k) 7 0 1,
    winTree := buildArrTree winFn 4 0 1,
    winList := mkWinListGo w k l 16 0,
    reqMasks := appendL (mkReqRows w k 3) (mkReqCols h w l 3),
    allowR := mkAllowRightList h w l notR (1 <<< (l + 1)) [],
    allowD := mkAllowDownList h w k allM (1 <<< (k + 1)) [] }

lemma withSWARCtx_eq {α : Type} (l k : Nat) (mode6 : Bool) (cont : SWARCtx → α) :
    withSWARCtx l k mode6 cont = cont (pureCtx l k mode6) := by
  simp [withSWARCtx, pureCtx]

def winMaskOf (l k wi : ℕ) : ℕ :=
  mkWinMaskR (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0

lemma testBit_winMaskOf {l k wi p : ℕ} (hwi : wi < 16) :
    (winMaskOf l k wi).testBit p =
      decide (p < (6 + k) * (6 + l) ∧ inSkelWin k l wi (p / (6 + l)) (p % (6 + l))) :=
  testBit_winMask (k := k) (l := l) hwi

def nbmOf (l k q : ℕ) : ℕ := (cellEntry l k q).2

def ValidSkel (l k : ℕ) (mode6 : Bool) (S : ℕ) : Prop :=
  let ctx := pureCtx l k mode6
  let N := (6 + k) * (6 + l)
  S < 2 ^ N ∧
  (∀ wi < 16, bitCard N (S &&& winMaskOf l k wi) = 4) ∧
  (∀ q < N, S.testBit q = true → (S &&& nbmOf l k q) ≠ 0) ∧
  (∀ rm ∈ ctx.reqMasks, (S &&& rm) ≠ 0) ∧
  checkCorners (6 + k) (6 + l) S = true

open Classical in
noncomputable def ValidSet (l k : ℕ) (mode6 : Bool) (chosen forb : ℕ) : Finset ℕ :=
  (range (2 ^ ((6 + k) * (6 + l)))).filter fun S =>
    ValidSkel l k mode6 S ∧ (S &&& forb) = chosen

lemma evalAllowD_linear (w vpBase needV zc : ℕ) (list : List (Nat × Nat)) (acc : ℕ) :
    evalAllowD w vpBase needV zc list acc = acc + evalAllowD w vpBase needV zc list 0 := by
  induction list generalizing acc with
  | nil => simp [evalAllowD]
  | cons hd tl ih =>
    rcases hd with ⟨zr, ad⟩
    unfold evalAllowD
    dsimp only
    cases hbeq : Nat.beq (needV &&& (needV ^^^ (needV &&& ((vpBase &&& ad) ||| ((vpBase &&& ad) <<< w))))) 0 with
    | false => exact ih acc
    | true =>
      dsimp only
      have hm (x : ℕ) : (match x with
          | 0 => evalAllowD w vpBase needV zc tl 0
          | p + 1 => evalAllowD w vpBase needV zc tl (p + 1)) = evalAllowD w vpBase needV zc tl x := by
        cases x <;> rfl
      rw [hm, hm, ih (acc + _), ih (0 + _)]
      omega

lemma evalAllowR_linear (w chosen vpBase hpBase : ℕ) (allowD list : List (Nat × Nat)) (acc : ℕ) :
    evalAllowR w chosen vpBase hpBase allowD list acc =
      acc + evalAllowR w chosen vpBase hpBase allowD list 0 := by
  induction list generalizing acc with
  | nil => simp [evalAllowR]
  | cons hd tl ih =>
    rcases hd with ⟨zc, ar⟩
    simp only [evalAllowR, withNat_eq]
    rw [ih (evalAllowD _ _ _ _ _ acc), ih (evalAllowD _ _ _ _ _ 0),
      evalAllowD_linear _ _ _ _ _ acc]
    omega

lemma evalLeaf_linear (ctx : SWARCtx) (chosen acc : ℕ) :
    evalLeaf ctx chosen acc = acc + evalLeaf ctx chosen 0 := by
  unfold evalLeaf
  cases ctx.mode6 with
  | true =>
    dsimp only
    generalize Nat.beq _ 0 = ok
    cases ok <;> simp
  | false =>
    simp only [withNat_eq]
    exact evalAllowR_linear _ _ _ _ _ _ acc

lemma ctz64_two_pow : ∀ b : Fin 64, ctz64 (1 <<< b.val) = b.val := by
  decide +kernel

private lemma forbidHit4_spec {fuel hit4 nf : ℕ} {winTree : ArrTree Nat}
    (hhit : hit4 < 2 ^ 64) (hcard : bitCard 64 hit4 ≤ fuel) (z : ℕ) :
    (forbidHit4 fuel hit4 winTree nf).testBit z = true ↔
      nf.testBit z = true ∨ ∃ b < 64, hit4.testBit b = true ∧
        (ArrTree.get 0 4 winTree (b / 4)).testBit z = true := by
  induction fuel generalizing hit4 nf with
  | zero =>
    have h0 : hit4 = 0 := by
      by_contra hne
      obtain ⟨_, _, htb, _, _⟩ := lsb_spec hne (lt_of_lt_of_le hhit (by decide))
      set b := ctz128 (hit4 - (hit4 &&& (hit4 - 1)))
      have hb64 : b < 64 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhit (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb; cases htb
      have hpos : 0 < bitCard 64 hit4 := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr hb64, htb⟩⟩
      omega
    subst h0; simp [forbidHit4]
  | succ fuel ih =>
    unfold forbidHit4
    cases hbeq : Nat.beq hit4 0 with
    | true =>
      have h0 := Nat.eq_of_beq_eq_true hbeq
      subst h0; simp
    | false =>
      have hne := Nat.ne_of_beq_eq_false hbeq
      obtain ⟨_, hlsb, htb0, hprev, hprev_lt⟩ := lsb_spec hne (lt_of_lt_of_le hhit (by decide))
      set b0 := ctz128 (hit4 - (hit4 &&& (hit4 - 1))) with hb0_def
      have hb64 : b0 < 64 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhit (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb0; cases htb0
      have hprev64 : hit4 &&& (hit4 - 1) < 2 ^ 64 := lt_of_lt_of_le hprev_lt hhit.le
      have hcard_prev : bitCard 64 (hit4 &&& (hit4 - 1)) ≤ fuel := by
        have := bitCard_xor_bit hb64 htb0
        rw [← hprev] at this; omega
      have hwi : ctz64 (hit4 - (hit4 &&& (hit4 - 1))) >>> 2 = b0 / 4 := by
        rw [hlsb, ctz64_two_pow ⟨b0, hb64⟩, Nat.shiftRight_eq_div_pow]
      simp only [withNat_eq, hwi, ih hprev64 hcard_prev, Nat.testBit_or, Bool.or_eq_true, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (ht | ⟨b, hb, hprev_b, ht⟩)
        · exact ⟨b0, hb64, htb0, ht⟩
        · refine ⟨b, hb, ?_, ht⟩
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hprev_b
          by_cases hbb0 : b0 = b
          · subst hbb0; exact htb0
          · rwa [decide_eq_false hbb0, Bool.xor_false] at hprev_b
      · rintro ⟨b, hb, hhit_b, ht⟩
        by_cases hbb0 : b = b0
        · subst hbb0; exact Or.inl ht
        · refine Or.inr ⟨b, hb, ?_, ht⟩
          have hne' : b0 ≠ b := fun h => hbb0 h.symm
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
            decide_eq_false hne', Bool.xor_false]
          exact hhit_b

def StateInv (l k : ℕ) (chosen forb wsum isoMask : ℕ) : Prop :=
  let N := (6 + k) * (6 + l)
  chosen < 2 ^ N ∧
  forb < 2 ^ N ∧
  (chosen &&& forb) = chosen ∧
  (∀ wi < 16, bitCard N (chosen &&& winMaskOf l k wi) ≤ 4) ∧
  wsum = packSlots 4 16 (fun wi => bitCard N (chosen &&& winMaskOf l k wi)) ∧
  (∀ wi < 16, bitCard N (chosen &&& winMaskOf l k wi) = 4 →
    (winMaskOf l k wi &&& forb) = winMaskOf l k wi) ∧
  isoMask < 2 ^ N ∧
  (∀ p < N, isoMask.testBit p = decide (chosen.testBit p = true ∧ (chosen &&& nbmOf l k p) = 0))

lemma reqMasks_lt {l k : ℕ} {rm : ℕ} {mode6 : Bool} (hrm : rm ∈ (pureCtx l k mode6).reqMasks) :
    rm < 2 ^ ((6 + k) * (6 + l)) := by
  have appendL_eq {α : Type} (xs ys : List α) : appendL xs ys = xs ++ ys := by
    induction xs with | nil => rfl | cons x xs ih => simp [appendL, ih]
  simp only [pureCtx, appendL_eq, List.mem_append] at hrm
  rcases hrm with hrow | hcol
  · have haux : ∀ rk i, i + rk ≤ 6 + k → rm ∈ mkReqRows (6 + l) rk i → rm < 2 ^ ((6 + k) * (6 + l)) := by
      intro rk
      induction rk with
      | zero => simp [mkReqRows]
      | succ rk ih =>
        intro i hi hm; simp only [mkReqRows, List.mem_cons] at hm
        rcases hm with rfl | hm
        · apply lt_two_pow_of_testBit; intro p hp
          rw [testBit_mkRowMaskGo, Nat.zero_testBit, Bool.false_or]
          exact decide_eq_false (by
            have : (i + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at this; omega)
        · exact ih (i + 1) (by omega) hm
    exact haux k 3 (by omega) hrow
  · have haux : ∀ ck j, j + ck ≤ 6 + l → rm ∈ mkReqCols (6 + k) (6 + l) ck j → rm < 2 ^ ((6 + k) * (6 + l)) := by
      intro ck
      induction ck with
      | zero => simp [mkReqCols]
      | succ ck ih =>
        intro j hj hm; simp only [mkReqCols, List.mem_cons] at hm
        rcases hm with rfl | hm
        · apply lt_two_pow_of_testBit; intro p hp
          rw [Bool.eq_false_iff]
          intro htb
          rw [testBit_mkColMaskGo, Nat.zero_testBit] at htb
          rcases htb with h0 | ⟨u, _, hu2, rfl⟩
          · cases h0
          · have : (u + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at this; omega
        · exact ih (j + 1) (by omega) hm
    exact haux l 3 (by omega) hcol

lemma winList_spec (l k : ℕ) :
    ∀ wk wi, wi + wk = 16 →
      mkWinListGo (6 + l) k l wk wi =
        (List.range wk).map (fun t => ((wi + t) * 4, winMaskOf l k (wi + t))) := by
  intro wk
  induction wk with
  | zero => simp [mkWinListGo]
  | succ wk ih =>
    intro wi hwi
    rw [mkWinListGo, List.range_succ_eq_map, List.map_cons, List.map_map, ih (wi + 1) (by omega)]
    simp only [add_zero, winMaskOf]
    congr 1; apply List.map_congr_left
    intro t _; simp [Function.comp_apply, show wi + 1 + t = wi + (t + 1) by omega]

lemma addCell_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask q : ℕ}
    (hinv : StateInv l k chosen forb wsum isoMask)
    (hq : q < (6 + k) * (6 + l))
    (hfq : forb.testBit q = false) :
    let ctx := pureCtx l k mode6
    addCell ctx chosen forb wsum isoMask q (1 <<< q) (fun nc nf nw niso =>
      StateInv l k nc nf nw niso ∧
      bitCard ((6 + k) * (6 + l)) nc = bitCard ((6 + k) * (6 + l)) chosen + 1 ∧
      ValidSet l k mode6 nc nf =
        (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true)) := by
  intro ctx
  unfold StateInv at hinv
  dsimp only at hinv ⊢
  obtain ⟨hwq_eq, hnbm_lt, hnbm_tb⟩ := cellEntry_spec (l := l) (k := k) hq
  set N := (6 + k) * (6 + l) with hN_def
  obtain ⟨hch_lt, hfb_lt, hsub_cf, hcnt_le, hwsum_eq, hwin4, hiso_lt, hiso_spec⟩ := hinv
  have hcq : chosen.testBit q = false := by
    by_contra hct; simp only [Bool.not_eq_false] at hct
    have : (chosen &&& forb).testBit q = true := by rw [hsub_cf]; exact hct
    rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
  unfold addCell
  have hget_cell : ArrTree.get (0, 0) 7 ctx.cellTree q = cellEntry l k q := by
    have := ArrTree.get_buildArrTree (0, 0) (cellEntry l k) 7 0 1 q (by omega)
    simpa [ctx, pureCtx] using this
  rw [hget_cell]
  simp only [withNat_eq]
  let nc := chosen ||| (1 <<< q)
  have hnc_lt : nc < 2 ^ N := lt_two_pow_of_testBit fun i hi => by
    simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hch_lt (Nat.pow_le_pow_right (by omega) hi)),
      Bool.false_or, decide_eq_false (show q ≠ i by omega)]
  have hnc_card : bitCard N nc = bitCard N chosen + 1 := bitCard_or_bit hq hcq
  -- Window count update
  have hwin_nc : ∀ wi < 16,
      bitCard N (nc &&& winMaskOf l k wi) =
        bitCard N (chosen &&& winMaskOf l k wi) +
          (if inSkelWin k l wi (q / (6 + l)) (q % (6 + l)) then 1 else 0) ∧
      bitCard N (nc &&& winMaskOf l k wi) ≤ 4 := by
    intro wi hwi
    have htb_wm := testBit_winMask (k := k) (l := l) hwi (p := q)
    dsimp only at htb_wm
    rw [← hN_def] at htb_wm
    simp only [hq, true_and] at htb_wm
    by_cases hin : inSkelWin k l wi (q / (6 + l)) (q % (6 + l))
    · have hwm_q : (winMaskOf l k wi).testBit q = true := by
        unfold winMaskOf; rw [htb_wm, decide_eq_true hin]
      have hlt4 : bitCard N (chosen &&& winMaskOf l k wi) < 4 := by
        have hle := hcnt_le wi hwi
        by_contra hge
        have heq4 : bitCard N (chosen &&& winMaskOf l k wi) = 4 := by omega
        have hfb_wm := hwin4 wi hwi heq4
        have : (winMaskOf l k wi &&& forb).testBit q = true := by rw [hfb_wm]; exact hwm_q
        rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
      have hand_or : nc &&& winMaskOf l k wi = (chosen &&& winMaskOf l k wi) ||| (1 <<< q) := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hjq : q = j
        · subst hjq; simp [hwm_q]
        · simp [hjq]
      have hcw_q : (chosen &&& winMaskOf l k wi).testBit q = false := by
        rw [Nat.testBit_and, hcq, Bool.false_and]
      rw [hand_or, bitCard_or_bit hq hcw_q, if_pos hin]
      exact ⟨rfl, by omega⟩
    · have hwm_q : (winMaskOf l k wi).testBit q = false := by
        unfold winMaskOf; rw [htb_wm, decide_eq_false hin]
      have hand_eq : nc &&& winMaskOf l k wi = chosen &&& winMaskOf l k wi := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hjq : q = j
        · subst hjq; simp [hwm_q]
        · simp [hjq]
      rw [hand_eq, if_neg hin]
      exact ⟨by omega, hcnt_le wi hwi⟩
  have hnw_eq : wsum + (cellEntry l k q).1 =
      packSlots 4 16 (fun wi => bitCard N (nc &&& winMaskOf l k wi)) := by
    rw [hwsum_eq, hwq_eq, packSlots_add]
    unfold packSlots
    refine sum_congr rfl fun wi hwi => ?_
    dsimp only
    rw [(hwin_nc wi (mem_range.mp hwi)).1]
  -- Analyze hit4 and forbidHit4
  let nw := wsum + (cellEntry l k q).1
  let hit4 := nw &&& TARGET16 &&& (TARGET16 ^^^ (wsum &&& TARGET16))
  have hhit_tb : ∀ b, hit4.testBit b =
      decide (b < 64 ∧ b % 4 = 2 ∧ bitCard N (nc &&& winMaskOf l k (b / 4)) = 4 ∧
        bitCard N (chosen &&& winMaskOf l k (b / 4)) < 4) := by
    intro b
    simp only [hit4, nw, hnw_eq, hwsum_eq, target16_eq_packSlots,
      Nat.testBit_and, Nat.testBit_xor]
    rw [testBit_packSlots4 (fun m hm => lt_of_le_of_lt (hwin_nc m hm).2 (by omega)),
      testBit_packSlots4 (fun _ _ => by omega),
      testBit_packSlots4 (fun m hm => lt_of_le_of_lt (hcnt_le m hm) (by omega))]
    by_cases hb : b < 64
    · have hwi : b / 4 < 16 := by omega
      have hle_nc := (hwin_nc (b / 4) hwi).2
      have hle_ch := hcnt_le (b / 4) hwi
      have h4_tb : (4 : ℕ).testBit (b % 4) = decide (b % 4 = 2) := by
        have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        rcases hr with h | h | h | h <;> rw [h] <;> decide
      rw [decide_eq_true hb, Bool.true_and, h4_tb]
      by_cases hr2 : b % 4 = 2
      · have tb2 (v : ℕ) (hv : v ≤ 4) : v.testBit 2 = decide (v = 4) := by
          have hc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hr2, tb2 _ hle_nc, tb2 _ hle_ch]
        simp only [hb, true_and, decide_true, Bool.and_true]
        by_cases hnc4 : bitCard N (nc &&& winMaskOf l k (b / 4)) = 4 <;>
          by_cases hch4 : bitCard N (chosen &&& winMaskOf l k (b / 4)) = 4 <;>
          simp [hnc4, hch4, show bitCard N (chosen &&& winMaskOf l k (b / 4)) < 4 ↔
            bitCard N (chosen &&& winMaskOf l k (b / 4)) ≠ 4 by omega]
      · simp [hb, hr2]
    · simp [hb]
  have hhit_lt : hit4 < 2 ^ 64 := lt_two_pow_of_testBit fun b hb => by
    rw [hhit_tb b]; exact decide_eq_false (by omega)
  have hhit_card : bitCard 64 hit4 ≤ 16 := by
    have hsub_map : ((range 64).filter fun b => hit4.testBit b = true) ⊆
        (range 16).image (fun wi => 4 * wi + 2) := by
      intro b hb
      simp only [mem_filter, mem_range, hhit_tb, decide_eq_true_eq] at hb
      exact mem_image.mpr ⟨b / 4, mem_range.mpr (by omega), by omega⟩
    exact (card_le_card hsub_map).trans (card_image_le.trans (by simp))
  let nf := forbidHit4 16 hit4 ctx.winTree (forb ||| (1 <<< q))
  have hget_win : ∀ wi < 16, ArrTree.get 0 4 ctx.winTree wi = winMaskOf l k wi := by
    intro wi hwi
    have := ArrTree.get_buildArrTree 0
      (fun wi => mkWinMaskR (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0) 4 0 1 wi hwi
    simpa [ctx, pureCtx, winMaskOf] using this
  have hnf_tb : ∀ z, (nf.testBit z = true ↔ forb.testBit z = true ∨ q = z ∨
      ∃ wi < 16, bitCard N (nc &&& winMaskOf l k wi) = 4 ∧
        bitCard N (chosen &&& winMaskOf l k wi) < 4 ∧ (winMaskOf l k wi).testBit z = true) := by
    intro z
    rw [forbidHit4_spec hhit_lt hhit_card z]
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨b, hb, htb_b, htz⟩
      rw [hhit_tb, decide_eq_true_eq] at htb_b
      rw [hget_win (b / 4) (by omega)] at htz
      exact ⟨b / 4, by omega, htb_b.2.2.1, htb_b.2.2.2, htz⟩
    · rintro ⟨wi, hwi, hc1, hc2, htz⟩
      refine ⟨4 * wi + 2, by omega, ?_, ?_⟩
      · rw [hhit_tb, decide_eq_true_iff]
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> simpa [show (4 * wi + 2) / 4 = wi by omega]
      · simpa [show (4 * wi + 2) / 4 = wi by omega, hget_win wi hwi] using htz
  have hnf_lt : nf < 2 ^ N := lt_two_pow_of_testBit fun z hz => by
    rw [Bool.eq_false_iff]; intro htz
    rw [hnf_tb z] at htz
    rcases htz with hfz | rfl | ⟨wi, hwi, _, _, hwm_z⟩
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hfb_lt (Nat.pow_le_pow_right (by omega) hz))
      rw [this] at hfz; cases hfz
    · omega
    · have hwm_lt : winMaskOf l k wi < 2 ^ N := by rw [hN_def]; exact winMask_lt hwi
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) hz))
      rw [this] at hwm_z; cases hwm_z
  have hsub_nc_nf : (nc &&& nf) = nc := by
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and]
    cases hnc_z : nc.testBit z with
    | false => simp
    | true =>
      simp only [Bool.true_and, hnf_tb z]
      simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at hnc_z
      rcases hnc_z with hcz | rfl
      · left; have : (chosen &&& forb).testBit z = true := by rw [hsub_cf]; exact hcz
        rw [Nat.testBit_and] at this; exact (Bool.and_eq_true _ _).mp this |>.2
      · right; left; rfl
  have hwin4_nf : ∀ wi < 16, bitCard N (nc &&& winMaskOf l k wi) = 4 →
      (winMaskOf l k wi &&& nf) = winMaskOf l k wi := by
    intro wi hwi h4
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and]
    cases hwm_z : (winMaskOf l k wi).testBit z with
    | false => simp
    | true =>
      simp only [Bool.true_and, hnf_tb z]
      by_cases hch4 : bitCard N (chosen &&& winMaskOf l k wi) = 4
      · left
        have := hwin4 wi hwi hch4
        have h1 : (winMaskOf l k wi &&& forb).testBit z = true := by rw [this]; exact hwm_z
        rw [Nat.testBit_and] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.2
      · right; right
        exact ⟨wi, hwi, h4, lt_of_le_of_ne (hcnt_le wi hwi) hch4, hwm_z⟩
  -- Analyze niso
  let nbm_q := (cellEntry l k q).2
  let addIso := match Nat.beq (chosen &&& nbm_q) 0 with | true => 1 <<< q | false => 0
  let niso := (isoMask &&& (ctx.allMask ^^^ nbm_q)) ||| addIso
  have hallM_tb : ∀ z, ctx.allMask.testBit z = decide (z < N) := by
    intro z
    simp only [ctx, pureCtx, Nat.one_shiftLeft, ← hN_def]
    exact Nat.testBit_two_pow_sub_one N z
  have hniso_tb : ∀ p < N,
      niso.testBit p = decide (nc.testBit p = true ∧ (nc &&& nbmOf l k p) = 0) := by
    intro p hp
    simp only [niso, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hallM_tb p,
      decide_eq_true hp, Bool.true_xor]
    by_cases hpq : p = q
    · subst hpq
      have hiso_q : isoMask.testBit p = false := by rw [hiso_spec p hp]; simp [hcq]
      have hnbm_self : nbm_q.testBit p = false := by
        rw [hnbm_tb p]; exact decide_eq_false (fun h => GridAdj_irrefl _ _ h.2)
      have hnc_nbm : nc &&& nbmOf l k p = chosen &&& nbm_q := by
        apply Nat.eq_of_testBit_eq; intro z
        change ((chosen ||| (1 <<< p)) &&& nbm_q).testBit z = (chosen &&& nbm_q).testBit z
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hpz : p = z
        · subst hpz; simp [hnbm_self]
        · simp [hpz]
      have hnc_p : nc.testBit p = true := by
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
      rw [hiso_q, Bool.false_and, Bool.false_or, hnc_p, hnc_nbm]
      simp only [true_and]
      unfold addIso
      cases hbeq : Nat.beq (chosen &&& nbm_q) 0 with
      | true =>
        simp [Nat.eq_of_beq_eq_true hbeq, Nat.one_shiftLeft]
      | false =>
        simp [Nat.ne_of_beq_eq_false hbeq]
    · have hadd_p : addIso.testBit p = false := by
        unfold addIso; cases Nat.beq (chosen &&& nbm_q) 0 <;>
          simp [Nat.one_shiftLeft, show q ≠ p from fun h => hpq h.symm]
      have hnc_p : nc.testBit p = chosen.testBit p := by
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft, show q ≠ p from fun h => hpq h.symm]
      obtain ⟨_, _, hnbm_p_tb⟩ := cellEntry_spec (l := l) (k := k) (by rw [← hN_def]; exact hp)
      rw [← hN_def] at hnbm_p_tb
      have hsym : nbm_q.testBit p = (nbmOf l k p).testBit q := by
        change (cellEntry l k q).2.testBit p = (cellEntry l k p).2.testBit q
        rw [hnbm_tb p, hnbm_p_tb q]
        exact decide_eq_decide.mpr ⟨fun h => ⟨hq, GridAdj_symm.mp h.2⟩,
          fun h => ⟨hp, GridAdj_symm.mp h.2⟩⟩
      rw [hadd_p, Bool.or_false, hiso_spec p hp, hnc_p]
      by_cases hadj : nbm_q.testBit p = true
      · rw [hadj, Bool.not_true, Bool.and_false]
        symm; refine decide_eq_false (fun h => ?_)
        have hnz : (nc &&& nbmOf l k p).testBit q = true := by
          rw [Nat.testBit_and, ← hsym, hadj]
          simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
        rw [h.2] at hnz; simp at hnz
      · simp only [Bool.not_eq_true] at hadj
        rw [hadj, Bool.not_false, Bool.and_true]
        have hnc_nbm : nc &&& nbmOf l k p = chosen &&& nbmOf l k p := by
          apply Nat.eq_of_testBit_eq; intro z
          simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          by_cases hqz : q = z
          · subst hqz; rw [← hsym, hadj]; simp
          · simp [hqz]
        rw [hnc_nbm]
  have hniso_lt : niso < 2 ^ N := lt_two_pow_of_testBit fun z hz => by
    simp only [niso, Nat.testBit_or, Nat.testBit_and]
    have hi_z : isoMask.testBit z = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hiso_lt (Nat.pow_le_pow_right (by omega) hz))
    have ha_z : addIso.testBit z = false := by
      unfold addIso; cases Nat.beq (chosen &&& nbm_q) 0 <;>
        simp [Nat.one_shiftLeft, show q ≠ z by omega]
    simp [hi_z, ha_z]
  have hinv_nc : StateInv l k nc nf nw niso := by
    unfold StateInv; dsimp only; rw [← hN_def]
    exact ⟨hnc_lt, hnf_lt, hsub_nc_nf, fun wi hwi => (hwin_nc wi hwi).2, hnw_eq, hwin4_nf,
      hniso_lt, hniso_tb⟩
  refine ⟨hinv_nc, hnc_card, ?_⟩
  -- Finally prove ValidSet l k mode6 nc nf = (ValidSet l k mode6 chosen forb).filter (S.testBit q = true)
  ext S
  simp only [ValidSet, mem_filter, mem_range, ← hN_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hS_lt, hvalid, hS_nf⟩
    refine ⟨⟨hS_lt, hvalid, ?_⟩, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro z
      by_cases hz : z < N
      · have hfb_nf : forb.testBit z = true → nf.testBit z = true := by
          intro h1; rw [hnf_tb z]; exact Or.inl h1
        by_cases hfz : forb.testBit z = true
        · have hz_ne_q : q ≠ z := fun h => by rw [← h, hfq] at hfz; cases hfz
          have h1 : (S &&& nf).testBit z = nc.testBit z := by rw [hS_nf]
          rw [Nat.testBit_and, hfb_nf hfz, Bool.and_true] at h1
          simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
            decide_eq_false hz_ne_q, Bool.or_false] at h1
          rw [Nat.testBit_and, hfz, Bool.and_true, h1]
        · simp only [Bool.not_eq_true] at hfz
          have hcz : chosen.testBit z = false := by
            by_contra hct; simp only [Bool.not_eq_false] at hct
            have : (chosen &&& forb).testBit z = true := by rw [hsub_cf]; exact hct
            rw [Nat.testBit_and, hfz] at this; simp at this
          rw [Nat.testBit_and, hfz, Bool.and_false, hcz]
      · rw [Nat.testBit_and,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hfb_lt (Nat.pow_le_pow_right (by omega) (by omega))),
          Bool.and_false,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hch_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
    · have h1 : (S &&& nf).testBit q = nc.testBit q := by rw [hS_nf]
      have hnf_q : nf.testBit q = true := (hnf_tb q).mpr (Or.inr (Or.inl rfl))
      have hnc_q : nc.testBit q = true := by
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
      rw [Nat.testBit_and, hnf_q, Bool.and_true, hnc_q] at h1; exact h1
  · rintro ⟨⟨hS_lt, hvalid, hS_fb⟩, hSq⟩
    refine ⟨hS_lt, hvalid, ?_⟩
    have hnc_sub_S : ∀ z < N, nc.testBit z = true → S.testBit z = true := by
      intro z _ hnc_z
      simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at hnc_z
      rcases hnc_z with hcz | rfl
      · have h1 : (S &&& forb).testBit z = true := by rw [hS_fb]; exact hcz
        rw [Nat.testBit_and] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.1
      · exact hSq
    apply Nat.eq_of_testBit_eq; intro z
    by_cases hz : z < N
    · rw [Nat.testBit_and]
      cases hnf_z : nf.testBit z with
      | false =>
        rw [Bool.and_false, eq_comm, Bool.eq_false_iff]
        intro hnc_z
        have : (nc &&& nf).testBit z = true := by rw [hsub_nc_nf]; exact hnc_z
        rw [Nat.testBit_and, hnf_z, Bool.and_false] at this; cases this
      | true =>
        simp only [Bool.and_true]
        rw [hnf_tb z] at hnf_z
        rcases hnf_z with hfz | rfl | ⟨wi, hwi, hnc4, _, hwm_z⟩
        · have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
          rw [Nat.testBit_and, hfz, Bool.and_true] at h1
          have hzq : q ≠ z := fun h => by rw [← h, hfq] at hfz; cases hfz
          simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
            decide_eq_false hzq, Bool.or_false]
          exact h1
        · simp [Nat.testBit_or, Nat.one_shiftLeft, hSq]
        · have hSw4 : bitCard N (S &&& winMaskOf l k wi) = 4 := by
            have := hvalid.2.1 wi hwi; rwa [← hN_def] at this
          have heq_wm : nc &&& winMaskOf l k wi = S &&& winMaskOf l k wi := by
            apply eq_of_submask_of_bitCard_eq
              (lt_of_le_of_lt Nat.and_le_left hnc_lt)
              (lt_of_le_of_lt Nat.and_le_left hS_lt)
            · intro j hj hnj
              rw [Nat.testBit_and] at hnj ⊢
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hnj
              exact Bool.and_eq_true _ _ |>.mpr ⟨hnc_sub_S j hj h1, h2⟩
            · omega
          have h1 : (nc &&& winMaskOf l k wi).testBit z = (S &&& winMaskOf l k wi).testBit z := by
            rw [heq_wm]
          rw [Nat.testBit_and, Nat.testBit_and, hwm_z, Bool.and_true, Bool.and_true] at h1
          exact h1.symm
    · rw [Nat.testBit_and,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hnf_lt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.and_false,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hnc_lt (Nat.pow_le_pow_right (by omega) (by omega)))]

/-! ### `takeLsbs` and `branchBits_spec` -/

def takeLsbs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | tk + 1, av =>
    if av = 0 then 0
    else
      let prev := av &&& (av - 1)
      (av - prev) ||| takeLsbs tk prev

lemma takeLsbs_spec {N tk av : ℕ} (hN : N ≤ 128) (hav : av < 2 ^ N) :
    takeLsbs tk av < 2 ^ N ∧
    (∀ z, (takeLsbs tk av).testBit z = true → av.testBit z = true) ∧
    bitCard N (takeLsbs tk av) = min tk (bitCard N av) := by
  induction tk generalizing av with
  | zero =>
    simp [takeLsbs, bitCard_zero]
  | succ tk ih =>
    unfold takeLsbs
    by_cases hav0 : av = 0
    · subst hav0; simp [bitCard_zero]
    · rw [if_neg hav0]
      obtain ⟨_, hlsb, htb_q, hprev, hprev_lt⟩ :=
        lsb_spec hav0 (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) hN))
      set q := ctz128 (av - (av &&& (av - 1)))
      have hqN : q < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_q; cases htb_q
      have hprev_ltN : av &&& (av - 1) < 2 ^ N := lt_of_lt_of_le hprev_lt hav.le
      obtain ⟨htl_lt, htl_sub, htl_card⟩ := ih hprev_ltN
      dsimp only
      rw [hlsb]
      have hprev_q : (av &&& (av - 1)).testBit q = false := by
        rw [hprev, Nat.testBit_xor, htb_q, Nat.one_shiftLeft, Nat.testBit_two_pow_self]; rfl
      have htl_q : (takeLsbs tk (av &&& (av - 1))).testBit q = false := by
        by_contra hct; simp only [Bool.not_eq_false] at hct
        have := htl_sub q hct; rw [hprev_q] at this; cases this
      have hor_comm : (1 <<< q) ||| takeLsbs tk (av &&& (av - 1)) =
          takeLsbs tk (av &&& (av - 1)) ||| (1 <<< q) := Nat.lor_comm _ _
      refine ⟨lt_two_pow_of_testBit fun z hz => ?_, fun z hz => ?_, ?_⟩
      · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_false (show q ≠ z by omega), Bool.false_or]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le htl_lt (Nat.pow_le_pow_right (by omega) hz))
      · simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with rfl | hz
        · exact htb_q
        · have hpz := htl_sub z hz
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hpz
          by_cases hqz : q = z
          · subst hqz; exact htb_q
          · rwa [decide_eq_false hqz, Bool.xor_false] at hpz
      · rw [hor_comm, bitCard_or_bit hqN htl_q, htl_card]
        have hav_card : bitCard N av = bitCard N (av &&& (av - 1)) + 1 := by
          rw [hprev]; exact bitCard_xor_bit hqN htb_q
        omega

lemma branchBits_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {step : Nat → Nat → Nat → Nat → Nat → Nat}
    {chosen forb wsum isoMask tk av acc : ℕ}
    (hstep : ∀ nc nf nw niso acc0,
      StateInv l k nc nf nw niso →
      bitCard ((6 + k) * (6 + l)) nc = bitCard ((6 + k) * (6 + l)) chosen + 1 →
      step nc nf nw niso acc0 =
        acc0 + ∑ S ∈ ValidSet l k mode6 nc nf, evalLeaf (pureCtx l k mode6) S 0)
    (hinv : StateInv l k chosen forb wsum isoMask)
    (hav_lt : av < 2 ^ ((6 + k) * (6 + l)))
    (hav_disj : av &&& forb = 0) :
    branchBits (pureCtx l k mode6) step chosen wsum isoMask tk av forb acc =
      acc + ∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => (S &&& takeLsbs tk av) ≠ 0),
        evalLeaf (pureCtx l k mode6) S 0 := by
  set N := (6 + k) * (6 + l) with hN_def
  induction tk generalizing av forb acc with
  | zero =>
    simp [branchBits, takeLsbs]
  | succ tk ih =>
    unfold branchBits takeLsbs
    cases hbeq : Nat.beq av 0 with
    | true =>
      have hav0 := Nat.eq_of_beq_eq_true hbeq
      subst hav0; simp
    | false =>
      have hav0 := Nat.ne_of_beq_eq_false hbeq
      rw [if_neg hav0]
      obtain ⟨_, hlsb, htb_q, hprev, hprev_lt⟩ :=
        lsb_spec hav0 (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      set q := ctz128 (av - (av &&& (av - 1))) with hq_def
      have hqN : q < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_q; cases htb_q
      have hfq : forb.testBit q = false := by
        by_contra hft; simp only [Bool.not_eq_false] at hft
        have : (av &&& forb).testBit q = false := by rw [hav_disj]; simp
        rw [Nat.testBit_and, htb_q, hft] at this; cases this
      have hcq : chosen.testBit q = false := by
        by_contra hct; simp only [Bool.not_eq_false] at hct
        have : (chosen &&& forb).testBit q = true := by rw [hinv.2.2.1]; exact hct
        rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
      dsimp only
      simp only [withNat_eq]
      conv_lhs => rw [← hq_def, hlsb]
      have hadd := addCell_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv
        (by rw [← hN_def]; exact hqN) hfq
      dsimp only at hadd
      rw [← hN_def] at hadd
      let ctx := pureCtx l k mode6
      have hadd_cont : ∀ (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ → ℕ → ℕ),
          addCell ctx chosen forb wsum isoMask q (1 <<< q) P →
          (∀ nc nf nw niso, P nc nf nw niso → f nc nf nw niso =
            acc + (∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true),
              evalLeaf ctx S 0) +
            (∑ S ∈ (ValidSet l k mode6 chosen (forb ||| (1 <<< q))).filter
              (fun S => (S &&& takeLsbs tk (av &&& (av - 1))) ≠ 0), evalLeaf ctx S 0)) →
          addCell ctx chosen forb wsum isoMask q (1 <<< q) f =
            acc + (∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true),
              evalLeaf ctx S 0) +
            (∑ S ∈ (ValidSet l k mode6 chosen (forb ||| (1 <<< q))).filter
              (fun S => (S &&& takeLsbs tk (av &&& (av - 1))) ≠ 0), evalLeaf ctx S 0) := by
        intro P f hP hf
        simp only [addCell, withNat_eq] at hP ⊢
        exact hf _ _ _ _ hP
      have hinv_nfcur : StateInv l k chosen (forb ||| (1 <<< q)) wsum isoMask := by
        unfold StateInv at hinv ⊢; dsimp only at hinv ⊢; rw [← hN_def] at hinv ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
        refine ⟨h1, lt_two_pow_of_testBit fun z hz => ?_, ?_, h4, h5, fun wi hwi hw4 => ?_, h7, h8⟩
        · simp [Nat.testBit_or, Nat.one_shiftLeft,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hz)),
            show q ≠ z by omega]
        · apply Nat.eq_of_testBit_eq; intro z
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases hcz : chosen.testBit z with
          | false => simp
          | true =>
            have hfz : (chosen &&& forb).testBit z = true := by rw [h3]; exact hcz
            rw [Nat.testBit_and, hcz, Bool.true_and] at hfz
            simp [hfz]
        · have hw_fb := h6 wi hwi hw4
          apply Nat.eq_of_testBit_eq; intro z
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases hwz : (winMaskOf l k wi).testBit z with
          | false => simp
          | true =>
            have hfz : (winMaskOf l k wi &&& forb).testBit z = true := by rw [hw_fb]; exact hwz
            rw [Nat.testBit_and, hwz, Bool.true_and] at hfz
            simp [hfz]
      have hprev_ltN : av &&& (av - 1) < 2 ^ N := lt_of_lt_of_le hprev_lt hav_lt.le
      have hprev_disj : (av &&& (av - 1)) &&& (forb ||| (1 <<< q)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro z
        rw [hprev]
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.one_shiftLeft,
          Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hqz : q = z
        · subst hqz; simp [htb_q]
        · simp only [decide_eq_false hqz, Bool.xor_false, Bool.or_false]
          have : (av &&& forb).testBit z = false := by rw [hav_disj]; simp
          rwa [Nat.testBit_and] at this
      rw [hadd_cont _ _ hadd]
      · have hv_nfcur : ValidSet l k mode6 chosen (forb ||| (1 <<< q)) =
            (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = false) := by
          ext S
          simp only [ValidSet, mem_filter, mem_range]
          refine ⟨fun ⟨hS, hv, hS_nf⟩ => ⟨⟨hS, hv, ?_⟩, ?_⟩, fun ⟨⟨hS, hv, hS_fb⟩, hSq⟩ => ⟨hS, hv, ?_⟩⟩
          · apply Nat.eq_of_testBit_eq; intro z
            have h1 : (S &&& (forb ||| (1 <<< q))).testBit z = chosen.testBit z := by rw [hS_nf]
            by_cases hqz : q = z
            · subst hqz; simp [Nat.testBit_and, hfq, hcq]
            · simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hqz] using h1
          · have h1 : (S &&& (forb ||| (1 <<< q))).testBit q = chosen.testBit q := by rw [hS_nf]
            simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hcq] using h1
          · apply Nat.eq_of_testBit_eq; intro z
            by_cases hqz : q = z
            · subst hqz; simp [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hSq, hcq]
            · have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
              simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hqz] using h1
        rw [hv_nfcur, filter_filter, add_assoc]
        congr 1
        let V := ValidSet l k mode6 chosen forb
        let A := V.filter (fun S => S.testBit q = true)
        let B := V.filter (fun S => S.testBit q = false ∧ (S &&& takeLsbs tk (av &&& (av - 1))) ≠ 0)
        have hdisj : Disjoint A B := by
          rw [disjoint_left]; intro S hA hB
          simp only [A, B, mem_filter] at hA hB
          rw [hA.2] at hB; exact Bool.false_ne_true hB.2.1.symm
        rw [← sum_union hdisj]
        congr 1; ext S
        simp only [A, B, mem_union, mem_filter]
        rw [hlsb]
        refine ⟨?_, ?_⟩
        · rintro (⟨hV, hSq⟩ | ⟨hV, _, hne⟩)
          · refine ⟨hV, fun h0 => ?_⟩
            have : (S &&& ((1 <<< q) ||| takeLsbs tk (av &&& (av - 1)))).testBit q = true := by
              simp [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hSq]
            rw [h0] at this; simp at this
          · refine ⟨hV, fun h0 => hne ?_⟩
            apply Nat.eq_of_testBit_eq; intro z
            have : (S &&& ((1 <<< q) ||| takeLsbs tk (av &&& (av - 1)))).testBit z = false := by
              rw [h0]; simp
            simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left, Bool.or_eq_false_iff] at this
            simpa [Nat.testBit_and] using this.2
        · rintro ⟨hV, hne⟩
          cases hSq : S.testBit q with
          | true => exact Or.inl ⟨hV, rfl⟩
          | false =>
            refine Or.inr ⟨hV, rfl, fun h0 => hne ?_⟩
            apply Nat.eq_of_testBit_eq; intro z
            simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
            by_cases hqz : q = z
            · subst hqz; simp [hSq]
            · have : (S &&& takeLsbs tk (av &&& (av - 1))).testBit z = false := by rw [h0]; simp
              rw [Nat.testBit_and] at this
              simp [hqz, this]
      · intro nc nf nw niso ⟨hinv1, hcard1, hv1⟩
        rw [ih hinv_nfcur hprev_disj hprev_ltN, hstep nc nf nw niso acc hinv1 hcard1, hv1]

/-! ### `IsGoodBranch` and MRV selector specifications -/

def IsGoodBranch (l k : ℕ) (mode6 : Bool) (chosen forb bAv bTk : ℕ) : Prop :=
  0 < bTk ∧ bAv < 2 ^ ((6 + k) * (6 + l)) ∧ bAv &&& forb = 0 ∧
  ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& takeLsbs bTk bAv) ≠ 0

private lemma takeLsbs_full {N av tk : ℕ} (hN : N ≤ 128) (hav : av < 2 ^ N)
    (htk : bitCard N av ≤ tk) : takeLsbs tk av = av := by
  obtain ⟨hlt, hsub, hcard⟩ := takeLsbs_spec hN hav
  exact eq_of_submask_of_bitCard_eq hlt hav (fun z _ hz => hsub z hz) (by omega)

private lemma single_bit_card_one {N av : ℕ} (hN : N ≤ 128) (hav0 : av ≠ 0)
    (hav : av < 2 ^ N) (hprev0 : av &&& (av - 1) = 0) : bitCard N av = 1 := by
  obtain ⟨_, _, htb_q, hprev, _⟩ :=
    lsb_spec hav0 (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) hN))
  set q := ctz128 (av - (av &&& (av - 1)))
  have hqN : q < N := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
    rw [this] at htb_q; cases htb_q
  rw [bitCard_xor_bit hqN htb_q, ← hprev, hprev0, bitCard_zero]

private lemma mask_must_intersect_notForb {N chosen forb m : ℕ} {l k : ℕ} {mode6 : Bool}
    (hN_eq : N = (6 + k) * (6 + l))
    (hm_lt : m < 2 ^ N)
    (hcm : chosen &&& m = 0) :
    let notForb := ((pureCtx l k mode6).allMask ^^^ forb)
    (m &&& notForb) < 2 ^ N ∧
    (m &&& notForb) &&& forb = 0 ∧
    ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& m) ≠ 0 → (S &&& (m &&& notForb)) ≠ 0 := by
  intro notForb
  subst hN_eq
  set N := (6 + k) * (6 + l) with hN_def
  have hallM_tb : ∀ z, (pureCtx l k mode6).allMask.testBit z = decide (z < N) := by
    intro z; simp only [pureCtx, Nat.one_shiftLeft, ← hN_def]
    exact Nat.testBit_two_pow_sub_one N z
  refine ⟨lt_of_le_of_lt Nat.and_le_left hm_lt, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro z
    by_cases hz : z < N
    · simp only [notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
        hallM_tb z, decide_eq_true hz]
      cases forb.testBit z <;> cases m.testBit z <;> rfl
    · have hmz : m.testBit z = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [Nat.testBit_and, hmz]
  · intro S hS hSm h0
    simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
    obtain ⟨hS_lt, _, hS_fb⟩ := hS
    apply hSm
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hz : z < N
    · by_cases hfz : forb.testBit z = true
      · have hSz : S.testBit z = chosen.testBit z := by
          have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
          simpa [Nat.testBit_and, hfz] using h1
        have hcm_z : (chosen &&& m).testBit z = false := by rw [hcm]; simp
        rw [Nat.testBit_and] at hcm_z
        rwa [hSz]
      · simp only [Bool.not_eq_true] at hfz
        have h1 : (S &&& (m &&& notForb)).testBit z = false := by rw [h0]; simp
        simpa [notForb, Nat.testBit_and, Nat.testBit_xor, hallM_tb z, hz, hfz] using h1
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS_lt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]

lemma findIsoSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask : ℕ}
    (hinv : StateInv l k chosen forb wsum isoMask)
    (hiso_ne : isoMask ≠ 0) :
    let ctx := pureCtx l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := findIsoSWAR ctx notForb 16 isoMask 0 999
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      IsGoodBranch l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  unfold StateInv at hinv; dsimp only at hinv
  set N := (6 + k) * (6 + l) with hN_def
  suffices haux : ∀ fuel tmp bestAv bestLen,
      tmp < 2 ^ N →
      (∀ z, tmp.testBit z = true → isoMask.testBit z = true) →
      (IsGoodBranch l k mode6 chosen forb bestAv bestLen ∨
        (bestLen = 999 ∧ tmp ≠ 0 ∧ 0 < fuel)) →
      let res := findIsoSWAR ctx notForb fuel tmp bestAv bestLen
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        IsGoodBranch l k mode6 chosen forb res.1 res.2 from
    haux 16 isoMask 0 999 hinv.2.2.2.2.2.2.1 (fun _ h => h) (Or.inr ⟨rfl, hiso_ne, by omega⟩)
  intro fuel
  induction fuel with
  | zero =>
    intro tmp bestAv bestLen _ _ hpre
    rcases hpre with hgood | ⟨_, _, hpos⟩
    · exact Or.inr hgood
    · omega
  | succ fuel ih =>
    intro tmp bestAv bestLen htmp_lt htmp_sub hpre
    unfold findIsoSWAR
    cases hbeq : Nat.beq tmp 0 with
    | true =>
      have ht0 := Nat.eq_of_beq_eq_true hbeq
      rcases hpre with hgood | ⟨_, hne, _⟩
      · exact Or.inr hgood
      · exact absurd ht0 hne
    | false =>
      have ht_ne := Nat.ne_of_beq_eq_false hbeq
      obtain ⟨_, _, htb_p, hprev, hprev_lt⟩ :=
        lsb_spec ht_ne (lt_of_lt_of_le htmp_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      set p := ctz128 (tmp - (tmp &&& (tmp - 1))) with hp_def
      have hpN : p < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htmp_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_p; cases htb_p
      have hiso_p : isoMask.testBit p = true := htmp_sub p htb_p
      rw [hinv.2.2.2.2.2.2.2 p hpN, decide_eq_true_iff] at hiso_p
      obtain ⟨hcp, hcn0⟩ := hiso_p
      have hget_p : ArrTree.get (0, 0) 7 ctx.cellTree p = cellEntry l k p := by
        have := ArrTree.get_buildArrTree (0, 0) (cellEntry l k) 7 0 1 p (by omega)
        simpa [ctx, pureCtx] using this
      dsimp only
      rw [← hp_def, hget_p]
      simp only [withNat_eq]
      obtain ⟨_, hnbm_lt, _⟩ := cellEntry_spec (l := l) (k := k) (by rw [← hN_def]; exact hpN)
      rw [← hN_def] at hnbm_lt
      obtain ⟨hav_lt, hav_disj, hav_inter⟩ :=
        mask_must_intersect_notForb (chosen := chosen) (forb := forb) (m := nbmOf l k p)
          (l := l) (k := k) (mode6 := mode6) hN_def hnbm_lt hcn0
      have hS_nbm : ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& nbmOf l k p) ≠ 0 := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range] at hS
        have hSp : S.testBit p = true := by
          have h1 : (S &&& forb).testBit p = chosen.testBit p := by rw [hS.2.2]
          rw [hcp, Nat.testBit_and] at h1
          exact (Bool.and_eq_true _ _).mp h1 |>.1
        exact hS.2.1.2.2.1 p (by rw [← hN_def]; exact hpN) hSp
      set av := nbmOf l k p &&& notForb with hav_def
      change (let res := match Nat.beq av 0 with
        | true => (0, 0)
        | false =>
          match Nat.beq (av &&& (av - 1)) 0 with
          | true => (av, 1)
          | false =>
            match Nat.blt (pop128 av) bestLen with
            | true => findIsoSWAR ctx notForb fuel (tmp &&& (tmp - 1)) av (pop128 av)
            | false => findIsoSWAR ctx notForb fuel (tmp &&& (tmp - 1)) bestAv bestLen
        (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨ IsGoodBranch l k mode6 chosen forb res.1 res.2)
      cases hav0_b : Nat.beq av 0 with
      | true =>
        dsimp only
        have hav0 := Nat.eq_of_beq_eq_true hav0_b
        refine Or.inl ⟨rfl, eq_empty_iff_forall_notMem.mpr fun S hS => ?_⟩
        apply hav_inter S hS (hS_nbm S hS)
        rw [hav0, Nat.and_zero]
      | false =>
        dsimp only
        have hav_ne := Nat.ne_of_beq_eq_false hav0_b
        have hprev_sub : ∀ z, (tmp &&& (tmp - 1)).testBit z = true → isoMask.testBit z = true := by
          intro z hz
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hz
          by_cases hpz : p = z
          · subst hpz; exact htmp_sub p htb_p
          · simp only [decide_eq_false hpz, Bool.xor_false] at hz
            exact htmp_sub z hz
        cases h1_b : Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          dsimp only
          have hcard1 := single_bit_card_one (N := N) (by omega) hav_ne hav_lt (Nat.eq_of_beq_eq_true h1_b)
          refine Or.inr ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
          rw [takeLsbs_full (N := N) (by omega) hav_lt (by omega)]
          exact hav_inter S hS (hS_nbm S hS)
        | false =>
          dsimp only
          have hpop : pop128 av = bitCard N av := pop128_eq (by omega) hav_lt
          have hgood_av : IsGoodBranch l k mode6 chosen forb av (pop128 av) := by
            have hpos : 0 < bitCard N av := by
              obtain ⟨_, _, htb0, _, _⟩ :=
                lsb_spec hav_ne (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
              set q0 := ctz128 (av - (av &&& (av - 1)))
              have hq0N : q0 < N := by
                by_contra hge
                have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
                rw [this] at htb0; cases htb0
              exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨mem_range.mpr hq0N, htb0⟩⟩
            refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
            rw [takeLsbs_full (N := N) (by omega) hav_lt (by omega)]
            exact hav_inter S hS (hS_nbm S hS)
          cases hblt : Nat.blt (pop128 av) bestLen with
          | true =>
            exact ih (tmp &&& (tmp - 1)) av (pop128 av)
              (lt_of_lt_of_le hprev_lt htmp_lt.le) hprev_sub (Or.inl hgood_av)
          | false =>
            rcases hpre with hgood_best | ⟨hb999, _, _⟩
            · exact ih (tmp &&& (tmp - 1)) bestAv bestLen
                (lt_of_lt_of_le hprev_lt htmp_lt.le) hprev_sub (Or.inl hgood_best)
            · exfalso
              have hleN : pop128 av ≤ 100 := by rw [hpop]; exact (bitCard_le N av).trans hN
              rw [hb999, nat_blt_eq] at hblt
              simp only [decide_eq_false_iff_not] at hblt; omega

lemma findReqSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb : ℕ} :
    let ctx := pureCtx l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := findReqSWAR chosen notForb ctx.reqMasks 0 999
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      res.2 = 999 ∨
      IsGoodBranch l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  set N := (6 + k) * (6 + l) with hN_def
  suffices haux : ∀ rlist bestAv bestTake,
      (∀ rm ∈ rlist, rm ∈ ctx.reqMasks) →
      (bestTake = 999 ∨ IsGoodBranch l k mode6 chosen forb bestAv bestTake) →
      let res := findReqSWAR chosen notForb rlist bestAv bestTake
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        res.2 = 999 ∨
        IsGoodBranch l k mode6 chosen forb res.1 res.2 from
    haux ctx.reqMasks 0 999 (fun _ h => h) (Or.inl rfl)
  intro rlist
  induction rlist with
  | nil =>
    intro bestAv bestTake _ hpre
    rcases hpre with h999 | hgood
    · exact Or.inr (Or.inl h999)
    · exact Or.inr (Or.inr hgood)
  | cons rm rest ih =>
    intro bestAv bestTake hsub hpre
    unfold findReqSWAR
    cases hcm_b : Nat.beq (chosen &&& rm) 0 with
    | false =>
      exact ih bestAv bestTake (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpre
    | true =>
      simp only [withNat_eq]
      have hrm_mem : rm ∈ ctx.reqMasks := hsub rm List.mem_cons_self
      have hrm_lt : rm < 2 ^ N := by rw [hN_def]; exact reqMasks_lt hrm_mem
      obtain ⟨hav_lt, hav_disj, hav_inter⟩ :=
        mask_must_intersect_notForb (chosen := chosen) (forb := forb) (m := rm)
          (l := l) (k := k) (mode6 := mode6) hN_def hrm_lt (Nat.eq_of_beq_eq_true hcm_b)
      have hS_rm : ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& rm) ≠ 0 := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range] at hS
        exact hS.2.1.2.2.2.1 rm hrm_mem
      set av := rm &&& notForb with hav_def
      cases hav0_b : Nat.beq av 0 with
      | true =>
        dsimp only
        have hav0 := Nat.eq_of_beq_eq_true hav0_b
        refine Or.inl ⟨rfl, eq_empty_iff_forall_notMem.mpr fun S hS => ?_⟩
        apply hav_inter S hS (hS_rm S hS)
        rw [hav0, Nat.and_zero]
      | false =>
        dsimp only
        have hav_ne := Nat.ne_of_beq_eq_false hav0_b
        cases h1_b : Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          dsimp only
          have hcard1 := single_bit_card_one (N := N) (by omega) hav_ne hav_lt (Nat.eq_of_beq_eq_true h1_b)
          refine Or.inr (Or.inr ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩)
          rw [takeLsbs_full (N := N) (by omega) hav_lt (by omega)]
          exact hav_inter S hS (hS_rm S hS)
        | false =>
          dsimp only
          have hpop : pop128 av = bitCard N av := pop128_eq (by omega) hav_lt
          have hgood_av : IsGoodBranch l k mode6 chosen forb av (pop128 av) := by
            have hpos : 0 < bitCard N av := by
              obtain ⟨_, _, htb0, _, _⟩ :=
                lsb_spec hav_ne (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
              set q0 := ctz128 (av - (av &&& (av - 1)))
              have hq0N : q0 < N := by
                by_contra hge
                have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
                rw [this] at htb0; cases htb0
              exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨mem_range.mpr hq0N, htb0⟩⟩
            refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
            rw [takeLsbs_full (N := N) (by omega) hav_lt (by omega)]
            exact hav_inter S hS (hS_rm S hS)
          cases Nat.blt (pop128 av) bestTake with
          | true =>
            exact ih av (pop128 av) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (Or.inr hgood_av)
          | false =>
            exact ih bestAv bestTake (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpre

lemma findWinSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask avR tkR : ℕ}
    (hinv : StateInv l k chosen forb wsum isoMask)
    (hw_ne : wsum ≠ TARGET16)
    (hpreR : tkR = 999 ∨ IsGoodBranch l k mode6 chosen forb avR tkR) :
    let ctx := pureCtx l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := findWinSWAR notForb wsum ctx.winList avR tkR
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      IsGoodBranch l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  unfold StateInv at hinv; dsimp only at hinv
  set N := (6 + k) * (6 + l) with hN_def
  have hex_lt4 : ∃ wi < 16, ((wsum >>> (wi * 4)) &&& 15) < 4 := by
    by_contra hall
    push Not at hall
    apply hw_ne
    rw [hinv.2.2.2.2.1, target16_eq_packSlots]
    unfold packSlots
    refine sum_congr rfl fun wi hwi => ?_
    dsimp only
    have hwi16 := mem_range.mp hwi
    have hex := extract_packSlots (W := 4) (M := 16)
      (f := fun m => bitCard N (chosen &&& winMaskOf l k m))
      (fun m hm => lt_of_le_of_lt (hinv.2.2.2.1 m hm) (by omega)) hwi16
    have hge4 := hall wi hwi16
    rw [hinv.2.2.2.2.1, mul_comm wi 4, show (15 : ℕ) = 2 ^ 4 - 1 by decide, hex] at hge4
    have hle4 := hinv.2.2.2.1 wi hwi16
    have : bitCard N (chosen &&& winMaskOf l k wi) = 4 := by omega
    rw [this]
  have hwlist_eq : ctx.winList = (List.range 16).map (fun wi => (wi * 4, winMaskOf l k wi)) := by
    have := winList_spec l k 16 0 rfl
    simpa [ctx, pureCtx] using this
  suffices haux : ∀ wlist bestAv bestTake,
      (∀ p ∈ wlist, ∃ wi < 16, p = (wi * 4, winMaskOf l k wi)) →
      (IsGoodBranch l k mode6 chosen forb bestAv bestTake ∨
        (bestTake = 999 ∧ ∃ wi < 16, (wi * 4, winMaskOf l k wi) ∈ wlist ∧
          ((wsum >>> (wi * 4)) &&& 15) < 4)) →
      let res := findWinSWAR notForb wsum wlist bestAv bestTake
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        IsGoodBranch l k mode6 chosen forb res.1 res.2 by
    apply haux ctx.winList avR tkR
    · intro p hp; rw [hwlist_eq, List.mem_map] at hp
      obtain ⟨wi, hwi, rfl⟩ := hp
      exact ⟨wi, List.mem_range.mp hwi, rfl⟩
    · rcases hpreR with h999 | hgood
      · obtain ⟨wi, hwi, hlt4⟩ := hex_lt4
        refine Or.inr ⟨h999, wi, hwi, ?_, hlt4⟩
        rw [hwlist_eq]; exact List.mem_map_of_mem (List.mem_range.mpr hwi)
      · exact Or.inl hgood
  intro wlist
  induction wlist with
  | nil =>
    intro bestAv bestTake _ hpre
    rcases hpre with hgood | ⟨_, _, _, hmem, _⟩
    · exact Or.inr hgood
    · simp at hmem
  | cons hd rest ih =>
    intro bestAv bestTake hmem_all hpre
    rcases hd with ⟨sh, wm⟩
    obtain ⟨wi, hwi, hpair⟩ := hmem_all (sh, wm) List.mem_cons_self
    cases hpair
    unfold findWinSWAR
    dsimp only
    simp only [withNat_eq]
    set cnt := (wsum >>> (wi * 4)) &&& 15 with hcnt_def
    have hcnt_eq : cnt = bitCard N (chosen &&& winMaskOf l k wi) := by
      have hex := extract_packSlots (W := 4) (M := 16)
        (f := fun m => bitCard N (chosen &&& winMaskOf l k m))
        (fun m hm => lt_of_le_of_lt (hinv.2.2.2.1 m hm) (by omega)) hwi
      simpa [cnt, hinv.2.2.2.2.1, mul_comm 4 wi, show (2 ^ 4 - 1 : ℕ) = 15 by decide] using hex
    cases hlt4_b : Nat.blt cnt 4 with
    | false =>
      dsimp only
      have hge4 : 4 ≤ cnt := by simp [nat_blt_eq] at hlt4_b; exact hlt4_b
      apply ih bestAv bestTake (fun p hp => hmem_all p (List.mem_cons_of_mem _ hp))
      rcases hpre with hgood | ⟨hb999, wi', hwi', hmem', hlt4'⟩
      · exact Or.inl hgood
      · simp only [List.mem_cons, Prod.mk.injEq] at hmem'
        rcases hmem' with ⟨hsh_eq, _⟩ | hmem_rest
        · have : wi' = wi := by omega
          subst this; omega
        · exact Or.inr ⟨hb999, wi', hwi', hmem_rest, hlt4'⟩
    | true =>
      dsimp only
      have hcnt_lt4 : cnt < 4 := Nat.blt_eq.mp hlt4_b
      set av := winMaskOf l k wi &&& notForb with hav_def
      have hwm_lt : winMaskOf l k wi < 2 ^ N := by rw [hN_def]; exact winMask_lt hwi
      have hallM_tb : ∀ z, ctx.allMask.testBit z = decide (z < N) := by
        intro z; simp only [ctx, pureCtx, Nat.one_shiftLeft, ← hN_def]
        exact Nat.testBit_two_pow_sub_one N z
      have hav_lt : av < 2 ^ N := lt_of_le_of_lt Nat.and_le_left hwm_lt
      have hav_disj : av &&& forb = 0 := by
        apply Nat.eq_of_testBit_eq; intro z
        by_cases hz : z < N
        · simp only [av, notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
            hallM_tb z, decide_eq_true hz]
          cases forb.testBit z <;> cases (winMaskOf l k wi).testBit z <;> rfl
        · have hwm_z : (winMaskOf l k wi).testBit z = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [av, Nat.testBit_and, hwm_z]
      have hpop : pop128 av = bitCard N av := pop128_eq (by omega) hav_lt
      have hS_split : ∀ S ∈ ValidSet l k mode6 chosen forb,
          bitCard N (S &&& winMaskOf l k wi) = cnt + bitCard N (S &&& av) := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
        obtain ⟨hS_lt, _, hS_fb⟩ := hS
        have heq_or : S &&& winMaskOf l k wi = (chosen &&& winMaskOf l k wi) ||| (S &&& av) := by
          apply Nat.eq_of_testBit_eq; intro z
          by_cases hz : z < N
          · by_cases hfz : forb.testBit z = true
            · have hSz : S.testBit z = chosen.testBit z := by
                have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
                simpa [Nat.testBit_and, hfz] using h1
              simp [av, notForb, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
                hallM_tb z, hz, hfz, hSz]
            · simp only [Bool.not_eq_true] at hfz
              have hcz : chosen.testBit z = false := by
                by_contra hct; simp only [Bool.not_eq_false] at hct
                have : (chosen &&& forb).testBit z = true := by rw [hinv.2.2.1]; exact hct
                rw [Nat.testBit_and, hfz] at this; simp at this
              simp [av, notForb, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
                hallM_tb z, hz, hfz, hcz]
          · have hwm_z : (winMaskOf l k wi).testBit z = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [av, Nat.testBit_and, Nat.testBit_or, hwm_z]
        have hdisj_or : (chosen &&& winMaskOf l k wi) &&& (S &&& av) = 0 := by
          apply Nat.eq_of_testBit_eq; intro z
          by_cases hz : z < N
          · simp only [av, notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
              hallM_tb z, decide_eq_true hz]
            cases hfz : forb.testBit z with
            | true =>
              cases chosen.testBit z <;> cases (winMaskOf l k wi).testBit z <;> cases S.testBit z <;> rfl
            | false =>
              have hcz : chosen.testBit z = false := by
                by_contra hct; simp only [Bool.not_eq_false] at hct
                have : (chosen &&& forb).testBit z = true := by rw [hinv.2.2.1]; exact hct
                rw [Nat.testBit_and, hfz] at this; simp at this
              simp [hcz]
          · have hwm_z : (winMaskOf l k wi).testBit z = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [av, Nat.testBit_and, hwm_z]
        rw [heq_or, bitCard_disjoint_or hdisj_or, ← hcnt_eq]
      cases hneed_b : Nat.blt (pop128 av) (4 - cnt) with
      | true =>
        dsimp only
        have hc_lt : bitCard N av < 4 - cnt := by rw [← hpop]; exact Nat.blt_eq.mp hneed_b
        refine Or.inl ⟨rfl, eq_empty_iff_forall_notMem.mpr fun S hS => ?_⟩
        have h4 : bitCard N (S &&& winMaskOf l k wi) = 4 := by
          simp only [ValidSet, mem_filter] at hS
          have := hS.2.1.2.1 wi hwi; rwa [← hN_def] at this
        have hle_av : bitCard N (S &&& av) ≤ bitCard N av :=
          bitCard_mono fun z _ hz => by rw [Nat.testBit_and] at hz; exact (Bool.and_eq_true _ _).mp hz |>.2
        have hsp := hS_split S hS
        omega
      | false =>
        dsimp only
        have hc_ge : 4 - cnt ≤ bitCard N av := by
          simp [nat_blt_eq, hpop] at hneed_b; omega
        set tk := pop128 av - (4 - cnt) + 1 with htk_def
        have hgood_tk : IsGoodBranch l k mode6 chosen forb av tk := by
          refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS h0 => ?_⟩
          have h4 : bitCard N (S &&& winMaskOf l k wi) = 4 := by
            simp only [ValidSet, mem_filter] at hS
            have := hS.2.1.2.1 wi hwi; rwa [← hN_def] at this
          have hsp := hS_split S hS
          obtain ⟨_, htl_sub, htl_card⟩ := takeLsbs_spec (N := N) (by omega) hav_lt (tk := tk)
          let rem := av ^^^ takeLsbs tk av
          have hrem_disj : takeLsbs tk av &&& rem = 0 := by
            apply Nat.eq_of_testBit_eq; intro z
            simp only [rem, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
            cases htz : (takeLsbs tk av).testBit z with
            | false => simp
            | true => simp [htl_sub z htz]
          have hav_or : av = takeLsbs tk av ||| rem := by
            apply Nat.eq_of_testBit_eq; intro z
            simp only [rem, Nat.testBit_or, Nat.testBit_xor]
            cases htz : (takeLsbs tk av).testBit z with
            | false => simp
            | true => simp [htl_sub z htz]
          have hcard_rem : bitCard N av = bitCard N (takeLsbs tk av) + bitCard N rem := by
            conv_lhs => rw [hav_or]
            exact bitCard_disjoint_or hrem_disj
          have hSav_sub : bitCard N (S &&& av) ≤ bitCard N rem := by
            apply bitCard_mono; intro z _ hz
            rw [Nat.testBit_and] at hz
            obtain ⟨hSz, havz⟩ := (Bool.and_eq_true _ _).mp hz
            have hntz : (takeLsbs tk av).testBit z = false := by
              by_contra hct; simp only [Bool.not_eq_false] at hct
              have : (S &&& takeLsbs tk av).testBit z = true := by
                rw [Nat.testBit_and, hSz, hct]; rfl
              rw [h0] at this; simp at this
            simp [rem, Nat.testBit_xor, havz, hntz]
          have htk_val : tk = bitCard N av - (4 - cnt) + 1 := by rw [htk_def, hpop]
          omega
        cases htk1_b : Nat.beq tk 1 with
        | true =>
          dsimp only
          rw [Nat.eq_of_beq_eq_true htk1_b] at hgood_tk
          exact Or.inr hgood_tk
        | false =>
          dsimp only
          cases hblt : Nat.blt tk bestTake with
          | true =>
            dsimp only
            exact ih av tk (fun p hp => hmem_all p (List.mem_cons_of_mem _ hp)) (Or.inl hgood_tk)
          | false =>
            dsimp only
            rcases hpre with hgood_best | ⟨hb999, _⟩
            · exact ih bestAv bestTake (fun p hp => hmem_all p (List.mem_cons_of_mem _ hp))
                (Or.inl hgood_best)
            · exfalso
              have htk_le : tk ≤ 100 := by
                have := (bitCard_le N av).trans hN; rw [htk_def, hpop]; omega
              simp [hb999, nat_blt_eq] at hblt; omega

private lemma checkReqAll_spec (chosen : ℕ) (rlist : List Nat) :
    checkReqAll chosen rlist = decide (∀ rm ∈ rlist, (chosen &&& rm) ≠ 0) := by
  induction rlist with
  | nil => simp [checkReqAll]
  | cons rm rest ih =>
    unfold checkReqAll
    cases hbeq : Nat.beq (chosen &&& rm) 0 with
    | true =>
      have h0 := Nat.eq_of_beq_eq_true hbeq
      symm; refine decide_eq_false (fun h => h rm List.mem_cons_self h0)
    | false =>
      have hne := Nat.ne_of_beq_eq_false hbeq
      rw [ih]; refine decide_eq_decide.mpr ⟨fun h x hx => ?_, fun h x hx => h x (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hne
      · exact h x hx'

private lemma corner_wins_cover {l k p : ℕ} (hp : p < (6 + k) * (6 + l)) :
    (winMaskOf l k 0).testBit p = true ∨ (winMaskOf l k 3).testBit p = true ∨
    (winMaskOf l k 12).testBit p = true ∨ (winMaskOf l k 15).testBit p = true := by
  have hw_pos : 0 < 6 + l := by omega
  have hi_lt : p / (6 + l) < 6 + k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)
  have hj_lt : p % (6 + l) < 6 + l := Nat.mod_lt p hw_pos
  simp only [winMaskOf, testBit_winMask (by decide : 0 < 16), testBit_winMask (by decide : 3 < 16),
    testBit_winMask (by decide : 12 < 16), testBit_winMask (by decide : 15 < 16),
    decide_eq_true_eq, hp, true_and, inSkelWin]
  generalize p / (6 + l) = iq at hi_lt ⊢
  generalize p % (6 + l) = jq at hj_lt ⊢
  by_cases hi : iq < 3 + k <;> by_cases hj : jq < 3 + l
  · exact Or.inl ⟨by omega, hi, by omega, hj⟩
  · exact Or.inr (Or.inl ⟨by omega, hi, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hj⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))

theorem swarSearch_sound {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) (mode6 : Bool) :
    ∀ fuel chosen forb wsum isoMask acc,
      StateInv l k chosen forb wsum isoMask →
      (6 + k) * (6 + l) + 1 ≤ bitCard ((6 + k) * (6 + l)) chosen + fuel →
      swarSearch (pureCtx l k mode6) fuel chosen forb wsum isoMask acc =
        acc + ∑ S ∈ ValidSet l k mode6 chosen forb, evalLeaf (pureCtx l k mode6) S 0 := by
  set N := (6 + k) * (6 + l) with hN_def
  set ctx := pureCtx l k mode6 with hctx_def
  intro fuel
  induction fuel with
  | zero =>
    intro chosen _ _ _ _ _ hfuel
    exfalso
    have := bitCard_le N chosen
    omega
  | succ fuel ih =>
    intro chosen forb wsum isoMask acc hinv hfuel
    have hstep : ∀ nc nf nw niso acc0,
        StateInv l k nc nf nw niso →
        bitCard ((6 + k) * (6 + l)) nc = bitCard ((6 + k) * (6 + l)) chosen + 1 →
        swarSearch (pureCtx l k mode6) fuel nc nf nw niso acc0 =
          acc0 + ∑ S ∈ ValidSet l k mode6 nc nf, evalLeaf (pureCtx l k mode6) S 0 := by
      intro nc nf nw niso acc0 hinv1 hcard1
      rw [← hN_def] at hcard1
      exact ih nc nf nw niso acc0 hinv1 (by omega)
    have hgood_run : ∀ bAv bTk, IsGoodBranch l k mode6 chosen forb bAv bTk →
        branchBits ctx (swarSearch ctx fuel) chosen wsum isoMask bTk bAv forb acc =
          acc + ∑ S ∈ ValidSet l k mode6 chosen forb, evalLeaf ctx S 0 := by
      intro bAv bTk ⟨_, hb_lt, hb_disj, hb_all⟩
      rw [hctx_def, branchBits_spec (by rw [← hN_def]; exact hN) hstep hinv hb_lt hb_disj,
        filter_true_of_mem hb_all]
    unfold swarSearch
    simp only [withNat_eq]
    cases hiso_b : Nat.beq isoMask 0 with
    | false =>
      dsimp only
      have hiso_ne := Nat.ne_of_beq_eq_false hiso_b
      have hres := findIsoSWAR_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv hiso_ne
      dsimp only at hres
      rw [← hctx_def] at hres
      rcases h : findIsoSWAR ctx (ctx.allMask ^^^ forb) 16 isoMask 0 999 with ⟨bAv, bLen⟩
      rw [h] at hres
      cases bLen with
      | zero =>
        rcases hres with ⟨_, hv0⟩ | ⟨hpos, _⟩
        · simp [hv0]
        · omega
      | succ bLen' =>
        rcases hres with ⟨h0, _⟩ | hgood
        · omega
        · exact hgood_run bAv (bLen' + 1) hgood
    | true =>
      dsimp only
      have hiso0 := Nat.eq_of_beq_eq_true hiso_b
      cases hw_b : Nat.beq wsum TARGET16 with
      | true =>
        dsimp only
        have hinv0 := hinv
        unfold StateInv at hinv0; dsimp only at hinv0; rw [← hN_def] at hinv0
        have hw_eq := Nat.eq_of_beq_eq_true hw_b
        have hall4 : ∀ wi < 16, bitCard N (chosen &&& winMaskOf l k wi) = 4 := by
          intro wi hwi
          have hex1 := extract_packSlots (W := 4) (M := 16)
            (f := fun m => bitCard N (chosen &&& winMaskOf l k m))
            (fun m hm => lt_of_le_of_lt (hinv0.2.2.2.1 m hm) (by omega)) hwi
          have hex2 := extract_packSlots (W := 4) (M := 16) (f := fun _ => 4)
            (fun _ _ => by omega) hwi
          rw [← hinv0.2.2.2.2.1, hw_eq, target16_eq_packSlots, hex2] at hex1
          exact hex1.symm
        have hforb_all : ∀ p < N, forb.testBit p = true := by
          intro p hp
          rcases corner_wins_cover (by rw [← hN_def]; exact hp) with h0 | h3 | h12 | h15
          · have h1 := hinv0.2.2.2.2.2.1 0 (by decide) (hall4 0 (by decide))
            have h2 : (winMaskOf l k 0 &&& forb).testBit p = true := by rw [h1]; exact h0
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 3 (by decide) (hall4 3 (by decide))
            have h2 : (winMaskOf l k 3 &&& forb).testBit p = true := by rw [h1]; exact h3
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 12 (by decide) (hall4 12 (by decide))
            have h2 : (winMaskOf l k 12 &&& forb).testBit p = true := by rw [h1]; exact h12
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 15 (by decide) (hall4 15 (by decide))
            have h2 : (winMaskOf l k 15 &&& forb).testBit p = true := by rw [h1]; exact h15
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
        have hS_eq_ch : ∀ S < 2 ^ N, (S &&& forb) = chosen ↔ S = chosen := by
          intro S hS
          refine ⟨fun h => ?_, fun h => by subst h; exact hinv0.2.2.1⟩
          apply Nat.eq_of_testBit_eq; intro p
          by_cases hp : p < N
          · have h1 : (S &&& forb).testBit p = chosen.testBit p := by rw [h]
            simpa [Nat.testBit_and, hforb_all p hp] using h1
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv0.1 (Nat.pow_le_pow_right (by omega) (by omega)))]
        have hno_iso : ∀ q < N, chosen.testBit q = true → (chosen &&& nbmOf l k q) ≠ 0 := by
          intro q hq hcq h0
          have h1 := hinv0.2.2.2.2.2.2.2 q hq
          rw [hiso0, Nat.zero_testBit] at h1
          simp [hcq, h0] at h1
        cases hchk : (checkReqAll chosen ctx.reqMasks && checkCorners ctx.h ctx.w chosen) with
        | true =>
          dsimp only
          obtain ⟨hreq_b, hcor_b⟩ := (Bool.and_eq_true _ _).mp hchk
          rw [checkReqAll_spec, decide_eq_true_iff] at hreq_b
          have hv_ch : ValidSkel l k mode6 chosen := by
            unfold ValidSkel; dsimp only; rw [← hN_def, ← hctx_def]
            exact ⟨hinv0.1, hall4, hno_iso, hreq_b, by simpa [ctx, pureCtx] using hcor_b⟩
          have hV_eq : ValidSet l k mode6 chosen forb = {chosen} := by
            ext S
            simp only [ValidSet, mem_filter, mem_range, mem_singleton, ← hN_def]
            refine ⟨fun ⟨hS, _, hfb⟩ => (hS_eq_ch S hS).mp hfb, ?_⟩
            rintro rfl
            exact ⟨hinv0.1, hv_ch, hinv0.2.2.1⟩
          rw [hV_eq, sum_singleton]
          exact evalLeaf_linear ctx chosen acc
        | false =>
          dsimp only
          have hV_emp : ValidSet l k mode6 chosen forb = ∅ := by
            refine eq_empty_iff_forall_notMem.mpr fun S hS => ?_
            simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
            have hSc := (hS_eq_ch S hS.1).mp hS.2.2
            subst hSc
            have htrue : (checkReqAll S ctx.reqMasks && checkCorners ctx.h ctx.w S) = true := by
              rw [Bool.and_eq_true, checkReqAll_spec, decide_eq_true_iff]
              exact ⟨by rw [hctx_def]; exact hS.2.1.2.2.2.1, by simpa [ctx, pureCtx] using hS.2.1.2.2.2.2⟩
            rw [htrue] at hchk; cases hchk
          simp [hV_emp]
      | false =>
        dsimp only
        have hw_ne := Nat.ne_of_beq_eq_false hw_b
        have hreq_res := findReqSWAR_spec (l := l) (k := k) (mode6 := mode6)
          (chosen := chosen) (forb := forb) (by rw [← hN_def]; exact hN)
        dsimp only at hreq_res
        rw [← hctx_def] at hreq_res
        rcases hr : findReqSWAR chosen (ctx.allMask ^^^ forb) ctx.reqMasks 0 999 with ⟨avR, tkR⟩
        rw [hr] at hreq_res
        cases tkR with
        | zero =>
          rcases hreq_res with ⟨_, hv0⟩ | h999 | ⟨hpos, _⟩
          · simp [hv0]
          · omega
          · omega
        | succ tkR' =>
          cases tkR' with
          | zero =>
            rcases hreq_res with ⟨h0, _⟩ | h999 | hgood
            · omega
            · omega
            · exact hgood_run avR 1 hgood
          | succ tkR'' =>
            change (match findWinSWAR (ctx.allMask ^^^ forb) wsum ctx.winList avR (tkR'' + 1 + 1) with
              | (_, 0) => acc
              | (bAv, bTk) => branchBits ctx (swarSearch ctx fuel) chosen wsum isoMask bTk bAv forb acc) = _
            have hpreR : tkR'' + 1 + 1 = 999 ∨ IsGoodBranch l k mode6 chosen forb avR (tkR'' + 1 + 1) := by
              rcases hreq_res with ⟨h0, _⟩ | h999 | hgood
              · omega
              · exact Or.inl h999
              · exact Or.inr hgood
            have hwin_res := findWinSWAR_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv hw_ne hpreR
            dsimp only at hwin_res
            rw [← hctx_def] at hwin_res
            rcases hw : findWinSWAR (ctx.allMask ^^^ forb) wsum ctx.winList avR (tkR'' + 1 + 1) with ⟨bAv, bTk⟩
            rw [hw] at hwin_res
            cases bTk with
            | zero =>
              rcases hwin_res with ⟨_, hv0⟩ | ⟨hpos, _⟩
              · simp [hv0]
              · omega
            | succ bTk' =>
              rcases hwin_res with ⟨h0, _⟩ | hgood
              · omega
              · exact hgood_run bAv (bTk' + 1) hgood

lemma stateInv_zero (l k : ℕ) : StateInv l k 0 0 0 0 := by
  refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, rfl, fun _ _ => ?_, ?_, fun _ _ h => ?_,
    Nat.two_pow_pos _, fun _ _ => ?_⟩
  · rw [Nat.zero_and, bitCard_zero]; omega
  · simp [packSlots, bitCard_zero]
  · rw [Nat.zero_and, bitCard_zero] at h; omega
  · simp

lemma withSWARCtx_search_eq_sum {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) (mode6 : Bool) :
    withSWARCtx l k mode6 (fun ctx => swarSearch ctx 128 0 0 0 0 0) =
      ∑ S ∈ ValidSet l k mode6 0 0, evalLeaf (pureCtx l k mode6) S 0 :=
  (withSWARCtx_eq l k mode6 (fun ctx => swarSearch ctx 128 0 0 0 0 0)).trans
    ((swarSearch_sound hN mode6 128 0 0 0 0 0 (stateInv_zero l k)
      (by rw [bitCard_zero]; omega)).trans (zero_add _))

theorem count6Fast_eq_sum :
    count6Fast = ∑ S ∈ ValidSet 0 0 true 0 0, evalLeaf (pureCtx 0 0 true) S 0 :=
  withSWARCtx_search_eq_sum (l := 0) (k := 0) (Nat.le_of_ble_eq_true rfl) true

theorem klPacked_eq_sum {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) :
    klPacked l k = ∑ S ∈ ValidSet l k false 0 0, evalLeaf (pureCtx l k false) S 0 :=
  withSWARCtx_search_eq_sum hN false

/-! ### Specifications of `checkCorners`, `reqMasks`, `evalLeaf`, and `klPacked_extract` -/

lemma bitCard_eq_of_lt {N M x : ℕ} (hNM : N ≤ M) (hx : x < 2 ^ N) :
    bitCard M x = bitCard N x := by
  unfold bitCard
  congr 1; ext i
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨_, ht⟩ => ⟨?_, ht⟩, fun ⟨hi, ht⟩ => ⟨lt_of_lt_of_le hi hNM, ht⟩⟩
  by_contra hge
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
  rw [this] at ht; cases ht

lemma shr_and_one_beq_one (x g : ℕ) : Nat.beq ((x >>> g) &&& 1) 1 = x.testBit g := by
  have h01 : (x >>> g) &&& 1 = 0 ∨ (x >>> g) &&& 1 = 1 := by
    have := @Nat.and_le_right (x >>> g) 1; omega
  have htb : ((x >>> g) &&& 1).testBit 0 = x.testBit g := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, add_zero]; exact Bool.and_true _
  rcases h01 with h0 | h1
  · rw [h0] at htb ⊢; exact htb
  · rw [h1] at htb ⊢; exact htb

lemma shr_and_one_beq_zero (x g : ℕ) : Nat.beq ((x >>> g) &&& 1) 0 = !x.testBit g := by
  have h01 : (x >>> g) &&& 1 = 0 ∨ (x >>> g) &&& 1 = 1 := by
    have := @Nat.and_le_right (x >>> g) 1; omega
  have htb : ((x >>> g) &&& 1).testBit 0 = x.testBit g := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, add_zero]; exact Bool.and_true _
  rcases h01 with h0 | h1
  · rw [h0] at htb ⊢; rw [← htb]; rfl
  · rw [h1] at htb ⊢; rw [← htb]; rfl

private lemma corner_bool (a b c : Bool) :
    ((!(!a && b && c)) = true) ↔ ¬(a = false ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

lemma checkCorners_spec (h w S : ℕ) :
    checkCorners h w S = true ↔
      ¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit w = true) ∧
      ¬(S.testBit (w - 1) = false ∧ S.testBit (w - 2) = true ∧ S.testBit (2 * w - 1) = true) ∧
      ¬(S.testBit ((h - 1) * w) = false ∧ S.testBit ((h - 1) * w + 1) = true ∧ S.testBit ((h - 2) * w) = true) ∧
      ¬(S.testBit (h * w - 1) = false ∧ S.testBit (h * w - 2) = true ∧ S.testBit ((h - 1) * w - 1) = true) := by
  unfold checkCorners
  have hz0 : S &&& 1 = (S >>> 0) &&& 1 := by simp
  rw [hz0]
  simp only [shr_and_one_beq_zero, shr_and_one_beq_one, Bool.and_eq_true, and_assoc]
  rw [corner_bool, corner_bool, corner_bool, corner_bool]

private lemma testBit_fullRow {w r p : ℕ} (hw : 0 < w) :
    (mkRowMaskGo w r w 0 0).testBit p = decide (p / w = r) := by
  rw [testBit_mkRowMaskGo, Nat.zero_testBit, Bool.false_or, add_zero]
  refine decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · have hlt : p < w * (r + 1) := by rw [mul_comm, add_mul, one_mul]; omega
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt))
      ((Nat.le_div_iff_mul_le hw).mpr h1)
  · subst h
    have hdiv := Nat.div_add_mod p w
    have hmod := Nat.mod_lt p hw
    rw [mul_comm] at hdiv
    exact ⟨by omega, by omega⟩

private lemma testBit_fullCol {h w col p : ℕ} (_hw : 0 < w) (hcol : col < w) :
    (mkColMaskGo w col h 0 0).testBit p = decide (p < h * w ∧ p % w = col) := by
  rw [Bool.eq_iff_iff, testBit_mkColMaskGo, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, zero_le, true_and, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    have hle : (u + 1) * w ≤ h * w := Nat.mul_le_mul_right w hu
    rw [add_mul, one_mul] at hle
    exact ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]⟩
  · rintro ⟨hp, hmod⟩
    refine ⟨p / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp), ?_⟩
    have := Nat.div_add_mod p w
    rw [mul_comm, hmod] at this
    omega

lemma reqMasks_spec {l k S : ℕ} {mode6 : Bool} (_hS : S < 2 ^ ((6 + k) * (6 + l))) :
    (∀ rm ∈ (pureCtx l k mode6).reqMasks, (S &&& rm) ≠ 0) ↔
      (∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) ∧
      (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true) := by
  have hw : 0 < 6 + l := by omega
  have appendL_eq {α : Type} (xs ys : List α) : appendL xs ys = xs ++ ys := by
    induction xs with | nil => rfl | cons x xs ih => simp [appendL, ih]
  have hrows : ∀ rk i0, mkReqRows (6 + l) rk i0 = (List.range rk).map (fun t => mkRowMaskGo (6 + l) (i0 + t) (6 + l) 0 0) := by
    intro rk; induction rk with
    | zero => simp [mkReqRows]
    | succ rk ih =>
      intro i0
      rw [mkReqRows, List.range_succ_eq_map, List.map_cons, List.map_map, ih (i0 + 1)]
      simp only [add_zero]; congr 1; apply List.map_congr_left
      intro t _; simp [Function.comp_apply, show i0 + 1 + t = i0 + (t + 1) by omega]
  have hcols : ∀ ck j0, mkReqCols (6 + k) (6 + l) ck j0 = (List.range ck).map (fun t => mkColMaskGo (6 + l) (j0 + t) (6 + k) 0 0) := by
    intro ck; induction ck with
    | zero => simp [mkReqCols]
    | succ ck ih =>
      intro j0
      rw [mkReqCols, List.range_succ_eq_map, List.map_cons, List.map_map, ih (j0 + 1)]
      simp only [add_zero]; congr 1; apply List.map_congr_left
      intro t _; simp [Function.comp_apply, show j0 + 1 + t = j0 + (t + 1) by omega]
  simp only [pureCtx, appendL_eq, hrows, hcols, List.mem_append, List.mem_map, List.mem_range]
  have hne_iff (rm : ℕ) : (S &&& rm) ≠ 0 ↔ ∃ p, S.testBit p = true ∧ rm.testBit p = true := by
    constructor
    · intro hne
      by_contra hall; push Not at hall; apply hne
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hSp : S.testBit p with
      | false => simp
      | true => rw [Bool.true_and]; exact eq_false_of_ne_true (hall p hSp)
    · rintro ⟨p, hSp, hrmp⟩ h0
      have : (S &&& rm).testBit p = true := by rw [Nat.testBit_and, hSp, hrmp]; rfl
      rw [h0] at this; simp at this
  constructor
  · intro hall
    refine ⟨fun i hi1 hi2 => ?_, fun j hj1 hj2 => ?_⟩
    · have hm := hall (mkRowMaskGo (6 + l) i (6 + l) 0 0) (Or.inl ⟨i - 3, by omega, by simp [show 3 + (i - 3) = i by omega]⟩)
      obtain ⟨p, hSp, hrmp⟩ := (hne_iff _).mp hm
      rw [testBit_fullRow hw, decide_eq_true_iff] at hrmp
      refine ⟨p % (6 + l), Nat.mod_lt p hw, ?_⟩
      have hdiv := Nat.div_add_mod p (6 + l)
      rw [hrmp, mul_comm] at hdiv; rwa [hdiv]
    · have hjl : j < 6 + l := by omega
      have hm := hall (mkColMaskGo (6 + l) j (6 + k) 0 0) (Or.inr ⟨j - 3, by omega, by simp [show 3 + (j - 3) = j by omega]⟩)
      obtain ⟨p, hSp, hrmp⟩ := (hne_iff _).mp hm
      rw [testBit_fullCol hw hjl, decide_eq_true_iff] at hrmp
      refine ⟨p / (6 + l), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrmp.1), ?_⟩
      have hdiv := Nat.div_add_mod p (6 + l)
      rw [hrmp.2, mul_comm] at hdiv; rwa [hdiv]
  · rintro ⟨hR, hC⟩ rm (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨j, hj, hSj⟩ := hR (3 + t) (by omega) (by omega)
      refine (hne_iff _).mpr ⟨(3 + t) * (6 + l) + j, hSj, ?_⟩
      rw [testBit_fullRow hw, decide_eq_true_iff, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]
    · obtain ⟨i, hi, hSi⟩ := hC (3 + t) (by omega) (by omega)
      have h3t : 3 + t < 6 + l := by omega
      refine (hne_iff _).mpr ⟨i * (6 + l) + (3 + t), hSi, ?_⟩
      rw [testBit_fullCol hw h3t, decide_eq_true_iff]
      have hle : (i + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right (6 + l) hi
      rw [add_mul, one_mul] at hle
      exact ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3t]⟩

private lemma testBit_mkNotRightMask (h w r acc p : ℕ) :
    (mkNotRightMask h w r acc).testBit p = true ↔
      acc.testBit p = true ∨ ∃ i < r, i * w ≤ p ∧ p < i * w + (w - 1) := by
  induction r generalizing acc with
  | zero =>
    simp only [mkNotRightMask]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨i, hi, _⟩; omega)⟩
  | succ r ih =>
    simp only [mkNotRightMask, ih, Nat.testBit_or, testBit_mkRowMaskGo, Nat.zero_testBit,
      Bool.false_or, add_zero, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
      · exact ⟨r, Nat.lt_succ_self r, h1, h2⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      by_cases hir : i = r
      · subst hir; exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨i, by omega, h1, h2⟩

lemma testBit_notRight (h w p : ℕ) (hw : 0 < w) :
    (mkNotRightMask h w h 0).testBit p = decide (p < h * w ∧ p % w < w - 1) := by
  rw [Bool.eq_iff_iff, testBit_mkNotRightMask, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, h1, h2⟩
    have hlt : p < w * (i + 1) := by rw [mul_comm, add_mul, one_mul]; omega
    have hdiv : p / w = i := le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt))
      ((Nat.le_div_iff_mul_le hw).mpr h1)
    have hdm := Nat.div_add_mod p w
    rw [hdiv, mul_comm] at hdm
    have hle : (i + 1) * w ≤ h * w := Nat.mul_le_mul_right w hi
    rw [add_mul, one_mul] at hle
    exact ⟨by omega, by omega⟩
  · rintro ⟨hp, hmod⟩
    refine ⟨p / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp), ?_, ?_⟩
    · have := Nat.div_add_mod p w; rw [mul_comm] at this; omega
    · have := Nat.div_add_mod p w; rw [mul_comm] at this; omega

private lemma and_xor_and_eq_zero_iff (a b : ℕ) :
    (a &&& (a ^^^ (a &&& b)) = 0) ↔ ∀ q, a.testBit q = true → b.testBit q = true := by
  constructor
  · intro h0 q ha
    have hq : (a &&& (a ^^^ (a &&& b))).testBit q = false := by rw [h0]; simp
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, ha] at hq
    cases hb : b.testBit q
    · rw [hb] at hq; simp at hq
    · rfl
  · intro h
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit q with
    | false => simp
    | true => simp [h q ha]

private lemma testBit_and_xor_and (a b q : ℕ) :
    (a &&& (a ^^^ (a &&& b))).testBit q = (a.testBit q && !b.testBit q) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit q <;> cases b.testBit q <;> rfl

open Classical in
lemma evalLeaf_mode6 {S : ℕ} (hS : S < 2 ^ 36) :
    evalLeaf (pureCtx 0 0 true) S 0 =
      if ∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false
      then 1 else 0 := by
  unfold evalLeaf
  change (let comp := ((1 <<< 36) - 1) ^^^ S
    let vp := comp &&& (comp >>> 6)
    let hp6 := comp &&& (comp >>> 1) &&& mkNotRightMask 6 6 6 0
    let hasNb := vp ||| (vp <<< 6) ||| hp6 ||| (hp6 <<< 1)
    match Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
    | true => 1
    | false => 0) = _
  dsimp only
  set comp := ((1 <<< 36) - 1) ^^^ S
  set vp := comp &&& (comp >>> 6)
  set hp6 := comp &&& (comp >>> 1) &&& mkNotRightMask 6 6 6 0
  set hasNb := vp ||| (vp <<< 6) ||| hp6 ||| (hp6 <<< 1)
  have hcomp_tb : ∀ q, comp.testBit q = decide (q < 36 ∧ S.testBit q = false) := by
    intro q
    simp only [comp, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hq : q < 36
    · cases hSq : S.testBit q <;> simp [hq]
    · have hSq : S.testBit q = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hSq]
  have hiff : (∀ q, comp.testBit q = true → hasNb.testBit q = true) ↔
      (∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false) := by
    constructor
    · intro hall q hq hSq
      have hnb := hall q (by rw [hcomp_tb, decide_eq_true_iff]; exact ⟨hq, hSq⟩)
      simp only [hasNb, vp, hp6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, testBit_notRight 6 6 _ (by omega), hcomp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnb
      rcases hnb with (((⟨⟨_, _⟩, ⟨hq6, hS6⟩⟩ | ⟨hge6, ⟨_, hSm6⟩, ⟨_, _⟩⟩) |
          ⟨⟨⟨_, _⟩, ⟨_, hS1⟩⟩, ⟨_, hmod5⟩⟩) | ⟨hge1, ⟨⟨⟨_, hSm1⟩, ⟨_, _⟩⟩, ⟨_, hmod5'⟩⟩⟩)
      · exact ⟨q + 6, by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩, by rwa [show q + 6 = 6 + q by omega]⟩
      · exact ⟨q - 6, by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩, hSm6⟩
      · exact ⟨q + 1, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩, by rwa [show q + 1 = 1 + q by omega]⟩
      · exact ⟨q - 1, by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩, hSm1⟩
    · intro hall q hcq
      rw [hcomp_tb, decide_eq_true_iff] at hcq
      obtain ⟨p, hpb, hadj, hSp⟩ := hall q hcq.1 hcq.2
      simp only [hasNb, vp, hp6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, testBit_notRight 6 6 _ (by omega), hcomp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hadj with ⟨hdr, hmc | hmc⟩ | ⟨hmc, hdr | hdr⟩
      · have hpq1 : p = 1 + q := by omega
        subst hpq1
        exact Or.inl (Or.inr ⟨⟨hcq, hpb, hSp⟩, hcq.1, by omega⟩)
      · have hqp1 : q = p + 1 := by omega
        subst hqp1
        exact Or.inr ⟨by omega, ⟨⟨by rw [Nat.add_sub_cancel]; exact ⟨by omega, hSp⟩,
          by rw [Nat.add_sub_cancel, show 1 + p = p + 1 by omega]; exact hcq⟩,
          by rw [Nat.add_sub_cancel]; exact ⟨by omega, by omega⟩⟩⟩
      · have hpq6 : p = 6 + q := by omega
        subst hpq6
        exact Or.inl (Or.inl (Or.inl ⟨hcq, hpb, hSp⟩))
      · have hqp6 : q = p + 6 := by omega
        subst hqp6
        exact Or.inl (Or.inl (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact ⟨hpb, hSp⟩,
          by rw [Nat.add_sub_cancel, show 6 + p = p + 6 by omega]; exact hcq⟩))
  cases hbeq : Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
  | true =>
    have h0 := (and_xor_and_eq_zero_iff _ _).mp (Nat.eq_of_beq_eq_true hbeq)
    rw [if_pos (hiff.mp h0)]
  | false =>
    have hne := fun h => Nat.ne_of_beq_eq_false hbeq ((and_xor_and_eq_zero_iff _ _).mpr h)
    rw [if_neg (fun h => hne (hiff.mpr h))]

def SeamAdj (l k rg cg q p : ℕ) : Prop :=
  let w := 6 + l
  (q / w = p / w ∧
    ((q % w + 1 = p % w ∧ (2 ≤ q % w → q % w < 3 + l → cg.testBit (q % w - 2) = false)) ∨
     (p % w + 1 = q % w ∧ (2 ≤ p % w → p % w < 3 + l → cg.testBit (p % w - 2) = false)))) ∨
  (q % w = p % w ∧
    ((q / w + 1 = p / w ∧ (2 ≤ q / w → q / w < 3 + k → rg.testBit (q / w - 2) = false)) ∨
     (p / w + 1 = q / w ∧ (2 ≤ p / w → p / w < 3 + k → rg.testBit (p / w - 2) = false))))

def SeamOk (l k S rg cg : ℕ) : Prop :=
  let N := (6 + k) * (6 + l)
  ∀ q < N, S.testBit q = true → ∃ p < N, S.testBit p = true ∧ SeamAdj l k rg cg q p

open Classical in
noncomputable def skelPairTerm (l k S rg cg m : ℕ) : ℕ :=
  if SeamOk l k S rg cg ∧ bitCard (k + 1) rg * 6 + bitCard (l + 1) cg = m then 1 else 0

noncomputable def skelSlot (l k S m : ℕ) : ℕ :=
  ∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m

private lemma testBit_mkAllowDownOne {h w allM rg : ℕ} (hw : 0 < w) :
    ∀ gk g cut p,
      (mkAllowDownOne h w allM rg gk g cut).testBit p =
        (allM.testBit p ^^ (cut.testBit p ||
          decide (2 + g ≤ p / w ∧ p / w < 2 + g + gk ∧ rg.testBit (p / w - 2) = true))) := by
  intro gk
  induction gk with
  | zero =>
    intro g cut p
    simp only [mkAllowDownOne]
    have hf : decide (2 + g ≤ p / w ∧ p / w < 2 + g + 0 ∧ rg.testBit (p / w - 2) = true) = false :=
      decide_eq_false (by omega)
    rw [hf, Bool.or_false, Nat.testBit_xor]
  | succ gk ih =>
    intro g cut p
    unfold mkAllowDownOne
    rw [shr_and_one_beq_one]
    have hcut1 : (match rg.testBit g with
        | true => cut ||| mkRowMaskGo w (2 + g) w 0 0
        | false => cut).testBit p =
        (cut.testBit p || (rg.testBit g && decide (p / w = 2 + g))) := by
      cases rg.testBit g <;> simp [Nat.testBit_or, testBit_fullRow hw]
    rw [ih (g + 1) _ p, hcut1, Bool.or_assoc]
    congr 2
    by_cases heq : p / w = 2 + g
    · have hsub : p / w - 2 = g := by omega
      have hf1 : decide (2 + (g + 1) ≤ p / w ∧ p / w < 2 + (g + 1) + gk ∧ rg.testBit (p / w - 2) = true) = false :=
        decide_eq_false (by omega)
      rw [decide_eq_true heq, Bool.and_true, hf1, Bool.or_false, hsub]
      cases hrg : rg.testBit g
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_true ⟨by omega, by omega, rfl⟩
    · rw [decide_eq_false heq, Bool.and_false, Bool.false_or]
      exact decide_eq_decide.mpr ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩

lemma testBit_allowDown (l k rg p : ℕ) :
    let h := 6 + k
    let w := 6 + l
    (mkAllowDownOne h w ((1 <<< (h * w)) - 1) rg (k + 1) 0 0).testBit p =
      decide (p < h * w ∧ (2 ≤ p / w → p / w < 3 + k → rg.testBit (p / w - 2) = false)) := by
  intro h w
  have hw : 0 < w := by omega
  rw [testBit_mkAllowDownOne hw, Nat.zero_testBit, Bool.false_or,
    Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < h * w
  · rw [decide_eq_true hp]
    by_cases hcut : 2 ≤ p / w ∧ p / w < 3 + k ∧ rg.testBit (p / w - 2) = true
    · rw [decide_eq_true (show 2 + 0 ≤ p / w ∧ p / w < 2 + 0 + (k + 1) ∧ rg.testBit (p / w - 2) = true from
        ⟨by omega, by omega, hcut.2.2⟩)]
      symm; refine decide_eq_false (fun h => ?_)
      have := h.2 hcut.1 hcut.2.1; rw [hcut.2.2] at this; cases this
    · rw [decide_eq_false (show ¬(2 + 0 ≤ p / w ∧ p / w < 2 + 0 + (k + 1) ∧ rg.testBit (p / w - 2) = true) from
        fun ⟨h1, h2, h3⟩ => hcut ⟨by omega, by omega, h3⟩)]
      symm; refine decide_eq_true ⟨hp, fun h1 h2 => ?_⟩
      cases hrg : rg.testBit (p / w - 2)
      · rfl
      · exact absurd ⟨h1, h2, hrg⟩ hcut
  · have hge_h : h ≤ p / w := by
      by_contra hlt
      have hle : (p / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
      have hdm := Nat.div_add_mod p w
      have hmod := Nat.mod_lt p hw
      rw [add_mul, one_mul] at hle; rw [mul_comm] at hdm; omega
    rw [decide_eq_false hp, decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl

private lemma testBit_mkAllowRightOne {h w notR cg : ℕ} (hw : 0 < w) :
    ∀ gk g cut p, 2 + g + gk ≤ w →
      (mkAllowRightOne h w notR cg gk g cut).testBit p =
        (notR.testBit p && !(cut.testBit p ||
          decide (p < h * w ∧ 2 + g ≤ p % w ∧ p % w < 2 + g + gk ∧ cg.testBit (p % w - 2) = true))) := by
  intro gk
  induction gk with
  | zero =>
    intro g cut p _
    simp only [mkAllowRightOne, testBit_and_xor_and]
    have hf : decide (p < h * w ∧ 2 + g ≤ p % w ∧ p % w < 2 + g + 0 ∧ cg.testBit (p % w - 2) = true) = false :=
      decide_eq_false (by omega)
    rw [hf, Bool.or_false]
  | succ gk ih =>
    intro g cut p hle
    unfold mkAllowRightOne
    rw [shr_and_one_beq_one]
    have h2g : 2 + g < w := by omega
    have hcut1 : (match cg.testBit g with
        | true => cut ||| mkColMaskGo w (2 + g) h 0 0
        | false => cut).testBit p =
        (cut.testBit p || (cg.testBit g && decide (p < h * w ∧ p % w = 2 + g))) := by
      cases cg.testBit g <;> simp [Nat.testBit_or, testBit_fullCol hw h2g]
    rw [ih (g + 1) _ p (by omega), hcut1, Bool.or_assoc]
    congr 3
    by_cases hp : p < h * w
    · by_cases heq : p % w = 2 + g
      · have hsub : p % w - 2 = g := by omega
        have hf1 : decide (p < h * w ∧ 2 + (g + 1) ≤ p % w ∧ p % w < 2 + (g + 1) + gk ∧ cg.testBit (p % w - 2) = true) = false :=
          decide_eq_false (by omega)
        rw [decide_eq_true ⟨hp, heq⟩, Bool.and_true, hf1, Bool.or_false, hsub]
        cases hcg : cg.testBit g
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_true ⟨hp, by omega, by omega, rfl⟩
      · rw [decide_eq_false (show ¬(p < h * w ∧ p % w = 2 + g) from fun h => heq h.2), Bool.and_false, Bool.false_or]
        exact decide_eq_decide.mpr ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, by omega, by omega, h3⟩,
          fun ⟨h0, h1, h2, h3⟩ => ⟨h0, by omega, by omega, h3⟩⟩
    · rw [decide_eq_false (show ¬(p < h * w ∧ p % w = 2 + g) from fun h => hp h.1),
        decide_eq_false (by simp [hp]), decide_eq_false (by simp [hp])]
      simp

lemma testBit_allowRight (l k cg p : ℕ) :
    let h := 6 + k
    let w := 6 + l
    (mkAllowRightOne h w (mkNotRightMask h w h 0) cg (l + 1) 0 0).testBit p =
      decide (p < h * w ∧ p % w < w - 1 ∧
        (2 ≤ p % w → p % w < 3 + l → cg.testBit (p % w - 2) = false)) := by
  intro h w
  have hw : 0 < w := by omega
  rw [testBit_mkAllowRightOne hw _ _ _ _ (by omega), Nat.zero_testBit, Bool.false_or,
    testBit_notRight h w p hw]
  by_cases hnr : p < h * w ∧ p % w < w - 1
  · rw [decide_eq_true hnr, Bool.true_and]
    by_cases hcut : 2 ≤ p % w ∧ p % w < 3 + l ∧ cg.testBit (p % w - 2) = true
    · rw [decide_eq_true (show p < h * w ∧ 2 + 0 ≤ p % w ∧ p % w < 2 + 0 + (l + 1) ∧ cg.testBit (p % w - 2) = true from
        ⟨hnr.1, by omega, by omega, hcut.2.2⟩)]
      symm; refine decide_eq_false (fun h => ?_)
      have := h.2.2 hcut.1 hcut.2.1; rw [hcut.2.2] at this; cases this
    · rw [decide_eq_false (show ¬(p < h * w ∧ 2 + 0 ≤ p % w ∧ p % w < 2 + 0 + (l + 1) ∧ cg.testBit (p % w - 2) = true) from
        fun ⟨_, h1, h2, h3⟩ => hcut ⟨by omega, by omega, h3⟩)]
      symm; refine decide_eq_true ⟨hnr.1, hnr.2, fun h1 h2 => ?_⟩
      cases hcg : cg.testBit (p % w - 2)
      · rfl
      · exact absurd ⟨h1, h2, hcg⟩ hcut
  · rw [decide_eq_false hnr, Bool.false_and]
    symm; exact decide_eq_false (fun h => hnr ⟨h.1, h.2.1⟩)

private lemma mkAllowDownList_eq (h w k allM n : ℕ) (acc : List (Nat × Nat)) :
    mkAllowDownList h w k allM n acc =
      ((List.range n).map fun rg => (pop64 rg, mkAllowDownOne h w allM rg (k + 1) 0 0)) ++ acc := by
  induction n generalizing acc with
  | zero => simp [mkAllowDownList]
  | succ n ih =>
    rw [mkAllowDownList, ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private lemma mkAllowRightList_eq (h w l notR n : ℕ) (acc : List (Nat × Nat)) :
    mkAllowRightList h w l notR n acc =
      ((List.range n).map fun cg => (pop64 cg, mkAllowRightOne h w notR cg (l + 1) 0 0)) ++ acc := by
  induction n generalizing acc with
  | zero => simp [mkAllowRightList]
  | succ n ih =>
    rw [mkAllowRightList, ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private lemma evalAllowD_append (w vpBase needV zc : ℕ) (l1 l2 : List (Nat × Nat)) (acc : ℕ) :
    evalAllowD w vpBase needV zc (l1 ++ l2) acc =
      evalAllowD w vpBase needV zc l2 (evalAllowD w vpBase needV zc l1 acc) := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨zr, ad⟩
    simp only [List.cons_append, evalAllowD]
    cases Nat.beq (needV &&& (needV ^^^ (needV &&& ((vpBase &&& ad) ||| ((vpBase &&& ad) <<< w))))) 0 with
    | false => exact ih acc
    | true =>
      cases acc + (1 <<< (128 * (zr * 6 + zc))) <;> exact ih _

private lemma evalAllowR_append (w chosen vpBase hpBase : ℕ) (allowD l1 l2 : List (Nat × Nat)) (acc : ℕ) :
    evalAllowR w chosen vpBase hpBase allowD (l1 ++ l2) acc =
      evalAllowR w chosen vpBase hpBase allowD l2 (evalAllowR w chosen vpBase hpBase allowD l1 acc) := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨zc, ar⟩
    simp only [List.cons_append, evalAllowR, withNat_eq]
    exact ih _

private lemma evalAllowD_map_range (w vpBase needV zc M : ℕ) (f : ℕ → Nat × Nat) :
    evalAllowD w vpBase needV zc ((List.range M).map f) 0 =
      ∑ rg ∈ range M, evalAllowD w vpBase needV zc [f rg] 0 := by
  induction M with
  | zero => simp [evalAllowD]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalAllowD_append,
      evalAllowD_linear _ _ _ _ [f M], ih, sum_range_succ]

private lemma evalAllowR_map_range (w chosen vpBase hpBase M : ℕ) (allowD : List (Nat × Nat)) (f : ℕ → Nat × Nat) :
    evalAllowR w chosen vpBase hpBase allowD ((List.range M).map f) 0 =
      ∑ cg ∈ range M, evalAllowR w chosen vpBase hpBase allowD [f cg] 0 := by
  induction M with
  | zero => simp [evalAllowR]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalAllowR_append,
      evalAllowR_linear _ _ _ _ _ [f M], ih, sum_range_succ]

private lemma evalLeaf_skel_hleaf (l k S : ℕ) :
    evalLeaf (pureCtx l k false) S 0 =
      evalAllowR (6 + l) S (S &&& (S >>> (6 + l))) (S &&& (S >>> 1))
        ((List.range (2 ^ (k + 1))).map fun rg =>
          (pop64 rg, mkAllowDownOne (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0))
        ((List.range (2 ^ (l + 1))).map fun cg =>
          (pop64 cg, mkAllowRightOne (6 + k) (6 + l) (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0)) 0 := by
  change (withNat (S &&& (S >>> (6 + l))) fun vpBase =>
    withNat (S &&& (S >>> 1)) fun hpBase =>
    evalAllowR (6 + l) S vpBase hpBase
      (mkAllowDownList (6 + k) (6 + l) k ((1 <<< ((6 + k) * (6 + l))) - 1) (1 <<< (k + 1)) [])
      (mkAllowRightList (6 + k) (6 + l) l (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) (1 <<< (l + 1)) []) 0) = _
  rw [withNat_eq, withNat_eq, mkAllowDownList_eq, mkAllowRightList_eq,
    List.append_nil, List.append_nil, Nat.one_shiftLeft (k + 1), Nat.one_shiftLeft (l + 1)]

private lemma evalLeaf_skel_hok {l k S rg cg : ℕ} (hS : S < 2 ^ ((6 + k) * (6 + l))) :
    let ar := mkAllowRightOne (6 + k) (6 + l) (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
    let ad := mkAllowDownOne (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
    let hp := (S &&& (S >>> 1)) &&& ar
    let hasH := hp ||| (hp <<< 1)
    let needV := S &&& (S ^^^ (S &&& hasH))
    let vp := (S &&& (S >>> (6 + l))) &&& ad
    let hasV := vp ||| (vp <<< (6 + l))
    (needV &&& (needV ^^^ (needV &&& hasV)) = 0) ↔ SeamOk l k S rg cg := by
  have hw : 0 < 6 + l := by omega
  set ar := mkAllowRightOne (6 + k) (6 + l) (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
  set ad := mkAllowDownOne (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
  set hp := (S &&& (S >>> 1)) &&& ar
  set hasH := hp ||| (hp <<< 1)
  set needV := S &&& (S ^^^ (S &&& hasH))
  set vp := (S &&& (S >>> (6 + l))) &&& ad
  set hasV := vp ||| (vp <<< (6 + l))
  have har_tb : ∀ u, ar.testBit u = decide (u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
      (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)) :=
    fun u => testBit_allowRight l k cg u
  have had_tb : ∀ u, ad.testBit u = decide (u < (6 + k) * (6 + l) ∧
      (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) :=
    fun u => testBit_allowDown l k rg u
  have hhp_tb : ∀ u, hp.testBit u = decide (u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
      S.testBit u = true ∧ S.testBit (u + 1) = true ∧
      (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)) := by
    intro u
    simp only [hp, Nat.testBit_and, Nat.testBit_shiftRight, har_tb, show 1 + u = u + 1 by omega]
    by_cases h1 : u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
        (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)
    · rw [decide_eq_true h1, Bool.and_true]
      cases hSu : S.testBit u <;> cases hSu1 : S.testBit (u + 1)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_true ⟨h1.1, h1.2.1, rfl, rfl, h1.2.2⟩
    · rw [decide_eq_false h1, Bool.and_false]
      symm; exact decide_eq_false (fun h => h1 ⟨h.1, h.2.1, h.2.2.2.2⟩)
  have hvp_tb : ∀ u, vp.testBit u = decide (u + (6 + l) < (6 + k) * (6 + l) ∧
      S.testBit u = true ∧ S.testBit (u + (6 + l)) = true ∧
      (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) := by
    intro u
    simp only [vp, Nat.testBit_and, Nat.testBit_shiftRight, had_tb, show (6 + l) + u = u + (6 + l) by omega]
    by_cases h1 : u + (6 + l) < (6 + k) * (6 + l)
    · have huN : u < (6 + k) * (6 + l) := by omega
      by_cases h2 : 2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false
      · rw [decide_eq_true (show u < (6 + k) * (6 + l) ∧ (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false) from ⟨huN, h2⟩), Bool.and_true]
        cases hSu : S.testBit u <;> cases hSuw : S.testBit (u + (6 + l))
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_true ⟨h1, rfl, rfl, h2⟩
      · rw [decide_eq_false (show ¬(u < (6 + k) * (6 + l) ∧ (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) from fun h => h2 h.2), Bool.and_false]
        symm; exact decide_eq_false (fun h => h2 h.2.2.2)
    · have hSuw : S.testBit (u + (6 + l)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hSuw, h1]
  change (needV &&& (needV ^^^ (needV &&& hasV)) = 0) ↔ SeamOk l k S rg cg
  rw [and_xor_and_eq_zero_iff]
  have hcoord (u v : ℕ) (hv : v < 6 + l) : (u * (6 + l) + v) / (6 + l) = u ∧ (u * (6 + l) + v) % (6 + l) = v :=
    ⟨by rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hv, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]⟩
  constructor
  · intro hall q hqN hSq
    by_cases hh : hasH.testBit q = true
    · simp only [hasH, Nat.testBit_or, Nat.testBit_shiftLeft, hhp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
      rcases hh with ⟨_, hmod, _, hS1, hcg_ok⟩ | ⟨hge1, _, hmod, hSm1, _, hcg_ok⟩
      · have hdm := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm
        have hq_div : q / (6 + l) < 6 + k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hqN)
        obtain ⟨hd1, hm1⟩ := hcoord (q / (6 + l)) (q % (6 + l) + 1) (by omega)
        have hq1_eq : q + 1 = q / (6 + l) * (6 + l) + (q % (6 + l) + 1) := by omega
        have hle : (q / (6 + l) + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right (6 + l) hq_div
        rw [add_mul, one_mul] at hle
        refine ⟨q + 1, by omega, hS1, Or.inl ⟨by rw [hq1_eq, hd1], Or.inl ⟨by rw [hq1_eq, hm1], hcg_ok⟩⟩⟩
      · set p := q - 1
        have hdm := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm
        obtain ⟨hd1, hm1⟩ := hcoord (p / (6 + l)) (p % (6 + l) + 1) (by omega)
        have hp1_eq : q = p / (6 + l) * (6 + l) + (p % (6 + l) + 1) := by omega
        refine ⟨p, by omega, hSm1, Or.inl ⟨by rw [hp1_eq, hd1], Or.inr ⟨by rw [hp1_eq, hm1], hcg_ok⟩⟩⟩
    · simp only [Bool.not_eq_true] at hh
      have hnv : needV.testBit q = true := by
        rw [show needV = S &&& (S ^^^ (S &&& hasH)) from rfl, testBit_and_xor_and, hSq, hh]; rfl
      have hv := hall q hnv
      simp only [hasV, Nat.testBit_or, Nat.testBit_shiftLeft, hvp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hqwN, _, hSw, hrg_ok⟩ | ⟨hgew, hpwN, hSmw, _, hrg_ok⟩
      · have hdm := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm
        have hqm_lt := Nat.mod_lt q hw
        obtain ⟨hd1, hm1⟩ := hcoord (q / (6 + l) + 1) (q % (6 + l)) hqm_lt
        have hqw_eq : q + (6 + l) = (q / (6 + l) + 1) * (6 + l) + q % (6 + l) := by rw [add_mul, one_mul]; omega
        refine ⟨q + (6 + l), hqwN, hSw, Or.inr ⟨by rw [hqw_eq, hm1], Or.inl ⟨by rw [hqw_eq, hd1], hrg_ok⟩⟩⟩
      · set p := q - (6 + l)
        have hdm := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm
        have hpm_lt := Nat.mod_lt p hw
        obtain ⟨hd1, hm1⟩ := hcoord (p / (6 + l) + 1) (p % (6 + l)) hpm_lt
        have hpw_eq : q = (p / (6 + l) + 1) * (6 + l) + p % (6 + l) := by rw [add_mul, one_mul]; omega
        refine ⟨p, by omega, hSmw, Or.inr ⟨by rw [hpw_eq, hm1], Or.inr ⟨by rw [hpw_eq, hd1], hrg_ok⟩⟩⟩
  · intro hok q hnv
    simp only [needV, testBit_and_xor_and, Bool.and_eq_true, Bool.not_eq_true'] at hnv
    obtain ⟨hSq, hh_f⟩ := hnv
    have hqN : q < (6 + k) * (6 + l) := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
      rw [this] at hSq; cases hSq
    obtain ⟨p, hpN, hSp, hadj⟩ := hok q hqN hSq
    have hdm_q := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm_q
    have hdm_p := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm_p
    have hqm_lt := Nat.mod_lt q hw
    have hpm_lt := Nat.mod_lt p hw
    rcases hadj with ⟨hdr, ⟨hmc, hcg_ok⟩ | ⟨hmc, hcg_ok⟩⟩ | ⟨hmc, ⟨hdr, hrg_ok⟩ | ⟨hdr, hrg_ok⟩⟩
    · exfalso
      have hpq1 : p = q + 1 := by rw [← hdm_p, ← hdr, ← hmc]; omega
      have hhh : hasH.testBit q = true := by
        simp only [hasH, Nat.testBit_or, hhp_tb, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨hqN, by omega, hSq, hpq1 ▸ hSp, hcg_ok⟩
      rw [hhh] at hh_f; cases hh_f
    · exfalso
      have hqp1 : q = p + 1 := by rw [← hdm_q, hdr, ← hmc]; omega
      have hhh : hasH.testBit q = true := by
        simp only [hasH, Nat.testBit_or, Nat.testBit_shiftLeft, hhp_tb,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine Or.inr ⟨by omega, ?_⟩
        have hsub : q - 1 = p := by omega
        rw [hsub]
        exact ⟨hpN, by omega, hSp, hqp1 ▸ hSq, hcg_ok⟩
      rw [hhh] at hh_f; cases hh_f
    · simp only [hasV, Nat.testBit_or, hvp_tb, Bool.or_eq_true, decide_eq_true_eq]
      have hpqw : p = q + (6 + l) := by
        have : (q / (6 + l) + 1) * (6 + l) = q / (6 + l) * (6 + l) + (6 + l) := by rw [add_mul, one_mul]
        rw [← hdm_p, ← hdr, ← hmc]; omega
      exact Or.inl ⟨hpqw ▸ hpN, hSq, hpqw ▸ hSp, hrg_ok⟩
    · simp only [hasV, Nat.testBit_or, Nat.testBit_shiftLeft, hvp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hqpw : q = p + (6 + l) := by
        have : (p / (6 + l) + 1) * (6 + l) = p / (6 + l) * (6 + l) + (6 + l) := by rw [add_mul, one_mul]
        rw [← hdm_q, ← hdr, hmc]; omega
      refine Or.inr ⟨by omega, ?_⟩
      have hsub : q - (6 + l) = p := by omega
      rw [hsub]
      exact ⟨hqpw ▸ hqN, hSp, hqpw ▸ hSq, hrg_ok⟩

open Classical in
private lemma skelPairTerm_packSlots {W M l k S rg cg : ℕ}
    (hs : bitCard (k + 1) rg * 6 + bitCard (l + 1) cg < M) :
    packSlots W M (skelPairTerm l k S rg cg) =
      if SeamOk l k S rg cg then 2 ^ (W * (bitCard (k + 1) rg * 6 + bitCard (l + 1) cg)) else 0 := by
  unfold packSlots
  by_cases hP : SeamOk l k S rg cg
  · rw [if_pos hP]
    have hfn : ∀ m, skelPairTerm l k S rg cg m * 2 ^ (W * m) =
        if bitCard (k + 1) rg * 6 + bitCard (l + 1) cg = m then 2 ^ (W * m) else 0 := by
      intro m; simp [skelPairTerm, hP]
    simp_rw [hfn]
    rw [sum_ite_eq, if_pos (mem_range.mpr hs)]
  · rw [if_neg hP]
    simp [skelPairTerm, hP]

private lemma stepA_pop {n x : ℕ} (hn : n ≤ 64) (hx : x < 2 ^ n) :
    pop64 x = bitCard n x := by
  rw [pop64_eq (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hn)),
    bitCard_eq_of_lt hn hx]

private lemma evalAllowD_singleton (w vpBase needV zc zr ad : ℕ) :
    evalAllowD w vpBase needV zc [(zr, ad)] 0 =
      match Nat.beq (needV &&& (needV ^^^ (needV &&& ((vpBase &&& ad) ||| ((vpBase &&& ad) <<< w))))) 0 with
      | false => 0
      | true => 2 ^ (128 * (zr * 6 + zc)) := by
  unfold evalAllowD
  dsimp only
  cases Nat.beq _ 0 with
  | false => rfl
  | true =>
    dsimp only
    rw [zero_add, Nat.one_shiftLeft]
    generalize 2 ^ (128 * (zr * 6 + zc)) = x
    cases x <;> rfl

open Classical in
private lemma stepB_inner {l k S rg cg : ℕ} (hl : l ≤ 4) (hk : k ≤ 8)
    (hS : S < 2 ^ ((6 + k) * (6 + l))) (hcg : cg < 2 ^ (l + 1)) (hrg : rg < 2 ^ (k + 1)) :
    let ar := mkAllowRightOne (6 + k) (6 + l) (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
    let ad := mkAllowDownOne (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
    let hp := (S &&& (S >>> 1)) &&& ar
    let hasH := hp ||| (hp <<< 1)
    let needV := S &&& (S ^^^ (S &&& hasH))
    evalAllowD (6 + l) (S &&& (S >>> (6 + l))) needV (pop64 cg) [(pop64 rg, ad)] 0 =
      packSlots 128 60 (skelPairTerm l k S rg cg) := by
  intro ar ad hp hasH needV
  have hzc_eq : pop64 cg = bitCard (l + 1) cg := stepA_pop (by omega) hcg
  have hzr_eq : pop64 rg = bitCard (k + 1) rg := stepA_pop (by omega) hrg
  have hslot_lt : bitCard (k + 1) rg * 6 + bitCard (l + 1) cg < 60 := by
    have := bitCard_le (k + 1) rg; have := bitCard_le (l + 1) cg; omega
  have hok_iff := evalLeaf_skel_hok (rg := rg) (cg := cg) hS
  dsimp only at hok_iff
  refine (?_ : _ = if SeamOk l k S rg cg then 2 ^ (128 * (bitCard (k + 1) rg * 6 + bitCard (l + 1) cg)) else 0).trans
    (skelPairTerm_packSlots (W := 128) hslot_lt).symm
  rw [evalAllowD_singleton, hzc_eq, hzr_eq]
  cases hbeq : Nat.beq _ 0 with
  | false =>
    have hnot : ¬SeamOk l k S rg cg :=
      fun h => Nat.ne_of_beq_eq_false hbeq (hok_iff.mpr h)
    rw [if_neg hnot]
  | true =>
    have hok : SeamOk l k S rg cg := hok_iff.mp (Nat.eq_of_beq_eq_true hbeq)
    rw [if_pos hok]

lemma evalLeaf_skel {l k S : ℕ} (hl : l ≤ 4) (hk : k ≤ 8) (hS : S < 2 ^ ((6 + k) * (6 + l))) :
    evalLeaf (pureCtx l k false) S 0 = packSlots 128 60 (skelSlot l k S) := by
  have h1 := (evalLeaf_skel_hleaf l k S).trans (evalAllowR_map_range _ _ _ _ _ _ _)
  have hsingle : ∀ cg ∈ range (2 ^ (l + 1)),
      evalAllowR (6 + l) S (S &&& (S >>> (6 + l))) (S &&& (S >>> 1))
        ((List.range (2 ^ (k + 1))).map fun rg =>
          (pop64 rg, mkAllowDownOne (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0))
        [(pop64 cg, mkAllowRightOne (6 + k) (6 + l) (mkNotRightMask (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0)] 0 =
      packSlots 128 60 (fun m => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) := by
    intro cg hcg
    simp only [evalAllowR, withNat_eq]
    refine (evalAllowD_map_range _ _ _ _ _ _).trans ?_
    exact (sum_congr rfl fun rg hrg =>
      stepB_inner hl hk hS (mem_range.mp hcg) (mem_range.mp hrg)).trans (packSlots_sum 128 60 _ _)
  exact h1.trans ((sum_congr rfl hsingle).trans (packSlots_sum 128 60 _ _))

open Classical in
theorem klPacked_extract {l k zr zc : ℕ} (hl : l ≤ 4) (hk : k ≤ 8 - l)
    (hzr : zr ≤ k + 1) (hzc : zc ≤ l + 1) :
    ((klPacked l k >>> (128 * (zr * 6 + zc))) &&& MASK128) =
      ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S (zr * 6 + zc) := by
  have hmask : MASK128 = 2 ^ 128 - 1 := by decide +kernel
  have hkl : k + l ≤ 8 := by omega
  have hN : (6 + k) * (6 + l) ≤ 100 := by nlinarith
  have hk8 : k ≤ 8 := by omega
  have hleaf_eq : ∀ S ∈ ValidSet l k false 0 0,
      evalLeaf (pureCtx l k false) S 0 = packSlots 128 60 (skelSlot l k S) := by
    intro S hS
    simp only [ValidSet, mem_filter, mem_range] at hS
    exact evalLeaf_skel hl hk8 hS.1
  have hsum_eq : klPacked l k =
      packSlots 128 60 (fun m => ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) :=
    (klPacked_eq_sum hN).trans ((sum_congr rfl hleaf_eq).trans (packSlots_sum _ _ _ _))
  have hslot_lt : zr * 6 + zc < 60 := by omega
  have hbd : ∀ m < 60, (∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) < 2 ^ 128 := by
    intro m _
    have hcard_V : (ValidSet l k false 0 0).card ≤ 2 ^ 100 := by
      have hsub : ValidSet l k false 0 0 ⊆ range (2 ^ ((6 + k) * (6 + l))) := filter_subset _ _
      exact (card_le_card hsub).trans (by rw [card_range]; exact Nat.pow_le_pow_right (by omega) hN)
    have hslot_le : ∀ S ∈ ValidSet l k false 0 0, skelSlot l k S m ≤ 2 ^ 10 := by
      intro S _
      unfold skelSlot
      have hin : ∀ cg ∈ range (2 ^ (l + 1)),
          (∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) ≤ 2 ^ (k + 1) := by
        intro cg _
        have h1 : ∀ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m ≤ 1 := by
          intro rg _; unfold skelPairTerm; split_ifs <;> omega
        have h2 := sum_le_card_nsmul (range (2 ^ (k + 1))) (fun rg => skelPairTerm l k S rg cg m) 1 h1
        rw [card_range] at h2; simpa using h2
      have hout := sum_le_card_nsmul (range (2 ^ (l + 1)))
        (fun cg => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) (2 ^ (k + 1)) hin
      rw [card_range] at hout
      have hmul : (range (2 ^ (l + 1))).card • 2 ^ (k + 1) = 2 ^ ((l + 1) + (k + 1)) := by
        rw [card_range]; change 2 ^ (l + 1) * 2 ^ (k + 1) = _; rw [← pow_add]
      have hout' : (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) ≤
          2 ^ ((l + 1) + (k + 1)) := by
        have := sum_le_card_nsmul (range (2 ^ (l + 1)))
          (fun cg => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) (2 ^ (k + 1)) hin
        rwa [hmul] at this
      exact hout'.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m ≤
        (ValidSet l k false 0 0).card * 2 ^ 10 :=
      sum_le_card_nsmul (ValidSet l k false 0 0) (fun S => skelSlot l k S m) (2 ^ 10) hslot_le
    have h2 : (ValidSet l k false 0 0).card * 2 ^ 10 ≤ 2 ^ 100 * 2 ^ 10 :=
      Nat.mul_le_mul_right _ hcard_V
    have h3 : 2 ^ 100 * 2 ^ 10 < 2 ^ 128 := by norm_num
    exact lt_of_le_of_lt (h1.trans h2) h3
  exact (congrArg₂ (fun x y => (x >>> (128 * (zr * 6 + zc))) &&& y) hsum_eq hmask).trans
    (extract_packSlots (W := 128) (M := 60)
      (f := fun m => ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) hbd hslot_lt)

lemma ValidSkel_iff (l k : ℕ) (mode6 : Bool) (S : ℕ) :
    ValidSkel l k mode6 S ↔
      S < 2 ^ ((6 + k) * (6 + l)) ∧
      (∀ wi < 16, bitCard ((6 + k) * (6 + l)) (S &&& winMaskOf l k wi) = 4) ∧
      (∀ q < (6 + k) * (6 + l), S.testBit q = true →
        ∃ p < (6 + k) * (6 + l), GridAdj (6 + l) q p ∧ S.testBit p = true) ∧
      ((∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) ∧
       (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true)) ∧
      (¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit (6 + l) = true) ∧
       ¬(S.testBit ((6 + l) - 1) = false ∧ S.testBit ((6 + l) - 2) = true ∧ S.testBit (2 * (6 + l) - 1) = true) ∧
       ¬(S.testBit (((6 + k) - 1) * (6 + l)) = false ∧ S.testBit (((6 + k) - 1) * (6 + l) + 1) = true ∧ S.testBit (((6 + k) - 2) * (6 + l)) = true) ∧
       ¬(S.testBit ((6 + k) * (6 + l) - 1) = false ∧ S.testBit ((6 + k) * (6 + l) - 2) = true ∧ S.testBit (((6 + k) - 1) * (6 + l) - 1) = true)) := by
  unfold ValidSkel
  dsimp only
  refine and_congr_right fun hS => and_congr_right fun _ => ?_
  rw [reqMasks_spec hS, checkCorners_spec]
  refine and_congr_left fun _ => forall₂_congr fun q hq => imp_congr_right fun _ => ?_
  obtain ⟨_, _, htb⟩ := cellEntry_spec (l := l) (k := k) hq
  unfold nbmOf
  constructor
  · intro hne
    by_contra hall; push Not at hall; apply hne
    apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_and, htb p, Nat.zero_testBit]
    by_cases hp : p < (6 + k) * (6 + l) ∧ GridAdj (6 + l) q p
    · rw [decide_eq_true hp, Bool.and_true]
      exact eq_false_of_ne_true (hall p hp.1 hp.2)
    · rw [decide_eq_false hp, Bool.and_false]
  · rintro ⟨p, hp, hadj, hSp⟩ h0
    have : (S &&& (cellEntry l k q).2).testBit p = true := by
      rw [Nat.testBit_and, hSp, htb p, decide_eq_true ⟨hp, hadj⟩]; rfl
    rw [h0] at this; simp at this

open Classical in
theorem count6Fast_eq_card :
    count6Fast =
      ((range (2 ^ 36)).filter fun S =>
        ValidSkel 0 0 true S ∧
        (∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false)).card := by
  rw [count6Fast_eq_sum]
  have hleaf : ∀ S ∈ ValidSet 0 0 true 0 0,
      evalLeaf (pureCtx 0 0 true) S 0 =
        if ∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false then 1 else 0 := by
    intro S hS
    simp only [ValidSet, mem_filter, mem_range] at hS
    exact evalLeaf_mode6 hS.1
  have hf_eq : ((range (2 ^ 36)).filter fun S =>
        ValidSkel 0 0 true S ∧
        (∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false)) =
      ((ValidSet 0 0 true 0 0).filter fun S =>
        ∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false) := by
    ext S
    simp only [ValidSet, mem_filter, Nat.and_zero, and_true, and_assoc]
  rw [sum_congr rfl hleaf, hf_eq, card_eq_sum_ones, sum_filter]



/-! ### Expansion formulas and rectangular grid mask bijections -/

def waysExpand (m k z : Nat) : Nat :=
  match Nat.blt m k with
  | true => 0
  | false =>
    let rem := m - k
    match z with
    | 0 => match Nat.beq rem 0 with | true => 1 | false => 0
    | zp + 1 =>
      match Nat.blt rem (zp + 1) with
      | true => 0
      | false => binom (rem - 1) zp

def sumZc (m l wr zr packed : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | cnt + 1, zc, acc =>
    let wc := waysExpand m l zc
    let term := ((packed >>> (128 * (zr * 6 + zc))) &&& MASK128) * wr * wc
    sumZc m l wr zr packed cnt (zc + 1) (acc + term)

def sumZr (m l k packed : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | cnt + 1, zr, acc =>
    let wr := waysExpand m k zr
    let sub := sumZc m l wr zr packed (l + 2) 0 0
    sumZr m l k packed cnt (zr + 1) (acc + sub)

def expandKL (m l k packed : Nat) : Nat :=
  let mult := match Nat.beq l k with | true => 1 | false => 2
  mult * sumZr m l k packed (k + 2) 0 0

def fastCount (n : Nat) : Nat :=
  if n = 6 then count6Fast
  else expandKL (n - 6) 0 0 (klPacked 0 0) + expandKL (n - 6) 0 1 (klPacked 0 1) + expandKL (n - 6) 0 2 (klPacked 0 2) + expandKL (n - 6) 0 3 (klPacked 0 3) + expandKL (n - 6) 0 4 (klPacked 0 4) + expandKL (n - 6) 0 5 (klPacked 0 5) + expandKL (n - 6) 0 6 (klPacked 0 6) + expandKL (n - 6) 0 7 (klPacked 0 7) + expandKL (n - 6) 0 8 (klPacked 0 8) + expandKL (n - 6) 1 1 (klPacked 1 1) + expandKL (n - 6) 1 2 (klPacked 1 2) + expandKL (n - 6) 1 3 (klPacked 1 3) + expandKL (n - 6) 1 4 (klPacked 1 4) + expandKL (n - 6) 1 5 (klPacked 1 5) + expandKL (n - 6) 1 6 (klPacked 1 6) + expandKL (n - 6) 1 7 (klPacked 1 7) + expandKL (n - 6) 2 2 (klPacked 2 2) + expandKL (n - 6) 2 3 (klPacked 2 3) + expandKL (n - 6) 2 4 (klPacked 2 4) + expandKL (n - 6) 2 5 (klPacked 2 5) + expandKL (n - 6) 2 6 (klPacked 2 6) + expandKL (n - 6) 3 3 (klPacked 3 3) + expandKL (n - 6) 3 4 (klPacked 3 4) + expandKL (n - 6) 3 5 (klPacked 3 5) + expandKL (n - 6) 4 4 (klPacked 4 4)

lemma waysExpand_of_lt {m k z : ℕ} (h : m < k) : waysExpand m k z = 0 := by
  unfold waysExpand; rw [Nat.blt_eq.mpr h]

lemma waysExpand_eq_formula {m k z : ℕ} (h : k ≤ m) :
    waysExpand m k z = waysFormula (m - k) z := by
  unfold waysExpand waysFormula
  rw [nat_blt_eq, decide_eq_false (by omega)]
  dsimp only
  cases z with
  | zero =>
    dsimp only
    cases hbeq : Nat.beq (m - k) 0 with
    | true => rw [if_pos (Nat.eq_of_beq_eq_true hbeq)]
    | false => rw [if_neg (Nat.ne_of_beq_eq_false hbeq)]
  | succ zp =>
    dsimp only
    rw [nat_blt_eq]
    by_cases hlt : m - k < zp + 1
    · rw [decide_eq_true hlt, if_pos hlt]
    · rw [decide_eq_false hlt, if_neg hlt]

private lemma sumZc_eq (m l wr zr packed : ℕ) :
    ∀ cnt zc0 acc,
      sumZc m l wr zr packed cnt zc0 acc =
        acc + ∑ t ∈ range cnt,
          ((packed >>> (128 * (zr * 6 + (zc0 + t)))) &&& MASK128) * wr * waysExpand m l (zc0 + t) := by
  intro cnt
  induction cnt with
  | zero => simp [sumZc]
  | succ cnt ih =>
    intro zc0 acc
    rw [sumZc, ih, sum_range_succ', add_zero]
    have hs : (∑ t ∈ range cnt,
        ((packed >>> (128 * (zr * 6 + (zc0 + 1 + t)))) &&& MASK128) * wr * waysExpand m l (zc0 + 1 + t)) =
      ∑ t ∈ range cnt,
        ((packed >>> (128 * (zr * 6 + (zc0 + (t + 1))))) &&& MASK128) * wr * waysExpand m l (zc0 + (t + 1)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [show zc0 + 1 + t = zc0 + (t + 1) by omega]
    rw [hs]; omega

lemma sumZr_eq (m l k packed : ℕ) :
    sumZr m l k packed (k + 2) 0 0 =
      ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * (zr * 6 + zc))) &&& MASK128) * waysExpand m k zr * waysExpand m l zc := by
  suffices h : ∀ cnt zr0 acc,
      sumZr m l k packed cnt zr0 acc =
        acc + ∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
          ((packed >>> (128 * ((zr0 + r) * 6 + zc))) &&& MASK128) *
            waysExpand m k (zr0 + r) * waysExpand m l zc by
    simpa using h (k + 2) 0 0
  intro cnt
  induction cnt with
  | zero => simp [sumZr]
  | succ cnt ih =>
    intro zr0 acc
    rw [sumZr, ih, sumZc_eq, zero_add]
    have hs : (∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * ((zr0 + 1 + r) * 6 + zc))) &&& MASK128) *
          waysExpand m k (zr0 + 1 + r) * waysExpand m l zc) =
      ∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * ((zr0 + (r + 1)) * 6 + zc))) &&& MASK128) *
          waysExpand m k (zr0 + (r + 1)) * waysExpand m l zc := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun zc _ => ?_
      rw [show zr0 + 1 + r = zr0 + (r + 1) by omega]
    have h0 : (∑ t ∈ range (l + 2),
        ((packed >>> (128 * (zr0 * 6 + (0 + t)))) &&& MASK128) * waysExpand m k zr0 * waysExpand m l (0 + t)) =
      ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * (zr0 * 6 + zc))) &&& MASK128) * waysExpand m k zr0 * waysExpand m l zc := by
      simp
    rw [hs, h0, sum_range_succ' (fun r => ∑ zc ∈ range (l + 2),
      ((packed >>> (128 * ((zr0 + r) * 6 + zc))) &&& MASK128) * waysExpand m k (zr0 + r) * waysExpand m l zc), add_zero]
    omega

def decPt {h w : ℕ} (hw : 0 < w) (q : ℕ) (hq : q < h * w) : Fin h × Fin w :=
  (⟨q / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)⟩, ⟨q % w, Nat.mod_lt q hw⟩)

lemma enc_lt {h w : ℕ} (p : Fin h × Fin w) : p.1.val * w + p.2.val < h * w := by
  have hle : (p.1.val + 1) * w ≤ h * w := Nat.mul_le_mul_right w p.1.isLt
  have hp2 := p.2.isLt
  rw [add_mul, one_mul] at hle; omega

lemma decPt_enc {h w : ℕ} (hw : 0 < w) (p : Fin h × Fin w) :
    decPt hw (p.1.val * w + p.2.val) (enc_lt p) = p := by
  ext <;> simp only [decPt]
  · rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt p.2.isLt, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

lemma enc_decPt {h w : ℕ} (hw : 0 < w) {q : ℕ} (hq : q < h * w) :
    (decPt hw q hq).1.val * w + (decPt hw q hq).2.val = q := by
  simp only [decPt]
  have := Nat.div_add_mod q w; rw [mul_comm] at this; exact this

def setOfMask (h w S : ℕ) : Finset (Fin h × Fin w) :=
  univ.filter fun p => S.testBit (p.1.val * w + p.2.val) = true

open Classical in
noncomputable def maskOfSet {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) : ℕ :=
  packSlots 1 (h * w) (fun q => if hq : q < h * w then if decPt hw q hq ∈ s then 1 else 0 else 0)

lemma maskOfSet_lt {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) :
    maskOfSet hw s < 2 ^ (h * w) := by
  have h := packSlots_lt (W := 1) (M := h * w)
    (f := fun q => by classical exact if hq : q < h * w then if decPt hw q hq ∈ s then 1 else 0 else 0)
    (fun q _ => by split_ifs <;> omega)
  rwa [one_mul] at h

lemma testBit_maskOfSet {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w))
    {q : ℕ} (hq : q < h * w) :
    (maskOfSet hw s).testBit q = decide (decPt hw q hq ∈ s) := by
  classical
  have hex := extract_packSlots (W := 1) (M := h * w)
    (f := fun u => if hu : u < h * w then if decPt hw u hu ∈ s then 1 else 0 else 0)
    (fun u _ => by split_ifs <;> omega) hq
  change ((maskOfSet hw s >>> (1 * q)) &&& (2 ^ 1 - 1)) = _ at hex
  rw [one_mul, show 2 ^ 1 - 1 = 1 from rfl, dif_pos hq] at hex
  rw [← shr_and_one_beq_one, hex]
  by_cases hm : decPt hw q hq ∈ s
  · rw [if_pos hm, decide_eq_true hm]; rfl
  · rw [if_neg hm, decide_eq_false hm]; rfl

lemma setOfMask_maskOfSet {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) :
    setOfMask h w (maskOfSet hw s) = s := by
  ext p
  simp only [setOfMask, mem_filter, mem_univ, true_and]
  rw [testBit_maskOfSet hw s (enc_lt p), decPt_enc, decide_eq_true_iff]

lemma maskOfSet_setOfMask {h w : ℕ} (hw : 0 < w) {S : ℕ} (hS : S < 2 ^ (h * w)) :
    maskOfSet hw (setOfMask h w S) = S := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : q < h * w
  · rw [testBit_maskOfSet hw _ hq]
    simp only [setOfMask, mem_filter, mem_univ, true_and, enc_decPt hw hq]
    cases S.testBit q <;> rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskOfSet_lt hw _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq)))]

lemma winCard_setOfMask {l k wi S : ℕ} (hwi : wi < 16) :
    bitCard ((6 + k) * (6 + l)) (S &&& winMaskOf l k wi) =
      ((univ.filter fun p : Fin (6 + k) × Fin (6 + l) => inSkelWin k l wi p.1.val p.2.val) ∩
        setOfMask (6 + k) (6 + l) S).card := by
  have hw : 0 < 6 + l := by omega
  unfold bitCard
  refine card_bij (fun q hq => decPt hw q (mem_range.mp (mem_filter.mp hq).1)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_range, Nat.testBit_and, testBit_winMaskOf hwi,
      Bool.and_eq_true, decide_eq_true_eq] at hq
    simp only [mem_inter, mem_filter, mem_univ, true_and, setOfMask, enc_decPt hw hq.1]
    exact ⟨hq.2.2.2, hq.2.1⟩
  · intro q1 hq1 q2 hq2 heq
    have h1 := enc_decPt hw (mem_range.mp (mem_filter.mp hq1).1)
    have h2 := enc_decPt hw (mem_range.mp (mem_filter.mp hq2).1)
    rw [heq] at h1; omega
  · intro p hp
    simp only [mem_inter, mem_filter, mem_univ, true_and, setOfMask] at hp
    refine ⟨p.1.val * (6 + l) + p.2.val, ?_, decPt_enc hw p⟩
    have hlt := enc_lt p
    have hd_eq := decPt_enc hw p
    have hdiv : (p.1.val * (6 + l) + p.2.val) / (6 + l) = p.1.val :=
      congrArg (fun x => x.1.val) hd_eq
    have hmod : (p.1.val * (6 + l) + p.2.val) % (6 + l) = p.2.val :=
      congrArg (fun x => x.2.val) hd_eq
    simp only [mem_filter, mem_range, Nat.testBit_and, testBit_winMaskOf hwi,
      Bool.and_eq_true, decide_eq_true_eq, hdiv, hmod]
    exact ⟨hlt, hp.2, hlt, hp.1⟩

lemma adj_iff_gridAdj6 (p p' : Pt 6) :
    Adj p p' ↔ GridAdj 6 (p.1.val * 6 + p.2.val) (p'.1.val * 6 + p'.2.val) := by
  have hw : 0 < 6 := by omega
  have hd1 : (p.1.val * 6 + p.2.val) / 6 = p.1.val := congrArg (fun x => x.1.val) (decPt_enc hw p)
  have hm1 : (p.1.val * 6 + p.2.val) % 6 = p.2.val := congrArg (fun x => x.2.val) (decPt_enc hw p)
  have hd2 : (p'.1.val * 6 + p'.2.val) / 6 = p'.1.val := congrArg (fun x => x.1.val) (decPt_enc hw p')
  have hm2 : (p'.1.val * 6 + p'.2.val) % 6 = p'.2.val := congrArg (fun x => x.2.val) (decPt_enc hw p')
  unfold Adj GridAdj
  rw [hd1, hm1, hd2, hm2, Fin.ext_iff, Fin.ext_iff]

/-! ### Case `n = 6` -/

open Classical in
lemma natCard_subtype_eq_filter {α : Type*} [Fintype α] (P : α → Prop) :
    Nat.card { x : α // P x } = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma validH2_six_iff_mask {S : ℕ} (hS : S < 2 ^ 36) :
    ValidH2 6 (setOfMask 6 6 S) ↔
      ValidSkel 0 0 true S ∧
      (∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false) := by
  have hw : 0 < 6 := by omega
  rw [validH2_iff_validFull (by omega), ValidSkel_iff]
  constructor
  · rintro ⟨hwin, hgood⟩
    have hwin16 : ∀ wi < 16, bitCard 36 (S &&& winMaskOf 0 0 wi) = 4 := by
      intro wi hwi
      change bitCard ((6 + 0) * (6 + 0)) (S &&& winMaskOf 0 0 wi) = 4
      rw [winCard_setOfMask hwi]
      have hrt := hwin (wi / 4) (by omega) (wi % 4) (by omega)
      convert hrt using 2
      simp only [winSet, inSkelWin]
    have h1 : ∀ q < 36, S.testBit q = true → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = true := by
      intro q hq hSq
      let pt := decPt (h := 6) hw q hq
      have hmem : pt ∈ setOfMask 6 6 S := by
        simp [setOfMask, pt, enc_decPt (h := 6) hw hq, hSq]
      obtain ⟨pt', hadj, hiff⟩ := hgood pt
      have hmem' : pt' ∈ setOfMask 6 6 S := hiff.mpr hmem
      simp only [setOfMask, mem_filter, mem_univ, true_and] at hmem'
      refine ⟨pt'.1.val * 6 + pt'.2.val, enc_lt pt', ?_, hmem'⟩
      have hadj' := (adj_iff_gridAdj6 pt pt').mp hadj
      rwa [enc_decPt (h := 6) hw hq] at hadj'
    have h0 : ∀ q < 36, S.testBit q = false → ∃ p < 36, GridAdj 6 q p ∧ S.testBit p = false := by
      intro q hq hSq
      let pt := decPt (h := 6) hw q hq
      have hnmem : pt ∉ setOfMask 6 6 S := by
        simp [setOfMask, pt, enc_decPt (h := 6) hw hq, hSq]
      obtain ⟨pt', hadj, hiff⟩ := hgood pt
      have hnmem' : pt' ∉ setOfMask 6 6 S := fun hm => hnmem (hiff.mp hm)
      simp only [setOfMask, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hnmem'
      refine ⟨pt'.1.val * 6 + pt'.2.val, enc_lt pt', ?_, hnmem'⟩
      have hadj' := (adj_iff_gridAdj6 pt pt').mp hadj
      rwa [enc_decPt (h := 6) hw hq] at hadj'
    have hcor : ¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit 6 = true) ∧
        ¬(S.testBit 5 = false ∧ S.testBit 4 = true ∧ S.testBit 11 = true) ∧
        ¬(S.testBit 30 = false ∧ S.testBit 31 = true ∧ S.testBit 24 = true) ∧
        ¬(S.testBit 35 = false ∧ S.testBit 34 = true ∧ S.testBit 29 = true) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 0 (by omega) hc0
        have hp_cases : p = 1 ∨ p = 6 := by unfold GridAdj at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 5 (by omega) hc0
        have hp_cases : p = 4 ∨ p = 11 := by unfold GridAdj at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 30 (by omega) hc0
        have hp_cases : p = 31 ∨ p = 24 := by unfold GridAdj at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 35 (by omega) hc0
        have hp_cases : p = 34 ∨ p = 29 := by unfold GridAdj at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
    exact ⟨⟨hS, hwin16, h1, ⟨fun i h1 h2 => by omega, fun j h1 h2 => by omega⟩, hcor⟩, h0⟩
  · rintro ⟨⟨_, hwin16, h1, _, _⟩, h0⟩
    refine ⟨fun r hr t ht => ?_, fun pt => ?_⟩
    · have hwi : r * 4 + t < 16 := by omega
      have hcard := hwin16 (r * 4 + t) hwi
      change bitCard ((6 + 0) * (6 + 0)) (S &&& winMaskOf 0 0 (r * 4 + t)) = 4 at hcard
      rw [winCard_setOfMask hwi] at hcard
      have hdr : (r * 4 + t) / 4 = r := by omega
      have hdt : (r * 4 + t) % 4 = t := by omega
      convert hcard using 2
      simp only [winSet, inSkelWin, hdr, hdt]
    · by_cases hmem : pt ∈ setOfMask 6 6 S
      · have hSq : S.testBit (pt.1.val * 6 + pt.2.val) = true := by
          simpa [setOfMask] using hmem
        obtain ⟨p, hp, hadj, hSp⟩ := h1 _ (enc_lt pt) hSq
        refine ⟨decPt (h := 6) hw p hp, ?_, iff_of_true ?_ hmem⟩
        · rw [adj_iff_gridAdj6, enc_decPt (h := 6) hw hp]; exact hadj
        · simp [setOfMask, enc_decPt (h := 6) hw hp, hSp]
      · have hSq : S.testBit (pt.1.val * 6 + pt.2.val) = false := by
          simpa [setOfMask] using hmem
        obtain ⟨p, hp, hadj, hSp⟩ := h0 _ (enc_lt pt) hSq
        refine ⟨decPt (h := 6) hw p hp, ?_, iff_of_false ?_ hmem⟩
        · rw [adj_iff_gridAdj6, enc_decPt (h := 6) hw hp]; exact hadj
        · simp [setOfMask, enc_decPt (h := 6) hw hp, hSp]

open Classical in
theorem card_validH2_six : Nat.card { s : Finset (Pt 6) // ValidH2 6 s } = count6Fast := by
  rw [natCard_subtype_eq_filter, count6Fast_eq_card]
  have hw : 0 < 6 := by omega
  refine card_bij (fun s _ => maskOfSet hw s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have hlt : maskOfSet hw s < 2 ^ 36 := maskOfSet_lt hw s
    rw [← setOfMask_maskOfSet hw s, validH2_six_iff_mask hlt] at hs
    simp only [mem_filter, mem_range]; exact ⟨hlt, hs⟩
  · intro s1 _ s2 _ heq
    have := congrArg (setOfMask 6 6) heq
    rwa [setOfMask_maskOfSet, setOfMask_maskOfSet] at this
  · intro S hS
    simp only [mem_filter, mem_range] at hS
    refine ⟨setOfMask 6 6 S, ?_, maskOfSet_setOfMask hw hS.1⟩
    rw [mem_filter]
    exact ⟨mem_univ _, (validH2_six_iff_mask hS.1).mpr hS.2⟩

/-! ### Case `7 ≤ n ≤ 16`: Partitioning by `(l, k)` and transpose symmetry -/

open Classical in
noncomputable def countKL (n l k : ℕ) : ℕ :=
  (univ.filter fun s : Finset (Pt n) =>
    ValidOnesCorners n s ∧ (midCols n s).card = l ∧ (midRows n s).card = k).card

private lemma mapBoard_swap_involutive {n : ℕ} (s : Finset (Pt n)) :
    mapBoard (swapEquiv n) (mapBoard (swapEquiv n) s) = s := by
  ext p; simp [mapBoard, swapEquiv, swapPt]

private lemma midRows_swap {n : ℕ} (s : Finset (Pt n)) :
    midRows n (mapBoard (swapEquiv n) s) = midCols n s := by
  ext u
  simp only [midRows, midCols, mapBoard, swapEquiv, mem_filter, mem_univ, true_and,
    mem_map_equiv, Equiv.coe_fn_symm_mk, swapPt]

private lemma midCols_swap {n : ℕ} (s : Finset (Pt n)) :
    midCols n (mapBoard (swapEquiv n) s) = midRows n s := by
  ext v
  simp only [midRows, midCols, mapBoard, swapEquiv, mem_filter, mem_univ, true_and,
    mem_map_equiv, Equiv.coe_fn_symm_mk, swapPt]

lemma countKL_symm (n l k : ℕ) : countKL n k l = countKL n l k := by
  classical
  unfold countKL
  refine card_bij (fun s _ => mapBoard (swapEquiv n) s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨validOnesCorners_swap hs.1, by rw [midCols_swap, hs.2.2], by rw [midRows_swap, hs.2.1]⟩
  · intro s1 _ s2 _ heq
    have := congrArg (mapBoard (swapEquiv n)) heq
    rwa [mapBoard_swap_involutive, mapBoard_swap_involutive] at this
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨mapBoard (swapEquiv n) s, ?_, mapBoard_swap_involutive s⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨validOnesCorners_swap hs.1, by rw [midCols_swap, hs.2.2], by rw [midRows_swap, hs.2.1]⟩

lemma validOnesCorners_sum_triangle {n : ℕ} (hn : 7 ≤ n) :
    (by classical exact (univ.filter (ValidOnesCorners n)).card) =
      ∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.1 + p.2 ≤ 8), countKL n p.1 p.2 := by
  classical
  let tri := (range 9 ×ˢ range 9).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ 8)
  have hpart : univ.filter (ValidOnesCorners n) =
      tri.biUnion (fun p => univ.filter fun s : Finset (Pt n) =>
        ValidOnesCorners n s ∧ (midCols n s).card = p.1 ∧ (midRows n s).card = p.2) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, tri, mem_product, mem_range]
    refine ⟨fun hs => ?_, fun ⟨_, _, hs, _, _⟩ => hs⟩
    have hsum := active_sum_le_eight (by omega) hs.1
    exact ⟨((midCols n s).card, (midRows n s).card),
      ⟨⟨by omega, by omega⟩, by omega⟩, hs, rfl, rfl⟩
  rw [hpart, card_biUnion]
  · rfl
  · intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro s hs1 hs2
    simp only [mem_filter, mem_univ, true_and] at hs1 hs2
    exact hne (Prod.ext (hs1.2.1.symm.trans hs2.2.1) (hs1.2.2.symm.trans hs2.2.2))

private lemma sum_triangle_symm (f : ℕ → ℕ → ℕ) (hf : ∀ l k, f k l = f l k) :
    (∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.1 + p.2 ≤ 8), f p.1 p.2) =
      1 * f 0 0 + 2 * f 0 1 + 2 * f 0 2 + 2 * f 0 3 + 2 * f 0 4 + 2 * f 0 5 + 2 * f 0 6 + 2 * f 0 7 + 2 * f 0 8 +
      1 * f 1 1 + 2 * f 1 2 + 2 * f 1 3 + 2 * f 1 4 + 2 * f 1 5 + 2 * f 1 6 + 2 * f 1 7 +
      1 * f 2 2 + 2 * f 2 3 + 2 * f 2 4 + 2 * f 2 5 + 2 * f 2 6 +
      1 * f 3 3 + 2 * f 3 4 + 2 * f 3 5 +
      1 * f 4 4 := by
  rw [sum_filter, sum_product]
  simp [sum_range_succ]
  have e01 := hf 0 1; have e02 := hf 0 2; have e03 := hf 0 3; have e04 := hf 0 4
  have e05 := hf 0 5; have e06 := hf 0 6; have e07 := hf 0 7; have e08 := hf 0 8
  have e12 := hf 1 2; have e13 := hf 1 3; have e14 := hf 1 4; have e15 := hf 1 5
  have e16 := hf 1 6; have e17 := hf 1 7
  have e23 := hf 2 3; have e24 := hf 2 4; have e25 := hf 2 5; have e26 := hf 2 6
  have e34 := hf 3 4; have e35 := hf 3 5
  omega

/-! ### Order embeddings ↔ subsets `powersetCard k univ` and `gapMask` fibers -/

private lemma orderEmb_eq_of_map_eq {m k : ℕ} (e1 e2 : Fin k ↪o Fin m)
    (heq : univ.map e1.toEmbedding = univ.map e2.toEmbedding) : e1 = e2 := by
  have hle_dir : ∀ (a b : Fin k ↪o Fin m),
      univ.map a.toEmbedding = univ.map b.toEmbedding → ∀ i : Fin k, b i ≤ a i := by
    intro a b hab i
    have hmem : a i ∈ univ.map b.toEmbedding := by rw [← hab]; exact mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, _, hbj⟩ := mem_map.mp hmem
    change b j = a i at hbj
    have hij : i.val ≤ j.val := by
      have hmem_u : ∀ u : Fin (i.val + 1), a ⟨u.val, by omega⟩ ∈ univ.map b.toEmbedding := fun u => by
        rw [← hab]; exact mem_map_of_mem _ (mem_univ _)
      let vOf (u : Fin (i.val + 1)) : Fin k := Classical.choose (mem_map.mp (hmem_u u))
      have hv_eq (u : Fin (i.val + 1)) : b (vOf u) = a ⟨u.val, by omega⟩ :=
        (Classical.choose_spec (mem_map.mp (hmem_u u))).2
      let g : Fin (i.val + 1) → Fin (j.val + 1) := fun u =>
        ⟨(vOf u).val, by
          have hv_le : vOf u ≤ j := b.le_iff_le.mp (by
            rw [hv_eq u, hbj]
            exact a.le_iff_le.mpr (by simp [Fin.le_def]; omega))
          simp only [Fin.le_def] at hv_le; omega⟩
      have hinj : Function.Injective g := by
        intro u1 u2 hg
        have hv12 : vOf u1 = vOf u2 := Fin.ext (by simpa [g] using congrArg Fin.val hg)
        have ha12 : a ⟨u1.val, by omega⟩ = a ⟨u2.val, by omega⟩ := by
          rw [← hv_eq u1, hv12, hv_eq u2]
        have hu12 : (⟨u1.val, by omega⟩ : Fin k) = ⟨u2.val, by omega⟩ := a.injective ha12
        exact Fin.ext (by simpa using congrArg Fin.val hu12)
      have hcard := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin] at hcard; omega
    rw [← hbj]
    exact b.le_iff_le.mpr (Fin.le_def.mpr hij)
  exact DFunLike.ext e1 e2 fun i => le_antisymm (hle_dir e2 e1 heq.symm i) (hle_dir e1 e2 heq i)

private lemma map_orderEmbOfFin_eq {m k : ℕ} (A : Finset (Fin m)) (hA : A.card = k) :
    univ.map (A.orderEmbOfFin hA).toEmbedding = A := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem A hA i
  · rw [card_map, card_univ, Fintype.card_fin, hA]

open Classical in
noncomputable def gapMask (m k : ℕ) (e : Fin k ↪o Fin m) : ℕ :=
  packSlots 1 (k + 1) (fun g => if hg : g < k + 1 then if 0 < seamGap m k e ⟨g, hg⟩ then 1 else 0 else 0)

lemma gapMask_lt (m k : ℕ) (e : Fin k ↪o Fin m) : gapMask m k e < 2 ^ (k + 1) := by
  have h := packSlots_lt (W := 1) (M := k + 1)
    (f := fun g => by classical exact if hg : g < k + 1 then if 0 < seamGap m k e ⟨g, hg⟩ then 1 else 0 else 0)
    (fun g _ => by split_ifs <;> omega)
  rwa [one_mul] at h

lemma testBit_gapMask (m k : ℕ) (e : Fin k ↪o Fin m) (g : Fin (k + 1)) :
    (gapMask m k e).testBit g.val = decide (0 < seamGap m k e g) := by
  classical
  have hex := extract_packSlots (W := 1) (M := k + 1)
    (f := fun u => if hu : u < k + 1 then if 0 < seamGap m k e ⟨u, hu⟩ then 1 else 0 else 0)
    (fun u _ => by split_ifs <;> omega) g.isLt
  change ((gapMask m k e >>> (1 * g.val)) &&& (2 ^ 1 - 1)) = _ at hex
  rw [one_mul, show 2 ^ 1 - 1 = 1 from rfl, dif_pos g.isLt] at hex
  rw [← shr_and_one_beq_one, hex]
  by_cases hp : 0 < seamGap m k e g
  · rw [if_pos hp, decide_eq_true hp]; rfl
  · rw [if_neg hp, decide_eq_false hp]; rfl

lemma bitCard_eq_fin_filter (r x : ℕ) :
    (univ.filter fun i : Fin r => x.testBit i.val = true).card = bitCard r x := by
  unfold bitCard
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩
  · intro i1 _ i2 _ h; exact Fin.ext h
  · intro u hu; simp only [mem_filter, mem_range] at hu
    exact ⟨⟨u, hu.1⟩, mem_filter.mpr ⟨mem_univ _, hu.2⟩, rfl⟩

lemma card_sets_with_gapMask {m k rg : ℕ} (hkm : k ≤ m) (hrg : rg < 2 ^ (k + 1)) :
    (by classical exact ((powersetCard k (univ : Finset (Fin m))).filter fun A =>
      if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False).card) =
    waysExpand m k (bitCard (k + 1) rg) := by
  classical
  let F := (powersetCard k (univ : Finset (Fin m))).filter fun A =>
    if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False
  let V := { g : Fin (k + 1) → ℕ // (∑ i, g i = m - k) ∧ ∀ i, decide (0 < g i) = rg.testBit i.val }
  have hcard_F : F.card = Nat.card { A : Finset (Fin m) // A ∈ F } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hequiv : { A : Finset (Fin m) // A ∈ F } ≃ V :=
    { toFun := fun ⟨A, hAF⟩ => by
        have hmem := mem_filter.mp hAF
        have hA : A.card = k := (mem_powersetCard.mp hmem.1).2
        have hgm : gapMask m k (A.orderEmbOfFin hA) = rg := by simpa [dif_pos hA] using hmem.2
        refine ⟨seamGap m k (A.orderEmbOfFin hA), seamGap_sum _, fun i => ?_⟩
        rw [← testBit_gapMask, hgm]
      invFun := fun ⟨g, hg_sum, hg_pos⟩ => by
        let e := embOfGaps hkm g hg_sum
        let A := univ.map e.toEmbedding
        have hA : A.card = k := by simp [A]
        refine ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩, ?_⟩⟩
        rw [dif_pos hA]
        have he_eq : A.orderEmbOfFin hA = e :=
          orderEmb_eq_of_map_eq _ _ (map_orderEmbOfFin_eq A hA)
        rw [he_eq]
        apply Nat.eq_of_testBit_eq; intro u
        by_cases hu : u < k + 1
        · rw [testBit_gapMask m k e ⟨u, hu⟩, seamGap_embOfGaps hkm g hg_sum]
          exact hg_pos ⟨u, hu⟩
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (gapMask_lt m k e) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hrg (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu)))]
      left_inv := fun ⟨A, hAF⟩ => by
        have hA : A.card = k := (mem_powersetCard.mp (mem_filter.mp hAF).1).2
        ext x; dsimp only
        rw [embOfGaps_seamGap hkm (A.orderEmbOfFin hA), map_orderEmbOfFin_eq A hA]
      right_inv := fun ⟨g, hg_sum, _⟩ => by
        ext i; dsimp only
        let e := embOfGaps hkm g hg_sum
        let A := univ.map e.toEmbedding
        have hA : A.card = k := by simp [A]
        have he_eq : A.orderEmbOfFin hA = e :=
          orderEmb_eq_of_map_eq _ _ (map_orderEmbOfFin_eq A hA)
        change seamGap m k (A.orderEmbOfFin hA) i = g i
        rw [he_eq, seamGap_embOfGaps hkm g hg_sum] }
  change F.card = _
  rw [hcard_F, Nat.card_congr hequiv, posVec_card, waysExpand_eq_formula hkm, bitCard_eq_fin_filter]

/-! ### Lifting skeletons `(S, A_r, A_c)` to `n × n` boards (`7 ≤ n`) -/

def liftBoard {n l k : ℕ} (hn : 6 ≤ n) (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (S : ℕ) : Finset (Pt n) :=
  (setOfMask (6 + k) (6 + l) S).map
    ((liftEmb n k hn er).toEmbedding.prodMap (liftEmb n l hn ec).toEmbedding)

@[simp] private lemma prodMap_liftEmb_apply {n l k : ℕ} (hn : 6 ≤ n)
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (p : Fin (6 + k) × Fin (6 + l)) :
    ((liftEmb n k hn er).toEmbedding.prodMap (liftEmb n l hn ec).toEmbedding) p =
      (liftEmb n k hn er p.1, liftEmb n l hn ec p.2) := rfl

@[simp] private lemma liftEmb_val {n k : ℕ} (hn : 6 ≤ n)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (liftEmb n k hn e x).val = liftVal n k e x.val := rfl

@[simp] private lemma liftEmb_toEmb_val {n k : ℕ} (hn : 6 ≤ n)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (liftEmb n k hn e).toEmbedding x = liftEmb n k hn e x := rfl

private lemma liftVal_in_win {n k r : ℕ} (hn : 7 ≤ n) (hr : r ≤ 3)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (r ≤ liftVal n k e x.val ∧ liftVal n k e x.val < r + (n - 3)) ↔
      (r ≤ x.val ∧ x.val < r + 3 + k) := by
  have hx := x.isLt
  unfold liftVal
  split_ifs with h1 h2
  · omega
  · have := (e ⟨x.val - 3, by omega⟩).isLt; omega
  · omega

private lemma seamAdj_imp_gridAdj {l k rg cg q p : ℕ} (h : SeamAdj l k rg cg q p) :
    GridAdj (6 + l) q p := by
  unfold SeamAdj at h; unfold GridAdj
  rcases h with ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr h2⟩
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr h2⟩

private lemma liftPt_adj_iff {n l k : ℕ} (hn : 6 ≤ n)
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (p1 p2 : Fin (6 + k) × Fin (6 + l)) :
    Adj (liftEmb n k hn er p1.1, liftEmb n l hn ec p1.2)
        (liftEmb n k hn er p2.1, liftEmb n l hn ec p2.2) ↔
      SeamAdj l k (gapMask (n - 6) k er) (gapMask (n - 6) l ec)
        (p1.1.val * (6 + l) + p1.2.val) (p2.1.val * (6 + l) + p2.2.val) := by
  have hw : 0 < 6 + l := by omega
  have hd1 : (p1.1.val * (6 + l) + p1.2.val) / (6 + l) = p1.1.val :=
    congrArg (fun x => x.1.val) (decPt_enc hw p1)
  have hm1 : (p1.1.val * (6 + l) + p1.2.val) % (6 + l) = p1.2.val :=
    congrArg (fun x => x.2.val) (decPt_enc hw p1)
  have hd2 : (p2.1.val * (6 + l) + p2.2.val) / (6 + l) = p2.1.val :=
    congrArg (fun x => x.1.val) (decPt_enc hw p2)
  have hm2 : (p2.1.val * (6 + l) + p2.2.val) % (6 + l) = p2.2.val :=
    congrArg (fun x => x.2.val) (decPt_enc hw p2)
  unfold Adj SeamAdj
  dsimp only [liftEmb, OrderEmbedding.coe_ofStrictMono]
  rw [hd1, hm1, hd2, hm2, (liftCoord_strictMono hn er).injective.eq_iff,
    (liftCoord_strictMono hn ec).injective.eq_iff,
    liftCoord_consec_iff hn ec p1.2 p2.2, liftCoord_consec_iff hn ec p2.2 p1.2,
    liftCoord_consec_iff hn er p1.1 p2.1, liftCoord_consec_iff hn er p2.1 p1.1]
  have hseam {m r : ℕ} (e : Fin r ↪o Fin m) (u : ℕ) :
      (∀ g : Fin (r + 1), u = 2 + g.val → seamGap m r e g = 0) ↔
        (2 ≤ u → u < 3 + r → (gapMask m r e).testBit (u - 2) = false) := by
    constructor
    · intro hg hge hlt
      let g : Fin (r + 1) := ⟨u - 2, by omega⟩
      have h0 := hg g (by simp [g]; omega)
      have htb := testBit_gapMask m r e g
      simpa [g, h0] using htb
    · intro htb g hgu
      have h1 := htb (by omega) (by have := g.isLt; omega)
      have hsub : u - 2 = g.val := by omega
      rw [hsub, testBit_gapMask m r e g] at h1
      simpa using h1
  rw [hseam ec p1.2.val, hseam ec p2.2.val, hseam er p1.1.val, hseam er p2.1.val,
    Fin.ext_iff, Fin.ext_iff]

lemma liftBoard_valid_iff {n l k S : ℕ} (hn : 7 ≤ n) (hS : S < 2 ^ ((6 + k) * (6 + l)))
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6)) :
    (ValidOnesCorners n (liftBoard (by omega) er ec S) ∧
      midRows n (liftBoard (by omega) er ec S) = univ.map er.toEmbedding ∧
      midCols n (liftBoard (by omega) er ec S) = univ.map ec.toEmbedding) ↔
      ValidSkel l k false S ∧ SeamOk l k S (gapMask (n - 6) k er) (gapMask (n - 6) l ec) := by
  have hn6 : 6 ≤ n := by omega
  have hw : 0 < 6 + l := by omega
  let embP : Fin (6 + k) × Fin (6 + l) ↪ Pt n :=
    (liftEmb n k hn6 er).toEmbedding.prodMap (liftEmb n l hn6 ec).toEmbedding
  have hborderR (t : ℕ) (ht : t < 3) :
      liftEmb n k hn6 er ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    ext; simp [liftEmb, liftCoord, liftVal, ht]
  have hborderR_hi (t : ℕ) (ht : t < 3) :
      liftEmb n k hn6 er ⟨3 + k + t, by omega⟩ = ⟨n - 3 + t, by omega⟩ := by
    ext; simp only [liftEmb, OrderEmbedding.coe_ofStrictMono, liftCoord, liftVal]
    rw [dif_neg (by omega), dif_neg (by omega)]; omega
  have hborderC (t : ℕ) (ht : t < 3) :
      liftEmb n l hn6 ec ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    ext; simp [liftEmb, liftCoord, liftVal, ht]
  have hborderC_hi (t : ℕ) (ht : t < 3) :
      liftEmb n l hn6 ec ⟨3 + l + t, by omega⟩ = ⟨n - 3 + t, by omega⟩ := by
    ext; simp only [liftEmb, OrderEmbedding.coe_ofStrictMono, liftCoord, liftVal]
    rw [dif_neg (by omega), dif_neg (by omega)]; omega
  have hmem_border (a : ℕ) (ha : a < 6 + k) (b : ℕ) (hb : b < 6 + l) :
      embP (⟨a, ha⟩, ⟨b, hb⟩) ∈ liftBoard hn6 er ec S ↔ S.testBit (a * (6 + l) + b) = true := by
    simp [liftBoard, embP, setOfMask]
  -- Equivalence of the 5 clauses:
  have hwin_iff : (∀ r ≤ 3, ∀ t ≤ 3, (winSet n r t ∩ liftBoard hn6 er ec S).card = 4) ↔
      (∀ wi < 16, bitCard ((6 + k) * (6 + l)) (S &&& winMaskOf l k wi) = 4) := by
    have hcard_rt (r t : ℕ) (hr : r ≤ 3) (ht : t ≤ 3) :
        (winSet n r t ∩ liftBoard hn6 er ec S).card =
          bitCard ((6 + k) * (6 + l)) (S &&& winMaskOf l k (r * 4 + t)) := by
      have hwi : r * 4 + t < 16 := by omega
      rw [winCard_setOfMask hwi]
      have hmap : winSet n r t ∩ liftBoard hn6 er ec S =
          ((univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              inSkelWin k l (r * 4 + t) p.1.val p.2.val) ∩
            setOfMask (6 + k) (6 + l) S).map embP := by
        ext pt
        simp only [liftBoard, mem_inter, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hpt_w, p0, hp0_S, rfl⟩
          refine ⟨p0, ⟨?_, hp0_S⟩, rfl⟩
          simp only [winSet, mem_filter, mem_univ, true_and, prodMap_liftEmb_apply, liftEmb_val] at hpt_w
          have hrw1 := liftVal_in_win hn hr er p0.1
          have hrw2 := liftVal_in_win hn ht ec p0.2
          have hdr : (r * 4 + t) / 4 = r := by omega
          have hdt : (r * 4 + t) % 4 = t := by omega
          simp only [inSkelWin, hdr, hdt]; omega
        · rintro ⟨p0, ⟨hp0_w, hp0_S⟩, rfl⟩
          refine ⟨?_, p0, hp0_S, rfl⟩
          dsimp only [embP]
          simp only [winSet, mem_filter, mem_univ, true_and, prodMap_liftEmb_apply, liftEmb_val]
          have hrw1 := liftVal_in_win hn hr er p0.1
          have hrw2 := liftVal_in_win hn ht ec p0.2
          have hdr : (r * 4 + t) / 4 = r := by omega
          have hdt : (r * 4 + t) % 4 = t := by omega
          simp only [inSkelWin, hdr, hdt] at hp0_w; omega
      rw [hmap, card_map]
    constructor
    · intro hw16 wi hwi
      have := hcard_rt (wi / 4) (wi % 4) (by omega) (by omega)
      rw [show wi / 4 * 4 + wi % 4 = wi by omega] at this
      exact this.symm.trans (hw16 (wi / 4) (by omega) (wi % 4) (by omega))
    · intro hw16 r hr t ht
      rw [hcard_rt r t hr ht]
      exact hw16 (r * 4 + t) (by omega)
  have hmidR_iff : (midRows n (liftBoard hn6 er ec S) = univ.map er.toEmbedding) ↔
      (∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) := by
    have hsub : midRows n (liftBoard hn6 er ec S) ⊆ univ.map er.toEmbedding := by
      intro u hu
      have hu_lt := u.isLt
      simp only [midRows, mem_filter, mem_univ, true_and] at hu
      obtain ⟨j', hj'⟩ := hu
      obtain ⟨p0, _, hp0_eq⟩ := mem_map.mp hj'
      have h1 : liftVal n k er p0.1.val = 3 + u.val := by
        have := congrArg (fun x => x.1.val) hp0_eq
        simpa [prodMap_liftEmb_apply, liftEmb_val] using this
      have hp01 := p0.1.isLt
      unfold liftVal at h1
      split_ifs at h1 with hlt1 hlt2
      · omega
      · exact mem_map.mpr ⟨⟨p0.1.val - 3, by omega⟩, mem_univ _, Fin.ext (by change (er _).val = u.val; omega)⟩
      · omega
    constructor
    · intro heq i hi1 hi2
      have hmem : er ⟨i - 3, by omega⟩ ∈ midRows n (liftBoard hn6 er ec S) := by
        rw [heq]; exact mem_map_of_mem _ (mem_univ _)
      simp only [midRows, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨j', hj'⟩ := hmem
      obtain ⟨p0, hSp0, hp0_eq⟩ := mem_map.mp hj'
      simp only [setOfMask, mem_filter, mem_univ, true_and] at hSp0
      have h1 : liftEmb n k hn6 er p0.1 = liftEmb n k hn6 er ⟨i, by omega⟩ := by
        ext; rw [liftEmb_val, liftEmb_val]; dsimp only
        have hl1 : liftVal n k er p0.1.val = 3 + (er ⟨i - 3, by omega⟩).val := by
          have := congrArg (fun x => x.1.val) hp0_eq
          simpa [prodMap_liftEmb_apply, liftEmb_val] using this
        rw [hl1]; unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
      have hp01_eq : p0.1.val = i := congrArg Fin.val ((liftEmb n k hn6 er).injective h1)
      exact ⟨p0.2.val, p0.2.isLt, by rwa [← hp01_eq]⟩
    · intro hall
      apply Subset.antisymm hsub
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_map.mp hu
      obtain ⟨j, hj, hSj⟩ := hall (3 + v.val) (by omega) (by omega)
      simp only [midRows, mem_filter, mem_univ, true_and]
      refine ⟨liftEmb n l hn6 ec ⟨j, hj⟩, mem_map.mpr ⟨(⟨3 + v.val, by omega⟩, ⟨j, hj⟩), ?_, ?_⟩⟩
      · simp [setOfMask, hSj]
      · rw [prodMap_liftEmb_apply]
        refine Prod.ext (Fin.ext ?_) rfl
        rw [liftEmb_val]; dsimp only
        unfold liftVal
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun z => 3 + (er z).val) (Fin.ext (by dsimp; omega))
  have hmidC_iff : (midCols n (liftBoard hn6 er ec S) = univ.map ec.toEmbedding) ↔
      (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true) := by
    have hsub : midCols n (liftBoard hn6 er ec S) ⊆ univ.map ec.toEmbedding := by
      intro u hu
      have hu_lt := u.isLt
      simp only [midCols, mem_filter, mem_univ, true_and] at hu
      obtain ⟨i', hi'⟩ := hu
      obtain ⟨p0, _, hp0_eq⟩ := mem_map.mp hi'
      have h1 : liftVal n l ec p0.2.val = 3 + u.val := by
        have := congrArg (fun x => x.2.val) hp0_eq
        simpa [prodMap_liftEmb_apply, liftEmb_val] using this
      have hp02 := p0.2.isLt
      unfold liftVal at h1
      split_ifs at h1 with hlt1 hlt2
      · omega
      · exact mem_map.mpr ⟨⟨p0.2.val - 3, by omega⟩, mem_univ _, Fin.ext (by change (ec _).val = u.val; omega)⟩
      · omega
    constructor
    · intro heq j hj1 hj2
      have hmem : ec ⟨j - 3, by omega⟩ ∈ midCols n (liftBoard hn6 er ec S) := by
        rw [heq]; exact mem_map_of_mem _ (mem_univ _)
      simp only [midCols, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i', hi'⟩ := hmem
      obtain ⟨p0, hSp0, hp0_eq⟩ := mem_map.mp hi'
      simp only [setOfMask, mem_filter, mem_univ, true_and] at hSp0
      have h1 : liftEmb n l hn6 ec p0.2 = liftEmb n l hn6 ec ⟨j, by omega⟩ := by
        ext; rw [liftEmb_val, liftEmb_val]; dsimp only
        have hl1 : liftVal n l ec p0.2.val = 3 + (ec ⟨j - 3, by omega⟩).val := by
          have := congrArg (fun x => x.2.val) hp0_eq
          simpa [prodMap_liftEmb_apply, liftEmb_val] using this
        rw [hl1]; unfold liftVal; rw [dif_neg (by omega), dif_pos (by omega)]
      have hp02_eq : p0.2.val = j := congrArg Fin.val ((liftEmb n l hn6 ec).injective h1)
      exact ⟨p0.1.val, p0.1.isLt, by rwa [← hp02_eq]⟩
    · intro hall
      apply Subset.antisymm hsub
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_map.mp hu
      obtain ⟨i, hi, hSi⟩ := hall (3 + v.val) (by omega) (by omega)
      simp only [midCols, mem_filter, mem_univ, true_and]
      refine ⟨liftEmb n k hn6 er ⟨i, hi⟩, mem_map.mpr ⟨(⟨i, hi⟩, ⟨3 + v.val, by omega⟩), ?_, ?_⟩⟩
      · simp [setOfMask, hSi]
      · rw [prodMap_liftEmb_apply]
        refine Prod.ext rfl (Fin.ext ?_)
        rw [liftEmb_val]; dsimp only
        unfold liftVal
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun z => 3 + (ec z).val) (Fin.ext (by dsimp; omega))
  have h1_iff : (∀ p ∈ liftBoard hn6 er ec S, ∃ q ∈ liftBoard hn6 er ec S, Adj p q) ↔
      SeamOk l k S (gapMask (n - 6) k er) (gapMask (n - 6) l ec) := by
    constructor
    · intro h1 q hq hSq
      let p1 := decPt hw q hq
      have hp1_mem : embP p1 ∈ liftBoard hn6 er ec S :=
        mem_map_of_mem _ (by simp [setOfMask, p1, enc_decPt hw hq, hSq])
      obtain ⟨pt2, hpt2_mem, hadj⟩ := h1 _ hp1_mem
      obtain ⟨p2, hp2_S, rfl⟩ := mem_map.mp hpt2_mem
      simp only [setOfMask, mem_filter, mem_univ, true_and] at hp2_S
      refine ⟨p2.1.val * (6 + l) + p2.2.val, enc_lt p2, hp2_S, ?_⟩
      have hsadj := (liftPt_adj_iff hn6 er ec p1 p2).mp hadj
      rwa [enc_decPt hw hq] at hsadj
    · intro hok pt1 hpt1
      obtain ⟨p1, hp1_S, rfl⟩ := mem_map.mp hpt1
      simp only [setOfMask, mem_filter, mem_univ, true_and] at hp1_S
      obtain ⟨q2, hq2, hSq2, hsadj⟩ := hok _ (enc_lt p1) hp1_S
      let p2 := decPt hw q2 hq2
      refine ⟨embP p2, mem_map_of_mem _ ?_, ?_⟩
      · simp [setOfMask, p2, enc_decPt hw hq2, hSq2]
      · apply (liftPt_adj_iff hn6 er ec p1 p2).mpr
        rwa [enc_decPt hw hq2]
  have hcor_iff : (∀ p : Pt n, IsCorner n p → p ∉ liftBoard hn6 er ec S →
        ∃ q : Pt n, Adj p q ∧ q ∉ liftBoard hn6 er ec S) ↔
      (¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit (6 + l) = true) ∧
       ¬(S.testBit ((6 + l) - 1) = false ∧ S.testBit ((6 + l) - 2) = true ∧ S.testBit (2 * (6 + l) - 1) = true) ∧
       ¬(S.testBit (((6 + k) - 1) * (6 + l)) = false ∧ S.testBit (((6 + k) - 1) * (6 + l) + 1) = true ∧ S.testBit (((6 + k) - 2) * (6 + l)) = true) ∧
       ¬(S.testBit ((6 + k) * (6 + l) - 1) = false ∧ S.testBit ((6 + k) * (6 + l) - 2) = true ∧ S.testBit (((6 + k) - 1) * (6 + l) - 1) = true)) := by
    have hb (a : ℕ) (ha : a < 6 + k) (b : ℕ) (hb : b < 6 + l)
        (a' : ℕ) (ha' : a' < n) (b' : ℕ) (hb' : b' < n)
        (hr_eq : liftEmb n k hn6 er ⟨a, ha⟩ = ⟨a', ha'⟩)
        (hc_eq : liftEmb n l hn6 ec ⟨b, hb⟩ = ⟨b', hb'⟩) :
        ((⟨a', ha'⟩, ⟨b', hb'⟩) : Pt n) ∈ liftBoard hn6 er ec S ↔
          S.testBit (a * (6 + l) + b) = true := by
      have hpt : ((⟨a', ha'⟩, ⟨b', hb'⟩) : Pt n) = embP (⟨a, ha⟩, ⟨b, hb⟩) := by
        ext <;> [exact congrArg Fin.val hr_eq.symm; exact congrArg Fin.val hc_eq.symm]
      rw [hpt]; exact hmem_border a ha b hb
    have c00 := hb 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) (hborderR 0 (by omega)) (hborderC 0 (by omega))
    have c01 := hb 0 (by omega) 1 (by omega) 0 (by omega) 1 (by omega) (hborderR 0 (by omega)) (hborderC 1 (by omega))
    have c10 := hb 1 (by omega) 0 (by omega) 1 (by omega) 0 (by omega) (hborderR 1 (by omega)) (hborderC 0 (by omega))
    have c0w := hb 0 (by omega) (5 + l) (by omega) 0 (by omega) (n - 1) (by omega)
      (hborderR 0 (by omega)) (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have c0w1 := hb 0 (by omega) (4 + l) (by omega) 0 (by omega) (n - 2) (by omega)
      (hborderR 0 (by omega)) (by simpa [show 3 + l + 1 = 4 + l by omega, show n - 3 + 1 = n - 2 by omega] using hborderC_hi 1 (by omega))
    have c1w := hb 1 (by omega) (5 + l) (by omega) 1 (by omega) (n - 1) (by omega)
      (hborderR 1 (by omega)) (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have ch0 := hb (5 + k) (by omega) 0 (by omega) (n - 1) (by omega) 0 (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega)) (hborderC 0 (by omega))
    have ch1 := hb (5 + k) (by omega) 1 (by omega) (n - 1) (by omega) 1 (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega)) (hborderC 1 (by omega))
    have ch10 := hb (4 + k) (by omega) 0 (by omega) (n - 2) (by omega) 0 (by omega)
      (by simpa [show 3 + k + 1 = 4 + k by omega, show n - 3 + 1 = n - 2 by omega] using hborderR_hi 1 (by omega)) (hborderC 0 (by omega))
    have chw := hb (5 + k) (by omega) (5 + l) (by omega) (n - 1) (by omega) (n - 1) (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega))
      (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have chw1 := hb (5 + k) (by omega) (4 + l) (by omega) (n - 1) (by omega) (n - 2) (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega))
      (by simpa [show 3 + l + 1 = 4 + l by omega, show n - 3 + 1 = n - 2 by omega] using hborderC_hi 1 (by omega))
    have ch1w := hb (4 + k) (by omega) (5 + l) (by omega) (n - 2) (by omega) (n - 1) (by omega)
      (by simpa [show 3 + k + 1 = 4 + k by omega, show n - 3 + 1 = n - 2 by omega] using hborderR_hi 1 (by omega))
      (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have idx1 : ((6 + k) - 1) * (6 + l) + ((6 + l) - 1) = (6 + k) * (6 + l) - 1 := by
      have : (6 + k) * (6 + l) = ((5 + k) * (6 + l) + (5 + l)) + 1 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + l) - 1 = 5 + l by omega]; omega
    have idx2 : ((6 + k) - 1) * (6 + l) + ((6 + l) - 2) = (6 + k) * (6 + l) - 2 := by
      have : (6 + k) * (6 + l) = ((5 + k) * (6 + l) + (4 + l)) + 2 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + l) - 2 = 4 + l by omega]; omega
    have idx3 : ((6 + k) - 2) * (6 + l) + ((6 + l) - 1) = ((6 + k) - 1) * (6 + l) - 1 := by
      have : (5 + k) * (6 + l) = ((4 + k) * (6 + l) + (5 + l)) + 1 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + k) - 2 = 4 + k by omega,
        show (6 + l) - 1 = 5 + l by omega]; omega
    simp only [zero_mul, zero_add, one_mul, add_zero,
      show 5 + l = (6 + l) - 1 by omega,
      show 4 + l = (6 + l) - 2 by omega,
      show (6 + l) + ((6 + l) - 1) = 2 * (6 + l) - 1 by omega,
      show 5 + k = (6 + k) - 1 by omega,
      show 4 + k = (6 + k) - 2 by omega,
      idx1, idx2, idx3]
      at c00 c01 c10 c0w c0w1 c1w ch0 ch1 ch10 chw chw1 ch1w
    constructor
    · intro hcor
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨0, by omega⟩, ⟨0, by omega⟩) ⟨Or.inl rfl, Or.inl rfl⟩ (by rw [c00, h0]; simp)
        have hq_cases : q = (⟨0, by omega⟩, ⟨1, by omega⟩) ∨ q = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (c01.mpr h1)
        · exact hqn (c10.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ⟨Or.inl rfl, Or.inr rfl⟩ (by rw [c0w, h0]; simp)
        have hq_cases : q = (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ∨ q = (⟨1, by omega⟩, ⟨n - 1, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (c0w1.mpr h1)
        · exact hqn (c1w.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ⟨Or.inr rfl, Or.inl rfl⟩ (by rw [ch0, h0]; simp)
        have hq_cases : q = (⟨n - 1, by omega⟩, ⟨1, by omega⟩) ∨ q = (⟨n - 2, by omega⟩, ⟨0, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (ch1.mpr h1)
        · exact hqn (ch10.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ⟨Or.inr rfl, Or.inr rfl⟩ (by rw [chw, h0]; simp)
        have hq_cases : q = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) ∨ q = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (chw1.mpr h1)
        · exact hqn (ch1w.mpr h2)
    · rintro ⟨hc0, hc1, hc2, hc3⟩ p hp_cor hpn
      rcases hp_cor with ⟨hr0 | hr1, hc0' | hc1'⟩
      · have hp_eq : p = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hr0) (Fin.ext hc0')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit 0 = false := by simpa [c00] using hpn
        by_cases h1 : S.testBit 1 = true
        · have h2 : S.testBit (6 + l) = false := by
            cases hb2 : S.testBit (6 + l) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc0]
          exact ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), Or.inr ⟨rfl, Or.inl rfl⟩, by rw [c10, h2]; simp⟩
        · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by rw [c01]; simpa using h1⟩
      · have hp_eq : p = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext hr0) (Fin.ext hc1')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit ((6 + l) - 1) = false := by simpa [c0w] using hpn
        by_cases h1 : S.testBit ((6 + l) - 2) = true
        · have h2 : S.testBit (2 * (6 + l) - 1) = false := by
            cases hb2 : S.testBit (2 * (6 + l) - 1) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc1]
          exact ⟨(⟨1, by omega⟩, ⟨n - 1, by omega⟩), Or.inr ⟨rfl, Or.inl rfl⟩, by rw [c1w, h2]; simp⟩
        · exact ⟨(⟨0, by omega⟩, ⟨n - 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [c0w1]; simpa using h1⟩
      · have hp_eq : p = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hr1) (Fin.ext hc0')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit (((6 + k) - 1) * (6 + l)) = false := by simpa [ch0] using hpn
        by_cases h1 : S.testBit (((6 + k) - 1) * (6 + l) + 1) = true
        · have h2 : S.testBit (((6 + k) - 2) * (6 + l)) = false := by
            cases hb2 : S.testBit (((6 + k) - 2) * (6 + l)) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc2]
          exact ⟨(⟨n - 2, by omega⟩, ⟨0, by omega⟩), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [ch10, h2]; simp⟩
        · exact ⟨(⟨n - 1, by omega⟩, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by rw [ch1]; simpa using h1⟩
      · have hp_eq : p = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext hr1) (Fin.ext hc1')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit ((6 + k) * (6 + l) - 1) = false := by simpa [chw] using hpn
        by_cases h1 : S.testBit ((6 + k) * (6 + l) - 2) = true
        · have h2 : S.testBit (((6 + k) - 1) * (6 + l) - 1) = false := by
            cases hb2 : S.testBit (((6 + k) - 1) * (6 + l) - 1) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc3]
          exact ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [ch1w, h2]; simp⟩
        · exact ⟨(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [chw1]; simpa using h1⟩
  rw [ValidOnesCorners, ValidSkel_iff, hwin_iff, h1_iff, hcor_iff, hmidR_iff, hmidC_iff]
  constructor
  · rintro ⟨⟨hw4, hok, hcor⟩, hmR, hmC⟩
    refine ⟨⟨hS, hw4, ?_, ⟨hmR, hmC⟩, hcor⟩, hok⟩
    intro q hq hSq
    obtain ⟨p, hp, hSp, hsadj⟩ := hok q hq hSq
    exact ⟨p, hp, seamAdj_imp_gridAdj hsadj, hSp⟩
  · rintro ⟨⟨_, hw4, _, ⟨hmR, hmC⟩, hcor⟩, hok⟩
    exact ⟨⟨hw4, hok, hcor⟩, hmR, hmC⟩

lemma countKL_eq_sumZr {n l k : ℕ} (hn : 7 ≤ n) (hl : l ≤ 4) (hk : k ≤ 8 - l) :
    countKL n l k = sumZr (n - 6) l k (klPacked l k) (k + 2) 0 0 := by
  classical
  set m := n - 6 with hm_def
  rw [sumZr_eq]
  by_cases hlt_k : m < k
  · have h0_lhs : countKL n l k = 0 := by
      unfold countKL; rw [card_eq_zero, filter_eq_empty_iff]
      intro s _ ⟨_, _, hrk⟩
      have hle : (midRows n s).card ≤ m := by
        simpa [hm_def] using card_le_univ (midRows n s)
      omega
    rw [h0_lhs]; symm; apply sum_eq_zero; intro zr _; apply sum_eq_zero; intro zc _
    rw [waysExpand_of_lt hlt_k, mul_zero, zero_mul]
  · by_cases hlt_l : m < l
    · have h0_lhs : countKL n l k = 0 := by
        unfold countKL; rw [card_eq_zero, filter_eq_empty_iff]
        intro s _ ⟨_, hcl, _⟩
        have hle : (midCols n s).card ≤ m := by
          simpa [hm_def] using card_le_univ (midCols n s)
        omega
      rw [h0_lhs]; symm; apply sum_eq_zero; intro zr _; apply sum_eq_zero; intro zc _
      rw [waysExpand_of_lt hlt_l, mul_zero]
    · have hkm : k ≤ m := not_lt.mp hlt_k
      have hlm : l ≤ m := not_lt.mp hlt_l
      have hn6 : 6 ≤ n := by omega
      have hw : 0 < 6 + l := by omega
      -- Biject valid boards in countKL n l k with valid triples (S, Ar, Ac)
      have hlift_self (s : Finset (Pt n))
          (hAr : (midRows n s).card = k) (hAc : (midCols n s).card = l) :
          liftBoard hn6 ((midRows n s).orderEmbOfFin hAr) ((midCols n s).orderEmbOfFin hAc)
            (maskOfSet hw (univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (liftEmb n k hn6 ((midRows n s).orderEmbOfFin hAr) p.1,
               liftEmb n l hn6 ((midCols n s).orderEmbOfFin hAc) p.2) ∈ s)) = s := by
        let er := (midRows n s).orderEmbOfFin hAr
        let ec := (midCols n s).orderEmbOfFin hAc
        ext pt
        simp only [liftBoard, setOfMask_maskOfSet hw _, mem_map, mem_filter, mem_univ,
          true_and, prodMap_liftEmb_apply]
        refine ⟨fun ⟨p0, hp0, hpeq⟩ => hpeq ▸ hp0, fun hpt => ?_⟩
        have hx : ∃ x : Fin (6 + k), liftEmb n k hn6 er x = pt.1 := by
          have h1 := pt.1.isLt
          by_cases hlo : pt.1.val < 3
          · exact ⟨⟨pt.1.val, by omega⟩, Fin.ext (by simp [liftEmb_val, liftVal, hlo])⟩
          · by_cases hhi : n - 3 ≤ pt.1.val
            · refine ⟨⟨3 + k + (pt.1.val - (n - 3)), by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold liftVal
              rw [dif_neg (by omega), dif_neg (by omega)]; omega
            · have hmid : (⟨pt.1.val - 3, by omega⟩ : Fin m) ∈ midRows n s := by
                simp only [midRows, mem_filter, mem_univ, true_and]
                have hpt_eq : ((⟨3 + (pt.1.val - 3), by omega⟩, pt.2) : Pt n) = pt :=
                  Prod.ext (Fin.ext (by dsimp; omega)) rfl
                exact ⟨pt.2, by rwa [hpt_eq]⟩
              rw [← map_orderEmbOfFin_eq (midRows n s) hAr] at hmid
              obtain ⟨u, _, hu_eq⟩ := mem_map.mp hmid
              refine ⟨⟨3 + u.val, by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold liftVal
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hval : (er u).val = pt.1.val - 3 := congrArg Fin.val hu_eq
              have heq_u : (⟨3 + u.val - 3, by omega⟩ : Fin k) = u := Fin.ext (by dsimp; omega)
              rw [heq_u, hval]; omega
        have hy : ∃ y : Fin (6 + l), liftEmb n l hn6 ec y = pt.2 := by
          have h2 := pt.2.isLt
          by_cases hlo : pt.2.val < 3
          · exact ⟨⟨pt.2.val, by omega⟩, Fin.ext (by simp [liftEmb_val, liftVal, hlo])⟩
          · by_cases hhi : n - 3 ≤ pt.2.val
            · refine ⟨⟨3 + l + (pt.2.val - (n - 3)), by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold liftVal
              rw [dif_neg (by omega), dif_neg (by omega)]; omega
            · have hmid : (⟨pt.2.val - 3, by omega⟩ : Fin m) ∈ midCols n s := by
                simp only [midCols, mem_filter, mem_univ, true_and]
                have hpt_eq : ((pt.1, ⟨3 + (pt.2.val - 3), by omega⟩) : Pt n) = pt :=
                  Prod.ext rfl (Fin.ext (by dsimp; omega))
                exact ⟨pt.1, by rwa [hpt_eq]⟩
              rw [← map_orderEmbOfFin_eq (midCols n s) hAc] at hmid
              obtain ⟨v, _, hv_eq⟩ := mem_map.mp hmid
              refine ⟨⟨3 + v.val, by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold liftVal
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hval : (ec v).val = pt.2.val - 3 := congrArg Fin.val hv_eq
              have heq_v : (⟨3 + v.val - 3, by omega⟩ : Fin l) = v := Fin.ext (by dsimp; omega)
              rw [heq_v, hval]; omega
        obtain ⟨x, hx_eq⟩ := hx; obtain ⟨y, hy_eq⟩ := hy
        exact ⟨(x, y), by rw [hx_eq, hy_eq]; exact hpt, Prod.ext hx_eq hy_eq⟩
      let PR := powersetCard k (univ : Finset (Fin m))
      let PC := powersetCard l (univ : Finset (Fin m))
      let V := ValidSet l k false 0 0
      let Triples := (V ×ˢ (PR ×ˢ PC)).filter fun t =>
        if h : t.2.1.card = k ∧ t.2.2.card = l then
          SeamOk l k t.1
            (gapMask m k (t.2.1.orderEmbOfFin h.1))
            (gapMask m l (t.2.2.orderEmbOfFin h.2))
        else False
      have hbij_triples : countKL n l k = Triples.card := by
        unfold countKL
        refine card_bij
          (fun s hs => by
            let Ar := midRows n s
            let Ac := midCols n s
            have hAr : Ar.card = k := (mem_filter.mp hs).2.2.2
            have hAc : Ac.card = l := (mem_filter.mp hs).2.2.1
            let er := Ar.orderEmbOfFin hAr
            let ec := Ac.orderEmbOfFin hAc
            let s0 := univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (liftEmb n k hn6 er p.1, liftEmb n l hn6 ec p.2) ∈ s
            exact (maskOfSet hw s0, (Ar, Ac)))
          ?_ ?_ ?_
        · intro s hs
          simp only [mem_filter, mem_univ, true_and] at hs
          obtain ⟨hvoc, hAc, hAr⟩ := hs
          let er := (midRows n s).orderEmbOfFin hAr
          let ec := (midCols n s).orderEmbOfFin hAc
          let s0 := univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
            (liftEmb n k hn6 er p.1, liftEmb n l hn6 ec p.2) ∈ s
          have hS_lt := maskOfSet_lt hw s0
          have hlift_eq := hlift_self s hAr hAc
          have hv_iff := (liftBoard_valid_iff hn hS_lt er ec).mp
            ⟨by rwa [hlift_eq],
             by rw [hlift_eq]; exact (map_orderEmbOfFin_eq _ hAr).symm,
             by rw [hlift_eq]; exact (map_orderEmbOfFin_eq _ hAc).symm⟩
          simp only [Triples, V, ValidSet, PR, PC, mem_filter, mem_product, mem_range,
            mem_powersetCard, subset_univ, true_and, Nat.and_zero, and_true]
          rw [dif_pos ⟨hAr, hAc⟩]
          exact ⟨⟨⟨hS_lt, hv_iff.1⟩, hAr, hAc⟩, hv_iff.2⟩
        · intro s1 hs1 s2 hs2 heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hS_eq, hAr_eq, hAc_eq⟩ := heq
          have hAr1 : (midRows n s1).card = k := (mem_filter.mp hs1).2.2.2
          have hAc1 : (midCols n s1).card = l := (mem_filter.mp hs1).2.2.1
          have hAr2 : (midRows n s2).card = k := (mem_filter.mp hs2).2.2.2
          have hAc2 : (midCols n s2).card = l := (mem_filter.mp hs2).2.2.1
          have her_eq : (midRows n s1).orderEmbOfFin hAr1 = (midRows n s2).orderEmbOfFin hAr2 := by
            apply orderEmb_eq_of_map_eq
            rw [map_orderEmbOfFin_eq, map_orderEmbOfFin_eq, hAr_eq]
          have hec_eq : (midCols n s1).orderEmbOfFin hAc1 = (midCols n s2).orderEmbOfFin hAc2 := by
            apply orderEmb_eq_of_map_eq
            rw [map_orderEmbOfFin_eq, map_orderEmbOfFin_eq, hAc_eq]
          rw [← hlift_self s1 hAr1 hAc1, ← hlift_self s2 hAr2 hAc2, hS_eq, her_eq, hec_eq]
        · intro ⟨S, Ar, Ac⟩ ht
          simp only [Triples, V, ValidSet, PR, PC, mem_filter, mem_product, mem_range,
            mem_powersetCard] at ht
          obtain ⟨⟨⟨hS_lt, hvS, _⟩, ⟨_, hAr⟩, ⟨_, hAc⟩⟩, hok⟩ := ht
          rw [dif_pos ⟨hAr, hAc⟩] at hok
          let er := Ar.orderEmbOfFin hAr
          let ec := Ac.orderEmbOfFin hAc
          let s := liftBoard hn6 er ec S
          obtain ⟨hvoc, hmR, hmC⟩ := (liftBoard_valid_iff hn hS_lt er ec).mpr ⟨hvS, hok⟩
          rw [map_orderEmbOfFin_eq Ar hAr] at hmR
          rw [map_orderEmbOfFin_eq Ac hAc] at hmC
          have hs_mem : s ∈ univ.filter fun s => ValidOnesCorners n s ∧ (midCols n s).card = l ∧ (midRows n s).card = k :=
            mem_filter.mpr ⟨mem_univ _, hvoc, by rw [hmC, hAc], by rw [hmR, hAr]⟩
          refine ⟨s, hs_mem, ?_⟩
          have her' : (midRows n s).orderEmbOfFin (by rw [hmR]; exact hAr) = er :=
            orderEmb_eq_of_map_eq _ _ (by rw [map_orderEmbOfFin_eq, map_orderEmbOfFin_eq, hmR])
          have hec' : (midCols n s).orderEmbOfFin (by rw [hmC]; exact hAc) = ec :=
            orderEmb_eq_of_map_eq _ _ (by rw [map_orderEmbOfFin_eq, map_orderEmbOfFin_eq, hmC])
          have hs0 : (univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (liftEmb n k hn6 ((midRows n s).orderEmbOfFin (by rw [hmR]; exact hAr)) p.1,
               liftEmb n l hn6 ((midCols n s).orderEmbOfFin (by rw [hmC]; exact hAc)) p.2) ∈ s) =
              setOfMask (6 + k) (6 + l) S := by
            rw [her', hec']
            ext p
            simp only [s, liftBoard, mem_filter, mem_univ, true_and, mem_map, prodMap_liftEmb_apply]
            refine ⟨fun ⟨p', hp', heq⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
            have h1 := (liftEmb n k hn6 er).injective (congrArg Prod.fst heq)
            have h2 := (liftEmb n l hn6 ec).injective (congrArg Prod.snd heq)
            have hp_eq : p' = p := Prod.ext h1 h2
            rwa [← hp_eq]
          refine Prod.ext ?_ (Prod.ext hmR hmC)
          dsimp only
          rw [hs0, maskOfSet_setOfMask hw hS_lt]
      -- Now evaluate Triples.card by summing over S, cg, rg, zc, zr!
      rw [hbij_triples, card_eq_sum_ones, sum_filter, sum_product]
      have hexp_prod : ∀ S ∈ V,
          (∑ y ∈ PR ×ˢ PC,
            if (if h : (S, y).2.1.card = k ∧ (S, y).2.2.card = l then
              SeamOk l k (S, y).1 (gapMask m k ((S, y).2.1.orderEmbOfFin h.1)) (gapMask m l ((S, y).2.2.orderEmbOfFin h.2))
            else False) then 1 else 0) =
          ∑ Ar ∈ PR, ∑ Ac ∈ PC,
            if (if h : Ar.card = k ∧ Ac.card = l then
              SeamOk l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
            else False) then 1 else 0 := by
        intro S _; rw [sum_product]
      rw [sum_congr rfl hexp_prod]
      -- Group PR by rg ∈ range (2^(k+1)) and PC by cg ∈ range (2^(l+1)):
      have hfactor_S : ∀ S ∈ V,
          (∑ Ar ∈ PR, ∑ Ac ∈ PC,
            if (if h : Ar.card = k ∧ Ac.card = l then
              SeamOk l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
            else False) then 1 else 0) =
          ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
            skelSlot l k S (zr * 6 + zc) * waysExpand m k zr * waysExpand m l zc := by
        intro S _
        have hPR_part : ∀ f : Finset (Fin m) → ℕ,
            (∑ Ar ∈ PR, f Ar) =
              ∑ rg ∈ range (2 ^ (k + 1)),
                ∑ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
                  f Ar := by
          intro f
          rw [← sum_biUnion]
          · congr 1; ext Ar
            simp only [mem_biUnion, mem_range, mem_filter]
            refine ⟨fun hAr => ?_, fun ⟨_, _, hAr, _⟩ => hAr⟩
            have hk_card := (mem_powersetCard.mp hAr).2
            exact ⟨gapMask m k (Ar.orderEmbOfFin hk_card), gapMask_lt m k _, hAr, by simp [hk_card]⟩
          · intro rg1 _ rg2 _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro A h1 h2
            simp only [mem_filter] at h1 h2
            have hk_card := (mem_powersetCard.mp h1.1).2
            rw [dif_pos hk_card] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        have hPC_part : ∀ f : Finset (Fin m) → ℕ,
            (∑ Ac ∈ PC, f Ac) =
              ∑ cg ∈ range (2 ^ (l + 1)),
                ∑ Ac ∈ PC.filter (fun A => if hA : A.card = l then gapMask m l (A.orderEmbOfFin hA) = cg else False),
                  f Ac := by
          intro f
          rw [← sum_biUnion]
          · congr 1; ext Ac
            simp only [mem_biUnion, mem_range, mem_filter]
            refine ⟨fun hAc => ?_, fun ⟨_, _, hAc, _⟩ => hAc⟩
            have hl_card := (mem_powersetCard.mp hAc).2
            exact ⟨gapMask m l (Ac.orderEmbOfFin hl_card), gapMask_lt m l _, hAc, by simp [hl_card]⟩
          · intro cg1 _ cg2 _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro A h1 h2
            simp only [mem_filter] at h1 h2
            have hl_card := (mem_powersetCard.mp h1.1).2
            rw [dif_pos hl_card] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hPR_part]
        have hstep1 : ∀ rg ∈ range (2 ^ (k + 1)),
            (∑ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
              ∑ Ac ∈ PC,
                if (if h : Ar.card = k ∧ Ac.card = l then
                  SeamOk l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
            ∑ cg ∈ range (2 ^ (l + 1)),
              (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0) := by
          intro rg hrg
          have hrg_lt := mem_range.mp hrg
          have hAr_const : ∀ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
              (∑ Ac ∈ PC,
                if (if h : Ar.card = k ∧ Ac.card = l then
                  SeamOk l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
              ∑ cg ∈ range (2 ^ (l + 1)),
                if SeamOk l k S rg cg then waysExpand m l (bitCard (l + 1) cg) else 0 := by
            intro Ar hAr_mem
            simp only [mem_filter] at hAr_mem
            have hAr_card := (mem_powersetCard.mp hAr_mem.1).2
            have hrg_eq : gapMask m k (Ar.orderEmbOfFin hAr_card) = rg := by simpa [dif_pos hAr_card] using hAr_mem.2
            rw [hPC_part]
            refine sum_congr rfl fun cg hcg => ?_
            have hcg_lt := mem_range.mp hcg
            have hAc_const : ∀ Ac ∈ PC.filter (fun A => if hA : A.card = l then gapMask m l (A.orderEmbOfFin hA) = cg else False),
                (if (if h : Ar.card = k ∧ Ac.card = l then
                  SeamOk l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
                if SeamOk l k S rg cg then 1 else 0 := by
              intro Ac hAc_mem
              simp only [mem_filter] at hAc_mem
              have hAc_card := (mem_powersetCard.mp hAc_mem.1).2
              have hcg_eq : gapMask m l (Ac.orderEmbOfFin hAc_card) = cg := by simpa [dif_pos hAc_card] using hAc_mem.2
              simp only [dif_pos (And.intro hAr_card hAc_card), hrg_eq, hcg_eq]
            rw [sum_congr rfl hAc_const, sum_const]
            change (PC.filter _).card * (if SeamOk l k S rg cg then 1 else 0) = _
            rw [card_sets_with_gapMask hlm hcg_lt]
            split_ifs <;> simp
          rw [sum_congr rfl hAr_const, sum_const]
          change (PR.filter _).card * _ = _
          rw [card_sets_with_gapMask hkm hrg_lt, mul_sum]
          refine sum_congr rfl fun cg _ => ?_
          split_ifs <;> ring
        rw [sum_congr rfl hstep1, sum_comm]
        -- Partition (cg, rg) by (zr, zc) ∈ range (k + 2) × range (l + 2)
        have hzc_part : ∀ cg ∈ range (2 ^ (l + 1)), ∀ rg ∈ range (2 ^ (k + 1)),
            (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0) =
            ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
              skelPairTerm l k S rg cg (zr * 6 + zc) * waysExpand m k zr * waysExpand m l zc := by
          intro cg _ rg _
          have hzr_le : bitCard (k + 1) rg < k + 2 := by
            unfold bitCard
            have := card_filter_le (range (k + 1)) (fun i => rg.testBit i = true)
            rw [card_range] at this; omega
          have hzc_le : bitCard (l + 1) cg < l + 2 := by
            unfold bitCard
            have := card_filter_le (range (l + 1)) (fun i => cg.testBit i = true)
            rw [card_range] at this; omega
          have hterm_eq : ∀ zr ∈ range (k + 2), ∀ zc ∈ range (l + 2),
              skelPairTerm l k S rg cg (zr * 6 + zc) * waysExpand m k zr * waysExpand m l zc =
                if zr = bitCard (k + 1) rg ∧ zc = bitCard (l + 1) cg then
                  (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0)
                else 0 := by
            intro zr hzr zc hzc
            have hzc_lt6 : zc < 6 := by have := mem_range.mp hzc; omega
            have hbc_lt6 : bitCard (l + 1) cg < 6 := by omega
            have hinj_slot : (bitCard (k + 1) rg * 6 + bitCard (l + 1) cg = zr * 6 + zc) ↔
                (zr = bitCard (k + 1) rg ∧ zc = bitCard (l + 1) cg) := by omega
            unfold skelPairTerm
            simp only [hinj_slot]
            by_cases hpair : zr = bitCard (k + 1) rg ∧ zc = bitCard (l + 1) cg
            · rcases hpair with ⟨rfl, rfl⟩
              by_cases hok : SeamOk l k S rg cg <;> simp [hok]
            · simp [hpair]
          trans (∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
              if zr = bitCard (k + 1) rg ∧ zc = bitCard (l + 1) cg then
                (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0)
              else 0)
          · symm
            have hin : ∀ zr ∈ range (k + 2),
                (∑ zc ∈ range (l + 2),
                  if zr = bitCard (k + 1) rg ∧ zc = bitCard (l + 1) cg then
                    (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0)
                  else 0) =
                if zr = bitCard (k + 1) rg then
                  (if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0)
                else 0 := by
              intro zr _
              by_cases hzr_eq : zr = bitCard (k + 1) rg
              · subst hzr_eq
                simp only [true_and, ↓reduceIte]
                rw [sum_ite_eq', if_pos (mem_range.mpr hzc_le)]
              · simp [hzr_eq]
            rw [sum_congr rfl hin, sum_ite_eq', if_pos (mem_range.mpr hzr_le)]
          · exact sum_congr rfl fun zr hzr => (sum_congr rfl fun zc hzc => (hterm_eq zr hzr zc hzc).symm)
        calc (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
              if SeamOk l k S rg cg then waysExpand m k (bitCard (k + 1) rg) * waysExpand m l (bitCard (l + 1) cg) else 0)
            = ∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
                ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                  skelPairTerm l k S rg cg (zr * 6 + zc) * waysExpand m k zr * waysExpand m l zc :=
              sum_congr rfl fun cg hcg => sum_congr rfl fun rg hrg => hzc_part cg hcg rg hrg
          _ = ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
                  skelPairTerm l k S rg cg (zr * 6 + zc)) * waysExpand m k zr * waysExpand m l zc := by
              conv_lhs =>
                arg 2; ext cg
                rw [sum_comm]
                arg 2; ext zr
                rw [sum_comm]
              rw [sum_comm]
              refine sum_congr rfl fun zr _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun zc _ => ?_
              simp only [sum_mul]
          _ = ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                skelSlot l k S (zr * 6 + zc) * waysExpand m k zr * waysExpand m l zc := rfl
      rw [sum_congr rfl hfactor_S, sum_comm]
      refine sum_congr rfl fun zr hzr => ?_
      rw [sum_comm]
      refine sum_congr rfl fun zc hzc => ?_
      have hzr_le : zr ≤ k + 1 := by have := mem_range.mp hzr; omega
      have hzc_le : zc ≤ l + 1 := by have := mem_range.mp hzc; omega
      rw [← sum_mul, ← sum_mul, ← klPacked_extract hl hk hzr_le hzc_le]

theorem card_validH2_eq_fastCount {n : ℕ} (h6 : 6 ≤ n) (h16 : n ≤ 16) :
    Nat.card { s : Finset (Pt n) // ValidH2 n s } = fastCount n := by
  by_cases hn6 : n = 6
  · subst hn6
    unfold fastCount
    rw [if_pos rfl]
    exact card_validH2_six
  · have hn7 : 7 ≤ n := by omega
    unfold fastCount
    rw [if_neg hn6]
    classical
    have heq_f : univ.filter (ValidH2 n) = univ.filter (ValidOnesCorners n) := by
      ext s
      simp only [mem_filter, mem_univ, true_and]
      exact (validH2_iff_validFull (by omega) s).trans (validFull_iff_onesCorners hn7 s)
    rw [natCard_subtype_eq_filter, heq_f, validOnesCorners_sum_triangle hn7,
      sum_triangle_symm (countKL n) (countKL_symm n)]
    have ckl {l k : ℕ} (hl : l ≤ 4) (hk : k ≤ 8 - l) :
        (if l = k then 1 else 2) * countKL n l k = expandKL (n - 6) l k (klPacked l k) := by
      unfold expandKL
      rw [countKL_eq_sumZr hn7 hl hk]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hbeq : Nat.beq l k = false := by
          cases h : Nat.beq l k
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hlk
        rw [if_neg hlk, hbeq]
    have h1x {l k : ℕ} (hl : l ≤ 4) (hkl : l = k) (hk : k ≤ 8 - l) :
        1 * countKL n l k = expandKL (n - 6) l k (klPacked l k) := by
      simpa [hkl] using ckl hl hk
    have h2x {l k : ℕ} (hl : l ≤ 4) (hkl : l ≠ k) (hk : k ≤ 8 - l) :
        2 * countKL n l k = expandKL (n - 6) l k (klPacked l k) := by
      simpa [hkl] using ckl hl hk
    rw [h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega)]


set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_6 : count6Fast = 540 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_0 : klPacked 0 0 = 0x158000000000000000000000000000001ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea0000000000000000000000000000029c := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_1 : klPacked 0 1 = 0x18e000000000000000000000000000001fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4000000000000000000000000000007a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004910000000000000000000000000000060f := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_2 : klPacked 0 2 = 0x15a0000000000000000000000000000017e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085d00000000000000000000000000000a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0a0000000000000000000000000000128a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007070000000000000000000000000000097e := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_3 : klPacked 0 3 = 0x9000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054000000000000000000000000000000692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115c00000000000000000000000000001668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157400000000000000000000000000001b9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c800000000000000000000000000000b38 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_4 : klPacked 0 4 = 0x240000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000001fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1100000000000000000000000000000d4d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2b00000000000000000000000000001f27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192f00000000000000000000000000001d9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000889000000000000000000000000000009ee := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_5 : klPacked 0 5 = 0x2c40000000000000000000000000000033c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc000000000000000000000000000000f9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018fe00000000000000000000000000001bc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cc000000000000000000000000000015a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca0000000000000000000000000000063e := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_6 : klPacked 0 6 = 0xc0000000000000000000000000000000cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050a000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001224000000000000000000000000000012780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd000000000000000000000000000000bf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030200000000000000000000000000000308 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_7 : klPacked 0 7 = 0xfc000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e8000000000000000000000000000005e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000000000000000000000000000000fc := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_0_8 : klPacked 0 8 = 0x5a0000000000000000000000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2000000000000000000000000000001c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003840000000000000000000000000000038400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003840000000000000000000000000000038400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2000000000000000000000000000001c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0000000000000000000000000000005a := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_1 : klPacked 1 1 = 0x80000000000000000000000000000001ce0000000000000000000000000000017f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce00000000000000000000000000000810000000000000000000000000000006c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f000000000000000000000000000006c80000000000000000000000000000059e := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_2 : klPacked 1 2 = 0x38000000000000000000000000000000b40000000000000000000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af0000000000000000000000000000059200000000000000000000000000000443000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d200000000000000000000000000000a24000000000000000000000000000007b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b000000000000000000000000000005460000000000000000000000000000040b := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_3 : klPacked 1 3 = 0xc000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000000000000000000118000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e000000000000000000000000000005460000000000000000000000000000044c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b80000000000000000000000000000078c000000000000000000000000000005ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60000000000000000000000000000035200000000000000000000000000000292 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_4 : klPacked 1 4 = 0xc000000000000000000000000000000360000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af0000000000000000000000000000025a000000000000000000000000000001ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d70000000000000000000000000000061e00000000000000000000000000000447000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d100000000000000000000000000000606000000000000000000000000000004350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d0000000000000000000000000000020c0000000000000000000000000000016f := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_5 : klPacked 1 5 = 0x180000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000c8000000000000000000000000000000a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000001cc000000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000001a000000000000000000000000000000134000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000008400000000000000000000000000000060 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_6 : klPacked 1 6 = 0x12000000000000000000000000000000300000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048000000000000000000000000000000c40000000000000000000000000000007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000000000000000012c000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048000000000000000000000000000000cc00000000000000000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000003400000000000000000000000000000022 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_1_7 : klPacked 1 7 = 0x0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_2_2 : klPacked 2 2 = 0x1000000000000000000000000000000091000000000000000000000000000000f200000000000000000000000000000071000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091000000000000000000000000000003b6000000000000000000000000000005dd000000000000000000000000000002b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2000000000000000000000000000005dd0000000000000000000000000000094400000000000000000000000000000459000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071000000000000000000000000000002b80000000000000000000000000000045900000000000000000000000000000212 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_2_3 : klPacked 2 3 = 0xc000000000000000000000000000000180000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000000000000000000000a40000000000000000000000000000005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0000000000000000000000000000018a000000000000000000000000000002d6000000000000000000000000000001660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000000000000024e000000000000000000000000000004240000000000000000000000000000020a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0000000000000000000000000000010a000000000000000000000000000001da000000000000000000000000000000ea := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_2_4 : klPacked 2 4 = 0x1a000000000000000000000000000000cc0000000000000000000000000000014a0000000000000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e00000000000000000000000000000264000000000000000000000000000003e2000000000000000000000000000001cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e00000000000000000000000000000264000000000000000000000000000003e6000000000000000000000000000001d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a000000000000000000000000000000cc0000000000000000000000000000014e0000000000000000000000000000009c := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_2_5 : klPacked 2 5 = 0x1200000000000000000000000000000024000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000090000000000000000000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000000d80000000000000000000000000000006c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000009000000000000000000000000000000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000002400000000000000000000000000000012 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_2_6 : klPacked 2 6 = 0x0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_3_3 : klPacked 3 3 = 0x40000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000050000000000000000000000000000000800000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000080000000000000000000000000000000e4000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000003c0000000000000000000000000000007000000000000000000000000000000038 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_3_4 : klPacked 3 4 = 0x24000000000000000000000000000000480000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000e00000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074000000000000000000000000000000e800000000000000000000000000000074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000005000000000000000000000000000000028 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_3_5 : klPacked 3 5 = 0x0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem cert_4_4 : klPacked 4 4 = 0x240000000000000000000000000000006c0000000000000000000000000000006c0000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c00000000000000000000000000000144000000000000000000000000000001440000000000000000000000000000006c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c00000000000000000000000000000144000000000000000000000000000001440000000000000000000000000000006c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000006c0000000000000000000000000000006c00000000000000000000000000000024 := by decide +kernel


set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem fastCount_table (n : Nat) (h6 : 6 ≤ n) (h16 : n ≤ 16) :
    fastCount n = ([540, 4120, 12188, 31000, 67216, 129464, 228136, 375388, 585140, 873076, 1256644] : List Nat).getD (n - 6) 0 := by
  unfold fastCount
  rw [cert_6, cert_0_0, cert_0_1, cert_0_2, cert_0_3, cert_0_4, cert_0_5, cert_0_6, cert_0_7, cert_0_8, cert_1_1, cert_1_2, cert_1_3, cert_1_4, cert_1_5, cert_1_6, cert_1_7, cert_2_2, cert_2_3, cert_2_4, cert_2_5, cert_2_6, cert_3_3, cert_3_4, cert_3_5, cert_4_4]
  have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OeisA146123R1H2

theorem OMA.solution : OMA.R_oeis_a146123_R1.H2 := by
  intro n h6 h16
  exact (OeisA146123R1H2.card_validH2_eq_fastCount h6 h16).trans
    (OeisA146123R1H2.fastCount_table n h6 h16)
