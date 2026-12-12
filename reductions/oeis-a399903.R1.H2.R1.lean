import OMAReductions.R_oeis_a399903_R1
import Mathlib

-- Credit: @billylubanski

/-
# Permanent omissions from finite windows in the greedy grasshopper

Consider a window beginning at the opening sum of row r. If there is no
available distance-two pair starting in this window, no row from r onward
can reach its third prefix there. Hence only openings and their successors
can consume sites. This gives a finite counting test involving the first r
rows and the opening value alone.
-/

namespace OMA.R_oeis_a399903_R1_H2_R1

open OMA.S_oeis_a399903
open scoped Classical

/-- Arbitrarily late windows without a pair of available sites at distance two. -/
def H1 : Prop :=
  ∀ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts →
    ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
      ∀ x ∈ Finset.Ico (rows r 0) (rows r 0 + 3*r),
        Available rows r x → ¬ Available rows r (x+2)

/-- In every sufficiently late window the available sites outnumber
twice the possible consecutive pairs, including pairs crossing the right end. -/
def H2 : Prop :=
  ∀ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts →
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      let W := Finset.Ico (rows r 0) (rows r 0 + 3*r)
      2 * (W.filter fun x => Available rows r x ∧ Available rows r (x+1)).card <
        (W.filter (Available rows r)).card

variable {rows cuts : ℕ → ℕ → ℕ}

lemma shorten {r t x : ℕ} (hrt : r ≤ t) (h : Available rows t x) :
    Available rows r x := fun i hi => h i (hi.trans_le hrt)

lemma prefix_step (rows : ℕ → ℕ → ℕ) (r c : ℕ) :
    sumPrefix rows r (c+1) = sumPrefix rows r c + rows r c :=
  Finset.sum_range_succ _ _

lemma positive (hc : IsConstruction rows cuts) (r c : ℕ) : 0 < rows r c := by
  have aux (b : ℕ) : b ≤ cuts r b ∧ ∀ j < cuts r b, 0 < rows r j := by
    induction b with
    | zero => simp [hc.1 r]
    | succ b ih =>
      obtain ⟨k,hk,free,blocked⟩ := hc.2 r b
      have kp : 0 < k := hk.1.1
      by_cases ha : Available rows r (sumPrefix rows r (cuts r b) + k)
      · obtain ⟨hk',hcut⟩ := free ha
        rw [hcut]
        constructor
        · exact Nat.succ_le_succ ih.1
        intro j hj
        by_cases he : j = cuts r b
        · rwa [he, hk']
        exact ih.2 j (by omega)
      · obtain ⟨hh,hk',hcut⟩ := blocked ha
        rw [hcut]
        constructor
        · omega
        intro j hj
        by_cases he : j = cuts r b + 1
        · rwa [he, hk']
        by_cases hx : j = cuts r b
        · rw [hx]
          exact hh.1.1.1
        exact ih.2 j (by omega)
  exact (aux (c+1)).2 c (aux (c+1)).1

lemma first (hc : IsConstruction rows cuts) (r : ℕ) :
    (Available rows r 1 → rows r 0 = 1) ∧
    (¬ Available rows r 1 → IsLeast {x | Helper rows r 0 1 x} (rows r 0) ∧
      rows r 1 = 1 ∧ cuts r 1 = 2) := by
  have h := hc.2 r 0
  dsimp only at h
  rw [hc.1 r] at h
  obtain ⟨k,hk,hf,hb⟩ := h
  have hle : k ≤ 1 := hk.2 (show Fresh (rows r) 0 1 from ⟨by decide, by simp⟩)
  have he : k = 1 := by have := hk.1.1; omega
  subst k
  simp only [sumPrefix, Finset.range_zero, Finset.sum_empty, zero_add] at hf hb
  exact ⟨fun ha => (hf ha).1, hb⟩

lemma opening (hc : IsConstruction rows cuts) {r : ℕ} (hr : 0 < r) :
    IsLeast {x | Helper rows r 0 1 x} (rows r 0) ∧ rows r 1 = 1 ∧ cuts r 1 = 2 := by
  have h0 : rows 0 0 = 1 := (first hc 0).1 (by intro i h; omega)
  apply (first hc r).2
  intro h
  exact h 0 hr 1 (by decide) (by simp [sumPrefix, h0])

lemma opening_pair (hc : IsConstruction rows cuts) {r : ℕ} (hr : 0 < r) :
    Available rows r (rows r 0) ∧ Available rows r (rows r 0+1) := by
  have hp := (opening hc hr).1.1.2.2
  simpa [sumPrefix] using hp

lemma starts_lt (hc : IsConstruction rows cuts) {r t : ℕ} (hr : 0 < r)
    (hrt : r < t) : rows r 0 < rows t 0 := by
  have ho := (opening hc (hr.trans hrt)).1.1
  have ht : Helper rows r 0 1 (rows t 0) :=
    ⟨⟨ho.1.1, by simp⟩, ho.2.1, shorten hrt.le ho.2.2.1, shorten hrt.le ho.2.2.2⟩
  have hle : rows r 0 ≤ rows t 0 := (opening hc hr).1.2 ht
  refine lt_of_le_of_ne hle ?_
  intro he
  exact (opening_pair hc (hr.trans hrt)).1 r hrt 1 (by decide) (by simp [sumPrefix, he])

lemma starts_bound (hc : IsConstruction rows cuts) (r : ℕ) : r ≤ rows r 0 := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    by_cases hr : 0 < r
    · exact ih.trans_lt (starts_lt hc hr (Nat.lt_succ_self _))
    have := positive hc (r+1) 0
    omega

lemma third_pair (hc : IsConstruction rows cuts) {t : ℕ} (ht : 3 ≤ t) :
    ∃ x, rows t 0 ≤ x ∧ x ≤ sumPrefix rows t 3 ∧
      Available rows t x ∧ Available rows t (x+2) := by
  obtain ⟨_, h1, h2⟩ := opening hc (show 0 < t by omega)
  have h0 := starts_bound hc t
  have h := hc.2 t 1
  dsimp only at h
  rw [h2] at h
  obtain ⟨k, hk, hf, hb⟩ := h
  have hfresh : Fresh (rows t) 2 2 := by
    refine ⟨by decide, ?_⟩
    intro j hj
    interval_cases j <;> omega
  have hle : k ≤ 2 := hk.2 hfresh
  have hk1 := hk.1.2 1 (by decide)
  have hk2 : k = 2 := by have := hk.1.1; omega
  subst k
  have prefix2 : sumPrefix rows t 2 = rows t 0+1 := by
    rw [prefix_step, h1]
    simp [sumPrefix]
  have prefix3 : sumPrefix rows t 3 = sumPrefix rows t 2 + rows t 2 := prefix_step _ _ _
  by_cases ha : Available rows t (sumPrefix rows t 2 + 2)
  · refine ⟨sumPrefix rows t 2, by omega, by omega, ?_, ha⟩
    rw [prefix2]
    exact (opening_pair hc (show 0 < t by omega)).2
  · have hh := (hb ha).1.1.2.2
    exact ⟨sumPrefix rows t 2 + rows t 2, by omega, by omega, hh⟩

/-- Count permanent omissions in an arbitrary distance-two-free window. -/
lemma window (hc : IsConstruction rows cuts) {r L : ℕ} (hr : 3 ≤ r)
    (hq : ∀ x ∈ Finset.Ico (rows r 0) L, Available rows r x → ¬ Available rows r (x+2)) :
    let W := Finset.Ico (rows r 0) L
    let P := W.filter fun x => Available rows r x ∧ Available rows r (x+1)
    let A := W.filter (Available rows r)
    let M := W.filter (fun x => ∀ t c : ℕ, 0 < c → sumPrefix rows t c ≠ x)
    A.card ≤ 2 * P.card + M.card := by
  intro W P A M
  have sub : A ⊆ (P ∪ P.image (fun x => x+1)) ∪ M := by
    intro x hx
    obtain ⟨hxW,ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hxW
    by_cases h : ∀ t c : ℕ, 0 < c → sumPrefix rows t c ≠ x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxW,h⟩)
    push Not at h
    obtain ⟨t,c,hcpos,eq⟩ := h
    have hrt : r ≤ t := le_of_not_gt fun htr => ha t htr c hcpos eq
    have ht : 3 ≤ t := hr.trans hrt
    have hstart : rows r 0 ≤ rows t 0 := by
      rcases hrt.eq_or_lt with h' | h'
      · rw [h']
      exact (starts_lt hc (by omega) h').le
    have mono : StrictMono (sumPrefix rows t) := by
      apply strictMono_nat_of_lt_succ
      intro i
      rw [prefix_step]
      exact Nat.lt_add_of_pos_right (positive hc _ _)
    have hsmall : c < 3 := by
      by_contra! hbig
      obtain ⟨y,hy,hy3,hy0,hy2⟩ := third_pair hc ht
      have hyx := hy3.trans (mono.monotone hbig)
      exact hq y (Finset.mem_Ico.mpr ⟨hstart.trans hy, by omega⟩)
        (shorten hrt hy0) (shorten hrt hy2)
    have h1 : sumPrefix rows t 1 = rows t 0 := by simp [sumPrefix]
    have hbefore : rows t 0 ≤ x := by
      rw [← h1, ← eq]
      exact mono.monotone hcpos
    have hp := opening_pair hc (show 0 < t by omega)
    have hm : rows t 0 ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hstart, hbefore.trans_lt hhi⟩, shorten hrt hp.1, shorten hrt hp.2⟩
    apply Finset.mem_union_left
    rcases (show c = 1 ∨ c = 2 by omega) with h' | h'
    · rw [← eq, h', h1]
      exact Finset.mem_union_left _ hm
    · have h2 : sumPrefix rows t 2 = rows t 0 + 1 := by
        rw [prefix_step, h1, (opening hc (show 0 < t by omega)).2.1]
      rw [← eq, h', h2]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have pair := Finset.card_union_le P (P.image (fun x => x+1))
  have image : (P.image (fun x => x+1)).card ≤ P.card := Finset.card_image_le
  omega

theorem main : H1 → H2 → OMA.R_oeis_a399903_R1.H2 := by
  intro quiet excess rows cuts hc
  obtain ⟨N,hN⟩ := excess rows cuts hc
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨r,hr,hq⟩ := quiet rows cuts hc (n+N+3)
  have h1 := window hc (show 3 ≤ r by omega) hq
  have h2 := hN r (by omega)
  dsimp only at h1 h2
  have pos : 0 < ((Finset.Ico (rows r 0) (rows r 0+3*r)).filter
      (fun x => ∀ t c : ℕ, 0 < c → sumPrefix rows t c ≠ x)).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨hw,hm⟩ := Finset.mem_filter.mp hx
  have hlow := (Finset.mem_Ico.mp hw).1
  have := starts_bound hc r
  exact ⟨x, ⟨by omega, hm⟩, by omega⟩

end OMA.R_oeis_a399903_R1_H2_R1
