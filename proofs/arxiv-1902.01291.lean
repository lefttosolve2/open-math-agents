import OMAStatements.S_arxiv_1902_01291
import Mathlib

namespace OMA.AntiPow

open OMA.S_arxiv_1902_01291

variable {α : Type*}

/-- the window starting at `a0` of length `L` occurs at position `p` -/
def Occ (W : ℕ → α) (a0 L p : ℕ) : Prop := ∀ k < L, W (p + k) = W (a0 + k)

/-- the window has no shift-period `s` with `1 ≤ s ≤ t` -/
def Good (W : ℕ → α) (a0 L t : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ t → ∃ k, k + s < L ∧ W (a0 + k) ≠ W (a0 + k + s)

lemma exists_window (W : ℕ → α) (hap : ¬ EventuallyPeriodic W) (t : ℕ) :
    ∃ a0 L, Good W a0 L t := by
  induction t with
  | zero => exact ⟨0, 0, fun s h1 h2 => by omega⟩
  | succ t ih =>
    obtain ⟨a0, L, h⟩ := ih
    have : ∃ i ≥ a0, W (i + (t + 1)) ≠ W i := by
      by_contra hc
      push Not at hc
      exact hap ⟨a0, t + 1, by omega, hc⟩
    obtain ⟨i, hi, hne⟩ := this
    refine ⟨a0, L + (i + (t + 1) + 1), fun s h1 h2 => ?_⟩
    by_cases hs : s ≤ t
    · obtain ⟨k, hk, hk2⟩ := h s h1 hs
      exact ⟨k, by omega, hk2⟩
    · have hs' : s = t + 1 := by omega
      subst hs'
      refine ⟨i - a0, by omega, ?_⟩
      have e1 : a0 + (i - a0) = i := by omega
      rw [e1]
      intro h'
      exact hne h'.symm

lemma key (W : ℕ → α) {a0 L p q : ℕ} (hg : Good W a0 L 100) (hp : Occ W a0 L p)
    (hq : Occ W a0 L q) (h1 : p < q) (h2 : q ≤ p + 100) : False := by
  obtain ⟨k, hk, hne⟩ := hg (q - p) (by omega) (by omega)
  apply hne
  have a := hp (k + (q - p)) hk
  have b := hq k (by omega)
  have e : q + k = p + (k + (q - p)) := by omega
  rw [e] at b
  rw [add_assoc]
  exact b.symm.trans a

lemma occ_shift (W : ℕ → α) {a0 L c n x : ℕ} (hf : ∀ k < n, W (c + k) = W (a0 + k))
    (hx : Occ W a0 L x) (h1 : a0 ≤ x) (h2 : x - a0 + L ≤ n) : Occ W a0 L (c + (x - a0)) := by
  intro k hk
  have := hf (x - a0 + k) (by omega)
  rw [← add_assoc] at this
  rw [this]
  have e : a0 + (x - a0 + k) = x + k := by omega
  rw [e]
  exact hx k hk

lemma anchors (W : ℕ → α) (hrec : Recurrent W) (a0 L : ℕ) :
    ∃ i1 d1 d2, L + 1000 ≤ d1 ∧ 10 * d1 ≤ d2 ∧ d2 ≤ i1 ∧ Occ W a0 L i1 ∧
      Occ W a0 L (i1 + d1) ∧ Occ W a0 L (i1 + d1 + d2) ∧ Occ W a0 L (i1 + d1 + d2 + d1) := by
  obtain ⟨p2, hp2, hocc2⟩ := hrec a0 L (a0 + L + 1000)
  have o0 : Occ W a0 L a0 := fun k _ => rfl
  have o2 : Occ W a0 L p2 := hocc2
  set d1 := p2 - a0 with hd1
  obtain ⟨j, hj, hjocc⟩ := hrec a0 (d1 + L) (p2 + 10 * d1)
  have oj : Occ W a0 L j := fun k hk => hjocc k (by omega)
  have oj2 : Occ W a0 L (j + d1) := by
    intro k hk
    have := hjocc (d1 + k) (by omega)
    rw [← add_assoc] at this
    rw [this]
    have e : a0 + d1 = p2 := by omega
    rw [← add_assoc, e]
    exact o2 k hk
  -- shift by recurrence of the whole configuration
  obtain ⟨c, hc, hcocc⟩ := hrec a0 (j + d1 + L - a0) (j - p2)
  refine ⟨c, d1, j - p2, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have := occ_shift W hcocc o0 le_rfl (by omega)
    simpa using this
  · have := occ_shift W hcocc o2 (by omega) (by omega)
    have e : c + (p2 - a0) = c + d1 := by omega
    rw [e] at this
    exact this
  · have := occ_shift W hcocc oj (by omega) (by omega)
    have e : c + (j - a0) = c + d1 + (j - p2) := by omega
    rw [e] at this
    exact this
  · have := occ_shift W hcocc oj2 (by omega) (by omega)
    have e : c + (j + d1 - a0) = c + d1 + (j - p2) + d1 := by omega
    rw [e] at this
    exact this

end OMA.AntiPow

open OMA.AntiPow OMA.S_arxiv_1902_01291 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01291.main := by
  intro α _ W hap hrec
  obtain ⟨a0, L, hg⟩ := exists_window W hap 100
  obtain ⟨i1, d1, d2, hd1, hd2, hi1, o1, o2, o3, o4⟩ := anchors W hrec a0 L
  obtain ⟨D, e, he, hD⟩ : ∃ D e : ℕ, e ≤ 1 ∧ 2 * D = (d1 + d2) + e :=
    ⟨(d1 + d2 + (d1 + d2) % 2) / 2, (d1 + d2) % 2, by omega, by omega⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 + D = i1 + L + 500 := ⟨i1 + L + 500 - D, by omega⟩
  -- an anchor inside each of the blocks 0..3, for every shift c
  have contain : ∀ a, a ≤ 3 → ∃ p, Occ W a0 L p ∧ ∀ c, c ≤ 10 →
      j0 + a * (D + c) ≤ p ∧ p + L ≤ j0 + a * (D + c) + (D + c) := by
    intro a ha
    interval_cases a
    · exact ⟨i1, o1, fun c hc => by omega⟩
    · exact ⟨i1 + d1, o2, fun c hc => by omega⟩
    · exact ⟨i1 + d1 + d2, o3, fun c hc => by omega⟩
    · exact ⟨i1 + d1 + d2 + d1, o4, fun c hc => by omega⟩
  have claim : ∀ a b : ℕ, a < b → b ≤ 4 → ∀ c c' : ℕ, c < c' → c' ≤ 10 →
      (∀ x < D + c, W (j0 + a * (D + c) + x) = W (j0 + b * (D + c) + x)) →
      (∀ x < D + c', W (j0 + a * (D + c') + x) = W (j0 + b * (D + c') + x)) → False := by
    intro a b hab hb c c' hcc hc' h h'
    obtain ⟨p, hp, hpc⟩ := contain a (by omega)
    have key2 : ∀ c'' : ℕ, c'' ≤ 10 → (∀ x < D + c'', W (j0 + a * (D + c'') + x) =
        W (j0 + b * (D + c'') + x)) → Occ W a0 L (p + (b - a) * (D + c'')) := by
      intro c'' hc'' hh k hk
      obtain ⟨hp1, hp2⟩ := hpc c'' hc''
      have h1 := hh (p - (j0 + a * (D + c'')) + k) (by omega)
      have e1 : j0 + a * (D + c'') + (p - (j0 + a * (D + c'')) + k) = p + k := by omega
      have e2 : j0 + b * (D + c'') + (p - (j0 + a * (D + c'')) + k) =
          p + (b - a) * (D + c'') + k := by
        have : b * (D + c'') = a * (D + c'') + (b - a) * (D + c'') := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [e1, e2] at h1
      rw [← h1]
      exact hp k hk
    have q1 := key2 c (by omega) h
    have q2 := key2 c' hc' h'
    have h1 : (b - a) * (D + c') = (b - a) * (D + c) + (b - a) * (c' - c) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : (b - a) * (c' - c) ≤ 4 * 10 := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 ≤ (b - a) * (c' - c) := Nat.mul_pos (by omega) (by omega)
    rw [h1, ← add_assoc] at q2
    exact key W hg q1 q2 (by omega) (by omega)
  by_contra hnot
  have hbad : ∀ c ≤ 10, ∃ p : Fin 5 × Fin 5, p.1 < p.2 ∧
      ∀ x < D + c, W (j0 + (p.1 : ℕ) * (D + c) + x) = W (j0 + (p.2 : ℕ) * (D + c) + x) := by
    intro c hc
    by_contra hh
    push Not at hh
    apply hnot
    refine ⟨j0, D + c, ?_⟩
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨x, hx, hx2⟩ := hh (a, b) hlt
      apply hx2
      have := congrFun hab ⟨x, hx⟩
      simpa using this
    · obtain ⟨x, hx, hx2⟩ := hh (b, a) hlt
      apply hx2
      have := congrFun hab ⟨x, hx⟩
      simpa using this.symm
  choose! f hf1 hf2 using hbad
  have hmaps : ∀ c ∈ Finset.range 11, f c ∈ (Finset.univ.filter
      (fun p : Fin 5 × Fin 5 => p.1 < p.2)) := by
    intro c hc
    simp only [Finset.mem_range] at hc
    simp [hf1 c (by omega)]
  have hcard : (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)).card <
      (Finset.range 11).card := by decide
  obtain ⟨c, hc, c', hc', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hc hc'
  have hab := hf1 c (by omega)
  have hab' : (f c).1.val < (f c).2.val := hab
  have hb : (f c).2.val ≤ 4 := by have := (f c).2.isLt; omega
  have e1 := hf2 c (by omega)
  have e2 := hf2 c' (by omega)
  rw [← heq] at e2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact claim _ _ hab' hb c c' hlt (by omega) e1 e2
  · exact claim _ _ hab' hb c' c hlt (by omega) e2 e1
