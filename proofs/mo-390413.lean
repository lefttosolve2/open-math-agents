import OMAStatements.S_mo_390413
import Mathlib

open OMA.S_mo_390413

namespace OMA.S_mo_390413.Aux

open Classical

abbrev rv {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) := Sym2.map Fin.rev

lemma rv_rv {n : ℕ} (p : Sym2 (Fin n)) : rv (rv p) = p := by
  induction p using Sym2.ind with
  | h a b => simp [rv, Sym2.map_mk]

lemma rv_inj {n : ℕ} : Function.Injective (rv (n := n)) := by
  intro p q h
  have := congrArg rv h
  rwa [rv_rv, rv_rv] at this

lemma diff_rv {n : ℕ} (p : Sym2 (Fin n)) : pairDiff n (rv p) = pairDiff n p := by
  induction p using Sym2.ind with
  | h a b =>
    simp only [rv, Sym2.map_mk, pairDiff, Sym2.lift_mk, Fin.val_rev]
    omega

lemma mem_rv {n : ℕ} (x : Fin n) (p : Sym2 (Fin n)) : x ∈ rv p ↔ Fin.rev x ∈ p := by
  induction p using Sym2.ind with
  | h a b =>
    simp only [rv, Sym2.map_mk, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
    · rintro (h | h)
      · left; rw [← h]; simp
      · right; rw [← h]; simp

def g {n : ℕ} (M : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) := M.image rv

lemma g_g {n : ℕ} (M : Finset (Sym2 (Fin n))) : g (g M) = M := by
  unfold g
  rw [Finset.image_image]
  have : (rv ∘ rv : Sym2 (Fin n) → Sym2 (Fin n)) = id := funext rv_rv
  rw [this, Finset.image_id]

lemma good_g {n : ℕ} {M : Finset (Sym2 (Fin n))} (h : IsDistinctDiffPairing n M) :
    IsDistinctDiffPairing n (g M) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have := h1 q hq
    induction q using Sym2.ind with
    | h a b =>
      simp only [rv, Sym2.map_mk, Sym2.mk_isDiag_iff] at this ⊢
      intro hab
      exact this (Fin.rev_injective hab)
  · intro x
    obtain ⟨p, ⟨hp, hxp⟩, huniq⟩ := h2 (Fin.rev x)
    refine ⟨rv p, ⟨Finset.mem_image_of_mem _ hp, ?_⟩, ?_⟩
    · rw [mem_rv]; simpa using hxp
    · rintro q ⟨hq, hxq⟩
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      rw [mem_rv] at hxq
      have := huniq q' ⟨hq', hxq⟩
      rw [this]
  · intro p hp q hq hne
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    rw [diff_rv, diff_rv]
    apply h3 p' hp' q' hq'
    intro h
    exact hne (by rw [h])


lemma rev_ne {m : ℕ} (a : Fin (2 * m)) : Fin.rev a ≠ a := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_rev] at this
  have := a.isLt
  omega

def M0 (n : ℕ) : Finset (Sym2 (Fin n)) := Finset.univ.image (fun a : Fin n => s(a, Fin.rev a))

lemma good_M0 (m : ℕ) : IsDistinctDiffPairing (2 * m) (M0 (2 * m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hp
    rw [Sym2.mk_isDiag_iff]
    exact fun h => rev_ne a h.symm
  · intro x
    refine ⟨s(x, Fin.rev x), ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩,
      Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro q ⟨hq, hxq⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hq
    rw [Sym2.mem_iff] at hxq
    rcases hxq with rfl | rfl
    · rfl
    · simp [Sym2.eq_swap]
  · intro p hp q hq hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hq
    intro heq
    simp only [pairDiff, Sym2.lift_mk, Fin.val_rev] at heq
    have ha := a.isLt
    have hb := b.isLt
    have : a.val = b.val ∨ a.val = (Fin.rev b).val := by
      simp only [Fin.val_rev]
      omega
    apply hne
    rcases this with h | h
    · rw [Fin.ext h]
    · have h' : a = Fin.rev b := Fin.ext h
      rw [h', Fin.rev_rev]
      exact Sym2.eq_swap

lemma g_M0 (n : ℕ) : g (M0 n) = M0 n := by
  unfold g M0
  rw [Finset.image_image]
  congr 1
  funext a
  simp [rv, Sym2.map_mk, Sym2.eq_swap]

lemma form {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))} (hM : IsDistinctDiffPairing (2 * m) M)
    (hg : g M = M) : ∀ p ∈ M, ∃ c, p = s(c, Fin.rev c) := by
  intro p hp
  have hrp : rv p ∈ M := by
    rw [← hg]; exact Finset.mem_image_of_mem _ hp
  have hpp : rv p = p := by
    by_contra hne
    exact hM.2.2 p hp (rv p) hrp (fun h => hne h.symm) (diff_rv p).symm
  induction p using Sym2.ind with
  | h a b =>
    simp only [rv, Sym2.map_mk] at hpp
    rw [Sym2.eq_iff] at hpp
    rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 (rev_ne a)
    · exact ⟨a, by rw [← h1]⟩

lemma fixed_eq {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))} (hM : IsDistinctDiffPairing (2 * m) M)
    (hg : g M = M) : M = M0 (2 * m) := by
  have hf := form hM hg
  ext p
  constructor
  · intro hp
    obtain ⟨c, rfl⟩ := hf p hp
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩
  · intro hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q, ⟨hq, haq⟩, _⟩ := hM.2.1 a
    obtain ⟨c, rfl⟩ := hf q hq
    rw [Sym2.mem_iff] at haq
    rcases haq with rfl | rfl
    · exact hq
    · simpa [Sym2.eq_swap] using hq

end OMA.S_mo_390413.Aux

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := by
  classical
  intro m
  set S := (Finset.univ.filter
    (fun M : Finset (Sym2 (Fin (2 * m))) => IsDistinctDiffPairing (2 * m) M)) with hS
  have hmem : ∀ M, M ∈ S ↔ IsDistinctDiffPairing (2 * m) M := by
    intro M; simp [hS]
  have hM0 : Aux.M0 (2 * m) ∈ S := (hmem _).2 (Aux.good_M0 m)
  have hsum : ∑ M ∈ S.erase (Aux.M0 (2 * m)), (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun M _ => Aux.g M)
    · intro a ha; decide
    · intro a ha _ heq
      have hgood := (hmem a).1 (Finset.mem_of_mem_erase ha)
      exact (Finset.ne_of_mem_erase ha) (Aux.fixed_eq hgood heq)
    · intro a ha
      have hgood := (hmem a).1 (Finset.mem_of_mem_erase ha)
      refine Finset.mem_erase.2 ⟨?_, (hmem _).2 (Aux.good_g hgood)⟩
      intro h
      apply Finset.ne_of_mem_erase ha
      rw [← Aux.g_g a, h, Aux.g_M0]
    · intro a ha
      exact Aux.g_g a
  have hc : ((S.erase (Aux.M0 (2 * m))).card : ZMod 2) = 0 := by
    simpa using hsum
  have hev : Even (S.erase (Aux.M0 (2 * m))).card := by
    rw [even_iff_two_dvd]
    exact (ZMod.natCast_eq_zero_iff _ 2).1 hc
  have := Finset.card_erase_add_one hM0
  show Odd S.card
  rw [← this]
  exact hev.add_one
