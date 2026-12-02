import OMAStatements.S_arxiv_2007_11051
import Mathlib

namespace OMA.W283B

open Finset OMA.S_arxiv_2007_11051

lemma erase_sub {n : ℕ} (m : Fin n → Fin n) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S) :
    univ.erase (m u) ⊆ closedNeighbors m S := by
  intro v hv
  simp only [closedNeighbors, mem_filter, mem_univ, true_and]
  exact ⟨u, hu, Or.inr (Ne.symm (Finset.ne_of_mem_erase hv))⟩

lemma drac_iff {n : ℕ} (m : Fin n → Fin n) (hm : Function.Involutive m)
    (s : Sym (Fin n) (n - 1)) :
    Draconian m s ↔ ∀ v, m v ≠ v → s ≠ Sym.replicate (n - 1) v := by
  constructor
  · intro hd v hv hs
    have h := hd {v} (singleton_nonempty v)
    have hcnt : ((s : Multiset (Fin n)).filter fun w => w ∈ ({v} : Finset (Fin n))).card = n - 1 := by
      rw [hs, Sym.coe_replicate, Multiset.filter_eq_self.mpr]
      · exact Multiset.card_replicate _ _
      · intro a ha
        rw [Multiset.eq_of_mem_replicate ha]
        exact mem_singleton_self v
    have hcn : closedNeighbors m {v} = univ.erase (m v) := by
      ext w
      simp only [closedNeighbors, mem_filter, mem_univ, true_and, mem_singleton,
        exists_eq_left, mem_erase, and_true]
      constructor
      · rintro (h | h)
        · exact absurd h hv
        · exact Ne.symm h
      · intro h; exact Or.inr (Ne.symm h)
    rw [hcnt, hcn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    exact lt_irrefl _ h
  · intro H S hS
    by_contra hlt
    push Not at hlt
    obtain ⟨u0, hu0⟩ := hS
    have hle1 : ((s : Multiset (Fin n)).filter fun w => w ∈ S).card ≤ n - 1 := by
      calc _ ≤ (s : Multiset (Fin n)).card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = n - 1 := s.2
    have hle2 : n - 1 ≤ (closedNeighbors m S).card := by
      have := card_le_card (erase_sub m S u0 hu0)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      exact this
    have hne : closedNeighbors m S ≠ univ := by
      intro h
      rw [h, card_univ, Fintype.card_fin] at hlt
      have : n ≤ n - 1 := le_trans hlt hle1
      have : 0 < n := Fin.pos u0
      omega
    obtain ⟨v', hv'⟩ : ∃ v', v' ∉ closedNeighbors m S := by
      by_contra hc
      push Not at hc
      exact hne (eq_univ_of_forall hc)
    simp only [closedNeighbors, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_or, not_not] at hv'
    have hall : ∀ u ∈ S, u = u0 := by
      intro u hu
      have a := (hv' u hu).2
      have b := (hv' u0 hu0).2
      have := congrArg m (a.trans b.symm)
      rwa [hm u, hm u0] at this
    have hmu0 : m u0 ≠ u0 := (hv' u0 hu0).1
    apply H u0 hmu0
    rw [Sym.eq_replicate]
    have hcnt : ((s : Multiset (Fin n)).filter fun w => w ∈ S) = (s : Multiset (Fin n)) := by
      apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
      rw [show (s : Multiset (Fin n)).card = n - 1 from s.2]
      omega
    intro b hb
    have hb' : b ∈ (s : Multiset (Fin n)) := hb
    rw [← hcnt, Multiset.mem_filter] at hb'
    exact hall b hb'.2

theorem sol : ∀ n : ℕ, 2 < n → ∀ m : Fin n → Fin n, Function.Involutive m →
    Nat.card {s : Sym (Fin n) (n - 1) // Draconian m s} =
      (2 * (n - 1)).choose (n - 1) -
        (univ.filter fun v => m v ≠ v).card := by
  classical
  intro n hn m hm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sym (Fin n) (n - 1)))) (fun s => Draconian m s)
  have hbad : (univ.filter fun s : Sym (Fin n) (n - 1) => ¬ Draconian m s) =
      (univ.filter fun v => m v ≠ v).image (Sym.replicate (n - 1)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, drac_iff m hm]
    push Not
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have hinj : Function.Injective (Sym.replicate (α := Fin n) (n - 1)) :=
    Sym.replicate_right_injective (by omega)
  rw [hbad, card_image_of_injective _ hinj, card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin] at hsplit
  rw [show 2 * (n - 1) = n + (n - 1) - 1 by omega]
  omega

end OMA.W283B

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_11051.main := OMA.W283B.sol
