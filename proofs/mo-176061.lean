import OMAStatements.S_mo_176061
import Mathlib

open Finset Relation

namespace OMA.S_mo_176061

theorem mem_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
  simp [inversions]

theorem swap_lt {n : ℕ} (i j : Fin n) (hij : j.val = i.val + 1) (x y : Fin n)
    (h1 : ¬ (x = i ∧ y = j)) (h2 : ¬ (x = j ∧ y = i)) :
    Equiv.swap i j x < Equiv.swap i j y ↔ x < y := by
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  by_cases hxi : x = i
  · subst hxi
    have hyj : y ≠ j := fun h => h1 ⟨rfl, h⟩
    by_cases hyi : y = x
    · subst hyi; simp
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyi hyj]
      simp only [Fin.lt_def]
      have : y.val ≠ j.val := fun h => hyj (Fin.ext h)
      have : y.val ≠ x.val := fun h => hyi (Fin.ext h)
      omega
  · by_cases hxj : x = j
    · subst hxj
      have hyi : y ≠ i := fun h => h2 ⟨rfl, h⟩
      by_cases hyj : y = x
      · subst hyj; simp
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyi hyj]
        simp only [Fin.lt_def]
        have : y.val ≠ i.val := fun h => hyi (Fin.ext h)
        have : y.val ≠ x.val := fun h => hyj (Fin.ext h)
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      by_cases hyi : y = i
      · subst hyi
        rw [Equiv.swap_apply_left]
        simp only [Fin.lt_def]
        have : x.val ≠ j.val := fun h => hxj (Fin.ext h)
        have : x.val ≠ y.val := fun h => hxi (Fin.ext h)
        omega
      · by_cases hyj : y = j
        · subst hyj
          rw [Equiv.swap_apply_right]
          simp only [Fin.lt_def]
          have : x.val ≠ i.val := fun h => hxi (Fin.ext h)
          have : x.val ≠ y.val := fun h => hxj (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]

theorem desc_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (hij : j.val = i.val + 1)
    (hp : p i < p j) :
    inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  ext ⟨a, b⟩
  rw [Finset.mem_insert, mem_inv, mem_inv]
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap]
  by_cases hab : (a, b) = (p i, p j)
  · simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    simp [hp, hlt]
  · have hab' : ¬ (a = p i ∧ b = p j) := by simpa using hab
    simp only [hab, false_or]
    by_cases hc : p.symm b = i ∧ p.symm a = j
    · obtain ⟨hb, ha⟩ := hc
      have hb' : b = p i := by rw [← hb]; simp
      have ha' : a = p j := by rw [← ha]; simp
      subst hb' ha'
      constructor
      · rintro ⟨h, _⟩; exact absurd (lt_trans h hp) (lt_irrefl _)
      · rintro ⟨h, _⟩; exact absurd (lt_trans h hp) (lt_irrefl _)
    · have hc2 : ¬ (p.symm b = j ∧ p.symm a = i) := by
        rintro ⟨hb, ha⟩
        apply hab'
        constructor
        · rw [← ha]; simp
        · rw [← hb]; simp
      rw [swap_lt i j hij _ _ hc hc2]

theorem not_mem_desc {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (hij : j.val = i.val + 1) :
    (p i, p j) ∉ inversions p := by
  rw [mem_inv]
  simp only [Equiv.symm_apply_apply, not_and, not_lt]
  intro _
  rw [Fin.le_iff_val_le_val]; omega

theorem desc_ssubset {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : descends p q) :
    inversions p ⊂ inversions q := by
  obtain ⟨i, j, hij, hp, rfl⟩ := h
  rw [desc_inv p i j hij hp]
  exact Finset.ssubset_insert (not_mem_desc p i j hij)

theorem eq_of_strictMono {n : ℕ} (g : Fin n → Fin n) (hg : StrictMono g)
    (hs : Function.Surjective g) (x : Fin n) : g x = x := by
  let e := StrictMono.orderIsoOfSurjective g hg hs
  have : e = OrderIso.refl _ := Subsingleton.elim _ _
  have h2 : e x = x := by rw [this]; rfl
  exact h2

theorem step {n : ℕ} (p q : Equiv.Perm (Fin n)) (hsub : inversions p ⊆ inversions q)
    (hne : p ≠ q) : ∃ i j : Fin n, j.val = i.val + 1 ∧ p i < p j ∧ (p i, p j) ∈ inversions q := by
  by_contra H
  push Not at H
  apply hne
  cases n with
  | zero => ext x; exact x.elim0
  | succ m =>
    have hmono : StrictMono (fun x => q.symm (p x)) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro k
      have hk : (k.succ).val = (k.castSucc).val + 1 := by simp
      have hne' : p k.castSucc ≠ p k.succ := by
        intro h; have := p.injective h
        have := congrArg Fin.val this; simp at this
      rcases lt_or_gt_of_ne hne' with hl | hl
      · have := H _ _ hk hl
        rw [mem_inv] at this
        simp only [not_and, not_lt] at this
        refine lt_of_le_of_ne (this hl) ?_
        intro h
        have := q.symm.injective h
        exact hne' this
      · have hin : (p k.succ, p k.castSucc) ∈ inversions p := by
          rw [mem_inv]
          refine ⟨hl, ?_⟩
          simp only [Equiv.symm_apply_apply]
          exact Fin.castSucc_lt_succ
        have := hsub hin
        rw [mem_inv] at this
        exact this.2
    have hs : Function.Surjective (fun x => q.symm (p x)) :=
      (q.symm.bijective.comp p.bijective).surjective
    ext x
    have := eq_of_strictMono _ hmono hs x
    have h2 := congrArg q this
    simp at h2
    rw [h2]

theorem conv {n : ℕ} : ∀ N : ℕ, ∀ p q : Equiv.Perm (Fin n),
    (inversions q).card = (inversions p).card + N → inversions p ⊆ inversions q →
    p = q ∨ TransGen descends p q := by
  intro N
  induction N with
  | zero =>
    intro p q hc hsub
    by_cases hpq : p = q
    · exact Or.inl hpq
    · exfalso
      obtain ⟨i, j, hij, hp, hm⟩ := step p q hsub hpq
      have h1 : inversions ((Equiv.swap i j).trans p) ⊆ inversions q := by
        rw [desc_inv p i j hij hp]; exact Finset.insert_subset hm hsub
      have h2 := Finset.card_le_card h1
      rw [desc_inv p i j hij hp, Finset.card_insert_of_notMem (not_mem_desc p i j hij)] at h2
      omega
  | succ N ih =>
    intro p q hc hsub
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      obtain ⟨i, j, hij, hp, hm⟩ := step p q hsub hpq
      have hd : descends p ((Equiv.swap i j).trans p) := ⟨i, j, hij, hp, rfl⟩
      have h1 : inversions ((Equiv.swap i j).trans p) ⊆ inversions q := by
        rw [desc_inv p i j hij hp]; exact Finset.insert_subset hm hsub
      have hc' : (inversions q).card = (inversions ((Equiv.swap i j).trans p)).card + N := by
        rw [desc_inv p i j hij hp, Finset.card_insert_of_notMem (not_mem_desc p i j hij)]
        omega
      rcases ih _ q hc' h1 with h | h
      · rw [← h]; exact TransGen.single hd
      · exact TransGen.head hd h

theorem part1 {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    TransGen descends p q ↔ inversions p ⊂ inversions q := by
  constructor
  · intro h
    induction h with
    | single h => exact desc_ssubset _ _ h
    | tail _ h ih => exact ih.trans (desc_ssubset _ _ h)
  · intro h
    have hc := Finset.card_le_card h.1
    rcases conv ((inversions q).card - (inversions p).card) p q (by omega) h.1 with h' | h'
    · subst h'; exact absurd h (lt_irrefl _)
    · exact h'


end OMA.S_mo_176061

open OMA.S_mo_176061

theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  refine ⟨fun p q => part1 p q, ?_⟩
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => TransGen descends pq.1 pq.2)
      (q := fun pq => inversions pq.1 ⊂ inversions pq.2) (fun pq => part1 pq.1 pq.2)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl
