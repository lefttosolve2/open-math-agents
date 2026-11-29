import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477 Finset

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  let o : Grid m n := (0, 0)
  let l : Grid m n := (0, 1)
  let r : Grid m n := (1, 0)
  have hol : o ≠ l := by intro h; have := congrArg (fun p : Grid m n => p.2.val) h; simp [o, l] at this
  have hor : o ≠ r := by intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [o, r] at this
  have hlr : l ≠ r := by intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [l, r] at this
  have ha (x : Grid m n) : Adjacent o x ↔ x = l ∨ x = r := by
    rcases x with ⟨a, b⟩
    simp only [Adjacent, o, l, r, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  let all : Finset (Grid m n) := univ
  let deleted : Finset (Grid m n) := {o, l, r}
  let remainder := (all \ deleted).powersetCard k
  let good := evenSubsets m n (k + 2)
  let family (x : Grid m n) := remainder.image (fun s => insert o (insert x s))
  have havoid (s : Finset (Grid m n)) (hs : s ∈ remainder) :
      o ∉ s ∧ l ∉ s ∧ r ∉ s := by
    have sub := (mem_powersetCard.mp hs).1
    exact ⟨fun ho => (mem_sdiff.mp (sub ho)).2 (by simp [deleted]),
      fun hl => (mem_sdiff.mp (sub hl)).2 (by simp [deleted]),
      fun hr => (mem_sdiff.mp (sub hr)).2 (by simp [deleted])⟩
  have hx (x : Grid m n) (hxl : x = l ∨ x = r) :
      o ≠ x ∧ ∀ s ∈ remainder, x ∉ s := by
    rcases hxl with rfl | rfl
    · exact ⟨hol, fun s hs => (havoid s hs).2.1⟩
    · exact ⟨hor, fun s hs => (havoid s hs).2.2⟩
  have hcard (x : Grid m n) (hxl : x = l ∨ x = r) : (family x).card = remainder.card := by
    apply card_image_of_injOn
    intro s hs t ht h
    have hxs := (hx x hxl).2 s hs
    have hxt := (hx x hxl).2 t ht
    have hos := (havoid s hs).1
    have hot := (havoid t ht).1
    have h' := congrArg (fun z : Finset (Grid m n) => (z.erase o).erase x) h
    have h₁ : o ∉ insert x s := by simpa only [mem_insert, not_or] using And.intro (hx x hxl).1 hos
    have h₂ : o ∉ insert x t := by simpa only [mem_insert, not_or] using And.intro (hx x hxl).1 hot
    simpa only [erase_insert h₁, erase_insert h₂, erase_insert hxs, erase_insert hxt] using h' 
  have hneigh (x : Grid m n) (hxl : x = l ∨ x = r)
      (s : Finset (Grid m n)) (hs : s ∈ remainder) :
      ((insert o (insert x s)).filter (Adjacent o)) = {x} := by
    ext y
    have hso : o ∉ s := (havoid s hs).1
    have hsl : l ∉ s := (havoid s hs).2.1
    have hsr : r ∉ s := (havoid s hs).2.2
    simp only [mem_filter, mem_insert, mem_singleton, ha]
    rcases hxl with rfl | rfl <;> by_cases hy₁ : y = l <;> by_cases hy₂ : y = r <;>
      simp_all only [or_true, false_or, or_false, and_true, and_false] <;>
      subst y <;> simp_all [hol.symm, hor.symm]
  have hbad (x : Grid m n) (hxl : x = l ∨ x = r) :
      Disjoint good (family x) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht'
    have hp := (mem_filter.mp ht).2 o (mem_insert_self _ _)
    rw [hneigh x hxl s hs, card_singleton] at hp
    norm_num at hp
  have hboth : Disjoint (family l) (family r) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨s', hs', he⟩ := mem_image.mp ht'
    have hl : l ∈ insert o (insert l s) := mem_insert_of_mem (mem_insert_self _ _)
    rw [← he] at hl
    simp [hol.symm, hlr, (havoid s' hs').2.1] at hl
  have hsubset (x : Grid m n) (hxl : x = l ∨ x = r) :
      family x ⊆ all.powersetCard (k + 2) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    have ho : o ∉ insert x s := by
      simpa only [mem_insert, not_or] using And.intro (hx x hxl).1 (havoid s hs).1
    rw [card_insert_of_notMem ho,
      card_insert_of_notMem ((hx x hxl).2 s hs), (mem_powersetCard.mp hs).2]
  have hgood : good ⊆ all.powersetCard (k + 2) := filter_subset _ _
  have hu : good ∪ (family l ∪ family r) ⊆ all.powersetCard (k + 2) :=
    union_subset hgood (union_subset (hsubset l (Or.inl rfl)) (hsubset r (Or.inr rfl)))
  have h := card_le_card hu
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hbad l (Or.inl rfl), hbad r (Or.inr rfl)⟩),
    card_union_of_disjoint hboth, hcard l (Or.inl rfl), hcard r (Or.inr rfl), card_powersetCard] at h
  have hd : deleted.card = 3 := by simp [deleted, hol, hor, hlr]
  have ha' : all.card = (m + 2) * (n + 2) := by simp [all, Grid]
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), hd, ha'] at h
  change good.card ≤ _
  omega
