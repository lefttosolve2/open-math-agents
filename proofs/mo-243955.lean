import OMAStatements.S_mo_243955
import Mathlib

namespace OMA.H243955

lemma tight (n k m : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (E : Fin n → Fin n → Prop)
    (a b : Fin m → Fin k ↪ Fin n)
    (hinj : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (hE : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hge : n * (n + 1 - k) ≤ m * k) :
    ∀ x, (Finset.univ.filter (fun p : Fin m × Fin k => a p.1 p.2 = x)).card = n + 1 - k ∧
      ∀ i j, a i j = x → ∀ z, ¬ E x z → ∃ l, l ≠ j ∧ b i l = z := by
  classical
  set deg : Fin n → ℕ := fun x =>
    (Finset.univ.filter (fun p : Fin m × Fin k => a p.1 p.2 = x)).card with hdeg
  -- the key local estimate at a vertex with a given matching edge
  have local_ : ∀ x i0 j0, a i0 j0 = x → deg x + (k - 1) ≤ n ∧
      (deg x + (k - 1) = n → ∀ z, ¬ E x z → ∃ l, l ≠ j0 ∧ b i0 l = z) := by
    intro x i0 j0 hx
    set S := Finset.univ.filter (fun p : Fin m × Fin k => a p.1 p.2 = x) with hS
    set I := S.image (fun p => b p.1 p.2) with hI
    set T := (Finset.univ.filter (fun l : Fin k => l ≠ j0)).image (b i0) with hT
    have hIc : I.card = deg x := by
      rw [hI, Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      apply hinj
      simp only [Prod.mk.injEq]
      exact ⟨hp.trans hq.symm, hpq⟩
    have hTc : T.card = k - 1 := by
      rw [hT, Finset.card_image_of_injective _ (b i0).injective, Finset.filter_ne' ,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint I T := by
      rw [Finset.disjoint_left]
      intro z hzI hzT
      simp only [hI, hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hzI
      simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
      obtain ⟨p, hp, rfl⟩ := hzI
      obtain ⟨l, hl, hbl⟩ := hzT
      have h1 : E (a p.1 p.2) (b p.1 p.2) := (hE _ _).2 ⟨p.1, p.2, rfl⟩
      rw [hp, ← hx, ← hbl, hind] at h1
      exact hl h1.symm
    have hcard : (I ∪ T).card = deg x + (k - 1) := by
      rw [Finset.card_union_of_disjoint hdisj, hIc, hTc]
    refine ⟨?_, ?_⟩
    · rw [← hcard]
      calc (I ∪ T).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    · intro heq z hz
      have huniv : I ∪ T = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard, heq, Fintype.card_fin]
      have hzm : z ∈ I ∪ T := by rw [huniv]; exact Finset.mem_univ z
      rcases Finset.mem_union.1 hzm with hzI | hzT
      · exfalso
        simp only [hI, hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          at hzI
        obtain ⟨p, hp, rfl⟩ := hzI
        exact hz ((hE _ _).2 ⟨p.1, p.2, by rw [hp]⟩)
      · simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
        exact hzT
  have hle : ∀ x, deg x ≤ n + 1 - k := by
    intro x
    by_cases h : ∃ p : Fin m × Fin k, a p.1 p.2 = x
    · obtain ⟨p, hp⟩ := h
      have := (local_ x p.1 p.2 hp).1
      omega
    · push_neg at h
      have : deg x = 0 := by
        simp only [hdeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies]
        exact h
      omega
  have hsum : ∑ x, deg x = m * k := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m × Fin k)))
      (t := (Finset.univ : Finset (Fin n))) (f := fun p => a p.1 p.2)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    rw [this]
  have hall : ∀ x, deg x = n + 1 - k := by
    have h1 : ∑ x, deg x = ∑ _x : Fin n, (n + 1 - k) := by
      apply le_antisymm (Finset.sum_le_sum fun x _ => hle x)
      rw [hsum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact hge
    intro x
    exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).1 h1 x (Finset.mem_univ x)
  intro x
  refine ⟨hall x, fun i j hx z hz => ?_⟩
  have := local_ x i j hx
  exact this.2 (by rw [hall x]; omega) z hz

end OMA.H243955

open OMA.H243955 in
theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  classical
  intro n k m hk3 hkn _ E a b hinj hE hind
  by_contra hcon
  push_neg at hcon
  have L := tight n k m (by omega) hkn.le E a b hinj hE hind hcon
  have R := tight n k m (by omega) hkn.le (fun y x => E x y) b a
    (by
      intro p q hpq
      apply hinj
      simp only [Prod.mk.injEq] at hpq ⊢
      exact ⟨hpq.2, hpq.1⟩)
    (by
      intro y x
      rw [hE]
      constructor
      · rintro ⟨i, j, h⟩; exact ⟨i, j, by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩
      · rintro ⟨i, j, h⟩; exact ⟨i, j, by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩)
    (by intro i j l; rw [hind]; exact eq_comm) hcon
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
      simp at hcon; omega
    · exact h
  let i : Fin m := ⟨0, hm⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  let j2 : Fin k := ⟨2, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have h02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
  have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
  set x := a i j0 with hx
  -- a second matching edge at x
  have hdeg := (L x).1
  have hcard : 1 < (Finset.univ.filter (fun p : Fin m × Fin k => a p.1 p.2 = x)).card := by
    rw [hdeg]; omega
  obtain ⟨⟨i', j'⟩, hp, hne⟩ := Finset.exists_mem_ne hcard (i, j0)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  -- y = b i j1 is a non-neighbour of x
  have hy : ¬ E x (b i j1) := by rw [hx, hind]; exact h01
  obtain ⟨l', hl', hbl'⟩ := (L x).2 i' j' hp (b i j1) hy
  -- x2 = a i j2 is a non-neighbour of y
  have hx2 : ¬ E (a i j2) (b i j1) := by rw [hind]; exact h12.symm
  obtain ⟨j2', hj2', haj2'⟩ := (R (b i j1)).2 i' l' hbl' (a i j2) hx2
  have hjj : j2' ≠ j' := by
    intro h
    rw [h, hp, hx] at haj2'
    exact h02 ((a i).injective haj2')
  -- z = b i' j' is a non-neighbour of x2
  have hz : ¬ E (a i j2) (b i' j') := by rw [← haj2', hind]; exact hjj
  obtain ⟨l, hl, hbl⟩ := (L (a i j2)).2 i j2 rfl (b i' j') hz
  have hE1 : E x (b i' j') := (hE _ _).2 ⟨i', j', by rw [hp]⟩
  rw [hx, ← hbl, hind] at hE1
  -- so (a i' j', b i' j') = (a i j0, b i j0)
  apply hne
  apply hinj
  simp only [Prod.mk.injEq]
  refine ⟨hp, ?_⟩
  rw [← hbl, ← hE1]
