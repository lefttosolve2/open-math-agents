import OMAStatements.S_mo_455928
import Mathlib

/-!
The first claim counts the pairs. For the second, count the edges of `s` in two ways: by left
endpoint the number of edges is `r` times the number of left vertices of positive degree, and by
right endpoint it is `r` times the number of right vertices of positive degree. As `r > 0` the two
numbers of vertices are equal, and the left one is at most `m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro s hL hR
    have h1 : s.card = ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have himg : s.filter (fun p => p.1 = i)
          = (Finset.univ.filter (fun j => (i, j) ∈ s)).image (fun j => (i, j)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, rfl⟩
          exact ⟨b, hab, rfl, rfl⟩
        · rintro ⟨j, hj, rfl, rfl⟩
          exact ⟨hj, rfl⟩
      rw [himg, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
      rfl
    have h2 : s.card = ∑ j : Fin (k * m), OMA.S_mo_455928.rightDeg s j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have himg : s.filter (fun p => p.2 = j)
          = (Finset.univ.filter (fun i => (i, j) ∈ s)).image (fun i => (i, j)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, rfl⟩
          exact ⟨a, hab, rfl, rfl⟩
        · rintro ⟨i, hi, rfl, rfl⟩
          exact ⟨hi, rfl⟩
      rw [himg, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      rfl
    have e1 : ∀ i, OMA.S_mo_455928.leftDeg s i
        = if 0 < OMA.S_mo_455928.leftDeg s i then r else 0 := by
      intro i
      rcases hL i with h | h
      · rw [h]
        simp
      · rw [h]
        simp [hr]
    have e2 : ∀ j, OMA.S_mo_455928.rightDeg s j
        = if 0 < OMA.S_mo_455928.rightDeg s j then r else 0 := by
      intro j
      rcases hR j with h | h
      · rw [h]
        simp
      · rw [h]
        simp [hr]
    have s1 : ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i
        = (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card * r := by
      calc ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i
          = ∑ i : Fin m, (if 0 < OMA.S_mo_455928.leftDeg s i then r else 0) :=
            Finset.sum_congr rfl (fun i _ => e1 i)
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have s2 : ∑ j : Fin (k * m), OMA.S_mo_455928.rightDeg s j
        = (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card * r := by
      calc ∑ j : Fin (k * m), OMA.S_mo_455928.rightDeg s j
          = ∑ j : Fin (k * m), (if 0 < OMA.S_mo_455928.rightDeg s j then r else 0) :=
            Finset.sum_congr rfl (fun j _ => e2 j)
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hLR : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card
        = (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card := by
      apply Nat.eq_of_mul_eq_mul_right hr
      rw [← s1, ← s2, ← h1, ← h2]
    have hle : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m := by
      calc (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    omega
