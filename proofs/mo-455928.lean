import OMAStatements.S_mo_455928
open OMA.S_mo_455928
namespace OMAAux_S_mo_455928

theorem main_aux : ∀ m k r : ℕ, 0 < r →
    (Finset.univ : Edges m k).card = k*m^2 ∧
    ∀ s : Edges m k,
      (∀ i, leftDeg s i = 0 ∨ leftDeg s i = r) →
      (∀ j, rightDeg s j = 0 ∨ rightDeg s j = r) →
      (Finset.univ.filter (fun i => 0 < leftDeg s i)).card +
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card ≤ 2*m  := by
  intro m k r hr
  refine ⟨?_, fun s hl hrr => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hL : s.card = ∑ i : Fin m, leftDeg s i := by
    have h1 : s.card = ∑ i : Fin m, (s.filter (fun p => p.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold leftDeg
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hp.2]
      exact hp.1
    · intro p hp q hq h
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨hj.2, rfl⟩, rfl⟩
  have hR : s.card = ∑ j : Fin (k*m), rightDeg s j := by
    have h1 : s.card = ∑ j : Fin (k*m), (s.filter (fun p => p.2 = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold rightDeg
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hp.2]
      exact hp.1
    · intro p hp q hq h
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨hi.2, rfl⟩, rfl⟩
  have key : ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, d i = 0 ∨ d i = r) →
      ∑ i, d i = (Finset.univ.filter (fun i => 0 < d i)).card * r := by
    intro n d hd
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < d i)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < d i), d i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have := (Finset.mem_filter.mp hi).2
      omega
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => 0 < d i), d i
        = ∑ _i ∈ Finset.univ.filter (fun i => 0 < d i), r := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have h3 := (Finset.mem_filter.mp hi).2
      rcases hd i with h | h
      · omega
      · exact h
    rw [h1, h2, add_zero, Finset.sum_const, smul_eq_mul]
  have e1 := key m (leftDeg s) hl
  have e2 := key (k*m) (rightDeg s) hrr
  have e3 : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card =
      (Finset.univ.filter (fun j => 0 < rightDeg s j)).card := by
    have : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
      rw [← e1, ← e2, ← hL, ← hR]
    exact Nat.eq_of_mul_eq_mul_right hr this
  have e4 : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  omega
end OMAAux_S_mo_455928

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by exact @OMAAux_S_mo_455928.main_aux
