import OMAStatements.S_mo_143083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have back : (∀ i j, i ≠ j → 2 ∣ A i j + A j i) → ∀ P : Fin n → Fin n → ℤ,
      (∀ i j, P i j = P j i) → (∀ i, 2 ∣ P i i) → 2 ∣ OMA.S_mo_143083.period A P := by
    intro hA P hsym hdiag
    unfold OMA.S_mo_143083.period
    have hpt : ∀ i j, A i j * P i j = (if i < j then A i j * P i j else 0) +
        (if j < i then A i j * P i j else 0) + (if i = j then A i j * P i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · subst h; simp
      · simp [h, h.ne', not_lt.mpr h.le]
    have hre : ∑ i, ∑ j, A i j * P i j = ∑ i, ∑ j, ((if i < j then A i j * P i j else 0) +
        (if j < i then A i j * P i j else 0) + (if i = j then A i j * P i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    rw [hre]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then A i j * P i j else 0)]
    have e2 : ∑ i, ∑ j, ((if i < j then A i j * P i j else 0) + (if i < j then A j i * P j i else 0))
        = ∑ i, ∑ j, (if i < j then (A i j + A j i) * P i j else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hsym j i]; ring
    have e3 : (∑ i, ∑ j, (if i < j then A i j * P i j else 0)) +
        (∑ i, ∑ j, (if i < j then A j i * P j i else 0)) =
        ∑ i, ∑ j, (if i < j then (A i j + A j i) * P i j else 0) := by
      rw [← e2]; simp only [← Finset.sum_add_distrib]
    rw [e3]
    apply dvd_add
    · apply Finset.dvd_sum; intro i _; apply Finset.dvd_sum; intro j _
      split_ifs with h
      · exact Dvd.dvd.mul_right (hA i j h.ne) _
      · exact dvd_zero _
    · apply Finset.dvd_sum; intro i _; apply Finset.dvd_sum; intro j _
      split_ifs with h
      · subst h; exact Dvd.dvd.mul_left (hdiag i) _
      · exact dvd_zero _
  have fwd : ∀ i j, i ≠ j → OMA.S_mo_143083.period A
      (fun k l => (if k = i then (1:ℤ) else 0) * (if l = j then 1 else 0) +
        (if k = j then 1 else 0) * (if l = i then 1 else 0)) = A i j + A j i := by
    intro i j hij
    unfold OMA.S_mo_143083.period
    simp [mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  refine ⟨⟨fun h i j hij => ?_, fun h P hs hd => back h P hs hd⟩,
    ⟨fun h i j hij => ?_, fun h u v => back h _ (fun i j => by ring) (fun i => ⟨u i * v i, by ring⟩)⟩⟩
  · rw [← fwd i j hij]
    refine h _ (fun k l => by ring) (fun k => ?_)
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2] <;> first | exact hij | omega
  · rw [← fwd i j hij]
    exact h (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
