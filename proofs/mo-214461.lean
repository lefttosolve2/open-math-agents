import OMAStatements.S_mo_214461

namespace OMA.X_mo_214461
open OMA.S_mo_214461

theorem inv_erase {N p : ℕ} (A : Finset (Fin N)) (family : Fin N → Fin p) (x : Fin N)
    (hx : x ∈ A) :
    inventory (A.erase x) family =
      fun t => if t = family x then inventory A family t - 1 else inventory A family t := by
  funext t
  unfold inventory
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem]
    simp [hx, h]
  · rw [Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, not_and]
    intro _ h'
    exact h (h'.symm)

theorem gen {N p : ℕ} (family : Fin N → Fin p) :
    ∀ (k : ℕ) (A : Finset (Fin N)) (i : Fin p) (s : ℤ),
      ((words k A).filter (fun w => changes family i w = s)).card =
        count k (inventory A family) i s := by
  intro k
  induction k with
  | zero =>
    intro A i s
    simp only [words, count, Finset.filter_singleton, changes]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  | succ k ih =>
    intro A i s
    simp only [words, count]
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · have step : ∀ x ∈ A, (((words k (A.erase x)).image (List.cons x)).filter
          (fun w => changes family i w = s)).card =
          count k (fun t => if t = family x then inventory A family t - 1
            else inventory A family t) (family x) (s - if i = family x then 0 else 1) := by
        intro x hx
        rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
        rw [← inv_erase A family x hx, ← ih]
        congr 1
        apply Finset.filter_congr
        intro w _
        simp only [changes]
        constructor <;> intro h <;> omega
      rw [Finset.sum_congr rfl step]
      rw [← Finset.sum_fiberwise A family]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_const_nat (m := count k (fun t => if t = j then
          inventory A family t - 1 else inventory A family t) j (s - if i = j then 0 else 1))]
      · rfl
      · intro x hx
        rw [(Finset.mem_filter.mp hx).2]
    · intro x _ y _ hxy
      rw [Function.onFun]
      apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw2
      exact hxy (List.cons_eq_cons.mp hb).1.symm

end OMA.X_mo_214461

open OMA.X_mo_214461 OMA.S_mo_214461 in
theorem OMA.solution : type_of% @OMA.S_mo_214461.main := by
  intro N p q s family first _
  cases q with
  | zero => simp [words]
  | succ k =>
    simp only
    rw [← gen family k (Finset.univ.erase first) (family first) (s : ℤ)]
    rw [← Finset.card_image_of_injective ((words k (Finset.univ.erase first)).filter
      (fun w => changes family (family first) w = (s : ℤ))) (List.cons_injective (a := first))]
    congr 1
    ext w
    simp only [words, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨x, a, ha, rfl⟩, hh, hc⟩
      simp at hh
      subst hh
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      simpa [changes] using hc
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
      refine ⟨⟨first, a, ha, rfl⟩, by simp, ?_⟩
      simpa [changes] using hc
