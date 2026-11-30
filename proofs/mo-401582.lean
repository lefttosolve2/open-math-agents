import OMAStatements.S_mo_401582

open OMA.S_mo_401582
open scoped BigOperators

private theorem oddMoment (a : ℝ →₀ ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    moment a (2*k+1) = moment a (2*k) - h * quadraticValue a h k := by
  classical
  simp only [moment, quadraticValue, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  classical
  intro h d a b hh ha hb hdata
  let s := a.support ∪ b.support
  have hs : s.card ≤ 2*d :=
    (Finset.card_union_le a.support b.support).trans (by omega)
  have part (k : ℕ) (hk : k < s.card) : moment a k = moment b k := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact (hdata m (by omega)).1
    · rw [oddMoment a hh, oddMoment b hh]
      obtain ⟨hm, hv⟩ := hdata m (by omega)
      rw [hm, hv]
  let e := (Finset.equivFin s).symm
  let r : Fin s.card → ℝ := fun i => (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  have expand (a' : ℝ →₀ ℝ) (ha' : a'.support ⊆ s) (k : ℕ) :
      moment a' k = ∑ i : Fin s.card, a' (r i) * (r i)^k := by
    unfold moment Finsupp.sum
    rw [Finset.sum_subset ha' (fun x _ hx => by
      simp [Finsupp.notMem_support_iff.mp hx])]
    rw [← Finset.sum_attach s (fun x => a' x * x ^ k)]
    simpa [r] using (e.sum_comp (fun x : s => a' x.val * x.val ^ k)).symm
  have hzero : (fun i => a (r i) - b (r i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← expand a Finset.subset_union_left, ← expand b Finset.subset_union_right]
    exact sub_eq_zero.mpr (part i i.isLt)
  ext x
  by_cases hx : x ∈ s
  · have hval := congrFun hzero (e.symm ⟨x, hx⟩)
    exact sub_eq_zero.mp (by simpa [r] using hval)
  · have hxa : x ∉ a.support := fun hm => hx (Finset.mem_union_left _ hm)
    have hxb : x ∉ b.support := fun hm => hx (Finset.mem_union_right _ hm)
    rw [Finsupp.notMem_support_iff.mp hxa, Finsupp.notMem_support_iff.mp hxb]
