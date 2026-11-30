import OMAStatements.S_arxiv_2402_15621

open OMA.S_arxiv_2402_15621

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w hdiff heq v
  classical
  let sign : K := if c e u = c e v then -1 else 1
  let onSide (z : Fin k → V) := ∀ i, c e (z i) = c e v
  have difference (z : Fin k → V) :
      (cutDistance c u v z : K) - cutDistance c w v z =
        if onSide z then sign else 0 := by
    rw [cutDistance, cutDistance, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · by_cases h : onSide z
      · change (if c e u = c e v ∧ onSide z then 0 else 1) -
          (if c e w = c e v ∧ onSide z then 0 else 1) = _
        by_cases hu : c e u = c e v
        · have hw : c e w ≠ c e v := fun hw => hdiff (hu.trans hw.symm)
          simp [h, hu, hw, sign]
        · have hw : c e w = c e v := by
            cases hv : c e v <;> cases hu' : c e u <;> cases hw' : c e w <;>
              simp_all
          simp [h, hu, hw, sign]
      · change (if c e u = c e v ∧ onSide z then 0 else 1) -
          (if c e w = c e v ∧ onSide z then 0 else 1) = _
        simp [h]
    · intro f _ hf
      rw [heq f hf, sub_self]
    · simp
  change contracted k c x u v - contracted k c x w v =
    sign * (∑ a : V, if c e a = c e v then x a else 0)^k
  simp only [contracted, ← Finset.sum_sub_distrib, ← sub_mul, difference]
  rw [Fintype.sum_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_ite_zero]
  by_cases h : onSide z <;> simp [h, onSide] at *
