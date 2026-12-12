import OMAStatements.S_mo_287528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287528.main := by
  constructor
  · intro R _ _ t f m ht h x
    constructor
    · rintro ⟨k,hk⟩
      have hv : f ∣ t^k*x := (dvd_mul_left f _).trans hk
      clear hk
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ',mul_assoc] at hv
        obtain ⟨y,hy⟩ := hv
        obtain ⟨z,rfl⟩ := h y ⟨_,hy.symm⟩
        apply ih
        refine ⟨z,mul_left_cancel₀ ht ?_⟩
        rw [hy]; ring
    · rintro ⟨y,rfl⟩
      exact ⟨m,y,by ring⟩
  · intro ι _ a b
    constructor
    · contrapose!
      intro h
      simp [min_eq_left (h _)]
    · rintro ⟨i,h⟩
      exact lt_of_lt_of_le (by omega : 0 < a i - min (a i) (b i))
        (Finset.single_le_sum (f:=fun j => a j - min (a j) (b j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
