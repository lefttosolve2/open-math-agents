import OMAStatements.S_mo_457782
open OMA.S_mo_457782
theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  intro k L _ _ _ _
  classical
  let m (l : L) : Characters k L := ⟨AddMonoidAlgebra.single l 1, by
    constructor
    · simp [Finsupp.sum_single_index]
    · intro i j; simp [Finsupp.single_apply]; grind⟩
  have hinj : Function.Injective m := fun i j h =>
    AddMonoidAlgebra.single_left_injective one_ne_zero (congrArg Subtype.val h)
  refine ⟨Equiv.ofBijective m ⟨hinj, ?_⟩, fun _ => rfl, fun i j => ?_⟩
  · rintro ⟨f, hc, hd⟩
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
      by_contra! h
      have hz : f.coeff = 0 := Finsupp.ext h
      simp [hz] at hc
    refine ⟨i, Subtype.ext ?_⟩
    ext j
    by_cases hij : i = j <;> simp [m, hij] <;> grind
  · change AddMonoidAlgebra.single (i+j) (1:k) = AddMonoidAlgebra.single i 1 * AddMonoidAlgebra.single j 1
    simp [AddMonoidAlgebra.single_mul_single]
