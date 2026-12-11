import OMAStatements.S_mo_457782
open OMA.S_mo_457782
theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  intro k L _ _ _ _
  classical
  let m (l : L) : Characters k L := ⟨AddMonoidAlgebra.single l 1, by
    constructor
    · change (Finsupp.single l (1:k)).sum _ = 1
      simp
    · intro i j
      change Finsupp.single l (1:k) i * Finsupp.single l (1:k) j = (if i=j then Finsupp.single l (1:k) i else 0)
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all <;> grind⟩
  have hinj : Function.Injective m := fun i j h =>
    AddMonoidAlgebra.single_left_injective one_ne_zero (congrArg Subtype.val h)
  have hsur : Function.Surjective m := by
    rintro ⟨f,hc,hd⟩
    have hn : ∃ i, f.coeff i ≠ 0 := by
      by_contra! h
      have hz : f.coeff = 0 := Finsupp.ext h
      simp [hz] at hc
    obtain ⟨i,hi⟩ := hn
    refine ⟨i, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_))⟩
    change Finsupp.single i (1:k) j = f.coeff j
    by_cases hij : i=j
    · subst j
      have hh : f.coeff i * f.coeff i = f.coeff i * 1 := by simpa using hd i i
      simp [mul_left_cancel₀ hi hh]
    · have hh := hd i j
      simp [hij, hi] at hh
      simp [hij,hh]
  refine ⟨Equiv.ofBijective m ⟨hinj,hsur⟩, fun _ => rfl, ?_⟩
  intro i j
  change AddMonoidAlgebra.single (i+j) (1:k) = AddMonoidAlgebra.single i 1 * AddMonoidAlgebra.single j 1
  simp [AddMonoidAlgebra.single_mul_single]
