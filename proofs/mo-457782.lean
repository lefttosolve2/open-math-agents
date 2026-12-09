import OMAStatements.S_mo_457782
import Mathlib
open OMA.S_mo_457782
theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  intro k L _ _ _ _
  classical
  let s : L → AddMonoidAlgebra k L := fun l => AddMonoidAlgebra.single l 1
  let m (l : L) : Characters k L := ⟨s l, by
    constructor
    · simp [s]
    · intro i j
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all [s] <;> grind⟩
  have hinj : Function.Injective m := by
    intro i j h
    have hh := congrArg (fun x : Characters k L => x.1.coeff i) h
    change (s i).coeff i = (s j).coeff i at hh
    by_contra hn
    simp [s, Ne.symm hn] at hh
  have hsur : Function.Surjective m := by
    rintro ⟨f,hc,hd⟩
    have hn : ∃ i, f.coeff i ≠ 0 := by
      by_contra! h
      have hz : f.coeff = 0 := Finsupp.ext h
      simp [hz] at hc
    obtain ⟨i,hi⟩ := hn
    refine ⟨i, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_))⟩
    change (s i).coeff j = f.coeff j
    by_cases hij : i=j
    · subst j
      have hh : f.coeff i * f.coeff i = f.coeff i * 1 := by simpa using hd i i
      simp [s, mul_left_cancel₀ hi hh]
    · have hh := hd i j
      simp [hij, hi] at hh
      simp [s, hij,hh]
  refine ⟨Equiv.ofBijective m ⟨hinj,hsur⟩, fun _ => rfl, ?_⟩
  intro i j
  change s (i+j) = s i * s j
  simp [s, AddMonoidAlgebra.single_mul_single]
