import OMAStatements.S_mo_152578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hn i j
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩ hij
    apply c.valid huv
    rw [hu]
    exact e.injective (hij.trans hv.symm)
  · intro hij
    by_contra hno
    push Not at hno
    let C : G.Coloring {x : Fin n // e x ≠ j} := SimpleGraph.Coloring.mk
      (fun v => if h : e (c v) = j then ⟨i, hij⟩ else ⟨c v, h⟩) (by
        intro u v huv
        by_cases hu : e (c u) = j <;> by_cases hv : e (c v) = j
        · rw [dif_pos hu, dif_pos hv]
          exact absurd (e.injective (hu.trans hv.symm)) (c.valid huv)
        · rw [dif_pos hu, dif_neg hv]
          intro h
          exact hno v u huv.symm (congrArg Subtype.val h).symm hu
        · rw [dif_neg hu, dif_pos hv]
          intro h
          exact hno u v huv (congrArg Subtype.val h) hv
        · rw [dif_neg hu, dif_neg hv]
          intro h
          exact c.valid huv (congrArg Subtype.val h))
    have h1 := C.colorable.chromaticNumber_le
    have h2 : Fintype.card {x : Fin n // e x ≠ j} < n := by
      have := Fintype.card_subtype_lt (p := fun x => e x ≠ j) (x := e.symm j) (by simp)
      simpa using this
    have h3 := hn.trans h1
    norm_cast at h3
    omega
