import AxisRowDegrees
import Mathlib.Data.Real.Basic
open Classical
namespace TriLower

theorem OrderedAxisRow.physical_rank {n D : ℕ} {w : Fin n→ℤ} (R : OrderedAxisRow D w)
    (pos : 0<D) (a : Fin n→ℝ) (p : Fin n≃Fin n)
    (lev : ∀ v,(R.height (R.tail v):ℝ)=(D:ℝ)*a (p v)) :
    ((Finset.univ.image a).erase 0).card=R.r := by
  classical
  let I := (Finset.univ.erase R.sink).erase R.source
  let F (i : Fin (R.r+2)) : ℝ := (R.height i:ℝ)/D
  have pd : (D:ℝ)≠0 := by exact_mod_cast pos.ne'
  have fi : Function.Injective F := by
    intro i j eq
    apply R.height.injective
    exact_mod_cast (div_left_inj' pd).mp eq
  have zero : F R.source=0 := by change (R.height R.source:ℝ)/D=0; rw [R.atSource,Int.cast_zero,zero_div]
  have val (v) : F (R.tail v)=a (p v) := by
    change _ / _ = _
    rw [lev,mul_comm,div_eq_iff pd]
  have image : I.image F=(Finset.univ.image a).erase 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ns,ht⟩ := Finset.mem_erase.mp hi
      obtain ⟨v,vh⟩ := (R.incidence i).resolve_left (Finset.mem_erase.mp ht).1
      exact Finset.mem_erase.mpr ⟨fun h=>ns (fi (h.trans zero.symm)),
        Finset.mem_image.mpr ⟨p v,Finset.mem_univ _,(val v).symm.trans (congrArg F vh)⟩⟩
    · intro hx
      obtain ⟨nz,hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
      let u := p.symm v
      have eq : F (R.tail u)=a v := by simpa [u] using val u
      refine Finset.mem_image.mpr ⟨R.tail u,Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr
        ⟨R.sinkOut _,Finset.mem_univ _⟩⟩,eq⟩
      intro us
      exact nz (eq.symm.trans ((congrArg F us).trans zero))
  rw [←image,Finset.card_image_of_injective _ fi]
  change ((Finset.univ.erase R.sink).erase R.source).card=R.r
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨R.endpoints_ne pos,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

end TriLower
