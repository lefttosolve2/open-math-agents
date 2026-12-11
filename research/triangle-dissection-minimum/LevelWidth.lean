import DownTriangle
import EightLevel
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem base_widths {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (D : DownTriangle b T) {k j : Fin 3} (jk : j≠k)
    (height : U.a k=D.a k)
    (eq : S ∩ {x | b.coord k x=U.a k} = T ∩ {x | b.coord k x=U.a k}) :
    U.a j=D.a j-D.g ∧ U.a j+U.g=D.a j := by
  obtain ⟨m,mj,mk⟩ : ∃ m : Fin 3, m≠j ∧ m≠k := by fin_cases j <;> fin_cases k <;> decide
  have u (r : Fin 3) (rk : r≠k) : U.v r ∈ T := by
    have h : U.v r ∈ S ∩ {x | b.coord k x=U.a k} :=
      ⟨(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r)),by simp [U.coords,Ne.symm rk]⟩
    exact (eq ▸ h).1
  have d (r : Fin 3) (rk : r≠k) : D.v r ∈ S := by
    have h : D.v r ∈ T ∩ {x | b.coord k x=U.a k} :=
      ⟨(Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r)),by simp [D.coords,Ne.symm rk,height]⟩
    exact (eq.symm ▸ h).1
  have lower : T ⊆ (b.coord j) ⁻¹' Ici (D.a j-D.g) := by
    apply (subset_of_eq D.hull).trans (convexHull_min _ (Convex.affine_preimage _ (convex_Ici _)))
    rintro _ ⟨r,rfl⟩
    change _ ≤ b.coord j (D.v r)
    rw [D.coords]; split_ifs <;> linarith [D.pos]
  have upper : S ⊆ (b.coord j) ⁻¹' Iic (U.a j+U.g) := by
    apply (subset_of_eq U.hull).trans (convexHull_min _ (Convex.affine_preimage _ (convex_Iic _)))
    rintro _ ⟨r,rfl⟩
    change b.coord j (U.v r) ≤ _
    rw [U.coords]; split_ifs <;> linarith [U.pos]
  have a := (U.mem_iff _).mp (d j jk) j
  have c : D.a j-D.g ≤ b.coord j (U.v m) := lower (u m mk)
  have e := (D.mem_iff _).mp (u j jk) j
  have f : b.coord j (D.v m) ≤ U.a j+U.g := upper (d m mk)
  simp [U.coords,D.coords,Ne.symm mj] at a c e f
  exact ⟨by linarith,by linarith⟩

end TriLower
