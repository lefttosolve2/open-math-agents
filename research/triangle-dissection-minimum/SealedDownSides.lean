import NineSealedDown

open Set OMA.S_oeis_a290653
namespace TriLower

private theorem eq_cut_of_coords {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {x : Plane}
    (hi : b.coord i x = 1 - t i) (hj : b.coord j x = t i) (hk : b.coord k x = 0) :
    x = cutPoint b t i j := by
  apply b.ext_elem
  intro u
  have cases : u=i ∨ u=j ∨ u=k := by omega
  rcases cases with h|h|h <;> subst u <;> simp [cut_coord,ij,ij.symm,ik.symm,jk.symm,hi,hj,hk]

theorem SealedDownProfile.side_cuts {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane}
    {t : Fin 3 → ℝ} {S : E → Set Plane} {W : ∀ e, DownTriangle b (S e)} {i j k : Fin 3}
    (G : SealedDownProfile W t i j k) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (sealed : t i+t j=1) (larger : t j<t i) :
    (∀ e x, x ∈ S e → b.coord j x=0 → x=cutPoint b t i k ∨ x=cutPoint b t k i) ∧
    (∀ e x, x ∈ S e → b.coord i x=0 → x=cutPoint b t j k ∨ x=cutPoint b t k j) := by
  obtain ⟨ai,aj,ak⟩ := G.aCaps
  obtain ⟨bi,bj,bk,bg⟩ := G.bCaps
  obtain ⟨ci,cj,ck,_⟩ := G.cCaps
  constructor
  · intro e x hx h0
    obtain ⟨height,coords⟩ := (W e).boundary_caps (sub e) hx h0
    rcases G.exhaust e with rfl|rfl|rfl
    · exact Or.inl (eq_cut_of_coords ik ij jk.symm (by linarith [coords i ij]) (by linarith [coords k jk.symm]) h0)
    · exfalso; linarith
    · exact Or.inr (eq_cut_of_coords ik.symm jk.symm ij (by linarith [coords k jk.symm]) (by linarith [coords i ij]) h0)
  · intro e x hx h0
    obtain ⟨height,coords⟩ := (W e).boundary_caps (sub e) hx h0
    rcases G.exhaust e with rfl|rfl|rfl
    · exfalso; linarith [G.aWidth]
    · exact Or.inl (eq_cut_of_coords jk ij.symm ik.symm (by linarith [coords j ij.symm]) (by linarith [coords k ik.symm]) h0)
    · exact Or.inr (eq_cut_of_coords jk.symm ik.symm ij.symm (by linarith [coords k ik.symm]) (by linarith [coords j ij.symm]) h0)

end TriLower
