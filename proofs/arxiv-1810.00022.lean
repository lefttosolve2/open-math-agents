import OMAStatements.S_arxiv_1810_00022

namespace D8Gamma
open Matrix
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

def U (t : ℤ) : SL := ⟨!![1,t;0,1],by simp [Matrix.det_fin_two]⟩

lemma U_mul00 (t : ℤ) (h : SL) : (U t*h) 0 0=h 0 0+t*h 1 0 := by
  change ((!![1,t;0,1] : Matrix (Fin 2) (Fin 2) ℤ)*(h : Matrix (Fin 2) (Fin 2) ℤ)) _ _=_
  simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma U_mul10 (t : ℤ) (h : SL) : (U t*h) 1 0=h 1 0 := by
  change ((!![1,t;0,1] : Matrix (Fin 2) (Fin 2) ℤ)*(h : Matrix (Fin 2) (Fin 2) ℤ)) _ _=_
  simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma inv_mul10 (v g : SL) : (v⁻¹*g) 1 0= -v 1 0*g 0 0+v 0 0*g 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  change ((!![v 1 1,-v 0 1;-v 1 0,v 0 0] : Matrix (Fin 2) (Fin 2) ℤ)*
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0=_
  simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma whole : ∀ p : ℕ,p.Prime → ∀ H : Subgroup SL,
    CongruenceSubgroup.Gamma0 p ≤ H → H=CongruenceSubgroup.Gamma0 p ∨ H=⊤ := by
  intro p hp H hGamma
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hsub : H ≤ CongruenceSubgroup.Gamma0 p
  · exact Or.inl (le_antisymm hsub hGamma)
  · right
    obtain ⟨h,hh,hout⟩ := Set.not_subset.mp hsub
    have hc : (h 1 0 : ZMod p) ≠ 0 := by
      intro hz
      exact hout (CongruenceSubgroup.Gamma0_mem.mpr hz)
    apply top_unique
    intro g _
    by_cases hg : (g 1 0 : ZMod p)=0
    · exact hGamma (CongruenceSubgroup.Gamma0_mem.mpr hg)
    · obtain ⟨t,ht⟩ := ZMod.intCast_surjective
        ((g 0 0 : ZMod p)/(g 1 0 : ZMod p)-(h 0 0 : ZMod p)/(h 1 0 : ZMod p))
      have hu : U t ∈ H := by
        apply hGamma
        apply CongruenceSubgroup.Gamma0_mem.mpr
        change ((0 : ℤ) : ZMod p)=0
        simp
      have hv : U t*h ∈ H := H.mul_mem hu hh
      have hq : (U t*h)⁻¹*g ∈ H := by
        apply hGamma
        apply CongruenceSubgroup.Gamma0_mem.mpr
        rw [inv_mul10,U_mul10,U_mul00]
        push_cast
        rw [ht]
        field_simp [hc,hg]
        ring
      simpa only [mul_inv_cancel_left] using H.mul_mem hv hq
end D8Gamma
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := D8Gamma.whole
