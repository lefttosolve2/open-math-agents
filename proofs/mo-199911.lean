import OMAStatements.S_mo_199911
namespace D8Shear

abbrev shear := OMA.S_mo_199911.shear
abbrev stableUnderShear := OMA.S_mo_199911.stableUnderShear

def axis : Submodule ℂ (ℂ × ℂ) where
  carrier := {x | x.2=0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy;change x.2+y.2=0;rw [hx,hy];simp
  smul_mem' := by intro c x hx;change c*x.2=0;rw [hx];simp

def fixedSecond : Subgroup ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) where
  carrier := {g | ∀ x,(g x).2=x.2}
  one_mem' := by intro x;rfl
  mul_mem' := by
    intro g h hg hh x
    change (g (h x)).2=x.2
    rw [hg,hh]
  inv_mem' := by
    intro g hg x
    have he := hg (g.symm x)
    change (g.symm x).2=x.2
    simpa only [LinearEquiv.apply_symm_apply] using he.symm

def e : ℂ × ℂ := (1,0)

lemma e_nonzero : e≠0 := by
  intro h
  have hh := congrArg Prod.fst h
  norm_num [e] at hh

lemma axis_nonzero : axis≠⊥ := by
  intro h
  have he : e∈axis := rfl
  rw [h] at he
  exact e_nonzero (by simpa using he)

lemma axis_proper : axis≠⊤ := by
  intro h
  have he : ((0,1) : ℂ × ℂ)∈axis := by rw [h];simp
  change (1:ℂ)=0 at he
  norm_num at he

lemma axis_invariant (g : Subgroup.zpowers shear) (x : ℂ × ℂ) (hx : x∈axis) : g.val x∈axis := by
  have hs : shear∈fixedSecond := by intro z;rfl
  have hg : g.val∈fixedSecond := (Subgroup.zpowers_le.mpr hs) g.property
  have hf : ∀ z,(g.val z).2=z.2 := hg
  change (g.val x).2=0
  rw [hf]
  exact hx

lemma e_mem (U : Submodule ℂ (ℂ × ℂ)) (hU : U≠⊥) (hS : stableUnderShear U) : e∈U := by
  obtain ⟨v,hv,hv0⟩ := U.ne_bot_iff.mp hU
  by_cases h2 : v.2=0
  · have h1 : v.1≠0 := by
      intro hh
      exact hv0 (Prod.ext hh h2)
    have hm := U.smul_mem (v.1)⁻¹ hv
    convert hm using 1 <;> ext <;> simp [e,h1,h2,smul_eq_mul]
  · have hs := U.sub_mem (hS v hv) hv
    have hm := U.smul_mem (v.2)⁻¹ hs
    convert hm using 1 <;> ext <;> simp [shear,OMA.S_mo_199911.shear,e,h2,smul_eq_mul]

lemma whole :
    (∃ U : Submodule ℂ (ℂ × ℂ),U≠⊥ ∧ U≠⊤ ∧
      ∀ g : Subgroup.zpowers shear,∀ x∈U,g.val x∈U) ∧
    (∀ U V : Submodule ℂ (ℂ × ℂ),U≠⊥ → V≠⊥ →
      stableUnderShear U → stableUnderShear V → ¬Disjoint U V) := by
  refine ⟨⟨axis,axis_nonzero,axis_proper,axis_invariant⟩,?_⟩
  intro U V hU hV hSU hSV hd
  have he : e∈U⊓V := ⟨e_mem U hU hSU,e_mem V hV hSV⟩
  have hz : e=0 := by simpa using hd.le_bot he
  exact e_nonzero hz
end D8Shear

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  exact D8Shear.whole
