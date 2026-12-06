import OMAStatements.S_arxiv_2609_31907

namespace D8TriangleGroup
variable {G : Type*} [Group G]
lemma prod_replace (P Q : List G) {x y z t : G} (h : x*y=z*t) :
    (P++[x,y]++Q).prod=(P++[z,t]++Q).prod := by
  simpa only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using
    congrArg (fun v => P.prod*v*Q.prod) h
lemma commUV (a b c : G) (hbc : b*c=a^2) (hca : c*a=b^2) (hab : a*b=c^2) :
    Commute (a*c*b) (b*a*c) := by
  have h1 : b*c=a*a := by simpa only [pow_two] using hbc
  have h2 : c*a=b*b := by simpa only [pow_two] using hca
  have h3 : a*b=c*c := by simpa only [pow_two] using hab
  have hw : [a,c,b,b,a,c].prod=[b,a,c,a,c,b].prod := by
    calc
      [a,c,b,b,a,c].prod=[a,c,c,a,a,c].prod := prod_replace [a,c] [a,c] h2.symm
      _=[a,a,b,a,a,c].prod := prod_replace [a] [a,a,c] h3.symm
      _=[b,c,b,a,a,c].prod := prod_replace [] [b,a,a,c] h1.symm
      _=[b,c,b,b,c,c].prod := prod_replace [b,c,b] [c] h1.symm
      _=[b,c,c,a,c,c].prod := prod_replace [b,c] [c,c] h2.symm
      _=[b,a,b,a,c,c].prod := prod_replace [b] [a,c,c] h3.symm
      _=[b,a,b,a,a,b].prod := prod_replace [b,a,b,a] [] h3.symm
      _=[b,a,b,b,c,b].prod := prod_replace [b,a,b] [b] h1.symm
      _=[b,a,c,a,c,b].prod := prod_replace [b,a] [c,b] h2.symm
  change (a*c*b)*(b*a*c)=(b*a*c)*(a*c*b)
  simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hw
lemma rotateUV (a b c : G) (hbc : b*c=a^2) (hca : c*a=b^2) (hab : a*b=c^2) :
    a*(a*c*b)=(b*a*c)*a := by
  have h1 : b*c=a*a := by simpa only [pow_two] using hbc
  have h2 : c*a=b*b := by simpa only [pow_two] using hca
  have h3 : a*b=c*c := by simpa only [pow_two] using hab
  have hw : [a,a,c,b].prod=[b,a,c,a].prod := by
    calc
      [a,a,c,b].prod=[b,c,c,b].prod := prod_replace [] [c,b] h1.symm
      _=[b,a,b,b].prod := prod_replace [b] [b] h3.symm
      _=[b,a,c,a].prod := prod_replace [b,a] [] h2.symm
  simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hw
lemma rotateVW (a b c : G) (hbc : b*c=a^2) (hca : c*a=b^2) (hab : a*b=c^2) :
    a*(b*a*c)=(c*b*a)*a := by
  have h1 : b*c=a*a := by simpa only [pow_two] using hbc
  have h2 : c*a=b*b := by simpa only [pow_two] using hca
  have h3 : a*b=c*c := by simpa only [pow_two] using hab
  have hw : [a,b,a,c].prod=[c,b,a,a].prod := by
    calc
      [a,b,a,c].prod=[c,c,a,c].prod := prod_replace [] [a,c] h3
      _=[c,b,b,c].prod := prod_replace [c] [c] h2
      _=[c,b,a,a].prod := prod_replace [c,b] [] h1
  simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hw
end D8TriangleGroup

namespace D8TriangleGroup
variable {G : Type*} [Group G]
lemma triple_comm (a b c : G) (hab : Commute a b) (hbc : Commute b c) (hca : Commute c a) :
    IsMulCommutative (Subgroup.closure ({a,b,c} : Set G)) := by
  apply Subgroup.isMulCommutative_closure
  intro x hx y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | rfl | exact hab.eq | exact hab.symm.eq | exact hbc.eq | exact hbc.symm.eq |
      exact hca.eq | exact hca.symm.eq
lemma all_of_ab (a b c : G) (hbc : b*c=a^2)
    (hgen : Subgroup.closure ({a,b,c} : Set G)=⊤) (hab : Commute a b) :
    ∀ x y : G,x*y=y*x := by
  have hc : c=b⁻¹*a^2 := by
    calc c=b⁻¹*(b*c) := by simp
         _=b⁻¹*a^2 := by rw [hbc]
  have hac : Commute a c := by
    rw [hc]
    exact hab.inv_right.mul_right ((Commute.refl a).pow_right 2)
  have hbc' : Commute b c := by
    rw [hc]
    exact (Commute.refl b).inv_right.mul_right (hab.symm.pow_right 2)
  letI : IsMulCommutative (Subgroup.closure ({a,b,c} : Set G)) :=
    triple_comm a b c hab hbc' hac.symm
  intro x y
  have hx : x ∈ Subgroup.closure ({a,b,c} : Set G) := by rw [hgen];trivial
  have hy : y ∈ Subgroup.closure ({a,b,c} : Set G) := by rw [hgen];trivial
  exact setLike_mul_comm hx hy
lemma case_a (a b c : G) (hbc : b*c=a^2) (hca : c*a=b^2) (hab : a*b=c^2)
    (hgen : Subgroup.closure ({a,b,c} : Set G)=⊤)
    (ha : a ∈ Subgroup.closure ({a*c*b,b*a*c,c*b*a} : Set G)) :
    ∀ x y : G,x*y=y*x := by
  let U := a*c*b
  let V := b*a*c
  let W := c*b*a
  let H := Subgroup.closure ({U,V,W} : Set G)
  change a ∈ H at ha
  letI : IsMulCommutative H := triple_comm U V W
    (commUV a b c hbc hca hab) (commUV b c a hca hab hbc) (commUV c a b hab hbc hca)
  have huH : U ∈ H := Subgroup.subset_closure (by simp)
  have hvH : V ∈ H := Subgroup.subset_closure (by simp)
  have hau : a*U=U*a := setLike_mul_comm ha huH
  have hav : a*V=V*a := setLike_mul_comm ha hvH
  have hUV : U=V := mul_right_cancel (hau.symm.trans (rotateUV a b c hbc hca hab))
  have hVW : V=W := mul_right_cancel (hav.symm.trans (rotateVW a b c hbc hca hab))
  have hH : H=Subgroup.closure ({U} : Set G) := by
    dsimp only [H]
    rw [← hVW,← hUV]
    simp
  have hbu : b*U=U*b := by
    calc b*U=V*b := by simp only [U,V,mul_assoc]
         _=U*b := by rw [← hUV]
  have hcent : Subgroup.closure ({U} : Set G) ≤ Subgroup.centralizer {b} := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have he : x=U := Set.mem_singleton_iff.mp hx
    subst x
    exact Subgroup.mem_centralizer_singleton_iff.mpr hbu.symm
  have hab' : Commute a b :=
    Subgroup.mem_centralizer_singleton_iff.mp (hcent (hH ▸ ha))
  exact all_of_ab a b c hbc hgen hab'
lemma cyclic_set (a b c : G) : ({b,c,a} : Set G)={a,b,c} := by
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto
lemma whole : ∀ (G : Type) [Group G] (a b c : G),b*c=a^2 → c*a=b^2 → a*b=c^2 →
    Subgroup.closure ({a,b,c} : Set G)=⊤ →
    (a ∈ Subgroup.closure ({a*c*b,b*a*c,c*b*a} : Set G) ∨
      b ∈ Subgroup.closure ({a*c*b,b*a*c,c*b*a} : Set G) ∨
      c ∈ Subgroup.closure ({a*c*b,b*a*c,c*b*a} : Set G)) → ∀ x y : G,x*y=y*x := by
  intro G _ a b c hbc hca hab hgen hor
  rcases hor with ha|hb|hc
  · exact case_a a b c hbc hca hab hgen ha
  · apply case_a b c a hca hab hbc
    · rw [cyclic_set a b c]
      exact hgen
    · rw [cyclic_set (a*c*b) (b*a*c) (c*b*a)]
      exact hb
  · apply case_a c a b hab hbc hca
    · rw [cyclic_set b c a,cyclic_set a b c]
      exact hgen
    · rw [cyclic_set (b*a*c) (c*b*a) (a*c*b),cyclic_set (a*c*b) (b*a*c) (c*b*a)]
      exact hc
end D8TriangleGroup

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := D8TriangleGroup.whole
