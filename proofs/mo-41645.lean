import OMAStatements.S_mo_41645

open OMA.S_mo_41645 in
theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  classical
  intro R _ _ _ S _
  have reflectUnits (h : ∀ x : R, x ≠ 0 → FactorsUniquely S x) (s : S)
      (hs : IsUnit (s:R)) : IsUnit s := by
    obtain ⟨_,y,_,hy⟩ := (h 1 one_ne_zero).1
    obtain ⟨u,hu⟩ := hs
    apply hy s ((u⁻¹:Rˣ)*y)
    rw [← hu,← mul_assoc]
    simp
  have iff' : (∀ x : R, x ≠ 0 → FactorsUniquely S x) ↔
      (∀ s : S, IsUnit (s:R) → IsUnit s) ∧ CoversIntersections S := by
    constructor
    · intro H
      refine ⟨reflectUnits H,?_⟩
      rintro s t x hx ⟨y,hy⟩ ⟨z,hz⟩
      have yn : y≠0 := by rintro rfl; simp [hy] at hx
      have zn : z≠0 := by rintro rfl; simp [hz] at hx
      obtain ⟨a,m,ham,hm⟩ := (H y yn).1
      obtain ⟨b,n,hbn,hn⟩ := (H z zn).1
      have h1 : ((s*a:S):R)*m=x := by rw [Subring.coe_mul,mul_assoc,ham,←hy]
      have h2 : ((t*b:S):R)*n=x := by rw [Subring.coe_mul,mul_assoc,hbn,←hz]
      obtain ⟨u,hu,_⟩ := (H x hx).2 _ _ _ _ h1 h2 hm hn
      exact ⟨t*b,⟨a*u,by rw [← mul_assoc,← hu]⟩,⟨b,rfl⟩,⟨n,h2.symm⟩⟩
    · rintro ⟨reflect,cover⟩
      have exist (x : R) (hx : x≠0) : ∃ s : S, ∃ y : R, (s:R)*y=x ∧ LeftPrimitive S y := by
        let I (y : R) := Ideal.span ({y} : Set R)
        have wf : WellFounded fun v u : R => I u < I v :=
          (inferInstance : WellFoundedGT (Submodule R R)).wf.onFun
        induction x using wf.induction with
        | h x ih =>
          by_cases prim : LeftPrimitive S x
          · exact ⟨1,x,one_mul _,prim⟩
          unfold LeftPrimitive at prim
          push_neg at prim
          obtain ⟨t,z,ht,nt⟩ := prim
          have zn : z≠0 := by rintro rfl; simp [←ht] at hx
          have lt' : I x < I z := by
            apply (lt_iff_le_not_ge).mpr
            refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨t,ht⟩),?_⟩
            intro le'
            obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp ((Ideal.span_singleton_le_iff_mem _).mp le')
            apply nt
            apply reflect
            apply isUnit_iff_exists_inv'.mpr
            refine ⟨u,mul_right_cancel₀ zn ?_⟩
            rw [mul_assoc,ht,hu,one_mul]
          obtain ⟨a,v,hav,hv⟩ := ih z lt' zn
          exact ⟨t*a,v,by rw [Subring.coe_mul,mul_assoc,hav,ht],hv⟩
      intro x hx
      refine ⟨exist x hx,?_⟩
      intro s t y z h1 h2 hy hz
      have sn : (s:R)≠0 := by intro h; simp [←h1,h] at hx
      have tn : (t:R)≠0 := by intro h; simp [←h2,h] at hx
      obtain ⟨v,⟨a,ha⟩,⟨b,hb⟩,⟨w,hw⟩⟩ := cover s t x hx ⟨y,h1.symm⟩ ⟨z,h2.symm⟩
      have ay : (a:R)*w=y := by
        apply mul_left_cancel₀ sn
        rw [← mul_assoc,← Subring.coe_mul,←ha,←hw,h1]
      have bz : (b:R)*w=z := by
        apply mul_left_cancel₀ tn
        rw [← mul_assoc,← Subring.coe_mul,←hb,←hw,h2]
      obtain ⟨u,hu⟩ := hy a w ay
      obtain ⟨k,hk⟩ := hz b w bz
      subst a b
      refine ⟨u*k⁻¹,?_,?_⟩
      · simpa [mul_assoc] using congrArg (fun a : S => a*(k⁻¹:Sˣ)) (hb.symm.trans ha)
      · rw [← ay,← bz]
        rw [← mul_assoc,← Subring.coe_mul]
        simp [mul_assoc]
  refine ⟨iff',?_⟩
  constructor
  · intro H
    have reflect := reflectUnits (fun x _ => H x)
    have onePrim : LeftPrimitive S 1 := fun s y h => reflect s (isUnit_iff_exists_inv.mpr ⟨y,h⟩)
    apply top_unique
    intro x _
    obtain ⟨s,y,h,hy⟩ := (H x).1
    obtain ⟨u,_,hu⟩ := (H 0).2 0 0 y 1 (zero_mul _) (zero_mul _) hy onePrim
    rw [mul_one] at hu
    rw [←h,hu]
    exact S.mul_mem s.property (u:S).property
  · rintro rfl x
    let lift (r : R) : (⊤ : Subring R) := ⟨r,trivial⟩
    have onePrim : LeftPrimitive (⊤ : Subring R) 1 := by
      intro s z hz
      exact isUnit_iff_exists_inv.mpr ⟨lift z,Subtype.ext hz⟩
    refine ⟨⟨lift x,1,mul_one _,onePrim⟩,?_⟩
    intro s t y z h1 h2 hy hz
    obtain ⟨u,hu⟩ := hy (lift y) 1 (mul_one _)
    obtain ⟨k,hk⟩ := hz (lift z) 1 (mul_one _)
    have eq' : s*(u : (⊤:Subring R))=t*(k : (⊤:Subring R)) := by rw [hu,hk]; exact Subtype.ext (h1.trans h2.symm)
    refine ⟨u*k⁻¹,?_,?_⟩
    · simpa [mul_assoc] using congrArg (fun c : (⊤ : Subring R) => c*(k⁻¹:((⊤:Subring R)ˣ))) eq'.symm
    · change (lift y:R) = _
      rw [← hu,show z = ((lift z : (⊤:Subring R)):R) from rfl,← hk]
      rw [← Subring.coe_mul]
      simp [mul_assoc]
