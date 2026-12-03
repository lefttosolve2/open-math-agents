import OMAStatements.S_mo_441345

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  open OMA.S_mo_441345 in
  classical
  intro G hn p
  constructor
  · rintro ⟨hA,hD⟩
    let mul (a b : G) := p [a,b]
    have left (a c : G) : ∃! b, mul a b = c := by simpa [mul] using hD [a] [] c (by simp)
    have right (b c : G) : ∃! a, mul a b = c := by simpa [mul] using hD [] [b] c (by simp)
    have assoc (a b c : G) : mul (mul a b) c = mul a (mul b c) := by
      have h₁ := hA [] [a,b] [c] (by simp)
      have h₂ := hA [a] [b,c] [] (by simp)
      simpa [mul] using h₁.symm.trans h₂
    let a : G := Classical.choice hn
    obtain ⟨e,he,_⟩ := right a a
    have one_left (x : G) : mul e x = x := by
      obtain ⟨b,hb,_⟩ := left a x
      rw [← hb,← assoc,he]
    have one_entry (x : G) : p [x] = x := by
      have h₁ : mul (p [x]) a = mul x a := by simpa [mul] using (hA [] [x] [a] (by simp)).symm
      obtain ⟨y,_,hy⟩ := right a (mul x a)
      exact (hy _ h₁).trans (hy _ rfl).symm
    let inv (x : G) := Classical.choose (right x e).exists
    have hi (x : G) : mul (inv x) x = e := Classical.choose_spec (right x e).exists
    letI : Mul G := ⟨mul⟩
    letI : One G := ⟨e⟩
    letI : Inv G := ⟨inv⟩
    let grp : Group G := Group.ofLeftAxioms assoc one_left hi
    refine ⟨grp,?_⟩
    letI : Group G := grp
    intro xs
    induction xs with
    | nil => simp
    | cons x tail ih =>
      intro hne
      cases tail with
      | nil => simpa using one_entry x
      | cons a as =>
        have hh := hA [x] (a::as) [] (by simp)
        simp only [List.append_nil,List.singleton_append] at hh
        rw [hh,List.prod_cons,← ih (by simp)]
        rfl
  · rintro ⟨grp,h⟩
    letI : Group G := grp
    constructor
    · intro left block right hb
      have h₁ : left ++ block ++ right ≠ [] := by
        intro he
        simpa [hb] using he
      rw [h _ h₁,h _ (by simp),h _ hb]
      simp [List.prod_append]
    · intro left right target _
      have he (g : G) : p (left ++ g :: right) = left.prod * g * right.prod := by
        rw [h _ (by simp)]
        simp [List.prod_append,mul_assoc]
      refine ⟨left.prod⁻¹ * target * right.prod⁻¹,?_ ,?_⟩
      · dsimp only
        rw [he]
        group
      · intro y hy
        rw [he] at hy
        calc
          y = left.prod⁻¹ * (left.prod * y * right.prod) * right.prod⁻¹ := by group
          _ = _ := by rw [hy]
