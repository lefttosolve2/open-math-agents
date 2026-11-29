import OMAStatements.S_mo_340006

open OMA.S_mo_340006

private lemma norm_bound (x y D : ℤ) (hx : -D ≤ x ∧ x ≤ D)
    (hy : -D ≤ y ∧ y ≤ D) (hd : -D ≤ x-y ∧ x-y ≤ D) :
    x^2 - x*y + y^2 ≤ D^2 := by
  have sq (z : ℤ) (h : -D ≤ z ∧ z ≤ D) : z^2 ≤ D^2 := by
    nlinarith [mul_nonneg (show 0 ≤ D-z by omega) (show 0 ≤ D+z by omega)]
  have h1 := sq x hx
  have h2 := sq y hy
  have h3 := sq (x-y) hd
  by_cases h : 0 ≤ x*y
  · by_cases k : x ≤ y
    · by_cases l : 0 ≤ x
      · nlinarith [mul_nonneg l (sub_nonneg.mpr k)]
      · by_cases t : 0 ≤ y
        · nlinarith [mul_nonneg (by omega : 0 ≤ -x) t]
        · nlinarith [mul_nonneg (by omega : 0 ≤ -y) (sub_nonneg.mpr k)]
    · by_cases l : 0 ≤ y
      · nlinarith [mul_nonneg l (by omega : 0 ≤ x-y)]
      · by_cases t : 0 ≤ x
        · nlinarith [mul_nonneg (by omega : 0 ≤ -y) t]
        · nlinarith [mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ x-y)]
  · nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p hp v hv
  classical
  constructor
  · intro A
    rw [pairSums, pow_two, ← Finset.card_product, Finset.card_image_iff]
    constructor
    · intro h a ha b hb c hc d hd hne he
      have hh := h (x₁ := (a,b)) (by simp [ha,hb]) (x₂ := (c,d)) (by simp [hc,hd])
      apply hne
      exact congrArg Prod.fst (hh (by dsimp; linear_combination he))
    · rintro h ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
      change v*a+b=v*c+d at he
      have hac : a = c := by
        by_contra hn
        exact h a ha b hb c hc d hd hn (by linear_combination he)
      subst c
      exact Prod.ext rfl (add_left_cancel he)
  · intro hc hn m hm hmp
    have hr : v^2+v+1 = 0 := by
      have hf : (v-1)*(v^2+v+1)=0 := by linear_combination hc
      exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hn)
    let D : ℤ := (m : ℤ)-1
    have sep (a b : Fin m × Fin m) (he : value v a = value v b)
        (bound : let x := (a.1.val:ℤ)-b.1.val; let y := (a.2.val:ℤ)-b.2.val
                 x^2-x*y+y^2 < p) : a = b := by
      let x := (a.1.val:ℤ)-b.1.val
      let y := (a.2.val:ℤ)-b.2.val
      change x^2-x*y+y^2 < (p:ℤ) at bound
      have he' : v*(x:ZMod p)+(y:ZMod p)=0 := by
        dsimp [x,y,value] at *
        push_cast
        linear_combination he
      have hz : ((x^2-x*y+y^2 : ℤ):ZMod p)=0 := by
        push_cast
        linear_combination (-(v+1)*(x:ZMod p)+(y:ZMod p))*he' + (x:ZMod p)^2*hr
      have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have nonneg : 0 ≤ x^2-x*y+y^2 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x-y)]
      have zero : x^2-x*y+y^2 = 0 := by
        by_contra h
        exact (not_le.mpr bound) (Int.le_of_dvd (lt_of_le_of_ne nonneg (Ne.symm h)) dvd)
      have hxy : x = 0 ∧ y = 0 := by
        constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x-y)]
      apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hxy <;> omega
    have limits (a b : Fin m) : -D ≤ (a.val:ℤ)-b.val ∧ (a.val:ℤ)-b.val ≤ D := by
      dsimp [D]; have := a.isLt; have := b.isLt; omega
    constructor
    · let tag (a : Fin m × Fin m) : Bool := decide (a.1.val ≤ a.2.val)
      let f (a : Fin m × Fin m) : ↥(intervalSums p m v) × Bool :=
        (⟨value v a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩, tag a)
      have hf : Function.Injective f := by
        intro a b hab
        apply sep a b (congrArg (fun t => t.1.val) hab)
        have ht : tag a = tag b := congrArg Prod.snd hab
        have ha := limits a.1 a.2
        have hb := limits b.1 b.2
        have ht' : (a.1.val ≤ a.2.val) ↔ (b.1.val ≤ b.2.val) := by simpa [tag] using ht
        have h := norm_bound _ _ D (limits a.1 b.1) (limits a.2 b.2) (by constructor <;> omega)
        have hpm : (m:ℤ)^2 < p := by exact_mod_cast hmp
        dsimp [D] at h
        dsimp
        nlinarith
      simpa [pow_two, Nat.mul_comm] using Fintype.card_le_of_injective f hf
    constructor
    · intro hl
      suffices hi : Function.Injective (value (m := m) v) by
        simp [intervalSums, Finset.card_image_of_injective _ hi, pow_two]
      intro a b he
      apply sep a b he
      let x := (a.1.val:ℤ)-b.1.val
      let y := (a.2.val:ℤ)-b.2.val
      have hx := limits a.1 b.1
      have hy := limits a.2 b.2
      have hp' : 3*D^2 < (p:ℤ) := by dsimp [D]; zify [show 1 ≤ m by omega] at hl; exact hl
      change -D ≤ x ∧ x ≤ D at hx
      change -D ≤ y ∧ y ≤ D at hy
      change x^2-x*y+y^2 < p
      have hxx := mul_nonneg (show 0 ≤ D-x by omega) (show 0 ≤ D+x by omega)
      have hyy := mul_nonneg (show 0 ≤ D-y by omega) (show 0 ≤ D+y by omega)
      nlinarith [sq_nonneg (x+y)]
    · let I := Finset.Icc (-D) D
      let g (uv : ℤ × ℤ) : ZMod p := v*(uv.1:ZMod p)+(uv.2:ZMod p)
      have sub : tripleSums p m v ⊆ (I ×ˢ I).image g := by
        intro z hz
        obtain ⟨⟨a,b,c⟩,_,rfl⟩ := Finset.mem_image.mp hz
        apply Finset.mem_image.mpr
        refine ⟨((b.val:ℤ)-a.val,(c.val:ℤ)-a.val), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (limits b a), Finset.mem_Icc.mpr (limits c a)⟩
        · dsimp [g]; push_cast
          linear_combination -(a.val:ZMod p)*hr
      have hi : I.card = 2*m-1 := by simp [I,Int.card_Icc,D]; omega
      simpa [hi,pow_two] using (Finset.card_le_card sub).trans Finset.card_image_le
