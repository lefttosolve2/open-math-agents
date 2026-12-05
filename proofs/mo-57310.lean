import OMAStatements.S_mo_57310
import Mathlib

/-!
# Infinite quotients of the (2,4,4) triangle group

The only infinite quotient, up to the quotient map being an isomorphism, is
the triangle group itself. The theorem `SquareTriangle.classification` gives
this statement for the actual presentation on two generators. The required
permutation calculation supplies the infinite-order translation.

For the converse, put c = b⁻¹, x = ab² and y = cxc⁻¹. The defining
relations say that c sends x to y and y to x⁻¹ by conjugation, and that x
and y commute. Every word therefore has the form xᵐ yⁿ cᵏ, 0 ≤ k < 4.
If a quotient kills a nonzero translation (u,v), it also kills (−v,u).
Integer combinations give both (D,0) and (0,D), for D = u²+v² > 0.
There are then at most 4D² distinct words in the quotient. If all
translations survive faithfully, conjugating the first basis translation
distinguishes all four rotation exponents, so all normal forms survive.

This is the two-dimensional quarter-turn case of the irreducible point-group
criterion for just infinite crystallographic groups. The proof below derives
it directly from the relators. See "Profinite rigidity of affine Coxeter
groups", Proposition 2.13 (https://d-nb.info/1377761940/34), and the original
question (https://mathoverflow.net/questions/57310).
-/

open OMA.S_mo_57310

private theorem squareAction : a^2 = 1 ∧ b^4 = 1 ∧ (a*b)^4 = 1 ∧
    ∀ n : ℕ, ((a*b^2)^n) (0,0) = (-(n:ℤ),-(n:ℤ)) := by
  have shift (x y : ℤ) : (a*b^2) (x,y) = (x-1,y-1) := by
    simp [a,b,pow_two,Equiv.Perm.mul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x,y⟩ <;> simp [a,pow_two,Equiv.Perm.mul_apply]
  · ext ⟨x,y⟩ <;> simp [b,pow_succ,Equiv.Perm.mul_apply]
  · ext ⟨x,y⟩ <;> simp [a,b,pow_succ,Equiv.Perm.mul_apply]
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, shift]
      push_cast
      congr 1 <;> omega

namespace SquareTriangle

abbrev Lattice := ℤ × ℤ

def turn (v : Lattice) : Lattice := (-v.2,v.1)

/-- A quotient of the square wallpaper group is covered by four translates
of the image of the translation lattice. A quarter-turn rotates that lattice. -/
structure Image (G : Type*) [Group G] where
  translation : Lattice →+ Additive G
  rotation : G
  conjugate (v : Lattice) :
    rotation * (translation v).toMul * rotation⁻¹ = (translation (turn v)).toMul
  cover (g : G) : ∃ (v : Lattice) (k : Fin 4), (translation v).toMul * rotation^k.val = g

namespace Image
variable {G : Type*} [Group G] (Q : Image G)

private theorem turn_ker {v : Lattice} (h : v ∈ Q.translation.ker) :
    turn v ∈ Q.translation.ker := by
  change Q.translation v = 0 at h
  change Q.translation (turn v) = 0
  apply Additive.toMul.injective
  rw [← Q.conjugate, h]
  simp

private theorem axial_periods {x y : ℤ} (h : (x,y) ∈ Q.translation.ker) :
    (x*x+y*y,0) ∈ Q.translation.ker ∧ (0,x*x+y*y) ∈ Q.translation.ker := by
  have h' := Q.turn_ker h
  change (-y,x) ∈ Q.translation.ker at h'
  have hx := Q.translation.ker.sub_mem (Q.translation.ker.zsmul_mem h x)
    (Q.translation.ker.zsmul_mem h' y)
  have hy := Q.translation.ker.add_mem (Q.translation.ker.zsmul_mem h y)
    (Q.translation.ker.zsmul_mem h' x)
  convert And.intro hx hy using 2 <;> ext <;> simp <;> ring

private theorem finite_of_period {D : ℤ} (hd : 0 < D)
    (hx : (D,0) ∈ Q.translation.ker) (hy : (0,D) ∈ Q.translation.ker) : Finite G := by
  let res (x : ℤ) : Fin D.toNat :=
    ⟨(x%D).toNat, (Int.toNat_lt (Int.emod_nonneg x hd.ne')).2 (by simpa [Int.toNat_of_nonneg hd.le] using Int.emod_lt_of_pos x hd)⟩
  let rep (p : (Fin D.toNat × Fin D.toNat) × Fin 4) : G :=
    (Q.translation ((p.1.1.val : ℤ), (p.1.2.val : ℤ))).toMul * Q.rotation^p.2.val
  apply Finite.of_surjective rep
  intro g
  obtain ⟨⟨x,y⟩, k, rfl⟩ := Q.cover g
  refine ⟨((res x,res y),k), ?_⟩
  dsimp [rep,res]
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')]
  suffices Q.translation (x%D,y%D) = Q.translation (x,y) by rw [this]
  have hk := Q.translation.ker.add_mem (Q.translation.ker.zsmul_mem hx (x/D))
    (Q.translation.ker.zsmul_mem hy (y/D))
  have ident : (x/D) • ((D,0) : Lattice) + (y/D) • ((0,D) : Lattice) =
      (x,y) - (x%D,y%D) := by
    ext <;> simp [mul_comm] <;> first | linarith [Int.emod_add_mul_ediv x D] | linarith [Int.emod_add_mul_ediv y D]
  rw [ident] at hk
  change Q.translation ((x,y) - (x%D,y%D)) = 0 at hk
  exact (sub_eq_zero.mp (by rwa [map_sub] at hk)).symm

theorem translations_injective [Infinite G] : Function.Injective Q.translation := by
  intro a b h
  have hk : a-b ∈ Q.translation.ker := by
    change Q.translation (a-b) = 0
    simp [h]
  by_contra ab
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  change (x-u,y-v) ∈ Q.translation.ker at hk
  have hd : 0 < (x-u)*(x-u)+(y-v)*(y-v) := by
    by_cases e : x=u
    · have f : y ≠ v := by intro f; exact ab (Prod.ext e f)
      simpa [e] using mul_self_pos.mpr (sub_ne_zero.mpr f)
    · nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr e), sq_nonneg (y-v)]
  obtain ⟨hx,hy⟩ := Q.axial_periods hk
  exact Infinite.not_finite (Q.finite_of_period hd hx hy)

private theorem rot_power (k : ℕ) (w : Lattice) :
    Q.rotation^k * (Q.translation w).toMul * (Q.rotation^k)⁻¹ =
      (Q.translation (turn^[k] w)).toMul := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_inv_rev, Function.iterate_succ_apply', ← Q.conjugate, ← ih]
    group

private theorem normal_conjugate (v : Lattice) (k : ℕ) (w : Lattice) :
    (Q.translation v).toMul * Q.rotation^k * (Q.translation w).toMul *
      ((Q.translation v).toMul * Q.rotation^k)⁻¹ = (Q.translation (turn^[k] w)).toMul := by
  rw [mul_inv_rev]
  have rearrange : ∀ a b c : G, (a*b)*c*(b⁻¹*a⁻¹) = a*(b*c*b⁻¹)*a⁻¹ := by
    intros; group
  rw [rearrange, Q.rot_power]
  have comm : (Q.translation v).toMul * (Q.translation (turn^[k] w)).toMul =
      (Q.translation (turn^[k] w)).toMul * (Q.translation v).toMul := by
    change (Q.translation v + Q.translation (turn^[k] w)).toMul = _
    rw [← map_add, add_comm, map_add]; rfl
  rw [comm]; group

/-- In an infinite quotient every translation and rotation normal form is distinct. -/
theorem normal_forms_injective [Infinite G] :
    Function.Injective (fun p : Lattice × Fin 4 => (Q.translation p.1).toMul * Q.rotation^p.2.val) := by
  rintro ⟨v,k⟩ ⟨u,l⟩ h
  change (Q.translation v).toMul * Q.rotation^k.val =
    (Q.translation u).toMul * Q.rotation^l.val at h
  have he := Q.normal_conjugate v k.val (1,0)
  rw [h,Q.normal_conjugate] at he
  have ht := Q.translations_injective (Additive.toMul.injective he)
  have orbit : ∀ i j : Fin 4, turn^[i.val] (1,0) = turn^[j.val] (1,0) → i = j := by decide
  have e : l = k := orbit l k ht
  subst l
  have hv := Q.translations_injective (Additive.toMul.injective (mul_right_cancel h))
  exact Prod.ext hv rfl

end Image

section Presentation
variable {G : Type*} [Group G] (a b : G)
variable (ha : a^2=1) (hb : b^4=1) (hab : (a*b)^4=1)

include ha hb hab in
/-- Derive the translations and their commutation from the triangle relators. -/
private theorem generators :
    let c := b⁻¹
    let x := a*b^2
    let y := MulAut.conj c x
    MulAut.conj c y = x⁻¹ ∧ Commute x y := by
  let c := b⁻¹
  let x := a*b^2
  let φ := MulAut.conj c
  let y := φ x
  change φ y = x⁻¹ ∧ Commute x y
  have hc : c^4=1 := by simp [c,inv_pow,hb]
  have ha' : a⁻¹ = a := by
    have h : a*a=1 := by simpa [pow_two] using ha
    exact (inv_eq_of_mul_eq_one_right h)
  have hy : φ y = x⁻¹ := by
    change b⁻¹*(b⁻¹*(a*b^2)*(b⁻¹)⁻¹)*(b⁻¹)⁻¹ = (a*b^2)⁻¹
    calc _ = (b⁻¹)^2*a*b^4 := by simp only [pow_succ,pow_zero,one_mul]; group
         _ = (a*b^2)⁻¹ := by rw [hb,mul_one,mul_inv_rev,← inv_pow,ha']
  refine ⟨hy,?_⟩
  have hx : φ x=y := rfl
  have hh : (x*c)^4=1 := by simpa [x,c,pow_two,mul_assoc] using hab
  have twist (z : G) : c*z=φ z*c := by change c*z=(c*z*c⁻¹)*c; group
  have twist2 (z : G) : c^2*z=φ (φ z)*c^2 := by
    calc _ = c*(c*z) := by simp only [pow_succ,pow_zero,one_mul]; group
         _ = (c*(φ z))*c := by rw [twist z,mul_assoc]
         _ = _ := by rw [twist]; simp only [pow_succ,pow_zero,one_mul]; group
  have hs : (x*c)^2=(x*y)*c^2 := by
    calc _ = x*(c*x)*c := by simp only [pow_succ,pow_zero,one_mul]; group
         _ = _ := by rw [twist x,hx]; simp only [pow_succ,pow_zero,one_mul]; group
  have h4 : (x*y)*(x⁻¹*y⁻¹)=1 := by
    calc _ = (x*y)*(x⁻¹*y⁻¹)*c^4 := by rw [hc,mul_one]
         _ = (x*y)*((φ (φ (x*y)))*c^2)*c^2 := by rw [map_mul,map_mul,hx,hy,map_inv,hx]; simp only [pow_succ,pow_zero,one_mul]; group
         _ = ((x*c)^2)^2 := by rw [← twist2,hs]; simp only [pow_succ,pow_zero,one_mul]; group
         _ = 1 := by simpa [← pow_mul] using hh
  change x*y=y*x
  calc x*y = ((x*y)*(x⁻¹*y⁻¹))*(y*x) := by group
       _ = y*x := by rw [h4,one_mul]

private def translations {x y : G} (h : Commute x y) : Lattice →+ Additive G where
  toFun v := Additive.ofMul (x^v.1*y^v.2)
  map_zero' := by simp
  map_add' v w := by
    apply Additive.toMul.injective
    change x^(v.1+w.1)*y^(v.2+w.2)= (x^v.1*y^v.2)*(x^w.1*y^w.2)
    rw [zpow_add,zpow_add]
    calc _ = x^v.1*(x^w.1*y^v.2)*y^w.2 := by group
         _ = _ := by rw [((h.zpow_left w.1).zpow_right v.2).eq]; group

include ha hb hab in
/-- Every group generated by a pair satisfying the triangle relations has
the four-coset square-lattice normal form. -/
def imageOfRelators (generate : Subgroup.closure ({a,b} : Set G) = ⊤) : Image G := by
  let c := b⁻¹
  let x := a*b^2
  let y := MulAut.conj c x
  obtain ⟨hy,hxy⟩ := generators a b ha hb hab
  change MulAut.conj c y = x⁻¹ at hy
  change Commute x y at hxy
  let T := translations hxy
  have hc : c^4=1 := by simp [c,inv_pow,hb]
  have conjT (v : Lattice) : c*(T v).toMul*c⁻¹ = (T (turn v)).toMul := by
    change MulAut.conj c (x^v.1 * y^v.2) = x^(-v.2)*y^v.1
    rw [map_mul,map_zpow,map_zpow,hy]
    change y^v.1*(x⁻¹)^v.2 = _
    rw [inv_zpow,zpow_neg]
    exact ((hxy.zpow_right v.1).zpow_left v.2).symm.inv_right.eq
  refine ⟨T,c,conjT,?_⟩
  let P (g : G) := ∃ (v : Lattice) (k : Fin 4), (T v).toMul*c^k.val=g
  have p0 : P 1 := ⟨0,0,by simp⟩
  have pc {g : G} : P g → P (c*g) := by
    rintro ⟨v,k,rfl⟩
    have rot : c*(T v).toMul=(T (turn v)).toMul*c := by rw [← conjT]; group
    have form : (T (turn v)).toMul*c^(k.val+1) = c*((T v).toMul*c^k.val) := by
      rw [← mul_assoc,rot,pow_succ']; group
    fin_cases k
    · exact ⟨turn v,1,form⟩
    · exact ⟨turn v,2,form⟩
    · exact ⟨turn v,3,form⟩
    · exact ⟨turn v,0,by simpa [hc] using form⟩
  have px {g : G} : P g → P (x*g) := by
    rintro ⟨v,k,rfl⟩
    refine ⟨(1,0)+v,k,?_⟩
    rw [map_add,toMul_add,mul_assoc]
    have e : (T (1,0)).toMul=x := by simp [T,translations]
    rw [e]
  have pa {g : G} (h : P g) : P (a*g) := by
    have he : x*(c*(c*g))=a*g := by dsimp [x,c]; simp only [pow_succ,pow_zero,one_mul]; group
    exact he ▸ px (pc (pc h))
  have pb {g : G} (h : P g) : P (b*g) := by
    have b3 : c*c*c=b := by
      calc c*c*c = b*c^4 := by dsimp [c]; simp only [pow_succ,pow_zero,one_mul]; group
           _ = b := by rw [hc,mul_one]
    simpa only [← mul_assoc,b3] using pc (pc (pc h))
  intro g
  have hg : g ∈ Subgroup.closure ({a,b} : Set G) := by rw [generate]; trivial
  apply Subgroup.closure_induction_left (p:=fun z _ => P z) p0 ?_ ?_ hg
  · intro z hz w _ hw
    rcases (by simpa using hz : z=a ∨ z=b) with eq | eq
    all_goals subst z
    · exact pa hw
    · exact pb hw
  · intro z hz w _ hw
    rcases (by simpa using hz : z=a ∨ z=b) with eq | eq
    all_goals subst z
    · have e : a⁻¹=a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
      rw [e]; exact pa hw
    · exact pc hw
end Presentation

/-- The (2,4,4) triangle group is just infinite. The formulation works for
any group generated by elements satisfying the listed relations. -/
theorem infinite_quotient_injective {G H : Type*} [Group G] [Group H] [Infinite H]
    (a b : G) (ha : a^2=1) (hb : b^4=1) (hab : (a*b)^4=1)
    (generate : Subgroup.closure ({a,b} : Set G) = ⊤)
    (f : G →* H) (surj : Function.Surjective f) : Function.Injective f := by
  let Q := imageOfRelators a b ha hb hab generate
  let R : Image H := {
    rotation := f Q.rotation
    translation := f.toAdditive.comp Q.translation
    conjugate := by
      intro v
      change f Q.rotation * f (Q.translation v).toMul * (f Q.rotation)⁻¹ =
        f (Q.translation (turn v)).toMul
      simpa only [map_mul,map_inv] using congrArg f (Q.conjugate v)
    cover := by
      intro h
      obtain ⟨g,rfl⟩ := surj h
      obtain ⟨v,k,rfl⟩ := Q.cover g
      exact ⟨v,k,by simp [map_mul,map_pow]⟩ }
  intro g h e
  obtain ⟨v,k,rfl⟩ := Q.cover g
  obtain ⟨u,l,rfl⟩ := Q.cover h
  simp only [map_mul,map_pow] at e
  have pair : (v,k) = (u,l) := @Image.normal_forms_injective H _ R _ (v,k) (u,l) e
  cases pair
  rfl

def relators : Set (FreeGroup Bool) :=
  {(FreeGroup.of false)^2, (FreeGroup.of true)^4, (FreeGroup.of false * FreeGroup.of true)^4}

abbrev Triangle := PresentedGroup relators

/-- The group defined by the presentation is infinite and has no proper infinite quotient. -/
theorem classification : Infinite Triangle ∧
    ∀ (H : Type*) [Group H] [Infinite H] (f : Triangle →* H),
      Function.Surjective f → Function.Injective f := by
  let A : Triangle := PresentedGroup.of false
  let B : Triangle := PresentedGroup.of true
  have ha : A^2=1 := by
    exact (map_pow (PresentedGroup.mk relators) (FreeGroup.of false) 2).symm.trans
      (PresentedGroup.one_of_mem (by simp [relators]))
  have hb : B^4=1 := by
    exact (map_pow (PresentedGroup.mk relators) (FreeGroup.of true) 4).symm.trans
      (PresentedGroup.one_of_mem (by simp [relators]))
  have hab : (A*B)^4=1 := by
    change ((PresentedGroup.mk relators) _ * (PresentedGroup.mk relators) _)^4 = 1
    rw [← map_mul,← map_pow]
    apply PresentedGroup.one_of_mem
    simp [relators]
  constructor
  · let perm : Bool → Equiv.Perm Lattice := fun t => if t then OMA.S_mo_57310.b else OMA.S_mo_57310.a
    obtain ⟨ea,eb,eab,moves⟩ := squareAction
    have respects : ∀ r ∈ relators, FreeGroup.lift perm r = 1 := by
      intro r hr
      rcases hr with h | h | h
      · subst r; simpa [perm] using ea
      · subst r; simpa [perm] using eb
      · change r = _ at h; subst r; simpa [perm] using eab
    let action := PresentedGroup.toGroup respects
    apply Infinite.of_injective (fun n : ℕ => (A*B^2)^n)
    intro n m h
    have eh := congrArg action h
    have hperm : (OMA.S_mo_57310.a*OMA.S_mo_57310.b^2)^n =
        (OMA.S_mo_57310.a*OMA.S_mo_57310.b^2)^m := by
      simpa [action,A,B,perm] using eh
    have coord := congrArg (fun p : Equiv.Perm Lattice => (p (0,0)).1) hperm
    simp only [moves] at coord
    omega
  · intro H _ _ f hf
    apply infinite_quotient_injective A B ha hb hab _ f hf
    have range_eq : Set.range (PresentedGroup.of : Bool → Triangle) = {A,B} := by
      ext g
      constructor
      · rintro ⟨t,rfl⟩; cases t <;> simp [A,B]
      · rintro (h|h)
        · exact ⟨false,h.symm⟩
        · exact ⟨true,(Set.mem_singleton_iff.mp h).symm⟩
    rw [← range_eq,PresentedGroup.closure_range_of]
end SquareTriangle

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := squareAction
