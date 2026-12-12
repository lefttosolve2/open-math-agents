import OMAReductions.R_mo_191889_R1_H3_R1_H2_R5_H1_R1
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulEuclid.GaussianResidues
private theorem projection_square {F : Type*} [Field F] {A C x : F}
    (two : (2:F)≠0) (xn : x≠0) (rel : 2*x^2=A^3*C^2) :
    A≠0 ∧ C≠0 ∧ IsSquare (2*A) := by
  have nz : A^3*C^2≠0 := rel ▸ mul_ne_zero two (pow_ne_zero _ xn)
  obtain ⟨a,c⟩:=mul_ne_zero_iff.mp nz
  have an : A≠0 := by rintro rfl;simp at a
  have cn : C≠0 := by rintro rfl;simp at c
  refine ⟨an,cn,2*x/(A*C),?_⟩
  field_simp [an,cn]
  linear_combination -rel

theorem projected {b k x y : ℕ} (odd : Odd b) (kp : 0<k) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) : ∃ B W : GaussianInt, B.norm=b ∧ W.norm=k ∧
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
    ∀ p : ℕ,p.Prime → 2<p → p∣k →
      ∃ s : ZMod p, s*s= -1 ∧ (B.re:ZMod p)+B.im*s≠0 ∧ IsSquare (2*((B.re:ZMod p)+B.im*s)) := by
  obtain ⟨B,W,fac,nb,nk⟩:=OMA.R_mo_191889_R1_H3_R1.powerful_descent odd kp cop eq
  refine ⟨B,W,nb,nk,fac,?_⟩
  intro p prime large dvd
  letI : Fact p.Prime := ⟨prime⟩
  have two : (2:ZMod p)≠0 := by
    have h := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
    exact_mod_cast h
  have zk:=(ZMod.natCast_eq_zero_iff k p).mpr dvd
  have sum:=congrArg (fun v : ℕ=>(v:ZMod p)) eq
  push_cast at sum
  simp only [zk,zero_pow (by decide : 2≠0),mul_zero] at sum
  have no (a : (x:ZMod p)=0) (b : (y:ZMod p)=0) : False :=
    (Nat.not_coprime_of_dvd_of_dvd prime.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp a) ((ZMod.natCast_eq_zero_iff _ _).mp b)) cop
  have yn : (y:ZMod p)≠0 := fun hy=>no (by simpa [hy] using sum) hy
  have xn : (x:ZMod p)≠0 := fun hx=>no hx (by simpa [hx] using sum)
  let s:=(x:ZMod p)^2/y^2
  have ss : s*s= -1 := by dsimp [s];field_simp [yn];linear_combination sum
  let proj : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨s,by simpa using ss⟩
  have mapped:=congrArg proj fac
  rw [map_mul,map_pow,map_pow] at mapped
  let A:=(B.re:ZMod p)+B.im*s
  let C:=(W.re:ZMod p)+W.im*s
  change (((x:ℤ)^2:ℤ):ZMod p)+(((y:ℤ)^2:ℤ):ZMod p)*s=A^3*C^2 at mapped
  push_cast at mapped
  have yrel : (y:ZMod p)^2*s=x^2 := by dsimp [s];field_simp [yn]
  rw [yrel] at mapped
  obtain ⟨an,cn,⟨u,us⟩⟩:=projection_square two xn (show 2*(x:ZMod p)^2=A^3*C^2 by linear_combination mapped)
  exact ⟨s,ss,an,u,us⟩
end PowerfulEuclid.GaussianResidues

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R5_H1_R1.H2 := fun _ _ _ _ h k c eq=>PowerfulEuclid.GaussianResidues.projected h k c eq
