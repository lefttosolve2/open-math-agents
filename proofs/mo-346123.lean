import OMAStatements.S_mo_346123

namespace D8Smith
lemma whole (p x : ℤ) (hp : p ≠ 0) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,IsUnit U.det ∧ IsUnit V.det ∧
      U * !![p,0;x,p] * V=Matrix.diagonal ![(Int.gcd x p:ℤ),p^2/(Int.gcd x p:ℤ)] := by
  let g : ℤ := Int.gcd x p
  let X := x/g
  let P := p/g
  let u := Int.gcdA x p
  let v := Int.gcdB x p
  have hg : g ≠ 0 := by
    intro he
    have hd : g ∣ p := Int.gcd_dvd_right x p
    rw [he] at hd
    exact hp (by simpa using hd)
  have hx : X*g=x := Int.ediv_mul_cancel (Int.gcd_dvd_left x p)
  have hpg : P*g=p := Int.ediv_mul_cancel (Int.gcd_dvd_right x p)
  have hb : x*u+p*v=g := (Int.gcd_eq_gcd_ab x p).symm
  have hdet : v*P+u*X=1 := by
    apply mul_right_cancel₀ hg
    calc
      (v*P+u*X)*g=v*(P*g)+u*(X*g) := by ring
      _=1*g := by rw [hx,hpg];nlinarith [hb]
  have hbot : -X*p+P*x=0 := by
    rw [← hpg,← hx]
    ring
  have hq : p^2/g=P*p := by
    have hd : g ∣ p^2 := dvd_pow (Int.gcd_dvd_right x p) (by decide : (2:ℕ) ≠ 0)
    have hqg : (p^2/g)*g=p^2 := Int.ediv_mul_cancel hd
    apply mul_right_cancel₀ hg
    calc
      (p^2/g)*g=p^2 := hqg
      _=(P*p)*g := by rw [mul_assoc,mul_comm p g,← mul_assoc,hpg];ring
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![v,u;-X,P]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![1,-u*P;0,1]
  refine ⟨U,V,?_,?_,?_⟩
  · have he : U.det=1 := by simpa [U,Matrix.det_fin_two] using hdet
    rw [he];exact isUnit_one
  · norm_num [V,Matrix.det_fin_two]
  · have hUA : U * !![p,0;x,p]=!![g,u*p;0,P*p] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [U,Matrix.mul_apply,Fin.sum_univ_two]
      · nlinarith [hb]
      · simpa only [neg_mul] using hbot
    rw [hUA,hq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V,g,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply]
    calc
      -(g*(u*P))+u*p=u*(p-P*g) := by ring
      _=0 := by rw [hpg,sub_self,mul_zero]
end D8Smith

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  exact D8Smith.whole (p:ℤ) x (by exact_mod_cast hp.ne_zero)
