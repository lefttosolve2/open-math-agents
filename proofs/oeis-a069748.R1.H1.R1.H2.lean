import OMAReductions.R_oeis_a069748_R1_H1_R1

-- Credit: @sunidhiashtekar

namespace MiddleDigits

/-- The first digit a and two high quotient digits b and c lie in a fixed
finite box. Their necessary intervals have no joint residue solution. -/
private theorem casesTable : ∀ a : Fin 10, ∀ b : Fin 15, ∀ c : Fin 23,
    0<a.val → b.val%10 = 7*a.val%10 →
    147*a.val < 100*(b.val+1) → 100*b.val < 147*(a.val+1) →
    21*a.val^2 < 100*(c.val+1) →
    21609*100*c.val ≤ 103*21609+210000*(b.val+1)^2 →
    c.val%10 ≠ a.val^2%10 := by decide

set_option maxHeartbeats 1000000 in
theorem impossible (j u : ℕ) :
    let t := 10^j
    t ≤ u → u < 10*t → u%10 = u/t →
    (147*u)%10 = (147*u/(100*t))%10 →
    (1029*t+21*u^2)%10 ≠ ((1029*t+21*u^2)/(100*t^2))%10 := by
  intro t hu hu' eu eq₁ eq₂
  cases j with
  | zero =>
    change 1 ≤ u at hu
    change u < 10 at hu'
    change 147*u%10 = 147*u/100%10 at eq₁
    change (1029+21*u^2)%10 = (1029+21*u^2)/100%10 at eq₂
    interval_cases u <;> norm_num at *
  | succ j =>
    have ht : 10 ≤ t := by exact Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) (by omega)
    have ht0 : 0<t := by omega
    have tz : t%10=0 := by dsimp [t]; simp [pow_succ]
    let a := u/t
    let b := 147*u/(100*t)
    let c := (1029*t+21*u^2)/(100*t^2)
    have al : a*t≤u := Nat.div_mul_le_self _ _
    have au : u<(a+1)*t := by simpa [a,Nat.mul_comm] using Nat.lt_mul_div_succ u ht0
    have bl : b*(100*t)≤147*u := Nat.div_mul_le_self _ _
    have bu : 147*u<(b+1)*(100*t) := by simpa only [b,Nat.mul_comm (100*t)] using Nat.lt_mul_div_succ (147*u) (show 0<100*t by positivity)
    have cl : c*(100*t^2)≤1029*t+21*u^2 := Nat.div_mul_le_self _ _
    have cu : 1029*t+21*u^2<(c+1)*(100*t^2) := by simpa only [c,Nat.mul_comm (100*t^2)] using Nat.lt_mul_div_succ (1029*t+21*u^2) (show 0<100*t^2 by positivity)
    have a10 : a<10 := (Nat.div_lt_iff_lt_mul ht0).2 hu'
    have a0 : 0<a := (Nat.div_pos hu ht0)
    have la : 147*a<100*(b+1) := Nat.lt_of_mul_lt_mul_right (a:=t) (by nlinarith only [al,bu])
    have ub : 100*b<147*(a+1) := Nat.lt_of_mul_lt_mul_right (a:=t) (by nlinarith only [au,bl])
    have b15 : b<15 := by omega
    have ca : 21*a^2<100*(c+1) := Nat.lt_of_mul_lt_mul_right (a:=t^2)
      (by nlinarith only [Nat.pow_le_pow_left al 2,cu,Nat.zero_le (1029*t)])
    have small : 1029*t ≤ 103*t^2 := by nlinarith only [Nat.mul_le_mul_right t ht,Nat.zero_le t]
    have cb : 21609*100*c ≤ 103*21609+210000*(b+1)^2 :=
      Nat.le_of_mul_le_mul_right (c:=t^2) (by nlinarith only [Nat.pow_le_pow_left bu.le 2,cl,small]) (by positivity)
    have c23 : c<23 := Nat.lt_of_mul_lt_mul_right (a:=100*t^2)
      (by nlinarith only [Nat.pow_le_pow_left hu'.le 2,small,cl,show 0<t^2 by positivity])
    have mod₁ : b%10=7*a%10 := by
      change 147*u%10 = b%10 at eq₁
      rw [Nat.mul_mod, eu] at eq₁
      simpa [a,Nat.mul_mod] using eq₁.symm
    have mod₂ : c%10=a^2%10 := by
      change (1029*t+21*u^2)%10=c%10 at eq₂
      calc
        c%10 = (1029*t+21*u^2)%10 := eq₂.symm
        _ = a^2%10 := by
          rw [Nat.add_mod, Nat.mul_mod 1029, tz, Nat.mul_mod 21, Nat.pow_mod, eu]
          simp [a]
    exact casesTable ⟨a,a10⟩ ⟨b,b15⟩ ⟨c,c23⟩ a0 mod₁ la ub ca cb mod₂

end MiddleDigits

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1.H2 := MiddleDigits.impossible
