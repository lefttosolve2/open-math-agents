import OMAReductions.R_oeis_a069748_R1

-- Credit: @sunidhiashtekar. The seven-leading branch is from @strantalis.
namespace OMA.R_oeis_a069748_R1_H1_R1
open OMA.S_oeis_a069748

/-- The remaining roots have no nonempty middle word isolated from the two
end sevens by the stated gaps. The bound depends on the word length. -/
def H1 : Prop := ∀ k d : ℕ, 10 ≤ k → k%10=7 → (Nat.digits 10 k).length=d+1 →
    (Nat.digits 10 (k^3)).length=3*d+3 → IsPalindrome10 k →
    (¬ ∃ p j u : ℕ, 3*j+4 ≤ p ∧ d=2*p+j ∧ 10^j ≤ u ∧ u<10*10^j ∧
      k=7+10^p*u+7*10^j*(10^p)^2) → ¬ IsPalindrome10 (k^3)

/-- Reflections at the first two middle-block positions give incompatible
digits, uniformly in the width of the middle word. -/
def H2 : Prop := ∀ j u : ℕ, let t := 10^j
    t ≤ u → u < 10*t → u%10 = u/t →
    (147*u)%10 = (147*u/(100*t))%10 →
    (1029*t+21*u^2)%10 ≠ ((1029*t+21*u^2)/(100*t^2))%10

theorem reflected {n i j : ℕ} (pal : IsPalindrome10 n)
    (h : (Nat.digits 10 n).length=i+j+1) :
    n/10^i%10 = n/10^j%10 := by
  let l := Nat.digits 10 n
  have hi : i < l.length := by dsimp [l]; omega
  have hj : j < l.length := by dsimp [l]; omega
  have e : l.reverse = l := pal
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10), ← Nat.getD_digits n j (by decide : 2 ≤ 10)]
  change l.getD i 0 = l.getD j 0
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have he : l.reverse[i]'(by simpa using hi) = l[i] := by simp [e]
  rw [List.getElem_reverse] at he
  have hindex : l.length-1-i=j := by dsimp [l]; omega
  simpa [hindex] using he.symm

theorem block_digit (B s i : ℕ) (ds : List ℕ) (hB : 0<B) (hs : 0<s)
    (hd : 10*s ∣ B) (valid : ∀ v ∈ ds, v<B) :
    Nat.ofDigits B ds/(B^i*s)%10 = (ds.drop i).headD 0/s%10 := by
  rw [← Nat.div_div_eq_div_mul, Nat.ofDigits_div_pow_eq_ofDigits_drop i hB ds valid]
  cases ds.drop i with
  | nil => simp
  | cons a rest =>
    obtain ⟨z,hz⟩ := hd
    simp only [Nat.ofDigits_cons, List.headD_cons]
    rw [show B*Nat.ofDigits B rest=s*(10*(z*Nat.ofDigits B rest)) by rw [hz]; ring,
      Nat.add_mul_div_left _ _ hs]
    omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a069748_R1.H1 := by
  intro residual arithmetic k d hk hend hlen hcube hpal pal
  by_cases sparse : ∃ p j u : ℕ, 3*j+4 ≤ p ∧ d=2*p+j ∧ 10^j ≤ u ∧ u<10*10^j ∧
      k=7+10^p*u+7*10^j*(10^p)^2
  · obtain ⟨p,j,u,gap,rfl,hu,hu',hkform⟩ := sparse
    let B := 10^p
    let t := 10^j
    have bt : 0<t := by positivity
    have bp : 0<B := by positivity
    change t ≤ u at hu
    change u < 10*t at hu'
    change k=7+B*u+7*t*B^2 at hkform
    have big : 10000*t^3 ≤ B := by
      change 10000*(10^j)^3 ≤ 10^p
      rw [← pow_mul, show (10000:ℕ)=10^4 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have small1 : t ≤ t^3 := by exact Nat.le_self_pow (by decide) t
    have small2 : t^2 ≤ t^3 := Nat.pow_le_pow_right bt (by decide)
    have u2 : u^2 ≤ (10*t)^2 := Nat.pow_le_pow_left hu'.le 2
    have u3 : u^3 ≤ (10*t)^3 := Nat.pow_le_pow_left hu'.le 3
    let ds := [343,147*u,1029*t+21*u^2,294*t*u+u^3,
      t*(1029*t+21*u^2),147*u*t^2,343*t^3]
    have valid : ∀ v ∈ ds, v<B := by
      intro v hv
      simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        nlinarith [Nat.mul_le_mul_right t u2,Nat.mul_le_mul_right t hu'.le,
          Nat.mul_le_mul_right (t^2) hu'.le, Nat.one_le_pow 3 t bt]
    have val : Nat.ofDigits B ds=k^3 := by rw [hkform]; simp [ds,Nat.ofDigits]; ring
    have db (m : ℕ) (h : m+1 ≤ p) : 10*10^m ∣ B := by
      change 10*10^m ∣ 10^p
      rw [← pow_succ']; exact pow_dvd_pow _ h
    have unit : 10*1 ∣ B := db 0 (by omega)
    have scale : 10*(100*t^3) ∣ B := by
      have e : 100*t^3=10^(3*j+2) := by dsimp [t]; rw [show 3*j+2=j*3+2 by omega,pow_add,pow_mul]; ring
      rw [e]; exact db _ (by omega)
    have dsroot : ∀ v ∈ [7,u,7*t], v<B := by
      intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> omega
    have rootval : Nat.ofDigits B [7,u,7*t]=k := by rw [hkform]; simp [Nat.ofDigits]; ring
    have uBound : u/t<10 := (Nat.div_lt_iff_lt_mul bt).2 (by omega)
    have rootMirror := reflected hpal (i:=p) (j:=p+j) (by omega)
    have rl := block_digit B 1 1 _ bp (by decide) unit dsroot
    have rr := block_digit B t 1 _ bp bt (db j (by omega)) dsroot
    rw [rootval] at rl rr
    simp [B,t,pow_add] at rl rr rootMirror
    have eu : u%10=u/t := (rl.symm.trans (rootMirror.trans rr)).trans (Nat.mod_eq_of_lt uBound)
    have high (i : ℕ) : 10^(i*p+3*j+2)=B^i*(100*t^3) := by
      dsimp [B,t]; rw [pow_add, pow_add, Nat.mul_comm i p, pow_mul, Nat.mul_comm 3 j, pow_mul]; ring
    have low (i : ℕ) : 10^(i*p)=B^i := by rw [Nat.mul_comm i p,pow_mul]
    have pair (i h : ℕ) (E : i+h=6) :
        (ds.drop i).headD 0%10 = (ds.drop h).headD 0/(100*t^3)%10 := by
      have e := reflected pal (i:=i*p) (j:=h*p+3*j+2) (by
        rw [hcube]; calc
          3*(2*p+j)+3 = 6*p+3*j+3 := by ring
          _ = _ := by rw [← E]; ring)
      rw [low,high] at e
      rw [←val] at e
      simpa only [mul_one,Nat.div_one] using
        ((block_digit B 1 i ds bp (by decide) unit valid).symm.trans
          (by simpa only [mul_one] using e.trans (block_digit B _ h ds bp (by positivity) scale valid)))
    have e1 := pair 1 5 (by decide)
    have e2 := pair 2 4 (by decide)
    change (147*u)%10=147*u*t^2/(100*t^3)%10 at e1
    change (1029*t+21*u^2)%10=t*(1029*t+21*u^2)/(100*t^3)%10 at e2
    rw [show 100*t^3=100*t*t^2 by ring,Nat.mul_div_mul_right _ _ (by positivity)] at e1
    rw [show 100*t^3=t*(100*t^2) by ring,Nat.mul_div_mul_left _ _ bt] at e2
    exact arithmetic j u hu hu' eu e1 e2
  · exact residual k d hk hend hlen hcube hpal sparse pal

end OMA.R_oeis_a069748_R1_H1_R1
