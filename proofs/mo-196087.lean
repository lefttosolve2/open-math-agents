import OMAStatements.S_mo_196087

namespace OMA.X_mo_196087

private theorem decompose :
    Function.Bijective (fun p : ℕ × ℕ => 2 ^ p.2 * (2 * p.1 + 1) - 1) := by
  have expo (m k : ℕ) : (2^k * (2*m+1)).factorization 2 = k := by
    have hn : ¬ 2 ∣ 2*m+1 := by omega
    rw [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_pow_self Nat.prime_two,add_zero]
  constructor
  · rintro ⟨m,k⟩ ⟨m',k'⟩ he
    dsimp only at he
    have hk : 0 < (2:ℕ)^k * (2*m+1) := by positivity
    have hk' : 0 < (2:ℕ)^k' * (2*m'+1) := by positivity
    have he' : 2^k * (2*m+1) = 2^k' * (2*m'+1) := by omega
    have heK : k = k' := by rw [← expo m k,he',expo]
    subst k'
    have heM := Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^k by positivity) he'
    congr
    omega
  · intro n
    obtain ⟨k,l,hl,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := n+1) (by omega)
    obtain ⟨m,hm⟩ := hl
    subst l
    exact ⟨(m,k),by change 2^k*(2*m+1)-1=n; omega⟩

set_option maxHeartbeats 1000000 in
theorem result : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hx' : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hgeom := summable_geometric_of_norm_lt_one hx'
  have hF : Summable (fun i : ℕ => x^(2^i)) :=
    hgeom.comp_injective (pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide))
  have hShift (i : ℕ) : (x^2)^(2^i) = x^(2^(i+1)) := by
    rw [← pow_mul,pow_succ']
  have hEq : (∑' i : ℕ, (x^2)^(2^i)) = (∑' i : ℕ, x^(2^i)) - x := by
    simp_rw [hShift]
    have h := hF.tsum_eq_zero_add
    simp only [pow_zero,pow_one] at h
    linarith
  have hgeo' : Summable (fun n : ℕ => x^(n+1)) := by
    simpa [pow_succ'] using hgeom.mul_left x
  let e : ℕ × ℕ ≃ ℕ := Equiv.ofBijective _ decompose
  have hpow (p : ℕ × ℕ) : (x^(2*p.1+1))^(2^p.2) = x^(e p+1) := by
    rw [← pow_mul]
    congr 1
    change (2*p.1+1) * 2^p.2 = (2^p.2 * (2*p.1+1)-1)+1
    have h : 0 < (2:ℕ)^p.2 * (2*p.1+1) := by positivity
    rw [mul_comm (2*p.1+1)]
    omega
  have hprod : Summable (fun p : ℕ × ℕ => (x^(2*p.1+1))^(2^p.2)) := by
    simp_rw [hpow]
    change Summable ((fun n : ℕ => x^(n+1)) ∘ e)
    exact e.summable_iff.mpr hgeo'
  refine ⟨hF,hEq,hprod.prod,?_⟩
  rw [← hprod.tsum_prod]
  simp_rw [hpow]
  rw [e.tsum_eq (f := fun n : ℕ => x^(n+1))]
  simp_rw [pow_succ']
  rw [hgeom.tsum_mul_left,tsum_geometric_of_norm_lt_one hx',div_eq_mul_inv]

end OMA.X_mo_196087

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := OMA.X_mo_196087.result
