import Research.PermutablePrimeTrinomials
import Mathlib.NumberTheory.Niven
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reciprocal factors and separability of decimal near-repdigit trinomials

For the six ordered digit patterns left by Slinko's *Absolute Primes*, Theorem 3
(https://arxiv.org/abs/1811.08613), interior-position trinomials are separable
and coprime to their reciprocals. The roots-of-unity exclusion allows any
nonnegative exponents. An integer offset of either sign is permitted throughout.
-/

open Polynomial

namespace PrimePositions

/-- A root of unity can solve this normalized trinomial only when its rational
middle coefficient is one of the five integers from -2 to 2. -/
theorem integral_coefficient_of_torsion_root {d : ℚ} {z : ℂ} {m j n : ℕ}
    (hn : 0<n) (hz : z^n=1) (he : z^m+(d:ℂ)*z^j=1) :
    ∃ k : ℤ, d=k ∧ |k|≤2 := by
  have z0 : z≠0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hz
  have zi : IsIntegral ℤ z := .of_pow hn (by rw [hz]; exact isIntegral_one)
  have ii : IsIntegral ℤ z⁻¹ := .of_pow hn (by rw [inv_pow,hz,inv_one]; exact isIntegral_one)
  have deq : (d:ℂ)=(1-z^m)*(z⁻¹)^j := by
    rw [inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero j z0)]
    linear_combination he
  have di : IsIntegral ℤ (d:ℂ) := deq ▸ (isIntegral_one.sub (zi.pow _)).mul (ii.pow _)
  obtain ⟨k,hk⟩ := di.exists_int_iff_exists_rat.mp ⟨d,rfl⟩
  have kd : d=(k:ℚ) := by exact_mod_cast hk
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  have kbound : ‖(d:ℂ)‖≤2 := by
    rw [deq,norm_mul,norm_pow,norm_inv,hnorm,inv_one,one_pow,mul_one]
    calc ‖1-z^m‖ ≤ ‖(1:ℂ)‖ + ‖z^m‖ := norm_sub_le _ _
         _ = 2 := by rw [norm_one,norm_pow,hnorm,one_pow]; norm_num
  have kr : |(k:ℝ)|≤2 := by simpa [hk] using kbound
  exact ⟨k,kd,by exact_mod_cast kr⟩

private theorem decimal_coefficient_not_small {a b k : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (hb : |k|≤2) (s : ℤ) :
    ((9*(b-a):ℤ):ℚ)*(10:ℚ)^s ≠ (a:ℚ)*(k:ℚ) := by
  intro he
  have digitFacts : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)),
      q.1∈([1,3,7]:List ℤ) ∧ q.2≠q.1 := by decide
  obtain ⟨ad,ba⟩ := digitFacts _ p
  have kn : k≠0 := by
    intro h
    have nz : ((9*(b-a):ℤ):ℚ)≠0 := by exact_mod_cast mul_ne_zero (by decide : (9:ℤ)≠0) (sub_ne_zero.mpr ba)
    exact (mul_ne_zero nz (zpow_ne_zero _ (by decide : (10:ℚ)≠0))) (by simpa [h] using he)
  have mod9 : (a:ZMod 9)*(k:ZMod 9)=0 := by
    have nine : (9:ZMod 9)=0 := by decide
    have ten : (10:ZMod 9)=1 := by decide
    cases s with
    | ofNat s =>
      rw [Int.ofNat_eq_natCast,zpow_natCast] at he
      have he' : 9*(b-a)*10^s=a*k := by exact_mod_cast he
      have eq := congrArg (fun u:ℤ => (u:ZMod 9)) he'
      push_cast at eq
      simpa [nine,ten] using eq.symm
    | negSucc s =>
      rw [zpow_negSucc] at he
      field_simp at he
      have he' : 9*(b-a)=10^(s+1)*a*k := by exact_mod_cast he
      have eq := congrArg (fun u:ℤ => (u:ZMod 9)) he'
      push_cast at eq
      simpa [nine,ten] using eq.symm
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
  rcases ad with rfl|rfl|rfl <;> interval_cases k <;> first | exact kn rfl | revert mod9; decide

/-- No root of unity is a root of the decimal trinomial, for any integer offset. -/
theorem no_torsion_root_permutableTrinomial {m j n : ℕ} {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) {z : ℂ} (hn : 0<n) (hz : z^n=1) :
    aeval z (permutableTrinomial m j a b s) ≠ 0 := by
  intro h
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)), q.1≠0 := by decide
  have a0 : (a:ℂ)≠0 := by exact_mod_cast valid _ p
  let d : ℚ := ((9*(b-a):ℤ):ℚ)*10^s/a
  have eq : z^m+(d:ℂ)*z^j=1 := by
    simp [permutableTrinomial] at h
    dsimp [d]
    push_cast
    field_simp [a0]
    linear_combination h
  obtain ⟨k,hk,hb⟩ := integral_coefficient_of_torsion_root hn hz eq
  apply decimal_coefficient_not_small p hb s
  have an : (a:ℚ)≠0 := by exact_mod_cast valid _ p
  simpa [mul_comm] using (div_eq_iff an).mp hk

private theorem torsion_of_equal_powers {z:ℂ} (zn : z≠0) {k l:ℕ}
    (kl : k<l) (he:z^k=z^l) : ∃ n:ℕ, 0<n ∧ z^n=1 := by
  refine ⟨l-k,by omega,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k zn)
  rw [←pow_add,show k+(l-k)=l by omega,mul_one,he]

private theorem torsion_of_opposite_powers {z:ℂ} (zn : z≠0) {k l:ℕ}
    (he : z^k = -z^l) : ∃ n:ℕ, 0<n ∧ z^n=1 := by
  have hs : z^(k*2)=z^(l*2) := by rw [pow_mul,pow_mul, he,neg_sq]
  rcases lt_trichotomy k l with lt|eq|gt
  · exact torsion_of_equal_powers zn (by omega : k*2<l*2) hs
  · subst l
    exact False.elim ((pow_ne_zero k zn) (by linear_combination (1/2:ℂ)*he))
  · exact torsion_of_equal_powers zn (by omega : l*2<k*2) hs.symm

/-- The trinomial and its inverse substitution have no common nonzero complex root. -/
theorem no_inverse_roots_permutableTrinomial {m j : ℕ} (hj : j≤m) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) {z : ℂ} (zn : z≠0) (h : aeval z (permutableTrinomial m j a b s)=0) :
    aeval z⁻¹ (permutableTrinomial m j a b s)≠0 := by
  intro hi
  let c : ℚ := ((9*(b-a):ℤ):ℚ)*10^s
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)), q.2≠q.1 := by decide
  have cn : c≠0 := by
    apply mul_ne_zero _ (zpow_ne_zero _ (by decide : (10:ℚ)≠0))
    exact_mod_cast mul_ne_zero (by decide : (9:ℤ)≠0) (sub_ne_zero.mpr (valid _ p))
  have ce : (c:ℂ)≠0 := by exact_mod_cast cn
  have H : (a:ℂ)*(z^m-1)+(c:ℂ)*z^j=0 := by simpa [permutableTrinomial,c] using h
  have I : (a:ℂ)*((z⁻¹)^m-1)+(c:ℂ)*(z⁻¹)^j=0 := by simpa [permutableTrinomial,c] using hi
  have zm : z^m=z^j*z^(m-j) := by rw [←pow_add,show j+(m-j)=m by omega]
  have I' : (a:ℂ)*(1-z^m)+(c:ℂ)*z^(m-j)=0 := by
    rw [inv_pow, inv_pow] at I
    calc _ = ((a:ℂ)*((z^m)⁻¹-1)+(c:ℂ)*(z^j)⁻¹)*z^m := by
                field_simp [zn]
                rw [zm]
                ring
         _ = 0 := by rw [I,zero_mul]
  have op : z^j= -z^(m-j) := by
    apply mul_left_cancel₀ ce
    linear_combination H + I'
  obtain ⟨n,np,hn⟩ := torsion_of_opposite_powers zn op
  exact no_torsion_root_permutableTrinomial p s np hn h

private theorem coprime_of_no_common_complex_roots {P Q : ℚ[X]}
    (h : ∀ z : ℂ, aeval z P=0 → aeval z Q≠0) : IsCoprime P Q := by
  apply isRelPrime_iff_isCoprime.mp
  intro G GP GQ
  by_contra hnu
  have hd : (G.map (algebraMap ℚ ℂ)).degree≠0 := by
    rw [degree_map]
    exact fun eq => hnu (isUnit_iff_degree_eq_zero.mpr eq)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
  rw [IsRoot,eval_map_algebraMap] at hz
  obtain ⟨A,rfl⟩ := GP
  obtain ⟨B,rfl⟩ := GQ
  exact h z (by rw [aeval_mul,hz,zero_mul]) (by rw [aeval_mul,hz,zero_mul])

/-- For every positive n the corresponding roots-of-unity polynomial is coprime
to the decimal trinomial, so no cyclotomic factor can occur. -/
theorem isCoprime_X_pow_sub_one_permutableTrinomial {m j n : ℕ} {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) (hn : 0<n) : IsCoprime (X^n-1) (permutableTrinomial m j a b s) := by
  apply coprime_of_no_common_complex_roots
  intro z h
  exact no_torsion_root_permutableTrinomial p s hn (sub_eq_zero.mp (by simpa using h))

/-- For every interior position, the trinomial is coprime to its full reciprocal
polynomial. In particular it has no nonconstant self-reciprocal factor. -/
theorem isCoprime_reverse_permutableTrinomial {m j : ℕ} (hj : 0<j) (jm : j<m) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) : IsCoprime (permutableTrinomial m j a b s) (permutableTrinomial m j a b s).reverse := by
  apply coprime_of_no_common_complex_roots
  intro z h hr
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)), q.1≠0 := by decide
  have an : (a:ℂ)≠0 := by exact_mod_cast valid _ p
  have zn : z≠0 := by
    rintro rfl
    simp [permutableTrinomial,zero_pow hj.ne',zero_pow (show 0<m by omega).ne',an] at h
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero zn)
  apply no_inverse_roots_permutableTrinomial jm.le p s zn h
  apply (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ _).mp
  simpa [invOf_eq_inv,aeval_def] using hr

/-- No complex root of an interior-position trinomial lies on the unit circle. -/
theorem no_unit_circle_root_permutableTrinomial {m j : ℕ} (jm : j≤m) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) {z : ℂ} (hn : ‖z‖=1) : aeval z (permutableTrinomial m j a b s)≠0 := by
  intro h
  have zn : z≠0 := by rintro rfl; simp at hn
  apply no_inverse_roots_permutableTrinomial jm p s zn h
  rw [Complex.inv_eq_conj hn]
  have hc := congrArg (starRingEnd ℂ) h
  norm_num [permutableTrinomial] at hc ⊢
  simpa only [map_ofNat] using hc

private theorem rational_power_gcd {z : ℂ} (zn : z≠0) {m j : ℕ} {u v : ℚ}
    (hu : z^m=(u:ℂ)) (hv : z^j=(v:ℂ)) :
    ∃ w:ℚ, z^(m.gcd j)=(w:ℂ) := by
  refine ⟨u^(Nat.gcdA m j)*v^(Nat.gcdB m j),?_⟩
  rw [←zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add₀ zn,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hu,hv]
  push_cast
  rfl

/-- Every interior-position trinomial for the six digit pairs is separable.
A repeated root would yield a rational root after dividing both exponents by their gcd. -/
theorem separable_permutableTrinomial {m j : ℕ} (hj : 0<j) (jm : j<m) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) : (permutableTrinomial m j a b s).Separable := by
  apply coprime_of_no_common_complex_roots
  intro z h dh
  let c : ℚ := ((9*(b-a):ℤ):ℚ)*10^s
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)),
      q.1≠0 ∧ q.2≠q.1 := by decide
  obtain ⟨a0,ba⟩ := valid _ p
  have an : (a:ℂ)≠0 := by exact_mod_cast a0
  have cn : c≠0 := by
    apply mul_ne_zero _ (zpow_ne_zero _ (by decide : (10:ℚ)≠0))
    exact_mod_cast mul_ne_zero (by decide : (9:ℤ)≠0) (sub_ne_zero.mpr ba)
  have ce : (c:ℂ)≠0 := by exact_mod_cast cn
  have mp : 0<m := by omega
  have zn : z≠0 := by
    rintro rfl
    simp [permutableTrinomial,zero_pow hj.ne',zero_pow mp.ne',an] at h
  have H : (a:ℂ)*(z^m-1)+(c:ℂ)*z^j=0 := by simpa [permutableTrinomial,c] using h
  have D : (a:ℂ)*m*z^(m-1)+(c:ℂ)*j*z^(j-1)=0 := by
    simpa [permutableTrinomial,c,derivative_C_mul,derivative_X_pow,mul_assoc] using dh
  have ex (k:ℕ) (kp : 0<k) : z^(k-1)*z=z^k := by rw [←pow_succ,show k-1+1=k by omega]
  have D' : (a:ℂ)*m*z^m+(c:ℂ)*j*z^j=0 := by
    rw [←ex m mp,←ex j hj]
    linear_combination z*D
  have mn : (m:ℂ)-(j:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast jm.ne')
  let u : ℚ := -(j:ℚ)/((m:ℚ)-j)
  let v : ℚ := (a:ℚ)*m/(c*((m:ℚ)-j))
  have hu : z^m=(u:ℂ) := by
    dsimp [u]
    push_cast
    apply (eq_div_iff mn).mpr
    apply mul_left_cancel₀ an
    linear_combination D' - (j:ℂ)*H
  have hv : z^j=(v:ℂ) := by
    dsimp [v]
    push_cast
    apply (eq_div_iff (mul_ne_zero ce mn)).mpr
    linear_combination (m:ℂ)*H - D'
  obtain ⟨w,hw⟩ := rational_power_gcd zn hu hv
  let g := m.gcd j
  have mg : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j)
  have jg : g*(j/g)=j := Nat.mul_div_cancel' (Nat.gcd_dvd_right m j)
  have dj : 0<j/g := by
    apply Nat.pos_of_ne_zero
    intro e
    exact hj.ne' (by simpa [e] using jg.symm)
  have djm : j/g<m/g := by
    by_contra! e
    have := Nat.mul_le_mul_left g e
    omega
  apply no_rational_root_permutable_trinomial dj djm p s w
  have w1 : (w:ℂ)^(m/g)=z^m := by rw [←hw,←pow_mul]; exact congrArg (fun i:ℕ => z^i) mg
  have w2 : (w:ℂ)^(j/g)=z^j := by rw [←hw,←pow_mul]; exact congrArg (fun i:ℕ => z^i) jg
  have eq : (a:ℂ)*((w:ℂ)^(m/g)-1)+(c:ℂ)*(w:ℂ)^(j/g)=0 := by rw [w1,w2]; exact H
  change (a:ℚ)*(w^(m/g)-1)+c*w^(j/g)=0
  exact_mod_cast eq

end PrimePositions
