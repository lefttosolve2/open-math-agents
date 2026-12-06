import OMAStatements.S_oeis_a201267

/-!
For A201267, a subsequence with linear growth proves both unboundedness and
nonconvergence of the logarithmic exponent to zero. The other hypothesis only asks
for a short witness in a particular Euclidean algorithm at each greedy state.

Credit: @rongou
-/

namespace OMA.R_oeis_a201267_R1

open OMA.S_oeis_a201267 Filter Topology

private theorem cf_length_step {a b : ℕ} (hb : 0 < b) :
    (cf a b).length = (cf b (a%b)).length+1 := by
  cases b with
  | zero => omega
  | succ b => rw [cf]; rfl

private theorem cf_den_one (a : ℕ) : (cf a 1).length = 1 := by rw [cf_length_step (by decide), Nat.mod_one, cf]; rfl

private theorem cf_odd_half (a : ℕ) : (cf (2*a+1) 2).length = 2 := by
  rw [cf_length_step (by decide), show (2*a+1)%2=1 by omega, cf_den_one]

/-- A determinant-one neighbour on either chosen side, of exactly one greater
    Euclidean length. Both coordinates grow by a factor of at most three. -/
theorem neighbour (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) (hc : a.Coprime b) (upper : Bool) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ 3*a ∧ v ≤ 3*b ∧ (b < a → v < u) ∧
      (cf u v).length = (cf a b).length+1 ∧
      (if upper then b*u = a*v+1 else a*v = b*u+1) := by
  induction b using Nat.strong_induction_on generalizing a upper with
  | h b ih =>
    by_cases hz : a%b=0
    · have hba := Nat.dvd_of_mod_eq_zero hz
      have hb1 : b = 1 := (Nat.gcd_eq_right hba).symm.trans hc
      subst b
      cases upper with
      | false => exact ⟨2*(a-1)+1,2,by omega,by decide,by omega,by decide,by omega,
          by rw [cf_odd_half,cf_den_one],by simp; omega⟩
      | true => exact ⟨2*a+1,2,by omega,by decide,by omega,by decide,by omega,
          by rw [cf_odd_half,cf_den_one],by simp; omega⟩
    · let r := a%b
      let q := a/b
      have hr : 0 < r := Nat.pos_of_ne_zero hz
      have hl : r < b := Nat.mod_lt a hb
      have heq : a = q*b+r := by simpa [q,r,Nat.mul_comm] using (Nat.div_add_mod a b).symm
      have hq : 1 ≤ q := (Nat.one_le_div_iff hb).mpr hab
      have hcop : b.Coprime r := by
        change b.gcd (a%b) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec b a]; exact hc.symm
      obtain ⟨u,v,hu,hv,hua,hvb,huv,hlen,hd⟩ := ih r hl b hr hl.le hcop (!upper)
      have hlt := huv hl
      have hmod : (q*u+v)%u = v := by simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]
      have hsize : q*u ≤ q*(3*b) := Nat.mul_le_mul_left _ hua
      have huq : u ≤ q*u := by simpa using Nat.mul_le_mul_right u hq
      refine ⟨q*u+v, u, by omega,hu,by nlinarith, hua,by omega, ?_, ?_⟩
      · rw [cf_length_step hu,hmod,hlen,cf_length_step hb]
      · cases upper <;> simp at hd ⊢ <;> rw [heq] <;> nlinarith

private theorem coprime_neighbour {a b u v : ℕ} (hd : b*u = a*v+1) : u.Coprime v := by
  change u.gcd v = 1
  apply Nat.dvd_one.mp
  have h1 : u.gcd v ∣ b*u := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) b
  have h2 : u.gcd v ∣ a*v := dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) a
  have hsum : u.gcd v ∣ a*v+1 := hd ▸ h1
  simpa using Nat.dvd_sub hsum h2

private theorem length_reduced {u v : ℕ} (hv : 0 < v) (hc : u.Coprime v) :
    (cfQ ((u:ℚ)/v)).length = (cf u v).length := by
  have hvz : 0 < (v:ℤ) := by exact_mod_cast hv
  have hc' : (u:ℤ).natAbs.Coprime (v:ℤ).natAbs := by simpa using hc
  have hn := Rat.num_div_eq_of_coprime hvz hc'
  have hd := Rat.den_div_eq_of_coprime hvz hc'
  simp only [Int.cast_natCast] at hn hd
  have hd' : ((u:ℚ)/v).den = v := by exact_mod_cast hd
  rw [cfQ,hn,hd',Int.natAbs_natCast]

/-- A unit fraction achieving exactly one extra quotient always exists. -/
theorem unit_extension (x : ℚ) (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3*x.den^2 ∧ (cfQ (x+1/(k:ℚ))).length = (cfQ x).length+1 := by
  let a := x.num.natAbs
  let b := x.den
  have hb : 0 < b := x.den_pos
  have hnum : (a:ℤ) = x.num := Int.natAbs_of_nonneg ((Rat.num_nonneg).mpr (by linarith))
  have hxq : (a:ℚ)/b = x := by
    calc
      (a:ℚ)/b = (x.num:ℚ)/x.den := congrArg (fun t : ℚ => t / x.den) (by exact_mod_cast hnum)
      _ = x := x.num_div_den
  have hab : b ≤ a := by
    rw [← hxq] at hx
    have := (le_div_iff₀ (show 0 < (b:ℚ) by exact_mod_cast hb)).mp hx
    exact_mod_cast (by simpa using this : (b:ℚ) ≤ a)
  obtain ⟨u,v,_,hv,_,hvle,_,hlen,hd⟩ := neighbour a b hb hab x.reduced true
  change b*u = a*v+1 at hd
  refine ⟨b*v, Nat.mul_pos hb hv, ?_, ?_⟩
  · change b*v ≤ 3*b^2
    nlinarith [Nat.mul_le_mul_left b hvle]
  · have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hvq : (v:ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    have hdet : (b:ℚ)*u = (a:ℚ)*v+1 := by exact_mod_cast hd
    have he : x + 1/(b*v:ℕ) = (u:ℚ)/v := by rw [← hxq]; push_cast; field_simp; nlinarith
    rw [he,length_reduced hv (coprime_neighbour hd)]
    exact hlen

/-- The least admissible denominator is always positive and achieves the specified length. -/
theorem state_spec (j : ℕ) : 1 ≤ (st j).2 ∧ 1 ≤ (st j).1 ∧ (cfQ (st j).2).length = j+1 := by
  induction j with
  | zero => norm_num [st,cfQ,cf]
  | succ j ih =>
    let cand := {k : ℕ | 1 ≤ k ∧ (cfQ ((st j).2+1/(k:ℚ))).length = j+2}
    obtain ⟨k,hk,_,hlen⟩ := unit_extension _ ih.1
    have hmem : k ∈ cand := ⟨hk,by omega⟩
    have h := Nat.sInf_mem (show cand.Nonempty from ⟨k,hmem⟩)
    change 1 ≤ sInf cand ∧ (cfQ ((st j).2+1/(sInf cand:ℕ))).length = j+2 at h
    change 1 ≤ (st j).2+1/(sInf cand:ℕ) ∧ 1 ≤ sInf cand ∧ _
    exact ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)), h⟩

theorem step_upper (j : ℕ) : (st (j+1)).1 ≤ 3*(st j).2.den^2 := by
  obtain ⟨hx,_,hlen⟩ := state_spec j
  obtain ⟨k,hk,hb,h⟩ := unit_extension _ hx
  exact (Nat.sInf_le (s := {t : ℕ | 1 ≤ t ∧ (cfQ ((st j).2+1/(t:ℚ))).length = j+2})
    (m := k) ⟨hk,by omega⟩).trans hb

private theorem scale_length (a b d : ℕ) (hd : 0 < d) : (cf (a*d) (b*d)).length = (cf a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · simp [cf]
    · rw [cf_length_step (Nat.mul_pos hb hd), Nat.mul_mod_mul_right, cf_length_step hb, ih _ (Nat.mod_lt a hb) b]

/-- The Euclidean length is unchanged on reducing a fraction. -/
theorem raw_length (a b : ℕ) (hb : 0 < b) : (cfQ ((a:ℚ)/b)).length = (cf a b).length := by
  let x : ℚ := (a:ℚ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hnum := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have hq : (x.num.natAbs:ℚ)/x.den = (a:ℚ)/b := by
    calc
      _ = (x.num:ℚ)/x.den := congrArg (fun z : ℚ => z / x.den) (by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hnum)
      _ = x := x.num_div_den
  have hdet := (div_eq_div_iff (show (x.den:ℚ) ≠ 0 by positivity) (show (b:ℚ) ≠ 0 by exact_mod_cast hb.ne')).mp hq
  have hn : x.num.natAbs*b = a*x.den := by exact_mod_cast hdet
  change (cf x.num.natAbs x.den).length = _
  rw [← scale_length x.num.natAbs x.den b hb, hn, Nat.mul_comm x.den b, scale_length _ _ _ x.den_pos]

private theorem near_integer_length (m Q : ℕ) (hQ : 3 ≤ Q) :
    (cf (m*Q+(Q-1)) Q).length = 3 := by
  have h1 : (m*Q+(Q-1))%Q = Q-1 := by simp [Nat.mod_eq_of_lt (by omega : Q-1<Q)]
  have h2 : Q%(Q-1) = 1 := by
    conv_lhs => lhs; rw [show Q = 1+(Q-1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [cf_length_step (by omega),h1,cf_length_step (by omega),h2,cf_den_one]

private theorem four_steps_fail {Q k : ℕ} (hk : 2 ≤ k) (hlarge : k^2+k < Q)
    (hd : k^2 ∣ Q-1) : 5 ≤ (cf (2*(k*Q)+(Q-k)) (k*Q)).length := by
  let r := k^2-k+1
  have hk2 : k ≤ k^2 := by nlinarith
  have hQpos : 0 < Q := by omega
  have hkQ : k ≤ Q := by omega
  have hprod : Q ≤ k*Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ k by omega)
  have h1 : (2*(k*Q)+(Q-k))%(k*Q)=Q-k := by simp [Nat.mod_eq_of_lt (by omega : Q-k<k*Q)]
  have h2 : (k*Q)%(Q-k)=k^2 := by
    have : k*Q = k*(Q-k)+k^2 := by nlinarith [Nat.sub_add_cancel hkQ]
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hr0 : 0 < r := by dsimp [r]; omega
  have hrl : r < k^2 := by dsimp [r]; omega
  have h3 : (Q-k)%(k^2)=r := by
    obtain ⟨t,ht⟩ := hd
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    rw [Nat.mul_succ] at ht
    have : Q-k = k^2*z+r := by dsimp [r]; omega
    rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrl]
  have h4 : k^2%r=k-1 := by
    have hlt : k-1 < r := by
      dsimp [r]
      have hkk : 2*k ≤ k^2 := by nlinarith
      omega
    conv_lhs => lhs; rw [show k^2 = (k-1)+r by dsimp [r]; omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rw [cf_length_step (by positivity),h1,cf_length_step (by omega),h2,cf_length_step (by positivity),h3,
      cf_length_step hr0,h4,cf_length_step (by omega)]
  omega

/-- No bound depending just on the current continued-fraction length controls the
    least unit denominator. Length three already admits arbitrarily large first choices. -/
theorem length_three_obstruction (B : ℕ) : ∃ x : ℚ, 1 ≤ x ∧ (cfQ x).length = 3 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ B → (cfQ (x+1/(k:ℚ))).length ≠ 4 := by
  let f := (B+2).factorial
  let Q := f^2+1
  have hf : B+2 ≤ f := Nat.self_le_factorial _
  have hQ : 3 ≤ Q := by dsimp [Q]; nlinarith
  let x : ℚ := ((Q+(Q-1):ℕ):ℚ)/Q
  have hQq : 0 < (Q:ℚ) := by exact_mod_cast (show 0 < Q by omega)
  have hnum : ((Q-1:ℕ):ℚ) = (Q:ℚ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨x,?_,?_,?_⟩
  · dsimp [x]; rw [le_div_iff₀ hQq]; push_cast; linarith
  · rw [show x = ((1*Q+(Q-1):ℕ):ℚ)/Q by simp [x],raw_length _ _ (by omega),near_integer_length _ _ hQ]
  · intro k hk hb
    rcases eq_or_lt_of_le hk with h|h
    · subst k
      have he : x+1/(1:ℚ) = ((2*Q+(Q-1):ℕ):ℚ)/Q := by dsimp [x]; push_cast; field_simp; ring
      rw [Nat.cast_one,he,raw_length _ _ (by omega),near_integer_length _ _ hQ]; decide
    · have hkQ : k ≤ Q := by dsimp [Q]; nlinarith
      have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have he : x+1/(k:ℚ) = ((2*(k*Q)+(Q-k):ℕ):ℚ)/(k*Q:ℕ) := by
        dsimp [x]; push_cast [Nat.cast_sub hkQ, hnum]; field_simp; ring
      rw [he,raw_length _ _ (by positivity)]
      have hl : k^2+k < Q := by dsimp [Q]; nlinarith [Nat.pow_le_pow_left (show k+2 ≤ f by omega) 2]
      have hw : k^2 ∣ Q-1 := by simpa [Q] using pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) (by omega : k ≤ B+2)) 2
      have := four_steps_fail (by omega : 2 ≤ k) hl hw
      omega

/-- Test a candidate using the unreduced integer numerator and denominator. -/
theorem raw_step (x : ℚ) (hx : 0 ≤ x) (k : ℕ) (hk : 0 < k) :
    (cfQ (x+1/(k:ℚ))).length = (cf (x.num.natAbs*k+x.den) (x.den*k)).length := by
  have hn := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have hxq : (x.num.natAbs:ℚ)/x.den = x := by
    calc
      _ = (x.num:ℚ)/x.den := congrArg (fun t : ℚ => t/x.den) (by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hn)
      _ = x := x.num_div_den
  have hb : (x.den:ℚ) ≠ 0 := by positivity
  have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : x+1/(k:ℚ) = ((x.num.natAbs*k+x.den:ℕ):ℚ)/(x.den*k:ℕ) := by
    conv_lhs => lhs; rw [← hxq]
    push_cast; field_simp
  rw [he,raw_length _ _ (Nat.mul_pos x.den_pos hk)]

theorem bounds_iff : (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Real.log (a n:ℝ) ≤ C*Real.log (n:ℝ)) ↔
    (∃ E : ℕ, ∀ j : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ (j+2)^E ∧
      (cf ((st j).2.num.natAbs*k+(st j).2.den) ((st j).2.den*k)).length=j+2) := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨E,hE⟩ := exists_nat_ge C
    refine ⟨E, fun j => ?_⟩
    let k := (st (j+1)).1
    have ha : a (j+2) = k := by simp [a,k]
    have hstate := state_spec (j+1)
    have hk : 0 < k := hstate.2.1
    have hn : 0 < ((j+2:ℕ):ℝ) := by positivity
    have hl := hC (j+2) (by omega)
    rw [ha] at hl
    have he : Real.log (k:ℝ) ≤ Real.log (((j+2:ℕ):ℝ)^E) := by
      rw [Real.log_pow]
      exact hl.trans (mul_le_mul_of_nonneg_right hE (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j+2 by omega))))
    have hkle := (Real.log_le_log_iff (by positivity) (by positivity)).mp he
    refine ⟨k,hk,by exact_mod_cast hkle, ?_⟩
    rw [← raw_step _ ((by norm_num : (0:ℚ) ≤ 1).trans (state_spec j).1) _ hk]
    exact hstate.2.2
  · rintro ⟨E,hE⟩
    refine ⟨E,fun n hn => ?_⟩
    obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    obtain ⟨k,hk,hb,h⟩ := hE j
    rw [← raw_step _ ((by norm_num : (0:ℚ) ≤ 1).trans (state_spec j).1) _ hk] at h
    have hs := Nat.sInf_le (s := {t : ℕ | 1 ≤ t ∧ (cfQ ((st j).2+1/(t:ℚ))).length = j+2}) (m := k) ⟨hk,h⟩
    change (st (j+1)).1 ≤ k at hs
    have ha : a (j+2) = (st (j+1)).1 := by simp [a]
    have hapos : 0 < a (j+2) := ha ▸ (state_spec (j+1)).2.1
    have hh := Real.log_le_log (by exact_mod_cast hapos : 0 < (a (j+2):ℝ))
      (by exact_mod_cast (ha ▸ hs.trans hb : a (j+2) ≤ (j+2)^E) : (a (j+2):ℝ) ≤ ((j+2:ℕ):ℝ)^E)
    rwa [Real.log_pow] at hh

private theorem den_next (j : ℕ) : (st (j+1)).2.den ≤ 3*(st j).2.den^3 := by
  have hk := (state_spec (j+1)).2.1
  have hd := Rat.add_den_dvd (st j).2 (1/((st (j+1)).1:ℚ))
  rw [one_div,Rat.inv_natCast_den_of_pos (by omega)] at hd
  have hs := Nat.le_of_dvd (Nat.mul_pos (st j).2.den_pos hk) hd
  have he : (st (j+1)).2 = (st j).2+1/((st (j+1)).1:ℚ) := rfl
  rw [he,one_div]
  nlinarith [Nat.mul_le_mul_left (st j).2.den (step_upper j)]

/-- An unconditional explicit index-only upper bound. -/
theorem double_exp_upper (j : ℕ) : a (j+2) ≤ 3^(3^j) := by
  have growth (i : ℕ) : (st i).2.den^2 ≤ 3^(3^i-1) := by
    induction i with
    | zero => simp [st]
    | succ i ih =>
      have hp : 0 < 3^i := by positivity
      calc
        _ ≤ (3*(st i).2.den^3)^2 := Nat.pow_le_pow_left (den_next i) _
        _ = 3^2*((st i).2.den^2)^3 := by ring
        _ ≤ 3^2*(3^(3^i-1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _)
        _ = 3^(3^(i+1)-1) := by rw [← pow_mul,← pow_add,pow_succ 3 i]; congr 1; omega
  have h := (step_upper j).trans (Nat.mul_le_mul_left 3 (growth j))
  have hp : 0 < 3^j := by positivity
  have he : 3*3^(3^j-1) = 3^(3^j) := by rw [←pow_succ',Nat.sub_add_cancel hp]
  rw [he] at h
  simpa [a] using h

/-- A subsequence of the greedy denominators grows at least linearly. -/
def H1 : Prop := ∀ N : ℕ, ∃ i ≥ N, i ≤ 16*a i+1 ∧ 1 ≤ i

/-- Every greedy state has a positive polynomially bounded witness to one extra quotient. -/
def H2 : Prop := ∃ E : ℕ, ∀ j : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ (j+2)^E ∧
  (cf ((st j).2.num.natAbs*k+(st j).2.den) ((st j).2.den*k)).length = j+2

/-- Arbitrarily late logarithmic growth exponents approach or exceed one. -/
theorem log_peaks (hlower : H1) (ε : ℝ) (hε : 0 < ε) (N : ℕ) : ∃ n ≥ N, 2 ≤ n ∧
    1-ε ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨T,hT⟩ := exists_nat_ge (Real.exp (Real.log 17/ε))
  obtain ⟨n,hn,hl,_⟩ := hlower (N+T+2)
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < (n:ℝ) := by positivity
  have ha : 0 < a n := by omega
  have hlogpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hl' : (n:ℝ) ≤ 17 * (a n:ℝ) := by exact_mod_cast (show n ≤ 17*a n by omega)
  have hh := Real.log_le_log hnpos hl'
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  have hbound : Real.log 17 / ε ≤ Real.log (n:ℝ) :=
    (Real.le_log_iff_exp_le hnpos).mpr (hT.trans (by exact_mod_cast (show T ≤ n by omega)))
  have hmul := (div_le_iff₀ hε).mp hbound
  exact ⟨n,by omega, hn2, (le_div_iff₀ hlogpos).mpr (by nlinarith)⟩

theorem unbounded (hlower : H1) : ∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧ M < a n := by
  intro M
  obtain ⟨n,hn,h,h1⟩ := hlower (16*M+2)
  exact ⟨n,h1,by omega⟩

theorem log_not_zero (hlower : H1) : ¬ Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  intro ht
  have hel := ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hel
  obtain ⟨n,hn,_,hg⟩ := log_peaks hlower (1/2) (by norm_num) N
  have hlt := hN n hn
  change Real.log (a n : ℝ) / Real.log (n:ℝ) < 1/2 at hlt
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201267.main := by
  intro hlower hupper
  exact ⟨unbounded hlower, bounds_iff.mpr hupper, log_not_zero hlower⟩

end OMA.R_oeis_a201267_R1
