import OMAReductions.R_oeis_a215658_R1

/-! The quadratic-residue comparison in OEIS A215658.
    Gica, Rocky Mountain J. Math. 36 (2006), Theorem 2. -/

namespace OMA.P_oeis_a215658_R1_H2

private theorem prime_three (m : ℕ) (hm : m % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ m := by
  induction m using Nat.recOnMul with
  | zero => norm_num at hm
  | one => norm_num at hm
  | prime p hp => exact ⟨p,hp,hm,dvd_refl _⟩
  | mul a b ia ib =>
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      have ha := Nat.mod_lt a (by decide : 0 < 4)
      have hb := Nat.mod_lt b (by decide : 0 < 4)
      rw [Nat.mul_mod] at hm
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with ha | hb
    · obtain ⟨q,hq,h3,hd⟩ := ia ha
      exact ⟨q,hq,h3,dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨q,hq,h3,hd⟩ := ib hb
      exact ⟨q,hq,h3,dvd_mul_of_dvd_right hd a⟩

private theorem positive_witness (p x m D : ℕ) (hp : p.Prime) (h1 : p % 4 = 1)
    (hm : m % 4 = 3) (_hlt : m < p) (he : p = x^2 + D*m) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ≤ m ∧ IsSquare (q : ZMod p) := by
  obtain ⟨q,hq,h3,hd⟩ := prime_three m hm
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q,hq,h3,Nat.le_of_dvd (by omega) hd,?_⟩
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 (by omega : q ≠ 2)).mpr
  refine ⟨(x : ZMod q), ?_⟩
  have hh := congrArg (fun v : ℕ => (v : ZMod q)) he
  push_cast at hh
  simpa [((ZMod.natCast_eq_zero_iff m q).mpr hd),pow_two] using hh

private theorem negative_witness (p x m D : ℕ) (hp : p.Prime) (h3p : p % 4 = 3)
    (hm : m % 4 = 3) (hlt : m < p) (he : p+x^2 = D*m) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ≤ m ∧ IsSquare (q : ZMod p) := by
  obtain ⟨q,hq,h3,hd⟩ := prime_three m hm
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqm : q ≤ m := Nat.le_of_dvd (by omega) hd
  have hqp : q < p := hqm.trans_lt hlt
  refine ⟨q,hq,h3,hqm,?_⟩
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h3p h3 (by omega : p ≠ q)).mpr
  have hh := congrArg (fun v : ℕ => (v : ZMod q)) he
  push_cast at hh
  rw [(ZMod.natCast_eq_zero_iff m q).mpr hd,mul_zero] at hh
  have hnp : (p : ZMod q) ≠ 0 := by
    intro hh
    have h := (ZMod.natCast_eq_zero_iff p q).mp hh
    rcases (Nat.dvd_prime hp).mp h with heq | heq <;> have := hq.two_le <;> omega
  rintro ⟨z,hz⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp_all
  have hs : z^2 = -(x : ZMod q)^2 := by
    rw [pow_two z,←hz]; exact eq_neg_of_add_eq_zero_left hh
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hz0 hs h3

private theorem positive_parameters (p : ℕ) (hp : 49 < p) (hr : p % 4 = 1) :
    ∃ x D m : ℕ, x ≤ 7 ∧ (D = 4 ∨ D = 8) ∧ m % 4 = 3 ∧ m < p ∧ p = x^2 + D*m := by
  have H : p % 32 = 1 ∨ p % 32 = 5 ∨ p % 32 = 9 ∨ p % 32 = 13 ∨ p % 32 = 17 ∨ p % 32 = 21 ∨ p % 32 = 25 ∨ p % 32 = 29 := by omega
  rcases H with H | H | H | H | H | H | H | H
  · exact ⟨3,8,(p - 9)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨3,4,(p - 9)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨7,8,(p - 49)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,4,(p - 1)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨5,8,(p - 25)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨3,4,(p - 9)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,8,(p - 1)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,4,(p - 1)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩

private theorem negative_parameters (p : ℕ) (hp : 49 < p) (hr : p % 4 = 3) :
    ∃ x D m : ℕ, x ≤ 7 ∧ (D = 4 ∨ D = 8) ∧ m % 4 = 3 ∧ m < p ∧ p+x^2 = D*m := by
  have H : p % 32 = 3 ∨ p % 32 = 7 ∨ p % 32 = 11 ∨ p % 32 = 15 ∨ p % 32 = 19 ∨ p % 32 = 23 ∨ p % 32 = 27 ∨ p % 32 = 31 := by omega
  rcases H with H | H | H | H | H | H | H | H
  · exact ⟨3,4,(p + 9)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨7,8,(p + 49)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,4,(p + 1)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨3,8,(p + 9)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨3,4,(p + 9)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,8,(p + 1)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨1,4,(p + 1)/4, by decide, by decide, by omega, by omega, by norm_num; omega⟩
  · exact ⟨5,8,(p + 25)/8, by decide, by decide, by omega, by omega, by norm_num; omega⟩

theorem gica (p : ℕ) (hp : p.Prime) (h17 : 17 < p) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q < p ∧ IsSquare (q : ZMod p) := by
  by_cases hsmall : p ≤ 49
  · have cases : p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
      interval_cases p <;> norm_num at *
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨7,by decide,by decide,by decide,⟨8,by decide⟩⟩
    · exact ⟨3,by decide,by decide,by decide,⟨7,by decide⟩⟩
    · exact ⟨7,by decide,by decide,by decide,⟨6,by decide⟩⟩
    · exact ⟨7,by decide,by decide,by decide,⟨10,by decide⟩⟩
    · exact ⟨3,by decide,by decide,by decide,⟨15,by decide⟩⟩
    · exact ⟨23,by decide,by decide,by decide,⟨8,by decide⟩⟩
    · exact ⟨11,by decide,by decide,by decide,⟨21,by decide⟩⟩
    · exact ⟨3,by decide,by decide,by decide,⟨12,by decide⟩⟩
  · have ho := hp.odd_of_ne_two (by omega)
    have hr : p % 4 = 1 ∨ p % 4 = 3 := by rcases ho with ⟨k,hk⟩; omega
    rcases hr with h | h
    · obtain ⟨x,D,m,_,_,hm,hlt,he⟩ := positive_parameters p (by omega) h
      obtain ⟨q,hq,h3,hl,hsq⟩ := positive_witness p x m D hp h hm hlt he
      exact ⟨q,hq,h3,hl.trans_lt hlt,hsq⟩
    · obtain ⟨x,D,m,_,_,hm,hlt,he⟩ := negative_parameters p (by omega) h
      obtain ⟨q,hq,h3,hl,hsq⟩ := negative_witness p x m D hp h hm hlt he
      exact ⟨q,hq,h3,hl.trans_lt hlt,hsq⟩

/-- A square root just below sqrt(p) improves the prime bound to O(sqrt(p))
    when p is 1 modulo four. -/
theorem small_prime_one_mod_four (p : ℕ) (hp : p.Prime) (hbig : 49 < p)
    (hr : p % 4 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q < p ∧ q < 8*(p.sqrt+1) ∧ IsSquare (q : ZMod p) := by
  obtain ⟨x,D,m,hx,hD,hm,hlt,he⟩ := positive_parameters p hbig hr
  have hx' : x ≤ p.sqrt := hx.trans (Nat.le_sqrt'.mpr (by norm_num; omega : 7^2 ≤ p))
  let t := (p.sqrt-x)/16
  let y := x+16*t
  have hy : y ≤ p.sqrt := by dsimp [y,t]; omega
  have hgap : p.sqrt+1 ≤ y+16 := by dsimp [y,t]; omega
  have hs := (Nat.le_sqrt'.mp hy)
  have H : ∃ K : ℕ, y^2 = x^2 + D*(4*K) := by
    rcases hD with rfl | rfl
    · exact ⟨2*t*(x+8*t), by dsimp [y]; ring⟩
    · exact ⟨t*(x+8*t), by dsimp [y]; ring⟩
  obtain ⟨K,hK⟩ := H
  have hmK : 4*K ≤ m := by rcases hD with rfl | rfl <;> omega
  let m' := m - 4*K
  have hmd : m = 4*K + m' := by dsimp [m']; omega
  have hnew : p = y^2 + D*m' := by rw [he,hK,hmd]; ring
  have hm' : m' % 4 = 3 := by omega
  have hm'p : m' < p := by omega
  obtain ⟨q,hq,h3,hq',hsq⟩ := positive_witness p y m' D hp hr hm' hm'p hnew
  refine ⟨q,hq,h3,hq'.trans_lt hm'p,hq'.trans_lt ?_,hsq⟩
  let j := p.sqrt+1-y
  have hj : j ≤ 16 := by dsimp [j]; omega
  have hsum : j+y = p.sqrt+1 := by dsimp [j]; omega
  have hprod := Nat.mul_le_mul hj (show (p.sqrt+1)+y ≤ 2*(p.sqrt+1) by omega)
  have hfactor : j*((p.sqrt+1)+y)+y^2 = (p.sqrt+1)^2 := by rw [←hsum]; ring
  have htop := Nat.lt_succ_sqrt p
  rcases hD with rfl | rfl <;> nlinarith


private theorem lift_minus (p : ℕ) (hr : p % 8 = 7) (h : ℕ) :
    ∃ x m : ℕ, Odd x ∧ x < 4*2^h ∧ p+x^2 = (8*2^h)*m := by
  induction h with
  | zero => exact ⟨1,(p+1)/8,by decide,by decide,by norm_num; omega⟩
  | succ h ih =>
    obtain ⟨x,m,hx,hl,he⟩ := ih
    let u := 2^h
    change x < 4*u at hl
    change p+x^2 = 8*u*m at he
    have hu : 0 < u := by dsimp [u]; positivity
    have hnext : 2^(h+1) = 2*u := by simp [u,pow_succ,mul_comm]
    rw [hnext]
    obtain ⟨b,hb⟩ := hx
    by_cases hm : m % 2 = 0
    · have hm' : m = 2*(m/2) := by omega
      refine ⟨x,m/2,⟨b,hb⟩,by omega,?_⟩
      calc
        p+x^2 = 8*u*m := he
        _ = (8*(2*u))*(m/2) := by
          calc
            _ = 8*u*(2*(m/2)) := congrArg ((8*u)*·) hm'
            _ = _ := by ring
    · have hd : m+x+2*u = 2*((m+x+2*u)/2) := by omega
      refine ⟨x+4*u,(m+x+2*u)/2,⟨b+2*u,by omega⟩,by omega,?_⟩
      calc
        p+(x+4*u)^2 = (8*u)*(m+x+2*u) := by nlinarith
        _ = (8*(2*u))*((m+x+2*u)/2) := by
          calc
            _ = (8*u)*(2*((m+x+2*u)/2)) := congrArg ((8*u)*·) hd
            _ = _ := by ring

/-- For primes 7 mod 8, a lifted square root of -p yields a quadratic-residue
    prime 3 mod 4 of size less than eight times the integer square root. -/
theorem small_prime_seven_mod_eight (p : ℕ) (hp : p.Prime) (hbig : 256 ≤ p)
    (hr : p % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q < p ∧ q < 8*p.sqrt ∧ IsSquare (q : ZMod p) := by
  let s := p.sqrt
  have hs : 16 ≤ s := Nat.le_sqrt'.mpr (by norm_num; omega)
  have he4 : 4 ≤ s.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  let h := s.log2-4
  let u := 2^h
  let D := 16*u
  have hD : D = 2^s.log2 := by
    have hh : 4+h = s.log2 := by dsimp [h]; omega
    rw [←hh,pow_add]
    rfl
  have hDl : D ≤ s := hD ▸ Nat.log2_self_le (by omega)
  have hDu : s < 2*D := by
    rw [hD,mul_comm,←pow_succ]; exact Nat.lt_log2_self
  obtain ⟨x,m,hxo,hx,hE⟩ := lift_minus p hr (h+1)
  have hu2 : 2^(h+1) = 2*u := by simp [u,pow_succ,mul_comm]
  rw [hu2] at hx hE
  have hEU : p+x^2 = D*m := by dsimp [D]; nlinarith
  have hchoice : ∀ a b : Fin 4, b.val % 2 = 1 →
      ∃ i : Fin 4, (a.val+i.val*b.val)%4=3 := by decide
  obtain ⟨i,hi⟩ := hchoice ⟨m%4,Nat.mod_lt _ (by decide)⟩
    ⟨x%4,Nat.mod_lt _ (by decide)⟩ (by
      obtain ⟨k,hk⟩ := hxo; dsimp; omega)
  change (m%4+i.val*(x%4))%4=3 at hi
  let y := x + 8*u*i.val
  let m' := m+i.val*x+4*u*i.val^2
  have hm' : m' % 4 = 3 := by
    change (m+i.val*x+4*u*i.val^2)%4=3
    rw [show 4*u*i.val^2 = 4*(u*i.val^2) by ring,Nat.add_mul_mod_self_left]
    have hmcong : m ≡ m%4 [MOD 4] := by simp [Nat.ModEq]
    have hxcong : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
    have hc : (m+i.val*x)%4 = (m%4+i.val*(x%4))%4 :=
      hmcong.add ((Nat.ModEq.refl i.val).mul hxcong)
    exact hc.trans hi
  have hy : y < 2*D := by
    have hil : i.val ≤ 3 := by have := i.isLt; omega
    have hv := Nat.mul_le_mul_left (8*u) hil
    dsimp [y,D]; omega
  have hnew : p+y^2 = D*m' := by
    calc
      p+y^2 = (p+x^2) + 16*u*(i.val*x+4*u*i.val^2) := by dsimp [y]; ring
      _ = D*m' := by rw [hEU]; dsimp [D,m']; ring
  have hDpos : 0 < D := by dsimp [D,u]; positivity
  have h1 := Nat.pow_le_pow_left (show s+1 ≤ 2*D by omega) 2
  have h2 := Nat.pow_le_pow_left (show y ≤ 2*D by omega) 2
  have htop : p < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hmD : m' < 8*D := by
    by_contra! hb
    have := Nat.mul_le_mul_left D hb
    nlinarith
  have hmSmall : m' < 8*s := by omega
  have hmp : m' < p := by
    have hs2 : s^2 ≤ p := Nat.sqrt_le' _
    have hs8 := Nat.mul_le_mul_left s (show 8 ≤ s by omega)
    nlinarith
  obtain ⟨q,hq,h3,hqm,hsq⟩ := negative_witness p y m' D hp (by omega) hm' hmp hnew
  exact ⟨q,hq,h3,hqm.trans_lt hmp,hqm.trans_lt hmSmall,hsq⟩

open OMA.S_oeis_a215658

theorem comparison_set : A192579 = ({2,3,5,7,17} : Set ℕ) := by
  ext p
  change (p.Prime ∧ ∀ q : ℕ, q.Prime → q % 4 = 3 → q < p → ¬ IsSquare (q : ZMod p)) ↔ _
  by_cases h : 17 < p
  · constructor
    · intro ⟨hp,hn⟩
      obtain ⟨q,hq,h3,hlt,hsq⟩ := gica p hp h
      exact False.elim (hn q hq h3 hlt hsq)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega
  have he : (∀ q : ℕ, q.Prime → q % 4 = 3 → q < p → ¬ IsSquare (q : ZMod p)) ↔
      (∀ q : Fin p, q.val.Prime → q.val % 4 = 3 → ¬ IsSquare (q.val : ZMod p)) := by
    constructor
    · intro H q hq hc; exact H q hq hc q.isLt
    · intro H q hq hc hb; exact H ⟨q,hb⟩ hq hc
  rw [he]
  have hp : p ≤ 17 := by omega
  interval_cases p <;> first | norm_num [Set.mem_insert_iff] <;> done | decide

theorem least_increment (p : ℕ) :
    leastK p = ((primorial p).sqrt+1)^2 - primorial p := by
  let P := primorial p
  let k := (P.sqrt+1)^2-P
  let S := {j : ℕ | 0 < j ∧ IsSquare (P+j)}
  change sInf S = k
  have hlo := Nat.sqrt_le' P
  have hhi : P < (P.sqrt+1)^2 := Nat.lt_succ_sqrt' P
  have he : P+k = (P.sqrt+1)^2 := by dsimp [k]; omega
  have hk : k ∈ S := ⟨by dsimp [k]; omega, P.sqrt+1, by simpa [pow_two] using he⟩
  apply le_antisymm (Nat.sInf_le hk)
  obtain ⟨hj,y,hy⟩ := Nat.sInf_mem (show S.Nonempty from ⟨k,hk⟩)
  have hys : P.sqrt < y := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have hyy := Nat.pow_le_pow_left (show P.sqrt+1 ≤ y by omega) 2
  nlinarith

theorem primorial_small (p : ℕ) (hp : p ≤ 17) :
    p ∈ A215658 ↔ p ∈ ({2,3,5,7,17} : Set ℕ) := by
  change (p.Prime ∧ primorial p + leastK p = (leastK p)^2) ↔ _
  rw [least_increment]
  have h2 : primorial 2 = 2 := by decide
  have h3 : primorial 3 = 6 := by decide
  have h5 : primorial 5 = 30 := by decide
  have h7 : primorial 7 = 210 := by decide
  have h11 : primorial 11 = 2310 := by decide
  have h13 : primorial 13 = 30030 := by decide
  have h17 : primorial 17 = 510510 := by decide
  have calcSqrt (a b : ℕ) (lo : b^2 ≤ a) (hi : a < (b+1)^2) : a.sqrt = b :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hi)) (Nat.le_sqrt'.mpr lo)
  have S0 : Nat.sqrt 2 = 1 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S1 : Nat.sqrt 6 = 2 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S2 : Nat.sqrt 30 = 5 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S3 : Nat.sqrt 210 = 14 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S4 : Nat.sqrt 2310 = 48 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S5 : Nat.sqrt 30030 = 173 := calcSqrt _ _ (by norm_num) (by norm_num)
  have S6 : Nat.sqrt 510510 = 714 := calcSqrt _ _ (by norm_num) (by norm_num)
  interval_cases p <;> try simp only [h2,h3,h5,h7,h11,h13,h17,S0,S1,S2,S3,S4,S5,S6]
  all_goals decide

/-- The proposed inequality of the two OEIS sets is equivalent to the existence
    of a pronic primorial strictly beyond the five known primes. -/
theorem original_iff : (A215658 ≠ A192579) ↔ OMA.R_oeis_a215658_R1.H1 := by
  constructor
  · contrapose!
    intro hn
    ext p
    rw [comparison_set]
    by_cases hp : p ≤ 17
    · exact primorial_small p hp
    · constructor
      · intro ⟨hpr,he⟩
        have hk : 0 < leastK p := by
          rw [least_increment]; exact Nat.sub_pos_of_lt (Nat.lt_succ_sqrt' _)
        have hz : leastK p-1+1 = leastK p := by omega
        apply False.elim
        apply hn
        refine ⟨p,leastK p-1,hpr,by omega,?_⟩
        rw [hz]
        nlinarith [congrArg (fun u : ℕ => u * leastK p) hz]
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega
  · exact fun h => OMA.R_oeis_a215658_R1.main h gica

end OMA.P_oeis_a215658_R1_H2

theorem OMA.solution : OMA.R_oeis_a215658_R1.H2 := OMA.P_oeis_a215658_R1_H2.gica
