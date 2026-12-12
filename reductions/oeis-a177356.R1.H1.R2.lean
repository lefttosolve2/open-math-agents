import OMAReductions.R_oeis_a177356_R1

-- Credit: @ipt01titus
/-! Binary rumor sequences. An odd word of weight 2^e supplies a positive
terminating seed at the power checkpoint 2^e. Complementing the word and
following a seed-one orbit extends the certificate to a larger exponent.
Dividing its weight identity by 2^e gives a finite representation of 1
by distinct i/2^i. For background on these representations, see
P. Borwein and T. Loring, Math. Comp. 54 (1990), 377–394, and
S. Tengely, M. Ulas and J. Zygadło, J. Number Theory 217 (2020), 445–459. -/

namespace OMA.R_oeis_a177356_R1_H1_R2
open OMA.S_oeis_a177356

-- The exact jump and digit-sum lemmas are from our higher-base submission, PR 240332.
lemma append_weight {b a d : ℕ} (hb : 2 ≤ b) (hd : d < b) (t : ℕ) :
    (∑ j ∈ Finset.range (t+1), (t+1-j) * (((b*a+d)/b^j)%b) * b^j) =
      b * (∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j) + (t+1)*d := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hd, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show t+1-(j+1) = t-j by omega, pow_succ', ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd, Nat.add_zero]
  ring

/-- The quotient word of length t and its weighted sum, obtained without iterating
any divisions outside the original recurrence. -/
lemma word_certificate {b n x : ℕ} (hb : 2 ≤ b) (hx : x ≤ n) (t : ℕ) :
    ∃ a < b^t,
      let w := ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j
      b^t*x = rumorSeq b n x t + n*a + w ∧
      w + (t+2) ≤ 2*b^t ∧ a ≤ w := by
  induction t with
  | zero => exact ⟨0, by simp, by simp [rumorSeq]⟩
  | succ t ih =>
    obtain ⟨a, ha, he, hw, haw⟩ := ih
    let d := (b*rumorSeq b n x t)/(t+1+n)
    have hv : rumorSeq b n x t ≤ t+n := by
      cases t with
      | zero => simpa [rumorSeq] using hx
      | succ k => exact (Nat.mod_lt _ (by omega)).le
    have hd : d < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    have step := Nat.mod_add_div (b*rumorSeq b n x t) (t+1+n)
    change rumorSeq b n x (t+1) + (t+1+n)*d = _ at step
    refine ⟨b*a+d, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left b (show a+1 ≤ b^t by omega)
      rw [pow_succ']
      nlinarith only [h,hd]
    dsimp only
    rw [append_weight hb hd t, pow_succ']
    constructor
    · rw [mul_assoc, he]
      nlinarith only [step]
    constructor
    · have h := Nat.mul_le_mul_left b hw
      have u := Nat.mul_le_mul_left (t+1) (show d+1 ≤ b by omega)
      nlinarith only [h,u,hb]
    · have h := Nat.mul_le_mul_left b haw
      nlinarith only [h, Nat.zero_le (t*d)]

/-- At offset K=b^t*q, every normalized aligned seed q*(a+1) has an explicit
t-step endpoint. Its successive quotient digits are the base-b digits of a. -/
theorem power_jump {b q t a : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (ha : a+1 ≤ b^t) :
    let K := b^t*q
    rumorSeq b K (q*(a+1)) t =
      K - ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j := by
  let K := b^t*q
  let x := q*(a+1)
  have hk : 0 < K := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hK : 2*b^t ≤ K := by dsimp [K]; nlinarith only [Nat.mul_le_mul_left (b^t) hq]
  have hx : x ≤ K := by dsimp [x,K]; nlinarith only [Nat.mul_le_mul_left q ha]
  obtain ⟨c,hc,he,hw,hcw⟩ := word_certificate hb hx t
  let w := ∑ j ∈ Finset.range t, (t-j)*((c/b^j)%b)*b^j
  let y := rumorSeq b K x t
  change b^t*x = y + K*c + w at he
  change w + (t+2) ≤ 2*b^t at hw
  change c ≤ w at hcw
  rw [show b^t*x = K*(a+1) by dsimp [x,K]; ring] at he
  have hy : y ≤ t+K := by
    cases t with
    | zero => simpa [y,rumorSeq] using hx
    | succ k => exact (Nat.mod_lt _ (by omega)).le
  have hp : 0 < y+w := by
    by_contra! h
    have hc0 : c = 0 := by omega
    have hz : K*c = 0 := by simp [hc0]
    rw [hz] at he
    apply (Nat.ne_of_gt (Nat.mul_pos hk (by omega : 0 < a+1)))
    calc K*(a+1) = y + 0 + w := he
         _ = 0 := by omega
  have hlt : y+w < 2*K := by omega
  have hs : c < a+1 := by
    by_contra! h
    have := Nat.mul_le_mul_left K h
    omega
  have ht : a+1 < c+2 := by
    by_contra! h
    have u := Nat.mul_le_mul_left K h
    rw [Nat.mul_add] at u
    omega
  have hca : c = a := by omega
  subst c
  rw [Nat.mul_add, Nat.mul_one] at he
  change y = K - w
  omega

lemma shift (b n x j k : ℕ) :
    rumorSeq b n x (j+k) = rumorSeq b (n+j) (rumorSeq b n x j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (b * rumorSeq b n x (j+k)) % (j+k+1+n) =
      (b * rumorSeq b (n+j) (rumorSeq b n x j) k) % (k+1+(n+j))
    rw [ih, show j+k+1+n = k+1+(n+j) by omega]

lemma zero_start (b n t : ℕ) : rumorSeq b n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

lemma hit_of_collision {b n x y m : ℕ} (he : rumorSeq b n x m = rumorSeq b n y m)
    (hy : ∃ k, rumorSeq b n y k = 0) : ∃ k, rumorSeq b n x k = 0 := by
  obtain ⟨k,hk⟩ := hy
  refine ⟨m+k, ?_⟩
  rw [shift, he, ← shift, Nat.add_comm m k, shift, hk, zero_start]

/-- Finite representations of 1 as a sum of distinct i/2^i with unbounded largest index. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ e ≥ L, ∃ a < 2^e,
    a%2=1 ∧ (∑ j ∈ Finset.range e, (e-j)*((a/2^j)%2)*2^j) = 2^e

/-- At sufficiently late powers of two, positive even seeds eventually meet. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ e ≥ E, ∀ x y : ℕ,
    0 < x → x < 2^e → 2 ∣ x → 0 < y → y < 2^e → 2 ∣ y →
      ∃ k, rumorSeq 2 (2^e) x k = rumorSeq 2 (2^e) y k

section
variable (w : ℕ → ℕ → ℕ)
variable (base : w 0 0 = 0)
variable (append : ∀ t a d, d < 2 → w (t+1) (2*a+d) = 2*w t a + (t+1)*d)

include base append in
lemma complement_sum (t a c : ℕ) (h : a+c+1 = 2^t) :
    w t a + w t c + (t+2) = 2*2^t := by
  induction t generalizing a c with
  | zero =>
    have hp : a+c+1=1 := h
    obtain ⟨ha,hc⟩ : a=0 ∧ c=0 := by omega
    simp [ha,hc,base]
  | succ t ih =>
    have hp : a/2 + c/2 + 1 = 2^t := by rw [pow_succ] at h; omega
    have hr : a%2 + c%2 = 1 := by rw [pow_succ] at h; omega
    have ra := append t (a/2) (a%2) (Nat.mod_lt _ (by decide))
    have rc := append t (c/2) (c%2) (Nat.mod_lt _ (by decide))
    rw [show 2*(a/2)+a%2=a by omega] at ra
    rw [show 2*(c/2)+c%2=c by omega] at rc
    rw [ra,rc,pow_succ]
    have D := congrArg (fun z : ℕ => (t+1)*z) hr
    nlinarith only [ih _ _ hp, D]

include append in
lemma encoded_prefix (e c : ℕ) (he : 2 ≤ e) (hc : c < 2^e) (hw : w e c + 2 = 2^e)
    (k : ℕ) : ∃ a < 2^(e+k), w (e+k) a + rumorSeq 2 e 2 k = 2^(e+k) := by
  induction k with
  | zero => exact ⟨c,hc,hw⟩
  | succ k ih =>
    obtain ⟨a,ha,hh⟩ := ih
    let d := (2*rumorSeq 2 e 2 k)/(k+1+e)
    have hv : rumorSeq 2 e 2 k ≤ k+e := by
      cases k with
      | zero => simpa [rumorSeq] using he
      | succ j => exact (Nat.mod_lt _ (by omega)).le
    have hd : d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have eqn := Nat.mod_add_div (2*rumorSeq 2 e 2 k) (k+1+e)
    change rumorSeq 2 e 2 (k+1)+(k+1+e)*d = _ at eqn
    refine ⟨2*a+d,?_,?_⟩
    · rw [show e+(k+1)=e+k+1 by omega,pow_succ]; omega
    rw [show e+(k+1)=e+k+1 by omega, append _ _ _ hd,pow_succ]
    have ax : e+k+1 = k+1+e := by omega
    rw [ax]
    omega

lemma first_crossing (e m : ℕ) (hit : rumorSeq 2 e 2 m = 0) :
    ∃ k, 0 < rumorSeq 2 e 2 k ∧ rumorSeq 2 e 2 (k+1) = 0 := by
  induction m with
  | zero => simp [rumorSeq] at hit
  | succ m ih =>
    by_cases h : rumorSeq 2 e 2 m = 0
    · exact ih h
    · exact ⟨m,by omega,hit⟩

include base append in
lemma extend_at_half (e a k : ℕ) (he : 6 ≤ e)
    (ha : a < 2^e) (odd : a%2=1) (hw : w e a = 2^e) (last : 2*rumorSeq 2 e 2 k = e+k+1) :
    ∃ v < 2^(e+k+1), v%2=1 ∧ w (e+k+1) v = 2^(e+k+1) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  change e=t+1 at ht
  let c := 2^e-a
  have two : 2^e = 2*(2^t) := by rw [ht,pow_succ']
  have decay : c < 2^e := by dsimp [c]; omega
  have hc : a/2 + c/2 + 1 = 2^t := by dsimp [c]; omega
  have ca : 2*(a/2)+1=a := by omega
  have cc : 2*(c/2)+1=c := by dsimp [c]; omega
  have wa := append t (a/2) 1 (by decide)
  have wc := append t (c/2) 1 (by decide)
  rw [ca,← ht,hw] at wa
  rw [cc,← ht] at wc
  have comp := complement_sum w base append t _ _ hc
  have hwc : w e c + 2 = 2^e := by omega
  obtain ⟨u,hu,uw⟩ := encoded_prefix w append e c (by omega) decay hwc k
  refine ⟨2*u+1,?_,by omega,?_⟩
  · rw [pow_succ]; omega
  rw [append _ _ _ (by decide),pow_succ]
  omega

lemma half_before_hit (e k : ℕ) (he : 6 ≤ e) (hp : 0 < rumorSeq 2 e 2 k)
    (hz : rumorSeq 2 e 2 (k+1)=0) : 2*rumorSeq 2 e 2 k = e+k+1 := by
  have bound : rumorSeq 2 e 2 k < k+1+e := by
    cases k with
    | zero => simp [rumorSeq]; omega
    | succ j => exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  have mod := Nat.mod_add_div (2*rumorSeq 2 e 2 k) (k+1+e)
  change rumorSeq 2 e 2 (k+1) + _ = _ at mod
  rw [hz,zero_add] at mod
  have quotient : (2*rumorSeq 2 e 2 k)/(k+1+e)=1 := by
    have H := (Nat.div_lt_iff_lt_mul (show 0<k+1+e by omega)).mpr
      (show 2*rumorSeq 2 e 2 k < 2*(k+1+e) by omega)
    have nz : (2*rumorSeq 2 e 2 k)/(k+1+e) ≠ 0 := by
      intro q0
      rw [q0,mul_zero] at mod
      omega
    exact Nat.le_antisymm (Nat.le_of_lt_succ H) (Nat.one_le_iff_ne_zero.mpr nz)
  rw [quotient,mul_one] at mod
  omega

lemma seed_two_from_one (e : ℕ) (he : 6 ≤ e) (single : ∃ m, rumorSeq 2 (e-1) 1 m=0) :
    ∃ j, rumorSeq 2 e 2 j=0 := by
  obtain ⟨m,hm⟩ := single
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by intro h0; simp [h0,rumorSeq] at hm)
  have step : rumorSeq 2 (e-1) 1 1 = 2 := by
    change 2 % (1+(e-1))=2
    exact Nat.mod_eq_of_lt (by omega)
  rw [show m=1+j by omega, shift,step,show e-1+1=e by omega] at hm
  exact ⟨j,hm⟩

end

/-- The word is an unconditional first-zero certificate for its even seed. -/
theorem certificate_first_zero {e a : ℕ} (he : 0 < e) (ha : a < 2^e) (odd : a%2=1)
    (hw : (∑ j ∈ Finset.range e, (e-j)*((a/2^j)%2)*2^j) = 2^e) :
    rumorSeq 2 (2^e) (a+1) e=0 ∧ ∀ j < e, rumorSeq 2 (2^e) (a+1) j ≠ 0 := by
  let K := 2^e
  let w := fun t a : ℕ => ∑ j ∈ Finset.range t, (t-j)*((a/2^j)%2)*2^j
  change w e a = 2^e at hw
  have app (t a d : ℕ) (hd : d<2) : w (t+1) (2*a+d)=2*w t a+(t+1)*d :=
    append_weight (by decide) hd t
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  change e=t+1 at ht
  have two : K = 2^t*2 := by dsimp [K]; rw [ht,pow_succ]
  have wa := app t (a/2) 1 (by decide)
  rw [show 2*(a/2)+1=a by omega,← ht,hw] at wa
  have jump := power_jump (q:=2) (t:=t) (a:=a/2) (by decide : 2≤2) (by decide) (by dsimp [K] at two; omega)
  change rumorSeq 2 (2^t*2) (2*(a/2+1)) t = 2^t*2 - w t (a/2) at jump
  rw [← two,show 2*(a/2+1)=a+1 by omega] at jump
  have kill : rumorSeq 2 K (a+1) e=0 := by
    change w e a = K at hw
    change K = 2*w t (a/2) + e*1 at wa
    rw [ht,rumorSeq,jump,show 2*(K-w t (a/2))=t+1+K by omega,Nat.mod_self]
  refine ⟨kill,?_⟩
  intro j hj bad
  have nz : rumorSeq 2 K (a+1) t ≠ 0 := by
    change K = 2*w t (a/2) + e*1 at wa
    rw [jump]
    omega
  apply nz
  rw [← Nat.add_sub_of_le (show j≤t by omega),shift]
  rw [bad,zero_start]

/-- Every positive normalized seed divisible by the base at offset b^e needs at least e steps to hit zero. -/
theorem no_early_aligned_hit {b e x t : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hK : x ≤ b^e)
    (aligned : b ∣ x) (ht : t < e) : rumorSeq b (b^e) x t ≠ 0 := by
  intro hit
  obtain ⟨a,_,he,hw,ha⟩ := word_certificate hb hK t
  let W := ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j
  change b^t*x = rumorSeq b (b^e) x t + b^e*a + W at he
  change W+(t+2) ≤ 2*b^t at hw
  change a ≤ W at ha
  rw [hit,zero_add] at he
  have div1 : b^(t+1) ∣ b^t*x := by simpa [pow_succ] using Nat.mul_dvd_mul_left (b^t) aligned
  have div2 : b^(t+1) ∣ b^e*a := dvd_mul_of_dvd_left (pow_dvd_pow b ht) a
  rw [he] at div1
  have divW := (Nat.dvd_add_right div2).mp div1
  have small : W < b^(t+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (b^t) hb
    omega
  have W0 : W = 0 := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) divW)) small
  have a0 : a=0 := by omega
  rw [a0,mul_zero,W0,zero_add] at he
  exact (Nat.ne_of_gt (Nat.mul_pos (by positivity) hx)) he

/-- At the earliest possible time, the digit condition also is necessary, and
the word is uniquely determined by the seed. -/
theorem exact_aligned_hit_iff {b e x : ℕ} (hb : 2 ≤ b) (he : 0 < e) (hx : 0 < x) (hK : x ≤ b^e)
    (aligned : b ∣ x) :
    rumorSeq b (b^e) x e = 0 ↔
      (∑ j ∈ Finset.range e, (e-j)*(((x-1)/b^j)%b)*b^j) = b^e := by
  constructor
  · intro hit
    obtain ⟨a,_,eqn,bound,leW⟩ := word_certificate hb hK e
    let W := ∑ j ∈ Finset.range e, (e-j)*((a/b^j)%b)*b^j
    change b^e*x = rumorSeq b (b^e) x e + b^e*a + W at eqn
    change W+(e+2) ≤ 2*b^e at bound
    change a ≤ W at leW
    rw [hit,zero_add] at eqn
    have pos : 0 < b^e := by positivity
    have ax : a ≤ x := by
      exact Nat.le_of_mul_le_mul_left (show b^e*a ≤ b^e*x by omega) pos
    have lt : x < a+2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b^e)
      rw [Nat.mul_add]
      omega
    have Wpos : 0 < W := by
      by_contra! h
      have a0 : a=0 := by omega
      rw [a0,mul_zero] at eqn
      have := Nat.mul_pos pos hx
      omega
    have ne : a ≠ x := by intro h; rw [h] at eqn; omega
    have xx : x = a+1 := by omega
    rw [xx,Nat.mul_succ] at eqn
    change (∑ j ∈ Finset.range e, (e-j)*(((x-1)/b^j)%b)*b^j) = b^e
    rw [show x-1=a by omega]
    change W = b^e
    omega
  · intro hw
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    change e=t+1 at ht
    obtain ⟨u,hu⟩ := aligned
    have hu0 : u ≠ 0 := by intro h; rw [h,mul_zero] at hu; omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hu0
    rw [hv] at hu
    change x=b*(v+1) at hu
    have last : x-1=b*v+(b-1) := by rw [hu,Nat.mul_succ]; omega
    have lim : v+1 ≤ b^t := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
      calc
        b*(v+1) = x := hu.symm
        _ ≤ b^e := hK
        _ = b*b^t := by rw [ht,pow_succ']
    let W := ∑ j ∈ Finset.range t, (t-j)*((v/b^j)%b)*b^j
    have jump := power_jump hb hb lim
    change rumorSeq b (b^t*b) (b*(v+1)) t = b^t*b-W at jump
    have Kt : b^e = b^t*b := by rw [ht,pow_succ]
    rw [← Kt,← hu] at jump
    have weight := append_weight (a:=v) (d:=b-1) hb (by omega) t
    rw [← last,← ht,hw] at weight
    change b^e = b*W + e*(b-1) at weight
    have Wle : W ≤ b^e := by
      have := Nat.mul_le_mul_right W (show 1 ≤ b by omega)
      simp only [one_mul] at this
      omega
    have prod : b*(b^e-W)=(b-1)*(e+b^e) := by
      have A := Nat.sub_add_cancel Wle
      have B := congrArg (fun y : ℕ => b*y) A
      have C : b-1+1=b := by omega
      nlinarith only [weight,B,congrArg (fun y : ℕ => y*b^e) C]
    rw [ht] at jump prod
    rw [ht,rumorSeq,jump,prod,Nat.mul_mod_left]
/-- The earliest possible hit is excluded as well unless the exponent is divisible by the base. -/
theorem dvd_exponent_of_exact_hit {b e x : ℕ} (hb : 2 ≤ b) (he : 0 < e)
    (hx : 0 < x) (hK : x ≤ b^e) (aligned : b ∣ x) (hit : rumorSeq b (b^e) x e=0) :
    b ∣ e := by
  have hw := (exact_aligned_hit_iff hb he hx hK aligned).mp hit
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  change e=t+1 at ht
  obtain ⟨u,hu⟩ := aligned
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by intro h; rw [h,mul_zero] at hu; omega)
  rw [hv] at hu
  change x=b*(v+1) at hu
  have last : x-1=b*v+(b-1) := by rw [hu,Nat.mul_succ]; omega
  have weight := append_weight (a:=v) (d:=b-1) hb (by omega) t
  rw [← last,← ht,hw] at weight
  have db : b ∣ b^e := ⟨b^t,by rw [ht,pow_succ']⟩
  rw [weight] at db
  have de := (Nat.dvd_add_right (dvd_mul_right b _)).mp db
  have sum : e*(b-1)+e=e*b := by
    conv_rhs => rw [show b=b-1+1 by omega,Nat.mul_succ]
  apply (Nat.dvd_add_right de).mp
  rw [sum]
  exact dvd_mul_left _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem cofinal_of_seed_one
    (single : ∀ e : ℕ, 12230 ≤ e →
      (∃ a < 2^e, a%2=1 ∧ (∑ j ∈ Finset.range e, (e-j)*((a/2^j)%2)*2^j) = 2^e) →
      ∃ k, rumorSeq 2 (e-1) 1 k = 0) : H1 := by
  let w := fun t a : ℕ => ∑ j ∈ Finset.range t, (t-j)*((a/2^j)%2)*2^j
  have wb : w 0 0 = 0 := by simp [w]
  have app (t a d : ℕ) (hd : d<2) : w (t+1) (2*a+d)=2*w t a+(t+1)*d :=
    append_weight (by decide) hd t
  let good := fun e : ℕ => ∃ a < 2^e, a%2=1 ∧ w e a=2^e
  have advance (e k : ℕ) (he : 6 ≤ e) (old : good e)
      (last : 2*rumorSeq 2 e 2 k = e+k+1) : good (e+k+1) := by
    obtain ⟨a,ha,odd,hw⟩ := old
    exact extend_at_half w wb app e a k he ha odd hw last
  have g6 : good 6 := ⟨23,by decide,by decide,by decide⟩
  have g8 : good 8 := advance 6 1 (by decide) g6 (by decide +kernel)
  have g14 : good 14 := advance 8 5 (by decide) g8 (by decide +kernel)
  have g32 : good 32 := advance 14 17 (by decide) g14 (by decide +kernel)
  have g392 : good 392 := advance 32 359 (by decide) g32 (by decide +kernel)
  have g12230 : good 12230 := advance 392 11837 (by decide) g392 (by decide +kernel)
  have cofinal (L : ℕ) : ∃ e ≥ L, 12230 ≤ e ∧ good e := by
    induction L with
    | zero => exact ⟨12230,by decide,by decide,g12230⟩
    | succ L ih =>
      obtain ⟨e,hL,he,hgood⟩ := ih
      obtain ⟨j,hj⟩ := seed_two_from_one e (by omega) (single e he hgood)
      obtain ⟨k,hp,hz⟩ := first_crossing e j hj
      exact ⟨e+k+1,by omega,by omega,advance e k (by omega) hgood (half_before_hit e k (by omega) hp hz)⟩
  intro L
  obtain ⟨e,he,_,cert⟩ := cofinal L
  exact ⟨e,he,cert⟩

/-- The termination conjecture in base two implies both conditions of the reduction. -/
theorem requirements_of_binary_termination (h : OMA.R_oeis_a177356_R1.H1) : H1 ∧ H2 := by
  constructor
  · apply cofinal_of_seed_one
    intro e he _
    exact h (e-1) 1 (by decide) (by omega)
  · refine ⟨0,?_⟩
    intro e _ x y hx hxl _ hy hyl _
    obtain ⟨k,hk⟩ := h (2^e) x hx hxl.le
    obtain ⟨m,hm⟩ := h (2^e) y hy hyl.le
    refine ⟨k+m,?_⟩
    calc
      rumorSeq 2 (2^e) x (k+m) = 0 := by rw [shift,hk,zero_start]
      _ = rumorSeq 2 (2^e) y (k+m) := by rw [Nat.add_comm k m,shift,hm,zero_start]

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1.H1 := by
  intro cofinal merge n z _ _
  let w := fun t a : ℕ => ∑ j ∈ Finset.range t, (t-j)*((a/2^j)%2)*2^j
  have wb : w 0 0 = 0 := by simp [w]
  have app (t a d : ℕ) (hd : d<2) : w (t+1) (2*a+d)=2*w t a+(t+1)*d :=
    append_weight (by decide) hd t
  obtain ⟨E,hE⟩ := merge
  obtain ⟨e,he,a,ha,odd,hw⟩ := cofinal (E+n+6)
  change w e a = 2^e at hw
  let K := 2^e
  have hK : n < K := by have := Nat.lt_two_pow_self (n:=e); dsimp [K]; omega
  have haK : a+1 < K := by
    by_contra! h
    have eqn : a+0+1=2^e := by dsimp [K] at h; omega
    have allBits := complement_sum w wb app e a 0 eqn
    rw [hw,show w e 0 = 0 by simp [w]] at allBits
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
    have gap := Nat.lt_two_pow_self (n:=j)
    rw [hj,pow_succ] at allBits
    omega
  have kill := (certificate_first_zero (e:=e) (a:=a) (by omega) ha odd hw).1
  have two : 2 ∣ K := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
    exact ⟨2^t,by dsimp [K]; rw [ht,pow_succ']⟩
  let i := K-n
  have hi : 0 < i := by dsimp [i]; omega
  have ni : n+i=K := by dsimp [i]; omega
  let v := rumorSeq 2 n z i
  have arrived : v < K ∧ 2 ∣ v := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    have lev : j+1+n=K := by omega
    dsimp [v]
    rw [hj,rumorSeq,lev]
    exact ⟨Nat.mod_lt _ (by omega),(Nat.dvd_mod_iff two).mpr (dvd_mul_right _ _)⟩
  by_cases zero : v=0
  · exact ⟨i,zero⟩
  obtain ⟨m,hmeet⟩ := hE e (by omega) v (a+1) (by omega) arrived.1 arrived.2
    (by omega) haK (by omega)
  obtain ⟨u,hu⟩ := hit_of_collision hmeet ⟨e,kill⟩
  refine ⟨i+u,?_⟩
  rw [shift,ni]
  exact hu

end OMA.R_oeis_a177356_R1_H1_R2
