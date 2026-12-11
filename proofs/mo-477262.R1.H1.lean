import OMAReductions.R_mo_477262_R1

/-!
# Practical generators of the multiplicative semigroup of rationals above one

Source: https://mathoverflow.net/questions/477262
Step mo-477262.R1.H1, credit @Halldon.

We prove the stronger statement `OMA.Sun.previous_all` for every X > 1.
Write P(X) = X/(X-1). When 1/X = 1/Y + 1/V, a direct factorization gives

    P(X) = P(Y) P(V) P((Y-1)(V-1)).

Allow construction from a seed at most p, followed by multiplications by
b ≤ 2x+1 at current value x. We induct on p. An odd maximal seed m at X=mK
can be replaced by m+1, an even seed obtained from a smaller one. Take
Y=(m+1)K, V=mY. The first two factors use only smaller seeds. Recursing on
the correction multiplies its denominator by V²(Y-1), allowing one reserved
factor of two to be removed at each iteration. This is the amplification
argument below. At seed 1 the practical case follows from the three-free
lemma of @UlteriorAI and the fitting case of @WahajAB, with a doubling
argument to reach the latter.

The question about products of pairwise distinct generators is separate.
-/

open OMA.S_mo_477262
namespace OMA.Sun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/148954
-- The practical-number lemmas follow @UlteriorAI's R1, with the
-- @timzbinden08-afk quotient and remainder argument credited there.
private theorem subsum {a : ℕ} (ha : Practical a) {t : ℕ} (ht : t ≤ a) :
    ∃ s ⊆ a.divisors, ∑ i ∈ s, i = t := by
  rcases t with _ | t
  · exact ⟨∅, by simp, by simp⟩
  · exact ha.2 _ (by omega) ht

/-- The small-multiplier case of Margenstern's lemma. The quotient and
remainder argument follows @timzbinden08-afk's proof in
`proofs/oeis-a373421.R1.H2.R1.H1.lean`. -/
theorem practical_mul {a b : ℕ} (ha : Practical a) (hb : 0 < b)
    (bound : b ≤ a + 1) : Practical (a * b) := by
  have hab := Nat.mul_pos ha.1 hb
  refine ⟨hab, ?_⟩
  intro N _ hN
  have hr := Nat.mod_lt N hb
  have hq : N / b ≤ a := Nat.div_le_of_le_mul (by simpa only [mul_comm b a] using hN)
  obtain ⟨R, hR, hrSum⟩ := subsum ha (show N % b ≤ a by omega)
  obtain ⟨Q, hQ, hqSum⟩ := subsum ha hq
  refine ⟨R ∪ Q.image (b * ·), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hi)) b, hab.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨by
        rw [mul_comm a b]
        exact Nat.mul_dvd_mul_left b (Nat.dvd_of_mem_divisors (hQ hd)), hab.ne'⟩
  · have hd : Disjoint R (Q.image (b * ·)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hiQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hiQ
      have dpos := Nat.pos_of_mem_divisors (hQ hd)
      have hle : b * d ≤ N % b := by
        rw [← hrSum]
        exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hi
      have := Nat.le_mul_of_pos_right b dpos
      omega
    rw [Finset.sum_union hd,
      Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left hb h),
      ← Finset.mul_sum, hrSum, hqSum]
    have := Nat.div_add_mod N b
    omega

theorem practical_one : Practical 1 := by
  refine ⟨by decide, ?_⟩
  intro n hn h
  have : n = 1 := by omega
  subst n
  exact ⟨{1}, by simp, by simp⟩

/-- Expand the ratio X/(X-1) using an Egyptian fraction 1/X = 1/Y + 1/V.
The reciprocal correction has denominator (Y-1)(V-1). -/
private theorem split_ratio {X Y V : ℕ} (hx : 1 < X) (hy : 1 < Y) (hv : 1 < V)
    (heq : X * (Y + V) = Y * V) :
    (X : ℚ) / ((X : ℚ) - 1) =
      (Y : ℚ) / ((Y : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) *
      ((((Y - 1) * (V - 1) : ℕ) : ℚ) / ((((Y - 1) * (V - 1) : ℕ) : ℚ) - 1)) := by
  have hx' : 1 < (X : ℚ) := by exact_mod_cast hx
  have hy' : 1 < (Y : ℚ) := by exact_mod_cast hy
  have hv' : 1 < (V : ℚ) := by exact_mod_cast hv
  have e : (X : ℚ) * (Y + V) = Y * V := by exact_mod_cast heq
  have nz : ((Y : ℚ) - 1) * (V - 1) - 1 ≠ 0 := by
    have ex : (0 : ℚ) < (X-1 : ℚ) * (Y+V) :=
      mul_pos (by linarith) (by linarith)
    exact ne_of_gt (by nlinarith only [ex, e])
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Y), Nat.cast_sub (by omega : 1 ≤ V),
    Nat.cast_one]
  have dx : (X : ℚ) - 1 ≠ 0 := by linarith
  have dy : (Y : ℚ) - 1 ≠ 0 := by linarith
  have dv : (V : ℚ) - 1 ≠ 0 := by linarith
  field_simp
  nlinarith only [e]

private theorem tail_bound {Y V : ℕ} (hy : 4 ≤ Y) (hv : Y ≤ V) :
    V ≤ (Y - 1) * (V - 1) - 1 := by
  have h := Nat.mul_le_mul_right (V - 1) (show 2 ≤ Y - 1 by omega)
  omega

/-- Keeping the even factor V lets us consume one reserved factor of 2. -/
private theorem spend_two (k : ℕ) {V Y N : ℕ} (he : Even V) (hy : 4 ≤ Y)
    (hv : Y ≤ V) (hn : V ≤ N) (hp : Practical (2 * 2^(k+1) * N)) :
    Practical (2 * 2^k * (V^2 * (Y - 1) * N)) := by
  obtain ⟨q,hq⟩ := he
  have h0 : N ≤ 2 * 2^(k+1) * N := Nat.le_mul_of_pos_left _ (by positivity)
  have hp' := practical_mul hp (b := q) (by omega) (by omega)
  have h1 : N ≤ 2 * 2^(k+1) * N * q :=
    h0.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp'' := practical_mul hp' (b := V) (by omega) (by omega)
  have h2 : N ≤ 2 * 2^(k+1) * N * q * V :=
    h1.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp''' := practical_mul hp'' (b := Y - 1) (by omega) (by omega)
  convert hp''' using 1
  rw [hq, pow_succ 2 k]
  ring

private theorem next_value {Y V : ℕ} (hy : 4 ≤ Y) (hv : Y ≤ V) :
    let A := V * (Y - 1)
    let B := A * (V - 1)
    (A - 1) * (B - 1) - 1 = V^2 * (Y - 1) * ((Y - 1) * (V - 1) - 1) := by
  let A := V * (Y - 1)
  let B := A * (V - 1)
  have hA : V ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  have hB : A ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hz := tail_bound hy hv
  have hab := tail_bound (Y:=A) (V:=B) (by omega) hB
  change (A - 1) * (B - 1) - 1 = _
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sub (by omega : 1 ≤ (A-1)*(B-1)), Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_sub (by omega : 1 ≤ B),
    Nat.cast_sub (by omega : 1 ≤ (Y-1)*(V-1)), Nat.cast_pow, Nat.cast_one]
  dsimp only [A,B]
  push_cast [Nat.cast_sub (by omega : 1 ≤ V)]
  ring

/-- Starting from the correction factor, repeatedly split at V-1. The two
new main factors only require the weaker hypothesis T. The correction at
the next level can use a smaller reserve. -/
private theorem tail_ratio (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    (T : ℕ → Prop)
    (closed : ∀ {x b : ℕ}, T x → 0 < b → b ≤ 2*x+1 → T (x*b))
    (prev : ∀ x : ℕ, 1 < x → T x → (x:ℚ)/((x:ℚ)-1) ∈ S)
    (k Y V : ℕ) (hy : 4 ≤ Y) (hv : Y ≤ V) (he : Even V) (ht : T V)
    (hp : Practical (2 * 2^k * ((Y-1)*(V-1)-1))) :
    (((Y-1)*(V-1) : ℕ) : ℚ)/((((Y-1)*(V-1) : ℕ) : ℚ)-1) ∈ S := by
  have hn := tail_bound hy hv
  induction k generalizing Y V with
  | zero =>
    have hx : 1 < (Y-1)*(V-1) := by omega
    have h := allowed ((Y-1)*(V-1)-1) (by simpa using hp)
    rw [Nat.cast_sub hx.le, Nat.cast_one, sub_add_cancel] at h
    exact h
  | succ k ih =>
    let A := V * (Y - 1)
    let B := A * (V - 1)
    have hA : V ≤ A := Nat.le_mul_of_pos_right _ (by omega)
    have hB : A ≤ B := Nat.le_mul_of_pos_right _ (by omega)
    have ta : T A := closed ht (by omega) (by omega)
    have tb : T B := closed ta (by omega) (by omega)
    have eb : Even B := (he.mul_right (Y-1)).mul_right (V-1)
    have eq : (Y-1)*(V-1) * (A + B) = A * B := by
      have hab : A + B = A * V := by
        dsimp only [B]
        calc
          _ = A * (V-1+1) := by ring
          _ = A * V := by rw [Nat.sub_add_cancel (by omega : 1 ≤ V)]
      rw [hab]
      dsimp only [A,B]
      ring
    rw [split_ratio (by omega : 1 < (Y-1)*(V-1)) (by omega : 1 < A) (by omega : 1 < B) eq]
    have hnext : Practical (2 * 2^k * ((A-1)*(B-1)-1)) := by
      rw [show (A-1)*(B-1)-1 = V^2 * (Y-1) * ((Y-1)*(V-1)-1) from next_value hy hv]
      exact spend_two k he hy hv hn hp
    exact S.mul_mem (S.mul_mem (prev A (by omega) ta) (prev B (by omega) tb))
      (ih A B (by omega) hB eb tb hnext (tail_bound (by omega) hB))

/-- For a seed m, split the reciprocal of mK using Y = (m+1)K and V = mY.
Both Y and V belong to the lower seed class T. -/
theorem amplify (S : Submonoid ℚ) (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    (T : ℕ → Prop) (closed : ∀ {x b : ℕ}, T x → 0 < b → b ≤ 2*x+1 → T (x*b))
    (prev : ∀ x : ℕ, 1 < x → T x → (x:ℚ)/((x:ℚ)-1) ∈ S)
    {m K : ℕ} (hm : 3 ≤ m) (hK : 0 < K) (he : Even (m+1)) (hy : T ((m+1)*K)) :
    ((m*K:ℕ):ℚ)/(((m*K:ℕ):ℚ)-1) ∈ S := by
  let Y := (m+1)*K
  let V := Y*m
  have hx : 1 < m*K := lt_of_lt_of_le (by omega : 1 < m) (Nat.le_mul_of_pos_right _ hK)
  have hym : m+1 ≤ Y := Nat.le_mul_of_pos_right _ hK
  have hy4 : 4 ≤ Y := by omega
  have hv : Y ≤ V := Nat.le_mul_of_pos_right _ (by omega)
  have tv : T V := closed hy (by omega) (by omega)
  have ev : Even V := (he.mul_right K).mul_right m
  have e : m*K * (Y+V) = Y*V := by dsimp only [V,Y]; ring
  rw [split_ratio hx (by omega : 1 < Y) (by omega : 1 < V) e]
  refine S.mul_mem (S.mul_mem (prev Y (by omega) hy) (prev V (by omega) tv)) ?_
  let k := (Y-1)*(V-1)-1
  have hk : 0 < k := lt_of_lt_of_le (by omega : 0 < V) (tail_bound hy4 hv)
  have hp (j : ℕ) : Practical (2 * 2^j) := by
    induction j with
    | zero => simpa using practical_mul practical_one (b := 2) (by decide) (by decide)
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      exact practical_mul ih (by decide) (by have := ih.1; omega)
  have hb : k < 2^k := Nat.lt_two_pow_self
  exact tail_ratio S allowed T closed prev k Y V hy4 hv ev tv
    (practical_mul (hp k) hk (show k ≤ 2 * 2^k + 1 by omega))

end OMA.Sun

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/252560 (via LTS Wiki).
-- @WahajAB proved H2. We use the same argument in an arbitrary submonoid
-- containing the generators and share the two small-multiplier lemmas.
/-!
A proof of the second practical-number reduction. The final three-free descent is the public lemma of the merged R1 (@UlteriorAI). The small-multiplier lemma also appears in R1, based on @timzbinden08-afk.
-/

-- Source for practical_small: @UlteriorAI's R1 (and the @timzbinden08-afk argument credited there).
open OMA.S_mo_477262
namespace R11Reserve
theorem practical_small {a b : ℕ} (ha : Practical a) (hb : 0 < b)
    (bound : b ≤ a + 1) : Practical (a * b) := OMA.Sun.practical_mul ha hb bound

def T (z p : ℕ) := ∑ i ∈ Finset.range p, z^i

theorem T_mul (z p : ℕ) (hz : 1 ≤ z) : T z p * (z-1) = z^p-1 :=
  geom_sum_mul_of_one_le hz p

theorem T_pos (z p : ℕ) (hp : 0 < p) : 0 < T z p :=
  geom_sum_pos (Nat.zero_le z) hp.ne'

theorem T_mod {z p : ℕ} (hz : z ≡ 1 [MOD p]) :
    p ∣ T z p := by
  have hh : ∀ j : ℕ, T z j ≡ j [MOD p] := by
    intro j
    induction j with
    | zero => simp [T, Nat.ModEq]
    | succ j ih =>
      have ha : z^j ≡ 1 [MOD p] := by simpa using hz.pow j
      simpa [T, Finset.sum_range_succ] using ih.add ha
  exact Nat.modEq_zero_iff_dvd.mp ((hh p).trans (by simp [Nat.ModEq]))

theorem T_bound {z p L : ℕ} (hz : 0 < z) (h : p ≤ L) : T z p ≤ p * z^L := by
  unfold T
  calc
    _ ≤ ∑ _i ∈ Finset.range p, z^L :=
      Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right hz (le_trans (Finset.mem_range.mp hi).le h)
    _ = _ := by simp

private theorem sq_sub_one {r : ℕ} (h : 0 < r) :
    r^2 - 1 = (r-1)*(r+1) := by
  cases r with
  | zero => omega
  | succ j =>
    simp only [Nat.add_sub_cancel]
    have he : (j+1)^2=j*(j+1+1)+1 := by ring
    omega

/-- The next odd geometric factor after squaring has size at most the previous sum. -/
theorem square_step {z p : ℕ} (hz : 1 < z) (ho : Odd p) :
    ∃ b : ℕ, 0 < b ∧ b ≤ T z p ∧ T (z^2) p = T z p * b := by
  obtain ⟨b, hb⟩ : z+1 ∣ z^p+1 := by simpa using ho.nat_add_dvd_pow_add_pow z 1
  have hb0 : 0 < b := by
    by_contra! hn
    have hb' : b = 0 := by omega
    rw [hb', Nat.mul_zero] at hb
    omega
  have hp0 : 0 < p := by obtain ⟨v,hv⟩ := ho; omega
  have ht0 := T_pos z p hp0
  have htz := T_mul z p hz.le
  have hz2 : 1 < z^2 := one_lt_pow₀ hz (by decide)
  have ht2 := T_mul (z^2) p hz2.le
  have hzp : 0 < z^p := pow_pos (by omega) _
  have htadd : T z p * (z-1) + 1 = z^p := by omega
  have hbound : b ≤ T z p := by
    apply Nat.le_of_mul_le_mul_left (c := z+1) _ (by omega)
    rw [← hb]
    have heq : (z+1)*T z p = T z p*(z-1)+2*T z p := by
      nth_rw 1 [show z+1=(z-1)+2 by omega]
      ring
    rw [heq]
    omega
  refine ⟨b,hb0,hbound,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < z^2-1 by omega)
  calc
    T (z^2) p * (z^2-1) = (z^2)^p-1 := ht2
    _ = (z^p)^2-1 := by rw [← pow_mul, Nat.mul_comm 2 p, pow_mul]
    _ = (z^p-1)*(z^p+1) := sq_sub_one hzp
    _ = T z p * b * (z^2-1) := by
      rw [← htz, hb]
      rw [sq_sub_one (by omega : 0 < z)]; ring

theorem append_T {w p u : ℕ} (hw : 1 < w) (ho : Odd p) (hu : 1 ≤ u)
    (h : Practical (u * T w p)) (s : ℕ) :
    Practical (u * T (w^(2^s)) p) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    have hw' : 1 < w ^ (2 ^ s) := one_lt_pow₀ hw (by positivity)
    obtain ⟨b,hb0,hble,heq⟩ := square_step hw' ho
    rw [pow_succ, pow_mul, heq, ← mul_assoc]
    apply practical_small ih hb0
    have : T (w ^ (2 ^ s)) p ≤ u * T (w ^ (2 ^ s)) p := Nat.le_mul_of_pos_left _ hu
    omega

/-- Each stage consumes one p from the reserve, producing the entire p-fold growth. -/
theorem reserve_step {w p s d : ℕ} (hw : 1 < w) (ho : Odd p)
    (hm : w ≡ 1 [MOD p]) (hps : p ≤ 2^s) (hd : 1 ≤ d)
    (h : Practical (d * p * (w^(2^s)-1))) :
    Practical (d * ((w^p)^(2^s)-1)) := by
  have hp0 : 0 < p := by obtain ⟨t,ht⟩ := ho; omega
  let W := w^(2^s)
  have hW : 1 < W := one_lt_pow₀ hw (by positivity)
  obtain ⟨u,hu⟩ := T_mod hm
  have hu0 : 0 < u := by
    have ht := T_pos w p hp0
    rw [hu] at ht
    exact Nat.pos_of_mul_pos_left ht
  have huW : u ≤ W := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ hp0
    rw [← hu]; exact T_bound (by omega) hps
  change Practical (d*p*(W-1)) at h
  have hbase := practical_small h hu0 (show u ≤ d*p*(W-1)+1 by
    have hdp : 0 < d*p := Nat.mul_pos hd hp0
    have := Nat.le_mul_of_pos_left (W-1) hdp
    omega)
  have hstart : Practical ((d*(W-1))*T w p) := by
    rw [hu]; convert hbase using 1; ring
  have hinc := append_T hw ho (show 1 ≤ d*(W-1) by exact Nat.mul_pos hd (by omega)) hstart s
  change Practical (d*(W-1)*T W p) at hinc
  have hr : W^p - 1 = (W-1)*T W p := by rw [mul_comm]; exact (T_mul W p hW.le).symm
  have hpow : (w^p)^(2^s) = W^p := by dsimp [W]; rw [← pow_mul, Nat.mul_comm p _, pow_mul]
  rw [hpow,hr,← mul_assoc]; exact hinc

theorem reserve_aux {w p s A : ℕ} (hw : 1 < w) (ho : Odd p)
    (hm : w ≡ 1 [MOD p]) (hps : p ≤ 2^s) (hA : 1 ≤ A)
    (M : ℕ) (hM : Practical (A*p^M*(w^(2^s)-1))) :
    Practical (A*((w^(p^M))^(2^s)-1)) := by
  induction M generalizing w with
  | zero => simpa using hM
  | succ M ih =>
    have hp0 : 0 < p := by obtain ⟨t,ht⟩ := ho; omega
    have hbase : Practical ((A*p^M)*p*(w^(2^s)-1)) := by
      simpa only [pow_succ, mul_assoc] using hM
    have hstep := reserve_step hw ho hm hps (Nat.mul_pos hA (pow_pos hp0 _)) hbase
    have hpw : 1 < w^p := one_lt_pow₀ hw hp0.ne'
    have hm' : w^p ≡ 1 [MOD p] := by simpa using hm.pow p
    have hnew := ih hpw hm' hstep
    simpa [pow_succ',pow_mul] using hnew

/-- Practical A·(X−1) for X=(w^(2^s))^(p^M), obtained by a p-adic reserve. -/
theorem reserve {w p s A M : ℕ} (hw : 1 < w) (ho : Odd p)
    (hm : w ≡ 1 [MOD p]) (hps : p ≤ 2^s) (hA : 1 ≤ A)
    (hM : Practical (A*p^M)) (hb : w^(2^s)-1 ≤ A*p^M+1) :
    Practical (A*((w^(2^s))^(p^M)-1)) := by
  have hW : 1 < w^(2^s) := one_lt_pow₀ hw (by positivity)
  have h := reserve_aux hw ho hm hps hA M (practical_small hM (by omega : 0 < w^(2^s)-1) hb)
  have hswap : (w^(2^s))^(p^M) = (w^(p^M))^(2^s) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rwa [hswap]

end R11Reserve


namespace R11Reserve

private theorem lift_five {z : ℤ} {n : ℕ} (hn : 0 < n) (h : (5:ℤ)^n ∣ z+1) :
    (5:ℤ)^(n+1) ∣ z^5+1 := by
  have h5 : (5:ℤ) ∣ z+1 := (dvd_pow_self _ hn.ne').trans h
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h5
  refine ⟨a*(1+b*(z^3-2*z^2+3*z-4)), ?_⟩
  calc
    z^5+1 = (z+1)*(5+(z+1)*(z^3-2*z^2+3*z-4)) := by ring
    _ = _ := by nth_rw 1 [ha]; rw [hb,pow_succ]; ring

theorem seven_five (h : ℕ) : 5^(h+1) ∣ 7^(2*5^h)+1 := by
  suffices (5:ℤ)^(h+1) ∣ (7:ℤ)^(2*5^h)+1 by exact_mod_cast this
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hi := lift_five (Nat.succ_pos h) ih
    have he : 2*5^(h+1)=(2*5^h)*5 := by rw [pow_succ]; ring
    simpa only [he,pow_mul,Nat.succ_eq_add_one] using hi

/-- Strip a 3-primary factor with a fixed 7-power so that d+1 carries a prescribed
five-adic reserve; an odd terminal exponent preserves the congruence. -/
theorem three_seven_five {h a E Q : ℕ} (hE : (5^(h+1)).totient ∣ E) (hQ : Odd Q) :
    2*5^(h+1) ∣ ((3^(E*a)*7^(2*5^h))^Q)+1 := by
  let m := 5^(h+1)
  have hc : Nat.Coprime 3 m :=
    (by decide : Nat.Coprime 3 5).pow_right (h+1)
  obtain ⟨e,he⟩ := hE
  have har : 3^(E*a) ≡ 1 [MOD m] := by
    rw [he, mul_assoc, pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow (e*a)
  have hseven : m ∣ 7^(2*5^h)+1 := seven_five h
  have hz : m ∣ 3^(E*a)*7^(2*5^h)+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      _ ≡ 1*7^(2*5^h)+1 [MOD m] := (har.mul_right _).add_right _
      _ ≡ 0 [MOD m] := by simpa using Nat.modEq_zero_iff_dvd.mpr hseven
  have hodd : Odd (3^(E*a)*7^(2*5^h)) :=
    ((by decide : Odd 3).pow).mul ((by decide : Odd 7).pow)
  have two : 2 ∣ (3^(E*a)*7^(2*5^h))^Q+1 := by
    obtain ⟨k,hk⟩ := hodd.pow (n:=Q)
    exact ⟨k+1,by omega⟩
  have hm : m ∣ (3^(E*a)*7^(2*5^h))^Q+1 :=
    hz.trans (by simpa using hQ.nat_add_dvd_pow_add_pow (3^(E*a)*7^(2*5^h)) 1)
  exact ((by decide : Nat.Coprime 2 5).pow_right (h+1)).mul_dvd_of_dvd_of_dvd two hm

end R11Reserve

namespace R11Choose
open OMA.S_mo_477262

abbrev Small := ∀ {a b : ℕ}, Practical a → 0 < b → b ≤ a+1 → Practical (a*b)

structure Params (m p a c b : ℕ) : Prop where
  prime : Nat.Prime p
  odd : Odd p
  missing : ¬ p ∣ m
  apos : 0 < a
  cpos : 0 < c
  seed : ∀ M : ℕ, Practical (2*a*p^M)
  pick : ∀ E : ℕ, 0<E → c∣E → b≤E → ∃ d u : ℕ,
    0<d ∧ 0<u ∧ m^E=d*u ∧ 3∣d ∧ ¬3∣u ∧ a∣d+1

private abbrev Cert (n : ℕ) := ∀ i ∈ Finset.Icc 1 n,
  ∃ s ∈ n.divisors.powerset, ∑ d ∈ s,d=i
private theorem cert_practical {n : ℕ} (hn : 0<n) (hc : Cert n) : Practical n := by
  refine ⟨hn, ?_⟩
  intro i hi ht
  obtain ⟨s,hs,hr⟩ := hc i (Finset.mem_Icc.mpr ⟨hi,ht⟩)
  exact ⟨s, Finset.mem_powerset.mp hs, hr⟩
private theorem four : Practical 4 := cert_practical (by decide) (by decide +kernel)
private theorem twentyEight : Practical 28 := cert_practical (by decide) (by decide +kernel)

private theorem seed_pow (small : Small) {n p:ℕ} (hn:Practical n) (hp:0<p)
    (bound:p≤n+1) (M:ℕ) : Practical (n*p^M) := by
  induction M with
  | zero => simpa using hn
  | succ M ih =>
    rw [pow_succ, ← mul_assoc]
    apply small ih hp
    have := Nat.le_mul_of_pos_right n (pow_pos hp M)
    omega

private theorem seed7 (small : Small) (M:ℕ) : Practical (4*7^M) := by
  cases M with
  | zero => simpa using four
  | succ M =>
    have h := seed_pow small twentyEight (by decide : 0<7) (by decide) M
    rw [pow_succ']; simpa only [← Nat.mul_assoc] using h

private theorem easy {m : ℕ} (hm : 0 < m) (h3 : 3∣m) (E:ℕ) (hp : 0<E) :
    ∃ d u : ℕ, 0<d ∧ 0<u ∧ m^E=d*u ∧ 3∣d ∧ ¬3∣u ∧ 2∣d+1 := by
  obtain ⟨v,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  have hv : 0 < v := by
    by_contra! hz
    have hh : v=0 := by omega
    exact hr (by simpa [he,hh] using h3)
  have hrpos : 0 < r := Nat.pos_of_mul_pos_left (he ▸ hm)
  refine ⟨3^(v*E), r^E, by positivity, pow_pos hrpos _, ?_,
    dvd_pow_self 3 (Nat.mul_pos hv hp).ne', fun h => hr (Nat.prime_three.dvd_of_dvd_pow h), ?_⟩
  · rw [he, mul_pow, pow_mul]
  · obtain ⟨j,hj⟩ := ((by decide : Odd 3).pow (n:=v*E))
    exact ⟨j+1,by omega⟩

private theorem hard {m h E : ℕ} (hm : 0 < m) (h3 : 3∣m) (h7 : 7∣m)
    (hp : 0<E) (hE : (5^(h+1)).totient∣E) (hbound : 2*5^h ≤ E) :
    ∃ d u : ℕ, 0<d ∧ 0<u ∧ m^E=d*u ∧ 3∣d ∧ ¬3∣u ∧ (2*5^(h+1))∣d+1 := by
  obtain ⟨v,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  have hv : 0 < v := by
    by_contra! hz
    have hh : v=0 := by omega
    exact hr (by simpa [he,hh] using h3)
  have hrpos : 0 < r := Nat.pos_of_mul_pos_left (he ▸ hm)
  have pr7 : Nat.Prime 7 := by decide
  have hr7 : 7∣r := (pr7.dvd_mul.mp (he ▸ h7)).resolve_left (fun h =>
    (by decide : ¬7∣3) (pr7.dvd_of_dvd_pow h))
  obtain ⟨w,hw⟩ := hr7
  have hwp : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hrpos)
  have hw3 : ¬3∣w := fun h => hr (by rw [hw]; exact h.mul_left 7)
  let b := 2*5^h
  refine ⟨3^(E*v)*7^b,7^(E-b)*w^E, by positivity, by positivity, ?_, 
    dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.mul_pos hp hv).ne') _, ?_, ?_⟩
  · calc
      m^E = 3^(E*v)*(7^E*w^E) := by rw [he,hw,mul_pow,mul_pow,←pow_mul,Nat.mul_comm v E]
      _ = _ := by
        have hg : 7^E = 7^b*7^(E-b) := by rw [← pow_add, show b+(E-b)=E by dsimp [b]; omega]
        rw [hg]; ring
  · intro hf
    rcases Nat.prime_three.dvd_mul.mp hf with h | h
    · exact (by decide : ¬3∣7) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact hw3 (Nat.prime_three.dvd_of_dvd_pow h)
  · simpa [b] using R11Reserve.three_seven_five (a:=v) hE (by decide : Odd 1)

theorem exists_params (small : Small) {m : ℕ} (hm : 0 < m) (h3 : 3∣m) :
    ∃ p a c b : ℕ, Params m p a c b := by
  by_cases h5 : 5∣m
  · by_cases h7 : 7∣m
    · obtain ⟨p,hpbound,hp⟩ := Nat.exists_infinite_primes (m+3)
      have hp2 : p≠2 := by omega
      refine ⟨p,2*5^(p+1),(5^(p+1)).totient,2*5^p,hp,hp.odd_of_ne_two hp2,
        fun h => (by have := Nat.le_of_dvd hm h; omega), by positivity,
        Nat.totient_pos.mpr (by positivity), ?_, fun E hE hEc hEb => hard hm h3 h7 hE hEc hEb⟩
      intro M
      have hbase := seed_pow small four (by decide : 0<5) (by decide) (p+1)
      have hg : p+1 < 5^(p+1) := Nat.lt_pow_self (by decide)
      have h := seed_pow small hbase hp.pos (show p≤4*5^(p+1)+1 by omega) M
      convert h using 1; ring
    · exact ⟨7,2,1,1,by decide,by decide,h7,by decide,by decide,seed7 small,
        fun E hE _ _ => easy hm h3 E hE⟩
  · exact ⟨5,2,1,1,by decide,by decide,h5,by decide,by decide,
      seed_pow small four (by decide) (by decide),fun E hE _ _ => easy hm h3 E hE⟩

end R11Choose


open OMA.S_mo_477262
namespace R11Strip

abbrev Small := ∀ {a b : ℕ}, Practical a → 0 < b → b ≤ a+1 → Practical (a*b)

/-- Terminal practical product for X/d=Pu, with P the two-part. -/
theorem practical_endpoint (small : Small) {P d u : ℕ} (hP : Practical (2*P))
    (hu : 0 < u) (hq : u ≤ P) (hd : d ≤ P) :
    Practical (2*((d+1)*(P*u))) := by
  have hp := hP.1
  have h1 := small hP hu (show u ≤ 2*P+1 by omega)
  have hn : P ≤ P*u := Nat.le_mul_of_pos_right P hu
  have h2 := small h1 (b:=d+1) (by omega) (by rw [Nat.mul_assoc]; omega)
  convert h2 using 1; ring

/-- The other strip factor obtains practicality from its p-reserve. -/
theorem practical_strip (small : Small) {x d a : ℕ} (hx : 1 < x) (hd : d ≤ x) 
    (har : a ∣ d+1) (hp : Practical (2*a*(x-1))) :
    Practical (2*((d+1)*(x-1))) := by
  obtain ⟨c,hc⟩ := har
  have hac : 0 < a*c := by omega
  have ha := Nat.pos_of_mul_pos_right hac
  have hcp := Nat.pos_of_mul_pos_left hac
  have hcle : c ≤ d+1 := by rw [hc]; exact Nat.le_mul_of_pos_left c ha
  have hcmp : 2*(x-1) ≤ 2*a*(x-1) := Nat.mul_le_mul_right _ (by omega)
  have h := small hp hcp (show c ≤ 2*a*(x-1)+1 by omega)
  rw [hc]; convert h using 1; ring

/-- The 3-free shift removes exactly the residue d from the upper endpoint. -/
theorem finish (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    (free : ∀ y : ℕ, 1 < y → ¬ 3 ∣ y → Practical (2*y) → (y:ℚ)/((y:ℚ)-1) ∈ S)
    {x d t : ℕ} (hx : 1 < x) (heq : x = d*t) (hd : 0 < d) (ht : 0 < t)
    (hg : Practical (2*((d+1)*(x-1)))) (h3 : ¬ 3 ∣ (d+1)*t)
    (hp : Practical (2*((d+1)*t))) : (x:ℚ)/((x:ℚ)-1) ∈ S := by
  have hp' : 1 < (d+1)*t := by rw [Nat.add_mul, Nat.one_mul, ← heq]; omega
  have h := S.mul_mem (allowed _ hg) (free _ hp' h3 hp)
  convert h using 1
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ x)]
  have hc : (x:ℚ) = d*t := by exact_mod_cast heq
  have hq : 1 < (x:ℚ) := by exact_mod_cast hx
  have hq2 : 1 < (((d:ℚ)+1)*t) := by exact_mod_cast hp'
  have hqd : 0 < (d:ℚ) := by exact_mod_cast hd
  have hA : (x:ℚ)-1 ≠ 0 := by linarith
  have hB : (d:ℚ)+1 ≠ 0 := by positivity
  have hC : ((d:ℚ)+1)*t-1 ≠ 0 := by linarith
  field_simp [hA,hB,hC]
  rw [hc]
  ring

end R11Strip

open OMA.S_mo_477262
namespace R11Strip
theorem finish_of_params (S : Submonoid ℚ) (small : Small)
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    (free : ∀ y : ℕ, 1 < y → ¬ 3 ∣ y → Practical (2*y) → (y:ℚ)/((y:ℚ)-1) ∈ S)
    (twopow : ∀ j : ℕ, Practical (2*2^j))
    {m k E d u a : ℕ} (hX : 1 < (2^k*m)^E) (hmk : m≤2^k) (hd : 0<d) (hu : 0<u)
    (hmu : m^E=d*u) (hd3 : 3∣d) (hu3 : ¬3∣u) (ha : a∣d+1)
    (hr : Practical (2*a*((2^k*m)^E-1))) :
    (((2^k*m)^E : ℕ):ℚ) / ((((2^k*m)^E : ℕ):ℚ)-1) ∈ S := by
  let P := 2^(k*E)
  have hb : m^E ≤ P := by
    change m^E ≤ 2^(k*E)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hmk _
  have hdl : d ≤ P := le_trans (Nat.le_mul_of_pos_right _ hu) (hmu ▸ hb)
  have hul : u ≤ P := le_trans (Nat.le_mul_of_pos_left _ hd) (hmu ▸ hb)
  have hp : 0<P := by dsimp [P]; positivity
  have hpt : 0 < P*u := Nat.mul_pos hp hu
  have hsplit : (2^k*m)^E = d*(P*u) := by
    rw [mul_pow, ← pow_mul, hmu]
    dsimp [P]; ring
  have h3P : ¬3∣P := fun h =>
    (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h3d : ¬3∣d+1 := by omega
  have h3y : ¬3∣(d+1)*(P*u) := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim h3d (fun hh => (Nat.prime_three.dvd_mul.mp hh).elim h3P hu3)
  have hdx : d ≤ (2^k*m)^E := hsplit.symm ▸ Nat.le_mul_of_pos_right _ hpt
  exact finish S allowed free hX hsplit hd hpt (practical_strip small hX hdx ha hr)
    h3y (practical_endpoint small (twopow _) hu hul hdl)

end R11Strip


namespace R11Power
open OMA.S_mo_477262
-- Small multiplier lemma from the merged reduction @UlteriorAI; original @timzbinden08-afk.
private theorem practical_mul {a b : ℕ} (ha : Practical a) (hb : 0 < b)
    (bound : b ≤ a + 1) : Practical (a * b) := OMA.Sun.practical_mul ha hb bound

def T (z : ℕ) : ℕ → ℕ
| 0 => 0
| j+1 => z*T z j + 1

theorem T_pos (z j : ℕ) (hj : 0 < j) : 0 < T z j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [T]

theorem T_geom (z j : ℕ) :
    ((z:ℤ)-1)*(T z j:ℤ)=(z:ℤ)^j-1 := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
    simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_succ]
    linear_combination (z:ℤ)*ih

theorem T_small (z j : ℕ) (hz : 1 < z) : T z j ≤ z^j := by
  have h := T_geom z j
  have hz' : (2:ℤ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
  have h' := mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ (T z j:ℤ) by positivity)
  exact_mod_cast (show (T z j:ℤ) ≤ (z:ℤ)^j by nlinarith only [h,h'])

theorem oddFactor (z j : ℕ) (hz : 1 < z) (hj : Odd j) :
    ∃ B : ℕ, 0 < B ∧ B ≤ T z j ∧ T (z^2) j=T z j*B := by
  obtain ⟨b,hb⟩ : z+1 ∣ z^j+1 := by simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow z 1
  have hbj : (z:ℤ)^j+1 = ((z:ℤ)+1)*b := by exact_mod_cast hb
  have h0 : 0 < b := by
    by_contra! hn
    have hb' : b = 0 := by omega
    rw [hb', Nat.mul_zero] at hb
    omega
  have jp : 0 < j := by obtain ⟨u,hu⟩ := hj; omega
  have tp : 0 < (T z j : ℤ) := by exact_mod_cast T_pos z j jp
  have hz' : 1 < (z:ℤ) := by exact_mod_cast hz
  have g := T_geom z j
  have gg := T_geom (z^2) j
  push_cast at gg
  have bound : (b:ℤ) ≤ (T z j:ℤ) := by
    apply le_of_mul_le_mul_left (a:=(z:ℤ)+1) _ (by positivity)
    nlinarith only [g,hbj,tp]
  refine ⟨b,h0,by exact_mod_cast bound,?_⟩
  have eqn : ((z:ℤ)^2-1)*(T (z^2) j:ℤ) = ((z:ℤ)^2-1)*((T z j:ℤ)*b) := calc
    _ = ((z:ℤ)^2)^j-1 := gg
    _ = ((z:ℤ)^j-1)*((z:ℤ)^j+1) := by rw [← pow_mul, mul_comm 2 j, pow_mul]; ring
    _ = _ := by rw [← g,hbj]; ring
  exact_mod_cast (mul_left_cancel₀ (show (z:ℤ)^2-1 ≠ 0 by nlinarith [sq_nonneg ((z:ℤ)-1)]) eqn)

theorem T_double (y j : ℕ) (hy : 1 < y) : T y (j+j) = T y j*(y^j+1) := by
  have h := T_geom y j
  have h' := T_geom y (j+j)
  rw [pow_add] at h'
  have eqn : ((y:ℤ)-1)*(T y (j+j):ℤ) = ((y:ℤ)-1)*((T y j:ℤ)*((y:ℤ)^j+1)) := calc
    _ = (y:ℤ)^j*(y:ℤ)^j-1 := h'
    _ = ((y:ℤ)^j-1)*((y:ℤ)^j+1) := by ring
    _ = _ := by rw [←h];ring
  have hy' : 1 < (y:ℤ) := by exact_mod_cast hy
  exact_mod_cast (mul_left_cancel₀ (show (y:ℤ)-1 ≠ 0 by omega) eqn)

theorem T_practical (w s : ℕ) (hw : 1 < w)
    (hbase : Practical (2*w^(2^s))) :
    ∀ j : ℕ, 0 < j → j ≤ 2^s → Practical (2*w^(2^s)*T (w^(2^s)) j) := by
  let y := w^(2^s)
  have hy : 1 < y := one_lt_pow₀ hw (by positivity)
  change Practical (2*y) at hbase
  change ∀ j : ℕ, 0 < j → j ≤ 2^s → Practical (2*y*T y j)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjs
    rcases Nat.even_or_odd j with je|jo
    · obtain ⟨m,rfl⟩ := je
      have mp : 0 < m := by omega
      have px := ih m (by omega) mp (by omega)
      have g := T_geom y m
      have tm : 0 < (T y m : ℤ) := by exact_mod_cast T_pos y m mp
      have z : (y:ℤ)^m ≤ 2*(y:ℤ)*(T y m:ℤ) := by nlinarith [mul_nonneg (show 0 ≤ (y:ℤ) by positivity) (show 0 ≤ (T y m:ℤ) by positivity)]
      have le : y^m ≤ 2*y*T y m := by exact_mod_cast z
      rw [T_double _ _ hy, ← mul_assoc]
      exact practical_mul px (by positivity) (by omega)
    · have cle (i : ℕ) : Practical (2*y*T (w^(2^i)) j) := by
        induction i with
        | zero =>
          rw [pow_zero, pow_one]
          have hle : T w j ≤ y := (T_small w j hw).trans (Nat.pow_le_pow_right (by omega) hjs)
          exact practical_mul hbase (T_pos _ _ hj) (by omega)
        | succ i ih =>
          let z := w^(2^i)
          have hz : 1 < z := one_lt_pow₀ hw (by positivity)
          obtain ⟨B,Bp,Bl,hB⟩ := oddFactor z j hz jo
          change Practical (2*y*T z j) at ih
          have hs : w^(2^(i+1)) = z^2 := by dsimp [z]; rw [pow_succ, pow_mul]
          rw [hs,hB,←mul_assoc]
          exact practical_mul ih Bp (Bl.trans (by nlinarith only [show 0 < 2*y from by omega, Nat.le_mul_of_pos_left (T z j) (show 0 < 2*y by omega)]))
      exact cle s

def U (n : ℕ) : ℚ := (n:ℚ)/((n:ℚ)-1)
def V (n : ℕ) : ℚ := ((n:ℚ)+1)/(n:ℚ)

theorem U_step (y j : ℕ) (hy : 1 < y) (hj : 0 < j) :
    U (y^j) = V (y*T y j) * U (y^(j+1)) := by
  let Z := (y:ℚ)^j
  have h1 : 1 < Z := one_lt_pow₀ (by exact_mod_cast hy) hj.ne'
  have h2 : 1 < (y:ℚ) := by exact_mod_cast hy
  have h3 : 0 < (T y j:ℚ) := by exact_mod_cast T_pos y j hj
  have g : ((y:ℚ)-1)*(T y j:ℚ)=Z-1 := by
    have gg := congrArg (fun a : ℤ => (a:ℚ)) (T_geom y j)
    push_cast at gg
    exact gg
  simp only [U,V,Nat.cast_pow,Nat.cast_mul,pow_succ]
  change Z / (Z-1) = (((y:ℚ)*(T y j:ℚ)+1)/((y:ℚ)*(T y j:ℚ)))*(Z*y/(Z*y-1))
  have h4 : 0 < Z*(y:ℚ)-1 := by nlinarith only [h1,h2,mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  field_simp [show Z-1 ≠ 0 by linarith, h4.ne', h3.ne',show (y:ℚ) ≠ 0 by linarith]
  linear_combination g

theorem controlled_power_lift (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2*n) → V n ∈ S)
    (w s e : ℕ) (hw : 1 < w) (he : 0 < e) (hbound : e ≤ 2^s)
    (hp : Practical (2*w^(2^s))) (ht : U ((w^(2^s))^e) ∈ S) :
    U (w^(2^s)) ∈ S := by
  let y := w^(2^s)
  have hy : 1 < y := one_lt_pow₀ hw (by positivity)
  have back : ∀ j : ℕ, 0 < j → j ≤ 2^s → U (y^j) ∈ S → U y ∈ S := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ hjs hn
      rcases Nat.eq_zero_or_pos j with rfl|jp
      · simpa using hn
      · apply ih jp (by omega)
        rw [U_step y j hy jp]
        apply S.mul_mem _ hn
        apply allowed
        simpa only [mul_assoc] using T_practical w s hw hp j jp (by omega)
  exact back e he hbound ht

end R11Power


open OMA.S_mo_477262
open R11Power

namespace R11Top

abbrev Small := ∀ {a b : ℕ}, Practical a → 0 < b → b ≤ a+1 → Practical (a*b)

theorem practical_pow (small : Small) {x : ℕ} (hx : 1 < x)
    (hp : Practical (2*x)) {e : ℕ} (he : 0 < e) : Practical (2*x^e) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ x (n+1), ← mul_assoc]
    have hb : x ≤ x^(n+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    exact small (ih (Nat.succ_pos n)) (by omega)
      (hb.trans ((Nat.le_mul_of_pos_left (x^(n+1)) (by decide : 0 < 2)).trans (Nat.le_succ _)))

theorem square_lift (S : Submonoid ℚ) (allowed : ∀ n : ℕ, Practical (2*n) → V n ∈ S)
    (small : Small) {x : ℕ} (hx : 1 < x) (hp : Practical (2*x))
    (s : ℕ) (ht : U (x^(2^s)) ∈ S) : U x ∈ S := by
  induction s with
  | zero => simpa using ht
  | succ s ih =>
    apply ih
    let y := x^(2^s)
    have hy : 1 < y := one_lt_pow₀ hx (by positivity)
    have hpr : Practical (2*y) := practical_pow small hx hp (by positivity)
    have hstep : U y = V y * U (y^2) := by
      simpa [T] using U_step y 1 hy (by decide)
    change U y ∈ S
    rw [hstep]
    apply S.mul_mem (allowed y hpr)
    simpa only [y,pow_succ 2 s,pow_mul] using ht

theorem swap_pow (w a b : ℕ) : (w^a)^b = (w^b)^a := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]

theorem repeated_lift (S : Submonoid ℚ) (allowed : ∀ n : ℕ, Practical (2*n) → V n ∈ S)
    (small : Small) {w : ℕ} (hw : 1 < w) (hp : Practical (2*w))
    {p s : ℕ} (hp0 : 0 < p) (hps : p ≤ 2^s)
    (M : ℕ) (ht : U ((w^(2^s))^(p^M)) ∈ S) : U (w^(2^s)) ∈ S := by
  induction M with
  | zero => simpa using ht
  | succ M ih =>
    apply ih
    let z := w^(p^M)
    have hz : 1 < z := one_lt_pow₀ hw (by positivity)
    rw [swap_pow w (2^s) (p^M)]
    apply controlled_power_lift S allowed z s p hz hp0 hps
    · exact practical_pow small hz (practical_pow small hw hp (by positivity)) (by positivity)
    · simpa only [z, swap_pow w (p^M) (2^s), ← pow_mul, pow_succ p M, Nat.mul_assoc] using ht

abbrev Reserve := ∀ {w p s A M : ℕ}, 1 < w → Odd p → w ≡ 1 [MOD p] →
  p ≤ 2^s → 1 ≤ A → Practical (A*p^M) → w^(2^s)-1 ≤ A*p^M+1 →
  Practical (A*((w^(2^s))^(p^M)-1))

/-- It suffices to strip those exponents divisible by one prescribed c and exceeding b. -/
theorem lift_of_seed (S : Submonoid ℚ) (allowed : ∀ n : ℕ, Practical (2*n) → V n ∈ S)
    (small : Small) (reserve : Reserve) {x p a c b : ℕ} (hx : 1 < x)
    (hxp : Practical (2*x)) (hpp : p.Prime) (hodd : Odd p) (hn : ¬ p ∣ x)
    (ha : 0 < a) (hc : 0 < c) (seed : ∀ M, Practical (2*a*p^M))
    (term : ∀ E : ℕ, 0 < E → c ∣ E → b ≤ E → Practical (2*a*(x^E-1)) → U (x^E) ∈ S) :
    U x ∈ S := by
  let C := (p-1)*c*(b+1)
  have hp : 1 < p := hpp.one_lt
  have Cp : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) hc) (by omega)
  have cC : c ∣ C := ⟨(p-1)*(b+1), by dsimp [C];ring⟩
  have bC : b ≤ C := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left (b+1) (Nat.mul_pos (by omega) hc))
  let s := max p C
  let L := 2^s
  have Lp : 0 < L := by dsimp [L]; positivity
  have pL : p ≤ L := (le_max_left p C).trans s.lt_two_pow_self.le
  have CL : C ≤ L := (le_max_right p C).trans s.lt_two_pow_self.le
  let w := (x^L)^C
  have xL : 1 < x^L := one_lt_pow₀ hx Lp.ne'
  have wp : 1 < w := one_lt_pow₀ xL Cp.ne'
  have wpra : Practical (2*w) := practical_pow small xL (practical_pow small hx hxp Lp) Cp
  have hcpx : x.Coprime p := (hpp.coprime_iff_not_dvd.mpr hn).symm
  have hfer : x^(p-1) ≡ 1 [MOD p] := by simpa only [Nat.totient_prime hpp] using Nat.ModEq.pow_totient hcpx
  have wmod : w ≡ 1 [MOD p] := by
    have eq : w = (x^(p-1))^(L*c*(b+1)) := by dsimp [w,C]; simp only [←pow_mul]; congr 1; ring
    rw [eq]
    simpa using hfer.pow (L*c*(b+1))
  let M := w^L
  have hbM : w^(2^s)-1 ≤ (2*a)*p^M+1 := by
    have ht : M < p^M := Nat.lt_pow_self hp
    have hle : p^M ≤ (2*a)*p^M := Nat.le_mul_of_pos_left _ (by omega)
    change M-1 ≤ (2*a)*p^M+1
    omega
  have pres := reserve wp hodd wmod pL (show 1 ≤ 2*a by omega) (seed M) hbM
  let E := ((L*C)*L)*p^M
  have ep : 0 < E := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Lp Cp) Lp) (pow_pos (by omega) _)
  have cE : c ∣ E := by
    dsimp [E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right cC _) _) _
  have bE : b ≤ E := by
    dsimp [E]
    exact ((bC.trans (Nat.le_mul_of_pos_left _ Lp)).trans (Nat.le_mul_of_pos_right _ Lp)).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hX : ((w^L)^(p^M)) = x^E := by dsimp only [w,E];simp only [←pow_mul]
  have hpE : Practical (2*a*(x^E-1)) := by rwa [←hX]
  have terminal := term E ep cE bE hpE
  rw [←hX] at terminal
  have hW := repeated_lift S allowed small wp wpra (by omega : 0 < p) pL M terminal
  have hw := square_lift S allowed small wp wpra s hW
  have hStart := controlled_power_lift S allowed x s C hx Cp CL (practical_pow small hx hxp Lp) hw
  exact square_lift S allowed small hx hxp s hStart

end R11Top


namespace R11H2
open OMA.S_mo_477262
open R11Power

private theorem two_powers (k : ℕ) : Practical (2*2^k) := by
  have h1 : Practical 1 := by
    refine ⟨by decide, ?_⟩
    intro i hi ht
    obtain rfl : i = 1 := by omega
    exact ⟨{1},by simp,by simp⟩
  induction k with
  | zero => simpa using R11Reserve.practical_small h1 (b:=2) (by decide) (by decide)
  | succ k ih =>
    rw [pow_succ, ←mul_assoc]
    exact R11Reserve.practical_small ih (by decide) (by
      have hp : 0 < 2^k := by positivity
      omega)

/-- Stronger than the registered branch: the odd component need only fit under the two-power. -/
theorem prev_of_fitting_three (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    {m k : ℕ} (hmp : 0 < m) (hm : 3∣m) (mh : m ≤ 2^k) :
    U (2^k*m) ∈ S := by
  have hm3 : 3 ≤ m := Nat.le_of_dvd hmp hm
  let x := 2^k*m
  have hx : 1 < x := lt_of_lt_of_le (show 1 < m by omega) (Nat.le_mul_of_pos_left m (by positivity))
  have hxp : Practical (2*x) := by
    change Practical (2*(2^k*m))
    rw [←mul_assoc]
    exact R11Reserve.practical_small (two_powers k) hmp (by omega)
  obtain ⟨p,a,c,b,param⟩ := R11Choose.exists_params R11Reserve.practical_small hmp hm
  have hn2 : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0<2) h
    obtain ⟨i,hi⟩ := param.odd
    have bound := param.prime.two_le
    omega
  have hn : ¬ p∣x := fun h => (param.prime.dvd_mul.mp h).elim
    (fun hh => hn2 (param.prime.dvd_of_dvd_pow hh)) param.missing
  change U x ∈ S
  apply R11Top.lift_of_seed S allowed R11Reserve.practical_small R11Reserve.reserve hx hxp
    param.prime param.odd hn param.apos param.cpos param.seed
  intro E Ep cE bE pr
  obtain ⟨d,u,dp,up,hmu,h3,hu,had⟩ := param.pick E Ep cE bE
  exact R11Strip.finish_of_params S R11Reserve.practical_small allowed
    (fun _ h1 h2 h3 => OMA.R_mo_477262_R1.previous_of_three_free S allowed h1 h2 h3)
    two_powers (one_lt_pow₀ hx Ep.ne') mh dp up hmu h3 hu had pr

end R11H2

namespace OMA.Sun
open OMA.S_mo_477262

/-- Doubling the argument costs one additional allowed generator. -/
private theorem base_double {S : Submonoid ℚ}
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    {x : ℕ} (hx : 1 < x) (hp : Practical (2*x))
    (h : ((2*x:ℕ):ℚ)/(((2*x:ℕ):ℚ)-1) ∈ S) : (x:ℚ)/((x:ℚ)-1) ∈ S := by
  have hp' : Practical (2*(2*x)) := by
    rw [mul_comm 2 (2*x)]
    exact practical_mul hp (by decide) (by omega)
  have hq : Practical (2*(4*x*(x-1))) := by
    convert practical_mul hp' (b:=2*(x-1)) (by omega) (by omega) using 1
    ring
  have he : (x:ℚ)/((x:ℚ)-1) =
      (((2*x:ℕ):ℚ)/(((2*x:ℕ):ℚ)-1)) ^ 2 *
        ((((4*x*(x-1):ℕ):ℚ)+1) / ((4*x*(x-1):ℕ):ℚ)) := by
    have hxq : (1:ℚ) < x := by exact_mod_cast hx
    have h₁ : (x : ℚ) - 1 ≠ 0 := by linarith
    have h₂ : 2 * (x : ℚ) - 1 ≠ 0 := by linarith
    have h₃ : (x : ℚ) ≠ 0 := by linarith
    rw [Nat.cast_mul, Nat.cast_mul (4*x), Nat.cast_sub (by omega : 1 ≤ x)]
    push_cast
    rw [div_pow, div_mul_div_comm]
    apply (div_eq_div_iff h₁ (mul_ne_zero (pow_ne_zero 2 h₂)
      (mul_ne_zero (mul_ne_zero (by norm_num) h₃) h₁))).mpr
    ring
  rw [he]
  exact S.mul_mem (S.pow_mem h 2) (allowed _ hq)

/-- The practical case. When 3 divides x, double until x fits under the
new power of two, apply the fitting case of H2, and descend. -/
theorem base (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2*n) → ((n:ℚ)+1)/n ∈ S)
    (x : ℕ) (hx : 1 < x) (hp : Practical (2*x)) : (x:ℚ)/((x:ℚ)-1) ∈ S := by
  by_cases h3 : 3 ∣ x
  · have down (k y : ℕ) (hy : 1 < y) (hp' : Practical (2*y))
        (hu : ((2^k*y:ℕ):ℚ)/(((2^k*y:ℕ):ℚ)-1) ∈ S) : (y:ℚ)/((y:ℚ)-1) ∈ S := by
      induction k generalizing y with
      | zero => simpa only [pow_zero, one_mul] using hu
      | succ k ih =>
        refine base_double allowed hy hp' (ih (2*y) (by omega) ?_ ?_)
        · rw [mul_comm 2 (2*y)]
          exact practical_mul hp' (by decide) (by omega)
        · rwa [pow_succ, mul_assoc] at hu
    exact down x x hx hp (R11H2.prev_of_fitting_three S allowed
      (by omega : 0 < x) h3 x.lt_two_pow_self.le)
  · exact OMA.R_mo_477262_R1.previous_of_three_free S allowed hx h3 hp

end OMA.Sun

-- The list submonoid construction in the final proof follows @UlteriorAI in #148954.

namespace OMA.Sun

open OMA.S_mo_477262

/-- Start at any positive seed up to `p`, then multiply by factors small
enough for the practical-number construction at twice the current size. -/
private inductive W (p : ℕ) : ℕ → Prop
  | seed {m : ℕ} (hm : 0 < m) (hmp : m ≤ p) : W p m
  | mul {x b : ℕ} (hx : W p x) (hb : 0 < b) (hle : b ≤ 2 * x + 1) : W p (x * b)

/-- An even seed can be halved, then recovered by an admissible doubling. -/
private theorem even_seed {p m : ℕ} (hm : 0 < m) (he : Even m) (h : m ≤ 2 * p) :
    W p m := by
  obtain ⟨a, rfl⟩ := he
  rw [← mul_two]
  exact W.mul (W.seed (by omega) (by omega)) (by decide) (by omega)

/-- Remove the largest permitted seed. If it is odd, increasing it by one
preserves every later multiplier bound and produces an even seed. -/
private theorem improve {p x : ℕ} (hp : 1 ≤ p) (hw : W (p + 1) x) :
    W p x ∨ (3 ≤ p + 1 ∧ Even (p + 1 + 1) ∧
      ∃ K : ℕ, 0 < K ∧ x = (p + 1) * K ∧ W p ((p + 1 + 1) * K)) := by
  induction hw with
  | @seed m hm hmp =>
    by_cases h : m ≤ p
    · exact Or.inl (W.seed hm h)
    have heq : m = p + 1 := by omega
    subst m
    rcases Nat.even_or_odd (p + 1) with he | ho
    · exact Or.inl (even_seed hm he (by omega))
    obtain ⟨u, hu⟩ := ho
    have hev : Even (p + 1 + 1) := ⟨u + 1, by omega⟩
    refine Or.inr ⟨by omega, hev, 1, by decide, by simp, ?_⟩
    rw [mul_one]
    exact even_seed (by omega) hev (by omega)
  | @mul x b _ hb hle ih =>
    rcases ih with h | ⟨hp', he, K, hK, rfl, hw⟩
    · exact Or.inl (W.mul h hb hle)
    refine Or.inr ⟨hp', he, K * b, Nat.mul_pos hK hb, mul_assoc _ _ _, ?_⟩
    rw [← mul_assoc]
    apply W.mul hw hb
    rw [add_mul (p + 1) 1, one_mul]
    omega

private theorem small_seed {x : ℕ} (h : W 1 x) : Practical (2 * x) := by
  induction h with
  | @seed m hm hmp =>
    have hm1 : m = 1 := by omega
    subst m
    simpa using practical_mul practical_one (b := 2) (by decide) (by decide)
  | mul _ hb hle ih =>
    rw [← mul_assoc]
    exact practical_mul ih hb hle

/-- Induction on the initial seed bound. The two amplified upper endpoints
and all subsequent ones are generated with a strictly smaller seed. -/
private theorem previous_at_seed (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2 * n) → ((n : ℚ) + 1) / n ∈ S)
    (p : ℕ) (hp : 1 ≤ p) (x : ℕ) (hx : 1 < x) (hw : W p x) :
    (x : ℚ) / ((x : ℚ) - 1) ∈ S := by
  induction p, hp using Nat.le_induction generalizing x with
  | base => exact base S allowed x hx (small_seed hw)
  | succ p hp ih =>
    rcases improve hp hw with h | ⟨hm, he, K, hK, rfl, hy⟩
    · exact ih x hx h
    exact amplify S allowed (W p) W.mul ih hm hK he hy

theorem previous_all (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2 * n) → ((n : ℚ) + 1) / n ∈ S)
    (x : ℕ) (hx : 1 < x) :
    (x : ℚ) / ((x : ℚ) - 1) ∈ S :=
  previous_at_seed S allowed x hx.le x hx (W.seed (by omega) le_rfl)

end OMA.Sun

open OMA.S_mo_477262

theorem OMA.solution : OMA.R_mo_477262_R1.H1 := by
  intro t ht _
  let step (n : ℕ) := ((n : ℚ) + 1) / n
  let S : Submonoid ℚ := {
    carrier := fun r => ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map step).prod = r
    one_mem' := ⟨[], by simp, by simp⟩
    mul_mem' := by
      intro r s hr hs
      obtain ⟨l, hl, rfl⟩ := hr
      obtain ⟨j, hj, rfl⟩ := hs
      refine ⟨l ++ j, ?_, by simp⟩
      intro n hn
      exact (List.mem_append.mp hn).elim (hl n) (hj n) }
  have allowed (n : ℕ) (hn : Practical (2 * n)) : step n ∈ S := by
    have hpos := hn.1
    exact ⟨[n], by simpa using And.intro (show 0 < n by omega) hn, by simp⟩
  have hx : 1 < t ^ 2 + 1 := by nlinarith
  change (((t ^ 2 : ℕ) : ℚ) + 1) / (t ^ 2 : ℕ) ∈ S
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    OMA.Sun.previous_all S allowed (t ^ 2 + 1) hx
