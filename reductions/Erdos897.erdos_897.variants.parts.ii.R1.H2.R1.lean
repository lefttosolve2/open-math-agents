import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1

/-!
## A bounded denominator at prescribed prime powers

Fix p odd with f p positive, and two units q,r modulo p with opposite
signs. For every p-free L there is a uniform B so that, for every j≥1,
some n divisible by L has p^j dividing n+1 and 0 < f n ≤ B.

When a nontrivial unit congruent to 1 mod p has value zero, use the
lifting lemma from R1 with a composite base. Otherwise an elementary
halving argument gives arbitrarily fine negative steps in the identity
class of every p^j. In particular a finite negative prime support is
handled unconditionally, with no superlogarithmic growth required.

For a counterexample the remaining cofactor has to cancel a linear
amount at EVERY sufficiently high power, even after excluding any
fixed set of other primes. The residual cases distinguish a logarithmic
lower bound on primes from unbounded growth of both signs.
-/


-- Reduction Erdos897.erdos_897.variants.parts.ii.R1.H2.R1 of step Erdos897.erdos_897.variants.parts.ii.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H2_R1

open Real OMA.R_Erdos897_erdos_897_variants_parts_ii_R1
open scoped Classical

/-- Infinitely many negative primes with a logarithmic lower bound. -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    (∀ H : ℕ, ∃ q : ℕ, q.Prime ∧ H ≤ q ∧ f q < 0) →
    (∃ K : ℝ, ∀ q : ℕ, q.Prime → K * Real.log q ≤ f q) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → 0 < f p →
      ∀ L : ℕ, 0 < L → L.Coprime p →
      ∃ B : ℝ, 0 < B ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        ∃ n s : ℕ, L ∣ n ∧ n+1 = p^j*s ∧ 0 < f n ∧ f n ≤ B ∧
          2 * f s < -(j:ℝ) * f p) →
    ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n

/-- Prime slopes unbounded in both directions. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    (∀ H : ℕ, ∃ q : ℕ, q.Prime ∧ H ≤ q ∧ f q < 0) →
    (∀ K : ℝ, ∃ q : ℕ, q.Prime ∧ f q < K * Real.log q) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → 0 < f p →
      ∀ L : ℕ, 0 < L → L.Coprime p →
      ∃ B : ℝ, 0 < B ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        ∃ n s : ℕ, L ∣ n ∧ n+1 = p^j*s ∧ 0 < f n ∧ f n ≤ B ∧
          2 * f s < -(j:ℝ) * f p) →
    ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos897.erdos_897.variants.parts.ii.R1.lean (via LTS Wiki)
-- Generalized from a prime base to any unit greater than one.
lemma lift_unit (p q : ℕ) (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hpq : ¬ p ∣ q) :
    ∃ t : ℕ, ∀ m : ℕ, p ^ t ∣ m + 1 → ∀ j : ℕ, ∃ a : ℕ, p ^ j ∣ q ^ a * m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = q ^ (p - 1) := ⟨_, rfl⟩
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hpq).symm
  have hg1 : g ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp, ← hgdef] at this
  have hg_gt : 1 < g := by
    rw [hgdef]
    exact Nat.one_lt_pow (by have := hp.two_le; omega) hq
  have hpg : p ∣ g - 1 := (Nat.modEq_iff_dvd' hg_gt.le).1 hg1.symm
  have hpng : ¬ p ∣ g := by
    intro h
    rw [hgdef] at h
    exact hpq (hp.dvd_of_dvd_pow h)
  have hval : ∀ k : ℕ, padicValNat p (g ^ (p ^ k) - 1) = padicValNat p (g - 1) + k := by
    intro k
    have := padicValNat.pow_sub_pow hodd hg_gt hpg hpng (n := p ^ k) (pow_ne_zero _ hp.ne_zero)
    simpa [padicValNat.prime_pow] using this
  have hgk : ∀ k : ℕ, 1 < g ^ (p ^ k) := fun k =>
    Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hg_gt
  have ht1 : 1 ≤ padicValNat p (g - 1) := by
    have h := (padicValNat_dvd_iff_le (p := p) (n := 1) (a := g - 1) (by omega)).1
      (by simpa using hpg)
    exact h
  refine ⟨padicValNat p (g - 1), fun m hm j => ?_⟩
  have hall : ∀ i : ℕ, ∃ a : ℕ, p ^ (padicValNat p (g - 1) + i) ∣ q ^ a * m + 1 := by
    intro i
    induction i with
    | zero => exact ⟨0, by simpa using hm⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      have hne : g ^ (p ^ i) - 1 ≠ 0 := by have := hgk i; omega
      have hd1 : p ^ (padicValNat p (g - 1) + i) ∣ g ^ (p ^ i) - 1 :=
        (padicValNat_dvd_iff_le hne).2 (by rw [hval i])
      have hd2 : ¬ p ^ (padicValNat p (g - 1) + i + 1) ∣ g ^ (p ^ i) - 1 := by
        intro h
        have := (padicValNat_dvd_iff_le hne).1 h
        rw [hval i] at this
        omega
      have hcast : ((g ^ (p ^ i) - 1 : ℕ) : ℤ) = (g : ℤ) ^ (p ^ i) - 1 := by
        rw [Nat.cast_sub (hgk i).le]
        push_cast
        ring
      have hG : (p : ℤ) ^ (padicValNat p (g - 1) + i) ∣ (g : ℤ) ^ (p ^ i) - 1 := by
        rw [← hcast]
        exact_mod_cast Int.natCast_dvd_natCast.2 hd1
      have hG' : ¬ (p : ℤ) ^ (padicValNat p (g - 1) + i + 1) ∣ (g : ℤ) ^ (p ^ i) - 1 := by
        rw [← hcast]
        intro h
        exact hd2 (Int.natCast_dvd_natCast.1 (by exact_mod_cast h))
      have hX : (p : ℤ) ^ (padicValNat p (g - 1) + i) ∣ ((q : ℤ) ^ a * m + 1) := by
        exact_mod_cast Int.natCast_dvd_natCast.2 ha
      obtain ⟨k, hk⟩ := lift_step p (padicValNat p (g - 1) + i) (by omega)
        ((g : ℤ) ^ (p ^ i)) ((q : ℤ) ^ a * m + 1) hG hG' hX
      refine ⟨a + (p - 1) * p ^ i * k, ?_⟩
      apply Int.natCast_dvd_natCast.1
      have e : ((q ^ (a + (p - 1) * p ^ i * k) * m + 1 : ℕ) : ℤ)
          = ((q : ℤ) ^ a * m + 1 - 1) * ((g : ℤ) ^ (p ^ i)) ^ k + 1 := by
        rw [hgdef]
        push_cast
        rw [pow_add, pow_mul, pow_mul]
        ring
      rw [e]
      exact_mod_cast hk
  obtain ⟨a, ha⟩ := hall j
  exact ⟨a, (pow_dvd_pow p (Nat.le_add_left j _)).trans ha⟩

/-- Subtract as many steps as possible while remaining strictly positive.
Compare the tuning idea in the earlier attempt by yy5652-hash. -/
lemma step_down (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    ∃ k : ℕ, 0 < x - k*d ∧ x - k*d ≤ d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (x/d)
  have ex : ∃ n : ℕ, x ≤ n*d := ⟨k,((div_lt_iff₀ hd).mp hk).le⟩
  have ha := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h
    rw [show Nat.find ex = 0 by omega] at ha
    simp at ha
    linarith
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have strict := Nat.find_min ex (show m < Nat.find ex by omega)
  rw [hm] at ha
  push_cast at ha
  exact ⟨m,by linarith,by linarith⟩

lemma one_pow_mod {x M : ℕ} (h : x ≡ 1 [MOD M]) (k : ℕ) :
    x^k ≡ 1 [MOD M] := by simpa only [one_pow] using h.pow k

/-- Two opposite signs in the identity class of a modulus give
successively smaller negative steps unless an exact zero occurs. -/
lemma halve (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (M : ℕ) (nz : ∀ a : ℕ, 1 < a → a ≡ 1 [MOD M] → f a ≠ 0)
    (u v : ℕ) (hu : 1 < u) (hv : 1 < v) (mu : u ≡ 1 [MOD M]) (mv : v ≡ 1 [MOD M])
    (neg : f u < 0) (pos : 0 < f v) :
    ∃ w : ℕ, 1 < w ∧ w ≡ 1 [MOD M] ∧ f w < 0 ∧ f u ≤ 2 * f w := by
  obtain ⟨a,ha,ha'⟩ := step_down (f v) (-f u) pos (by linarith)
  let z := v * u^a
  have lz : 1 < z := hv.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have mz : z ≡ 1 [MOD M] := by simpa only [one_mul] using mv.mul (one_pow_mod mu a)
  have fz : f z = f v + a * f u := by
    dsimp [z]
    rw [ca _ _ (by omega) (by positivity),ca_pow f ca _ (by omega)]
  have pz : 0 < f z := by linarith
  have build (k : ℕ) : 1 < u * z^k ∧ u * z^k ≡ 1 [MOD M] ∧
      f (u * z^k) = f u + k * f z := by
    refine ⟨hu.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)),?_,?_⟩
    · simpa only [one_mul] using mu.mul (one_pow_mod mz k)
    · rw [ca _ _ (by omega) (by positivity),ca_pow f ca _ (by omega)]
  by_cases big : -f u ≤ 2 * f z
  · obtain ⟨l,m,e⟩ := build 1
    have h := nz _ l m
    simp only [Nat.cast_one,one_mul] at e
    exact ⟨_,l,m,lt_of_le_of_ne (by linarith) h,by linarith⟩
  obtain ⟨b,hb,hb'⟩ := step_down (-f u) (f z) (by linarith) pz
  obtain ⟨l,m,e⟩ := build b
  exact ⟨_,l,m,by linarith,by linarith⟩

lemma small_step (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (M : ℕ) (nz : ∀ a : ℕ, 1 < a → a ≡ 1 [MOD M] → f a ≠ 0)
    (u v : ℕ) (hu : 1 < u) (hv : 1 < v) (mu : u ≡ 1 [MOD M]) (mv : v ≡ 1 [MOD M])
    (neg : f u < 0) (pos : 0 < f v) :
    ∃ w : ℕ, 1 < w ∧ w ≡ 1 [MOD M] ∧ f w < 0 ∧ -f w ≤ 1 := by
  have aux (k : ℕ) : ∃ w : ℕ, 1 < w ∧ w ≡ 1 [MOD M] ∧ f w < 0 ∧
      (2:ℝ)^k * (-f w) ≤ -f u := by
    induction k with
    | zero => exact ⟨u,hu,mu,neg,by simp⟩
    | succ k ih =>
      obtain ⟨w,hw,mw,nw,le⟩ := ih
      obtain ⟨t,ht,mt,nt,lt⟩ := halve f ca M nz w v hw hv mw mv nw pos
      refine ⟨t,ht,mt,nt,?_⟩
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by linarith : 2 * -f t ≤ -f w) (by positivity)).trans le
  obtain ⟨k,hk⟩ := exists_nat_gt (-f u)
  obtain ⟨w,hw,mw,nw,lim⟩ := aux k
  have grow : (k : ℝ) < (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  refine ⟨w,hw,mw,nw,?_⟩
  by_contra! h
  nlinarith [show (0:ℝ) < 2^k by positivity]

lemma keep_div {a b M : ℕ} (h : a ≡ 1 [MOD M]) (hb : M ∣ b+1) : M ∣ a*b+1 := by
  have eq := (h.mul_right b).add_right 1
  rw [one_mul] at eq
  exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr hb))

/-- Simultaneously force divisibility by L, residue minus one modulo M,
and a strictly positive value of the function. -/
lemma positive_seed (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (M L r : ℕ) (hM : 0 < M) (hL : 0 < L) (hr : 0 < r)
    (lc : L.Coprime M) (rc : r.Coprime M) (fr : 0 < f r) :
    ∃ m : ℕ, 0 < m ∧ L ∣ m ∧ M ∣ m+1 ∧ 0 < f m := by
  let e := Nat.totient M
  have he : 0 < e := Nat.totient_pos.mpr hM
  let b := L^e * (2*M-1)
  have hb : 0 < b := Nat.mul_pos (pow_pos hL _) (by omega)
  have bl : L ∣ b := dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
  have bm : M ∣ b+1 := keep_div (Nat.ModEq.pow_totient lc)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*M)]; exact dvd_mul_left M 2)
  let v := r^e
  have vp : 0 < v := pow_pos hr e
  have vm : v ≡ 1 [MOD M] := Nat.ModEq.pow_totient rc
  have fv : 0 < f v := by
    dsimp only [v]; rw [ca_pow f ca _ hr]; exact mul_pos (by positivity) fr
  obtain ⟨k,hk⟩ := exists_nat_gt (-f b / f v)
  refine ⟨v^k*b,Nat.mul_pos (pow_pos vp _) hb,dvd_mul_of_dvd_right bl _,
    keep_div (one_pow_mod vm k) bm,?_⟩
  rw [ca _ _ (pow_pos vp _) hb,ca_pow f ca _ vp]
  linarith [(div_lt_iff₀ fv).mp hk]

/-- Simultaneous tuning. The bound B is independent of the prime power
p^j, even when the allowed signs on primes are mixed. -/
theorem tune (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (p q r L : ℕ) (hp : p.Prime) (odd : p ≠ 2) (hq : 1 < q) (hr : 1 < r)
    (hL : 0 < L) (qc : q.Coprime p) (rc : r.Coprime p) (lc : L.Coprime p)
    (fq : f q < 0) (fr : 0 < f r) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∃ n : ℕ,
      0 < n ∧ L ∣ n ∧ p^j ∣ n+1 ∧ 0 < f n ∧ f n ≤ B := by
  have seed (t : ℕ) := positive_seed f ca (p^t) L r (pow_pos hp.pos t) hL (by omega)
      (lc.pow_right _) (rc.pow_right _) fr
  by_cases zero : ∃ z : ℕ, 1 < z ∧ z ≡ 1 [MOD p] ∧ f z = 0
  · obtain ⟨z,hz,mz,fz⟩ := zero
    have nd : ¬p ∣ z := fun h =>
      hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (mz.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    obtain ⟨t,up⟩ := lift_unit p z hp hz odd nd
    obtain ⟨m,hm,ml,md,fm⟩ := seed t
    refine ⟨f m,fm,?_⟩
    intro j _
    obtain ⟨a,ha⟩ := up m md j
    have za : 0 < z^a := pow_pos (by omega) _
    have eq : f (z^a*m) = f m := by
      rw [ca _ _ za hm,ca_pow f ca _ (by omega),fz]; ring
    exact ⟨z^a*m,Nat.mul_pos za hm,dvd_mul_of_dvd_right ml _,ha,eq.symm ▸ fm,eq.le⟩
  refine ⟨1,by norm_num,?_⟩
  intro j hj
  let M := p^j
  let e := Nat.totient M
  have he : 0 < e := Nat.totient_pos.mpr (pow_pos hp.pos _)
  have nz (a : ℕ) (ha : 1 < a) (ma : a ≡ 1 [MOD M]) : f a ≠ 0 :=
    fun h => zero ⟨a,ha,Nat.ModEq.of_dvd (dvd_pow_self p (by omega : j ≠ 0)) ma,h⟩
  have neg : f (q^e) < 0 := by
    rw [ca_pow f ca _ (by omega)]
    exact mul_neg_of_pos_of_neg (by positivity) fq
  have pos : 0 < f (r^e) := by
    rw [ca_pow f ca _ (by omega)]
    exact mul_pos (by positivity) fr
  obtain ⟨w,hw,mw,nw,lim⟩ := small_step f ca M nz (q^e) (r^e)
    (Nat.one_lt_pow he.ne' hq) (Nat.one_lt_pow he.ne' hr)
    (Nat.ModEq.pow_totient (qc.pow_right _)) (Nat.ModEq.pow_totient (rc.pow_right _)) neg pos
  obtain ⟨m,hm,ml,md,fm⟩ := seed j
  obtain ⟨k,hk,hk'⟩ := step_down (f m) (-f w) fm (by linarith)
  have pw : 0 < w^k := pow_pos (by omega) _
  refine ⟨w^k*m,Nat.mul_pos pw hm,dvd_mul_of_dvd_right ml _,keep_div (one_pow_mod mw k) md,?_⟩
  rw [ca _ _ pw hm,ca_pow f ca _ (by omega)]
  constructor <;> linarith

lemma sign_factors (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (m : ℕ) (hm : 0 < m) (sign : ∀ a : ℕ, a.Prime → a ∣ m → 0 ≤ f a) : 0 ≤ f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · have h := ca 1 1 one_pos one_pos
      simp only [one_mul] at h
      rw [one]
      linarith
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd one
    have pos := sign p hp dvd
    obtain ⟨b,hb⟩ := dvd
    subst m
    have bp : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
    have lt : b < p*b := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt bp
    rw [ca p b hp.pos bp]
    exact add_nonneg pos (ih b lt bp (fun a ha hd => sign a ha (dvd_mul_of_dvd_right hd p)))

/-- A fixed finite set of exceptional primes can be screened out.
No growth assumption is needed here, just the two positive bases,
one negative base and eventual nonnegativity on the primes. -/
theorem finite_negative (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (p q r : ℕ) (hp : p.Prime) (odd : p ≠ 2) (hq : 1 < q) (hr : 1 < r)
    (qc : q.Coprime p) (rc : r.Coprime p)
    (fp : 0 < f p) (fq : f q < 0) (fr : 0 < f r)
    (finite : ∃ H : ℕ, ∀ b : ℕ, b.Prime → H ≤ b → 0 ≤ f b) :
    ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n := by
  obtain ⟨H,tail⟩ := finite
  let S := (Finset.range H).filter (fun a => a.Prime ∧ a ≠ p)
  let L := ∏ a ∈ S, a
  have pos : 0 < L := Finset.prod_pos (fun _ h => (Finset.mem_filter.mp h).2.1.pos)
  have cp : L.Coprime p := by
    apply Nat.Coprime.symm
    exact Nat.Coprime.prod_right (fun a ha =>
      (Nat.coprime_primes hp (Finset.mem_filter.mp ha).2.1).mpr
        (Finset.mem_filter.mp ha).2.2.symm)
  obtain ⟨B,hB,uniform⟩ := tune f ca p q r L hp odd hq hr pos qc rc cp fq fr
  intro C N
  obtain ⟨k,hk⟩ := exists_nat_gt (max C 0 * B / f p)
  let j := max k (N+1)
  have hj : N+1 ≤ j := le_max_right _ _
  obtain ⟨n,hn,ln,dn,fn,lim⟩ := uniform j (by omega)
  have high : N ≤ n := by
    have h₀ : j < 2^j := Nat.lt_two_pow_self
    have h₁ : 2^j ≤ p^j := Nat.pow_le_pow_left hp.two_le _
    have h₂ := Nat.le_of_dvd (Nat.succ_pos _) dn
    omega
  obtain ⟨s,hs⟩ := dn
  have sp : 0 < s := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hs; omega)
  have fs : 0 ≤ f s := by
    apply sign_factors f ca s sp
    intro b hb hd
    by_cases big : H ≤ b
    · exact tail b hb big
    by_cases eq : b = p
    · exact eq.symm ▸ fp.le
    have mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb,eq⟩
    have hbn : b ∣ n := (show b ∣ L from Finset.dvd_prod_of_mem id mem).trans ln
    have hnext : b ∣ n+1 := by rw [hs]; exact dvd_mul_of_dvd_right hd _
    exact (hb.not_dvd_one ((Nat.dvd_add_right hbn).mp hnext)).elim
  have lo : C * f n ≤ max C 0 * B :=
    mul_le_mul (le_max_left _ _) lim fn.le (le_max_right _ _)
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j from le_max_left _ _)
  have hlarge := (div_lt_iff₀ fp).mp (hk.trans_le hkj)
  refine ⟨n,high,?_⟩
  rw [lt_div_iff₀ fn,hs,ca _ _ (pow_pos hp.pos _) sp,ca_pow f ca _ hp.pos]
  linarith

/-- If the consecutive ratios are eventually bounded above, the
cofactor must contribute at least half the prime-power term with
the opposite sign at every large exponent. -/
theorem compensation (f : ℕ → ℝ)
    (ca : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (C : ℝ) (N : ℕ) (upper : ∀ n : ℕ, N ≤ n → f (n+1)/f n ≤ C)
    (p q r L : ℕ) (hp : p.Prime) (odd : p ≠ 2) (hq : 1 < q) (hr : 1 < r)
    (hL : 0 < L) (qc : q.Coprime p) (rc : r.Coprime p) (lc : L.Coprime p)
    (fp : 0 < f p) (fq : f q < 0) (fr : 0 < f r) :
    ∃ B : ℝ, 0 < B ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∃ n s : ℕ, L ∣ n ∧ n+1 = p^j*s ∧ 0 < f n ∧ f n ≤ B ∧
        2 * f s < -(j:ℝ) * f p := by
  obtain ⟨B,hB,uniform⟩ := tune f ca p q r L hp odd hq hr hL qc rc lc fq fr
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * (max C 0 * B) / f p)
  refine ⟨B,hB,max k (N+1),?_⟩
  intro j hj
  obtain ⟨n,_,ln,dn,fn,lim⟩ := uniform j (by omega)
  have high : N ≤ n := by
    have h₀ : j < 2^j := Nat.lt_two_pow_self
    have h₁ : 2^j ≤ p^j := Nat.pow_le_pow_left hp.two_le _
    have h₂ := Nat.le_of_dvd (Nat.succ_pos _) dn
    omega
  obtain ⟨s,hs⟩ := dn
  refine ⟨n,s,ln,hs,fn,lim,?_⟩
  have sp : 0 < s := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hs; omega)
  have le : f (n+1) ≤ C * f n := (div_le_iff₀ fn).mp (upper n high)
  rw [hs,ca _ _ (pow_pos hp.pos _) sp,ca_pow f ca _ hp.pos] at le
  have lo : C * f n ≤ max C 0 * B :=
    mul_le_mul (le_max_left _ _) lim fn.le (le_max_right _ _)
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
  have hlarge := (div_lt_iff₀ fp).mp (hk.trans_le hkj)
  linarith

lemma another (f : ℕ → ℝ)
    (hunb : ∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p)
    (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r.Prime ∧ 0 < f r ∧ r.Coprime p := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨r,hr,hrK⟩ := hunb (max (f p / Real.log p) 0)
  have hlr : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr.one_lt)
  have hfr := lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hlr.le) hrK
  refine ⟨r,hr,hfr,(Nat.coprime_primes hr hp).mpr ?_⟩
  intro eq
  rw [eq] at hrK
  have le : f p / Real.log p * Real.log p ≤ max (f p / Real.log p) 0 * Real.log p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlp.le
  rw [div_mul_cancel₀ _ hlp.ne'] at le
  linarith

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_ii_R1.H2 := by
  intro lower both f ca neg unb
  obtain ⟨q,hq,fq⟩ := neg
  have qc (p : ℕ) (hp : p.Prime) (fp : 0 < f p) : q.Coprime p := by
    refine (Nat.coprime_primes hq hp).mpr ?_
    rintro rfl
    linarith
  by_cases fin : ∃ H : ℕ, ∀ b : ℕ, b.Prime → H ≤ b → 0 ≤ f b
  · obtain ⟨p,hp,fp,h2⟩ := another f unb 2 Nat.prime_two
    obtain ⟨r,hr,fr,rc⟩ := another f unb p hp
    exact finite_negative f ca p q r hp ((Nat.coprime_primes hp Nat.prime_two).mp h2)
      hq.one_lt hr.one_lt (qc p hp fp) rc fp fq fr fin
  push Not at fin
  intro C N
  by_contra! bounded
  have losses (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) (fp : 0 < f p)
      (L : ℕ) (hL : 0 < L) (lc : L.Coprime p) :
      ∃ B : ℝ, 0 < B ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        ∃ n s : ℕ, L ∣ n ∧ n+1 = p^j*s ∧ 0 < f n ∧ f n ≤ B ∧
          2 * f s < -(j:ℝ) * f p := by
    obtain ⟨r,hr,fr,rc⟩ := another f unb p hp
    exact compensation f ca C N bounded p q r L hp odd hq.one_lt hr.one_lt
      hL (qc p hp fp) rc lc fp fq fr
  have result : ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n := by
    by_cases h : ∃ K : ℝ, ∀ b : ℕ, b.Prime → K * Real.log b ≤ f b
    · exact lower f ca unb fin h losses C N
    push Not at h
    exact both f ca unb fin h losses C N
  obtain ⟨n,hn,gt⟩ := result
  exact gt.not_ge (bounded n hn)

end OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H2_R1
