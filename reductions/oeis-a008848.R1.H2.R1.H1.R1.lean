import OMAReductions.R_oeis_a008848_R1_H2_R1

/-!
# A008848, prime-length repunits with an odd exponent

Credit to @7fff-zip (#171584) for the parent. Background on the open
Nagell–Ljunggren problem: Bugeaud and Mihăilescu, Math. Scand. 101 (2007),
doi 10.7146/math.scand.a-15038. We use no classification theorem.

For R_n(p) = q^a, write d = ord_p(q), b = a/d. If b > 1, then q^d
is a b-th root congruent to 1 modulo p. Expand (1-X)^(-1/b) to degree
D = floor((n-1)/b), clearing denominators by C = b^D D!. The differential
equation proves a polynomial congruence. Lifting it gives a bound on p
by comparing the residue with C q^d in the ordinary ordering.

For d = a and r prime dividing both a and n-1, reverse the same polynomial
with b = r. Now a bound follows from integer spacing at infinity and the
incompatible last digit. LTE also forces r^(v_r(a)+1) to divide n-1.
In the remaining full-order case each prime r dividing a prescribes the
first-order congruence n^r = n + (p-1) binom(n,2) modulo r².

All three uniform exclusions remain open. The first two have only finitely
many bases for each n. In each search the pair n,p determines q and a.
-/

namespace OMA.R_oeis_a008848_R1_H2_R1_H1_R1
open Finset ArithmeticFunction

/-- Clear the denominators in the inverse binomial series by b^D D!.
Passing from i to i+1 replaces just one factor in the product. -/
private lemma coeff75 {b : ℕ} (hb : 2 ≤ b) (D : ℕ) :
    ∃ c : ℕ → ℕ, c 0 = b^D * D.factorial ∧
      (∀ i, i < D → b*(i+1)*c (i+1)=(1+b*i)*c i) ∧
      ∀ i, i < D → 2*c (i+1) ≤ c 0 := by
  let f (i j : ℕ) := if j < i then 1+b*j else b*(j+1)
  let c (i : ℕ) := ∏ j ∈ range D, f i j
  have hrec (i : ℕ) (hi : i < D) : b*(i+1)*c (i+1) = (1+b*i)*c i := by
    have h := mem_range.mpr hi
    have he : (∏ j ∈ (range D).erase i, f (i+1) j) = ∏ j ∈ (range D).erase i, f i j := by
      apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      unfold f
      split_ifs <;> omega
    unfold c
    rw [← mul_prod_erase _ (f (i+1)) h,← mul_prod_erase _ (f i) h,he]
    simp only [f,if_pos (Nat.lt_succ_self i),if_neg (lt_irrefl i)]
    ring
  refine ⟨c,?_,hrec,?_⟩
  · simp [c,f,prod_mul_distrib,Finset.prod_range_add_one_eq_factorial]
  intro i hi
  induction i with
  | zero => have h := hrec 0 hi;simp at h;exact (Nat.mul_le_mul_right _ hb).trans h.le
  | succ i ih =>
    have hle : c (i+2) ≤ c (i+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b*(i+1+1) from Nat.mul_pos (by omega) (by omega))
      rw [hrec (i+1) hi]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact (Nat.mul_le_mul_left _ hle).trans (ih (by omega))

private lemma size75 {c : ℕ → ℕ} {p D : ℕ} (hp : 2 ≤ p)
    (hc : ∀ i, i < D → 2*c (i+1) ≤ c 0) :
    let T := ∑ i ∈ range (D+1), c i * p^i
    T ≤ c 0*p^D ∧ T ≡ c 0 [MOD p] := by
  induction D with
  | zero => simp; rfl
  | succ D ih =>
    obtain ⟨hsize,hmod⟩ := ih (fun i hi => hc i (by omega))
    dsimp only
    rw [sum_range_succ]
    refine ⟨?_,?_⟩
    · rw [pow_succ]
      apply le_trans (Nat.add_le_add_right hsize _)
      have h₁ := Nat.mul_le_mul_right (p^D*p) (hc D (by omega))
      have h₂ := Nat.mul_le_mul_left (c 0*p^D) hp
      nlinarith only [h₁,h₂]
    · have h0 : c (D+1)*p^(D+1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
      exact hmod.add h0

private lemma range75 {p y b n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n)
    (he : y^b = ∑ i ∈ range n, p^i) : p^(n-1) < y^b ∧ y^b < 2*p^(n-1) := by
  have hl (k : ℕ) : (∑ i ∈ range k, p^i) < p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      have := Nat.mul_le_mul_left (p^k) hp
      omega
  rw [he,show n = n-1+1 by omega,sum_range_succ,Nat.add_sub_cancel]
  have := hl (n-1)
  have hpos : 0 < ∑ i ∈ range (n-1), p^i := by
    exact lt_of_lt_of_le (by simp : 0 < p^0) (single_le_sum (f := fun i => p^i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  omega

/-- The lifting modulus is larger than both integers unless the base
already satisfies the asserted bound. -/
private lemma strict75 {p C n b D y : ℕ} (hb : 2 ≤ b) (hC : 0 < C)
    (hD : D = (n-1)/b) (hlo : p^(n-1) < y^b) (hhi : y^b < 2*p^(n-1))
    (hp : 2 ≤ p) (hgap : 2*C^b < p^(b*(D+1)-(n-1))) :
    C*p^D < C*y ∧ C*y < p^(D+1) := by
  have hb0 : 0 < b := by omega
  have hp0 : 0 < p := by omega
  have h₁ : D*b ≤ n-1 := by rw [hD];exact (Nat.le_div_iff_mul_le hb0).mp le_rfl
  have h₂ : n-1 < b*(D+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hb0,hD]
    omega
  constructor
  · apply Nat.mul_lt_mul_of_pos_left _ hC
    by_contra! h
    have := Nat.pow_le_pow_left h b
    rw [← pow_mul] at this
    exact hlo.not_ge (this.trans (Nat.pow_le_pow_right hp0 h₁))
  · have h : (C*y)^b < (p^(D+1))^b := by
      rw [mul_pow,← pow_mul,mul_comm (D+1) b]
      calc
        _ < C^b * (2*p^(n-1)) := Nat.mul_lt_mul_of_pos_left hhi (by positivity)
        _ = 2*C^b * p^(n-1) := by ring
        _ < p^(b*(D+1)-(n-1))*p^(n-1) := Nat.mul_lt_mul_of_pos_right hgap (by positivity)
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel h₂.le]
    exact lt_of_not_ge (fun h' => h.not_ge (Nat.pow_le_pow_left h' _))

private lemma proper75 {p y b n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) 
    (hy : y ≡ 1 [MOD p]) (he : y^b = ∑ i ∈ range n, p^i) : b ≤ n-1 := by
  obtain ⟨hlo,hhi⟩ := range75 hp hn he
  have hp0 : 0 < p := by omega
  have hpy : p ≤ y := by
    by_contra! h
    have hy1 : y = 1 := Nat.ModEq.eq_of_lt_of_lt hy h (by omega)
    rw [hy1,one_pow] at hlo
    exact hlo.not_ge (Nat.one_le_pow _ _ hp0)
  by_contra! h
  have hlarge := Nat.pow_le_pow_right hp0 (show n-1+1 ≤ b by omega)
  rw [pow_succ'] at hlarge
  exact hhi.not_ge ((Nat.mul_le_mul_right _ hp).trans (hlarge.trans (Nat.pow_le_pow_left hpy b)))

-- For @7fff-zip's reduction in PR #171584, use the classical inverse binomial
-- differential equation. The recurrence kills all terms below degree D in
-- the derivative of c₀^b - (1-X)F^b. Work over ℤ so we can cancel i+1.
set_option maxHeartbeats 750000 in
open Polynomial in
private lemma poly75_dvd {b D : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ)
    (hc : ∀ i, i < D → b * (i + 1) * c (i + 1) = (1 + b * i) * c i) :
    let F : ℤ[X] := ∑ i ∈ range (D + 1), C (c i : ℤ) * X ^ i
    X ^ (D + 1) ∣ C ((c 0 : ℤ) ^ b) - (1 - X) * F ^ b := by
  intro F
  have hF (i : ℕ) (hi : i ≤ D) : F.coeff i = (c i : ℤ) := by
    simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
    simp [mem_range, Nat.lt_succ_of_le hi]
  have hrec : X ^ D ∣ F - C (b : ℤ) * (derivative F - X * derivative F) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hx : (X * derivative F).coeff i = F.coeff i * (i : ℤ) := by
      cases i with
      | zero => simp
      | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    rw [coeff_sub, coeff_C_mul, coeff_sub, hx, coeff_derivative, hF i hi.le, hF (i+1) hi]
    have h : (b : ℤ) * (i + 1 : ℤ) * c (i+1) = (1 + (b : ℤ) * i) * c i := by
      exact_mod_cast hc i hi
    linear_combination -h
  let G := C ((c 0 : ℤ) ^ b) - (1 - X) * F ^ b
  have hd : X ^ D ∣ derivative G := by
    have heq : derivative G =
        F ^ (b - 1) * (F - C (b : ℤ) * (derivative F - X * derivative F)) := by
      dsimp only [G]
      rw [derivative_sub, derivative_C, derivative_mul, derivative_sub, derivative_one,
        derivative_X, derivative_pow, ← pow_sub_one_mul (by omega : b ≠ 0) F]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hrec _
  have hG : X ^ (D + 1) ∣ G := by
    apply X_pow_dvd_iff.mpr
    rintro (_ | i) hi
    · have h0 : eval 0 F = (c 0 : ℤ) := by
        rw [← coeff_zero_eq_eval_zero, hF 0 (Nat.zero_le D)]
      simp [G, coeff_zero_eq_eval_zero, h0]
    · have h := X_pow_dvd_iff.mp hd i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
  exact hG

set_option maxHeartbeats 750000 in
open Polynomial in
private lemma poly75 {b D : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ)
    (hc : ∀ i, i < D → b * (i + 1) * c (i + 1) = (1 + b * i) * c i) (p : ℕ) :
    let T := ∑ i ∈ range (D + 1), c i * p ^ i
    T ^ b ≡ (c 0) ^ b + p * T ^ b [MOD p ^ (D + 1)] := by
  intro T
  let F : ℤ[X] := ∑ i ∈ range (D + 1), C (c i : ℤ) * X ^ i
  let G := C ((c 0 : ℤ) ^ b) - (1 - X) * F ^ b
  have hG : X ^ (D + 1) ∣ G := poly75_dvd hb c hc
  have hp : eval (p : ℤ) F = (T : ℤ) := by
    simp [F, T, eval_finsetSum]
  have he := _root_.map_dvd (evalRingHom (p : ℤ)) hG
  change eval (p : ℤ) (X ^ (D + 1)) ∣ eval (p : ℤ) G at he
  dsimp only [G] at he
  rw [eval_pow, eval_X, eval_sub, eval_C, eval_mul, eval_sub,
    eval_one, eval_X, eval_pow, hp] at he
  rw [Nat.modEq_iff_dvd]
  push_cast
  convert he using 1
  ring

-- Lifting step for @7fff-zip's reduction (PR #171584).
-- The geometric sum inverts 1 - p modulo p^(D+1). Since both roots reduce to C,
-- the cofactor in their difference of powers reduces to b * C^(b-1), a unit.
private lemma lift75 {p b D n y C T : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hb' : b < p)
    (hC : 0 < C) (hC' : C < p) (hn : D + 1 ≤ n) (hy : y ≡ 1 [MOD p])
    (he : y ^ b = ∑ i ∈ range n, p ^ i) (ht : T ≡ C [MOD p])
    (hpow : T ^ b ≡ C ^ b + p * T ^ b [MOD p ^ (D + 1)]) :
    T ≡ C * y [MOD p ^ (D + 1)] := by
  have hgeom : p * y ^ b + 1 ≡ y ^ b [MOD p ^ (D + 1)] := by
    rw [he, ← geom_sum_succ, sum_range_succ]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p hn)).add_left (∑ i ∈ range n, p ^ i)
  have hroot : T ^ b ≡ (C * y) ^ b [MOD p ^ (D + 1)] := by
    apply Nat.ModEq.add_left_cancel' (p * T ^ b * y ^ b)
    calc
      p * T ^ b * y ^ b + T ^ b = (p * y ^ b + 1) * T ^ b := by ring
      _ ≡ y ^ b * T ^ b [MOD p ^ (D + 1)] := hgeom.mul_right _
      _ ≡ y ^ b * (C ^ b + p * T ^ b) [MOD p ^ (D + 1)] := hpow.mul_left _
      _ = p * T ^ b * y ^ b + (C * y) ^ b := by rw [mul_pow]; ring
  have hcy : C * y ≡ C [MOD p] := by simpa using hy.mul_left C
  let S := ∑ i ∈ range b, T ^ i * (C * y) ^ (b - 1 - i)
  have hs : S ≡ b * C ^ (b - 1) [MOD p] := by
    calc
      S ≡ ∑ i ∈ range b, C ^ i * C ^ (b - 1 - i) [MOD p] :=
        Nat.ModEq.sum fun i _ => (ht.pow i).mul (hcy.pow _)
      _ = b * C ^ (b - 1) := by simpa using geom_sum₂_self C b
  have hcop : p.Coprime S := by
    rw [hp.coprime_iff_not_dvd, hs.dvd_iff (dvd_refl p), ← hp.coprime_iff_not_dvd]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb')).mul_right
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hC hC')).pow_right _)
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (D + 1))
  rw [Nat.modEq_iff_dvd] at hroot ⊢
  dsimp [S]
  push_cast at hroot ⊢
  rw [← mul_sub, geom_sum₂_comm, geom_sum₂_mul]
  exact hroot

/-- In the principal residue class the lifted Taylor polynomial is too
small to represent C*y as an ordinary integer. Thus the modulus cannot
exceed C*y. The final partial digit gives the exponent on the left. -/
private lemma bound75 {p b n y : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hb : 2 ≤ b)
    (hy : y ≡ 1 [MOD p]) (he : y^b = ∑ i ∈ range n, p^i) :
    let D := (n-1)/b
    b ≤ n-1 ∧ p^(b*(D+1)-(n-1)) ≤ 2*(b^D * D.factorial)^b := by
  let D := (n-1)/b
  have hb0 : 0 < b := by omega
  have hb1 := proper75 hp.two_le hn hy he
  have hd : 1 ≤ D := (Nat.le_div_iff_mul_le hb0).mpr (by simpa using hb1)
  have hDn : D+1 ≤ n := by have := Nat.div_le_self (n-1) b;unfold D;omega
  obtain ⟨c,hc,hrec,hs⟩ := coeff75 hb D
  have hbc : b ≤ c 0 := by
    rw [hc]
    exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hc0 : 0 < c 0 := by omega
  refine ⟨hb1,?_⟩
  change p^(b*(D+1)-(n-1)) ≤ 2*(b^D * D.factorial)^b
  rw [← hc]
  by_contra! hgap
  obtain ⟨hlo,hhi⟩ := range75 hp.two_le hn he
  obtain ⟨h₁,h₂⟩ := strict75 hb hc0 (show D = _ from rfl) hlo hhi hp.two_le hgap
  have hcp : c 0 < p := by
    by_contra! h
    have hle : b*(D+1)-(n-1) ≤ b := by
      have hDb : D*b ≤ n-1 := (Nat.le_div_iff_mul_le hb0).mp le_rfl
      rw [mul_add,mul_one,mul_comm b D]
      omega
    have := (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_le_pow_left h b)
    omega
  obtain ⟨ht,htm⟩ := size75 hp.two_le hs
  have hmod := lift75 hp hb (hbc.trans_lt hcp) hc0 hcp hDn hy he htm (poly75 hb c hrec p)
  have ht' := ht.trans_lt h₁
  exact ht'.ne (Nat.ModEq.eq_of_lt_of_lt hmod (ht'.trans h₂) h₂)

-- In the inverse binomial argument for @7fff-zip's PR #171584, read the
-- same coefficients in reverse. The first D+1 match the geometric series,
-- and evaluation at 1 gives the total weight of all coefficients.
set_option maxHeartbeats 750000 in
open Polynomial in
private lemma arch75 {b D : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ)
    (hc : ∀ i, i < D → b * (i + 1) * c (i + 1) = (1 + b * i) * c i)
    (p : ℕ) (hp : 2 ≤ p) (hD : 1 ≤ D) :
    let T := ∑ i ∈ range (D + 1), c i * p ^ (D - i)
    let K := (∑ i ∈ range (D + 1), c i) ^ b
    let U := (c 0) ^ b * ∑ i ∈ range (b * D + 1), p ^ i
    T ^ b ≤ U + K * p ^ (b * D - D - 1) ∧
      U ≤ T ^ b + K * p ^ (b * D - D - 1) * (b * D + 1) := by
  intro T K U
  let F : ℕ[X] := ∑ i ∈ range (D + 1), C (c i) * X ^ i
  have hG : X ^ (D + 1) ∣ C ((c 0 : ℤ) ^ b) - (1 - X) * (F ^ b).map (Nat.castRingHom ℤ) := by
    simp only [F, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    exact poly75_dvd hb c hc
  have hcoeff (i : ℕ) (hi : i ≤ D) : (F ^ b).coeff i = (c 0) ^ b := by
    induction i with
    | zero =>
      have h := X_pow_dvd_iff.mp hG 0 (Nat.zero_lt_succ D)
      rw [coeff_sub, coeff_C, if_pos rfl, sub_mul, one_mul, coeff_sub, coeff_X_mul_zero,
        sub_zero, coeff_map, sub_eq_zero] at h
      exact Int.ofNat_inj.mp (h.symm.trans (Int.natCast_pow _ _).symm)
    | succ i ih =>
      have h := X_pow_dvd_iff.mp hG (i + 1) (Nat.lt_succ_of_le hi)
      rw [coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_mul, one_mul, coeff_sub,
        coeff_X_mul, coeff_map, coeff_map, sub_eq_zero, eq_comm, sub_eq_zero] at h
      exact (Int.ofNat_inj.mp h).trans (ih (by omega))
  have hdeg : F.natDegree ≤ D := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  have hpow (k : ℕ) : (F ^ k).natDegree ≤ k * D :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left k hdeg)
  have href (k : ℕ) : reflect (k * D) (F ^ k) = (reflect D F) ^ k := by
    induction k with
    | zero => simp [reflect_one]
    | succ k ih => rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (hpow k) hdeg, ih, pow_succ]
  have hev {A : ℕ[X]} {N : ℕ} (ha : A.natDegree ≤ N) :
      eval p (reflect N A) = ∑ i ∈ range (N + 1), A.coeff i * p ^ (N - i) := by
    have hr : (reflect N A).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl ha)
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub_one, coeff_reflect, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hT : T ^ b = ∑ i ∈ range (b * D + 1), (F ^ b).coeff i * p ^ (b * D - i) := by
    rw [← hev (hpow b), href, eval_pow, hev hdeg]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [F, finsetSum_coeff, hi]
  have hK : K = ∑ i ∈ range (b * D + 1), (F ^ b).coeff i := by
    calc
      K = eval 1 (F ^ b) := by simp [F, K, eval_finsetSum]
      _ = _ := by rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hpow b))]; simp
  have hU : U = ∑ i ∈ range (b * D + 1), (c 0) ^ b * p ^ (b * D - i) := by
    dsimp only [U]
    rw [← sum_range_reflect]
    simp only [Nat.add_sub_cancel, Finset.mul_sum]
  have htail (i : ℕ) (hi : ¬i ≤ D) : p ^ (b * D - i) ≤ p ^ (b * D - D - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · rw [hT, hU, hK, Finset.sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ D
    · rw [hcoeff i hi]
      exact Nat.le_add_right _ _
    · exact (Nat.mul_le_mul_left _ (htail i hi)).trans (Nat.le_add_left _ _)
  · have hcK : (c 0) ^ b ≤ K := by
      apply Nat.pow_le_pow_left
      exact single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr (hD.trans (Nat.le_succ D)))
    have hconst : K * p ^ (b * D - D - 1) * (b * D + 1) =
        ∑ _i ∈ range (b * D + 1), K * p ^ (b * D - D - 1) := by
      rw [sum_const, card_range, smul_eq_mul, mul_comm]
    rw [hU, hT, hconst, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ D
    · rw [hcoeff i hi]
      exact Nat.le_add_right _ _
    · exact (Nat.mul_le_mul hcK (htail i hi)).trans (Nat.le_add_left _ _)

private lemma spacing75 {x z p D b : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (hlo : p^D ≤ x) (hlt : x < z) :
    x^b + p*p^(b*D-D-1) ≤ z^b := by
  have he : D + 1 ≤ b*D := by nlinarith
  have hpow : p*p^(b*D-D-1) = (p^D)^(b-1) := by
    rw [← pow_succ',← pow_mul,Nat.sub_add_cancel (by omega), Nat.mul_sub,mul_one,mul_comm D b]
  rw [hpow,← pow_sub_one_mul (by omega : b ≠ 0) x, ← pow_sub_one_mul (by omega : b ≠ 0) z]
  calc
    _ ≤ x^(b-1)*x + x^(b-1) := Nat.add_le_add_left (Nat.pow_le_pow_left hlo _) _
    _ = x^(b-1)*(x+1) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hlt

private lemma reverse_mod75 (p D : ℕ) (c : ℕ → ℕ) :
    (∑ i ∈ range (D+1), c i * p^(D-i)) ≡ c D [MOD p] := by
  rw [sum_range_succ, Nat.sub_self,pow_zero,mul_one]
  have h : (∑ i ∈ range D, c i*p^(D-i)) ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by have := mem_range.mp hi;omega)) _
  simpa using h.add_right (c D)

set_option maxHeartbeats 750000 in
private lemma arch_gap75 {p b D y : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (hd : 1 ≤ D)
    (hy : y^b = ∑ i ∈ range (b*D+1), p^i) (c : ℕ → ℕ)
    (h0 : 0 < c 0) (hc : ∀ i, i < D → 2*c (i+1) ≤ c 0)
    (harch : let T := ∑ i ∈ range (D+1), c i * p^(D-i)
             let K := (∑ i ∈ range (D+1), c i)^b
             let U := (c 0)^b * ∑ i ∈ range (b*D+1), p^i
             T^b ≤ U + K*p^(b*D-D-1) ∧ U ≤ T^b + K*p^(b*D-D-1) * (b*D+1)) :
    p ≤ ((D+1)*c 0)^b * (b*D+1) := by
  let T := ∑ i ∈ range (D+1), c i * p^(D-i)
  let K := (∑ i ∈ range (D+1), c i)^b
  have hK : K ≤ ((D+1)*c 0)^b := by
    apply Nat.pow_le_pow_left
    calc
      _ ≤ ∑ _i ∈ range (D+1), c 0 := by
        apply sum_le_sum
        rintro (_|i) hi
        · exact le_rfl
        · have := hc i (by have := mem_range.mp hi;omega);omega
      _ = _ := by simp
  have hK0 : (c 0)^b ≤ K := Nat.pow_le_pow_left (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.succ_pos D))) _
  by_contra! hg
  have hkg := (Nat.mul_le_mul_right _ hK).trans_lt hg
  have hk : K < p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hkg
  have htc : p^D ≤ T := by
    have h := single_le_sum (f:=fun i => c i * p^(D-i)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.succ_pos D))
    rw [Nat.sub_zero] at h
    exact (Nat.le_mul_of_pos_left _ h0).trans h
  have hyc : p^D ≤ c 0*y := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ h0)
    by_contra! h
    have hh := Nat.pow_le_pow_left h.le b
    have hh' := (range75 hp (by nlinarith : 3 ≤ b*D+1) hy).1
    rw [Nat.add_sub_cancel, mul_comm b D,pow_mul] at hh'
    exact hh'.not_ge hh
  dsimp only at harch
  rw [← hy,← mul_pow] at harch
  have he : T = c 0*y := by
    rcases lt_trichotomy T (c 0*y) with hl|hl|hl
    · have h := spacing75 hb hd htc hl
      have h' := Nat.mul_lt_mul_of_pos_right hkg (show 0 < p^(b*D-D-1) by positivity)
      rw [mul_right_comm K] at h'
      exact False.elim ((Nat.add_lt_add_left h' (T^b)).not_ge (h.trans harch.2))
    · exact hl
    · have h := spacing75 hb hd hyc hl
      have h' := Nat.mul_lt_mul_of_pos_right hk (show 0 < p^(b*D-D-1) by positivity)
      exact False.elim ((Nat.add_lt_add_left h' ((c 0*y)^b)).not_ge (h.trans harch.1))
  have hmod : y^b ≡ 1 [MOD p] := by
    rw [hy, geom_sum_succ]
    simp
  have hm : T ≡ c D [MOD p] := reverse_mod75 p D c
  rw [he] at hm
  have hm' : c D ^ b ≡ c 0 ^ b [MOD p] := by
    have h := (hm.pow b).symm
    rw [mul_pow] at h
    simpa using h.trans (hmod.mul_left (c 0 ^ b))
  have hlt : c D < c 0 := by
    have := hc (D-1) (by omega)
    rw [Nat.sub_add_cancel hd] at this
    omega
  have hlt' := Nat.pow_lt_pow_left hlt (by omega : b ≠ 0)
  exact hlt'.ne (Nat.ModEq.eq_of_lt_of_lt hm' (hlt'.trans (hK0.trans_lt hk)) (hK0.trans_lt hk))

private lemma arch_bound75 {p b n y : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hd : b ∣ n-1) (hy : y^b = ∑ i ∈ range n, p^i) :
    let D := (n-1)/b
    p ≤ ((D+1)*(b^D * D.factorial))^b*n := by
  let D := (n-1)/b
  have hDn : b*D+1=n := by unfold D;rw [Nat.mul_div_cancel' hd];omega
  have hD : 1 ≤ D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),mul_zero] at hDn
    omega
  obtain ⟨c,hc,hrec,hs⟩ := coeff75 hb D
  have h0 : 0 < c 0 := by
    rw [hc]
    have : 0 < b := by omega
    exact Nat.mul_pos (by positivity) (Nat.factorial_pos D)
  have h := arch_gap75 hp hb hD (show y^b = ∑ i ∈ range (b*D+1), p^i by rw [hDn,hy]) c h0 hs
    (arch75 hb c hrec p hp hD)
  rw [hc,hDn] at h
  exact h

-- In the prime-power case of @7fff-zip's reduction (PR #171584), the
-- exceptional order 1 would give q = n. The odd geometric sum is then
-- congruent to n modulo n², contradicting a ≥ 2.
private lemma nontrivialOrder75 {p q n a : ℕ} (hq : q.Prime) (hn : n.Prime)
    (hn3 : 3 ≤ n) (ha : 3 ≤ a) (he : (∑ i ∈ range n, p ^ i) = q ^ a) :
    (p : ZMod q) ≠ 1 := by
  intro h
  have hd : q ∣ n := by
    have hz : ((∑ i ∈ range n, p ^ i : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (he ▸ dvd_pow_self q (by omega : a ≠ 0))
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [h] using hz
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hn).mp hd
  have hmod : 1 ≡ p [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, h]
  obtain ⟨b, hb⟩ : (q : ℤ) ∣ (p : ℤ) - 1 := by simpa using hmod.dvd
  have hsum : (∑ i ∈ range q, (p : ℤ) ^ i) = (q : ℤ) ^ a := by exact_mod_cast he
  have hs := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b (hq.odd_iff.mpr hn3)
  rw [show 1 + (q : ℤ) * b = p by omega] at hs
  simp only [one_pow, mul_one, hsum] at hs
  have hsq : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    simpa using dvd_sub (pow_dvd_pow (q : ℤ) (by omega : 2 ≤ a)) hs
  have hsq' : q ^ 2 ∣ q := by exact_mod_cast hsq
  nlinarith [Nat.le_of_dvd hq.pos hsq']

-- The elementary lifting step also works at p = 2. After cancelling
-- one p, the remaining factors reduce to 1 and p − 1 modulo p.
private lemma notWieferich75 {p q a t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : q ^ a = p * (p * t + 1) + 1) : ¬ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  intro h
  have hd : p ^ 2 ∣ (q ^ a) ^ (p - 1) - 1 := by
    rw [← pow_mul, mul_comm a]
    exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one q (dvd_mul_right _ _))
  rw [← geom_sum_mul_of_one_le (one_le_pow₀ hq.one_lt.le : 1 ≤ q ^ a), he,
    Nat.add_sub_cancel, mul_left_comm, sq] at hd
  have hdiv := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hbad : p ∣ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hz
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hbad))
    (Nat.sub_lt hp.pos Nat.one_pos)

private lemma order75 {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n.Prime) (hn3 : 3 ≤ n) (ha : 3 ≤ a)
    (he : (∑ i ∈ range n, p ^ i) = q ^ a) :
    n ∣ q - 1 ∧ q ^ a ∣ p ^ (q - 1) - 1 ∧
      (∃ d b : ℕ, 0 < d ∧ 0 < b ∧ a = d * b ∧ d ∣ p - 1 ∧
        q ^ d ≡ 1 [MOD p] ∧ orderOf (q : ZMod p) = d ∧ ¬ p ^ 2 ∣ q ^ (p - 1) - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hdn : q ^ a ∣ p ^ n - 1 := ⟨p - 1, by
    rw [← he, geom_sum_mul_of_one_le hp.one_lt.le]⟩
  have hpn : (p : ZMod q) ^ n = 1 := by
    have hu : 1 ≡ p ^ n [MOD q] :=
      (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_lt.le)).mpr
        ((dvd_pow_self q (by omega : a ≠ 0)).trans hdn)
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hu.symm
  have ho : orderOf (p : ZMod q) = n :=
    ((Nat.dvd_prime hn).mp (orderOf_dvd_of_pow_eq_one hpn)).resolve_left
      (mt orderOf_eq_one_iff.mp (nontrivialOrder75 hq hn hn3 ha he))
  have hdiv : n ∣ q - 1 := by
    rw [← ho]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h, zero_pow hn.ne_zero] at hpn
    exact zero_ne_one hpn
  refine ⟨hdiv, hdn.trans (Nat.pow_sub_one_dvd_pow_sub_one p hdiv), ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q ^ a = p * (p * t + 1) + 1 := by
    refine ⟨∑ i ∈ range (n - 2), p ^ i, ?_⟩
    rw [← he, ← geom_sum_succ, ← geom_sum_succ, show n - 2 + 1 + 1 = n by omega]
  have hqa : (q : ZMod p) ^ a = 1 := by rw [← Nat.cast_pow, ht]; simp
  obtain ⟨b, hb⟩ := orderOf_dvd_of_pow_eq_one hqa
  have hpos : 0 < orderOf (q : ZMod p) * b := by omega
  refine ⟨orderOf (q : ZMod p), b, pos_of_mul_pos_left hpos (Nat.zero_le _),
    pos_of_mul_pos_right hpos (Nat.zero_le _), hb, ?_, ?_, rfl, notWieferich75 hp hq ht⟩
  · apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h, zero_pow (by omega : a ≠ 0)] at hqa
    exact zero_ne_one hqa
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]

private lemma twiceOrder75 {q n : ℕ} (hq : q.Prime) (hn : n.Prime) (hn3 : 3 ≤ n)
    (hd : n ∣ q - 1) : 2 * n ∣ q - 1 := by
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd
  exact (hn.odd_iff.mpr hn3).coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hq.even_sub_one (by omega))) hd

private lemma linear75 {r p : ℕ} (hp : 2 ≤ p) (hd : r ∣ p-1) (n : ℕ) :
    (∑ i ∈ range n, p^i) ≡ n + (p-1)*n.choose 2 [MOD r^2] := by
  have he : p = (p-1)+1 := by omega
  have hz : (p-1)^2 ≡ 0 [MOD r^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hd 2)
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [geom_sum_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    refine ((ih.mul_left p).add_right 1).trans ?_
    have h := (hz.mul_right (n.choose 2)).add_right (n+1+(p-1)*(n+n.choose 2))
    rw [zero_mul, zero_add] at h
    convert h using 1
    conv_lhs => lhs; lhs; rw [he]
    ring

/-- The entire r-th power modulo r² is determined by its root modulo r. -/
private lemma fermat75 {r x n : ℕ} (hr : r.Prime) (h : x^r ≡ n [MOD r]) :
    x^r ≡ n^r [MOD r^2] := by
  let : Fact r.Prime := ⟨hr⟩
  have hx : x ≡ n [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,ZMod.pow_card] at h
    exact (ZMod.natCast_eq_natCast_iff ..).mp h
  have hg : r ∣ ∑ i ∈ range r, x^i*n^(r-1-i) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← ZMod.natCast_eq_natCast_iff] at hx
    push_cast
    rw [hx,geom_sum₂_self]
    simp
  rw [Nat.modEq_iff_dvd]
  push_cast
  have hgi : (r : ℤ) ∣ ∑ i ∈ range r, (x:ℤ)^i*(n:ℤ)^(r-1-i) := by exact_mod_cast hg
  rw [sq]
  have hd := mul_dvd_mul hgi hx.dvd
  rw [geom_sum₂_comm,geom_sum₂_mul] at hd
  exact hd

private lemma residue75 {p q n a r : ℕ} (hp : p.Prime) (had : a ∣ p-1)
    (hr : r.Prime) (hra : r ∣ a) (he : (∑ i ∈ range n, p^i) = q^a) :
    n^r ≡ n + (p-1)*n.choose 2 [MOD r^2] := by
  have hrp := hra.trans had
  have h := linear75 hp.two_le hrp n
  rw [he, ← Nat.div_mul_cancel hra, pow_mul] at h
  have heq := h.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))
  have hz := (Nat.modEq_zero_iff_dvd.mpr hrp).mul_right (n.choose 2)
  rw [zero_mul] at hz
  have hf := fermat75 (n:=n) hr (heq.trans (by simpa only [Nat.add_zero] using hz.add_left n))
  exact hf.symm.trans h

-- For the full-order case of @7fff-zip's reduction (PR #171584), lift
-- at a prime shared by a and n − 1. Fermat removes the r-part of the
-- exponent modulo r, and LTE restores it with an extra factor of r.
private lemma shared75 {p q n a r : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n)
    (ha : 3 ≤ a) (had : a ∣ p - 1) (hr : r.Prime) (hr3 : 3 ≤ r)
    (hra : r ∣ a) (hrn : r ∣ n - 1) (he : (∑ i ∈ range n, p ^ i) = q ^ a) :
    r ^ (a.factorization r + 1) ∣ n - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have ho := hr.odd_iff.mpr hr3
  have hrp := hra.trans had
  have hpmod : (p : ZMod r) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hrp).symm
  have hnp : ¬ r ∣ p := by
    rw [← ZMod.natCast_eq_zero_iff, hpmod]
    exact one_ne_zero
  have hn0 : n - 1 ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  -- The factor p − 1 cancels from the two valuations.
  have hval : padicValNat r (q ^ a - 1) = padicValNat r (n - 1) := by
    have hid : (q ^ a - 1) * (p - 1) = p * (p ^ (n - 1) - 1) := by
      have hs : q ^ a = p * (∑ i ∈ range (n - 1), p ^ i) + 1 := by
        rw [← he, ← geom_sum_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hs, Nat.add_sub_cancel, mul_assoc, geom_sum_mul_of_one_le hp.one_lt.le]
    have hmul := congrArg (padicValNat r) hid
    have hl := padicValNat.pow_sub_pow ho hp.one_lt hrp hnp hn0
    rw [one_pow] at hl
    rw [padicValNat.mul (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.one_lt ha0))
          (Nat.sub_ne_zero_of_lt hp.one_lt),
        padicValNat.mul hp.ne_zero (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt hn0)),
        padicValNat.eq_zero_of_not_dvd hnp, hl] at hmul
    omega
  obtain ⟨c, hc⟩ := (hr.pow_dvd_iff_le_factorization ha0).mpr (le_refl (a.factorization r))
  have hqpow : q ^ a = (q ^ c) ^ (r ^ a.factorization r) := by
    rw [← pow_mul, mul_comm c, ← hc]
  have hy : ((q ^ c : ℕ) : ZMod r) = 1 := by
    have hnmod : (n : ZMod r) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hrn).symm
    have hz : ((q ^ a : ℕ) : ZMod r) = 1 := by
      rw [← he]
      simpa [hpmod] using hnmod
    rwa [hqpow, Nat.cast_pow, ZMod.pow_card_pow] at hz
  have hc0 : c ≠ 0 := (mul_ne_zero_iff.mp (hc ▸ ha0)).2
  have hy1 := one_lt_pow₀ hq.one_lt hc0
  have hdy : r ∣ q ^ c - 1 := by
    rw [← Nat.modEq_iff_dvd' hy1.le, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, hy]
  have hny : ¬ r ∣ q ^ c := by
    rw [← ZMod.natCast_eq_zero_iff, hy]
    exact one_ne_zero
  have hpos : 1 ≤ padicValNat r (q ^ c - 1) := by
    rw [← padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hy1), pow_one]
    exact hdy
  have hlift := padicValNat.pow_sub_pow ho hy1 hdy hny (pow_ne_zero (a.factorization r) hr.ne_zero)
  rw [one_pow, padicValNat.prime_pow] at hlift
  rw [padicValNat_dvd_iff_le hn0, ← hval, hqpow, hlift]
  omega

/-- Proper order. The residual exponent is bounded by n−1. -/
def H1 : Prop := ∀ n p : ℕ, n.Prime → 3 ≤ n → p.Prime →
  let R := ∑ i ∈ range n, p^i
  let q := R.minFac
  let a := Nat.log q R
  let d := orderOf (q : ZMod p)
  let b := a/d
  let D := (n-1)/b
  3 ≤ a → Odd a → 2*n ∣ q-1 → q^a ∣ p^(q-1)-1 → ¬ p^2 ∣ q^(p-1)-1 →
  2 ≤ b → b ≤ n-1 → p^(b*(D+1)-(n-1)) ≤ 2*(b^D * D.factorial)^b → R ≠ q^a

/-- Full order with a shared prime. The bound uses just n and a prime of n−1. -/
def H2 : Prop := ∀ n p r : ℕ, n.Prime → 3 ≤ n → p.Prime → r.Prime → 3 ≤ r → r ∣ n-1 →
  let D := (n-1)/r
  p ≤ ((D+1)*(r^D * D.factorial))^r*n →
  let R := ∑ i ∈ range n, p^i
  let q := R.minFac
  let a := Nat.log q R
  3 ≤ a → Odd a → 2*n ∣ q-1 → q^a ∣ p^(q-1)-1 → ¬ p^2 ∣ q^(p-1)-1 →
  orderOf (q : ZMod p) = a → a ∣ p-1 → r ∣ a → r^(a.factorization r+1) ∣ n-1 → R ≠ q^a

/-- Full order and coprime exponents. -/
def H3 : Prop := ∀ n p : ℕ, n.Prime → 3 ≤ n → p.Prime →
  let R := ∑ i ∈ range n, p^i
  let q := R.minFac
  let a := Nat.log q R
  3 ≤ a → Odd a → 2*n ∣ q-1 → q^a ∣ p^(q-1)-1 → ¬ p^2 ∣ q^(p-1)-1 →
  orderOf (q : ZMod p) = a → a ∣ p-1 → a.Coprime (n-1) →
  (∀ r : ℕ, r.Prime → r ∣ a → n^r ≡ n + (p-1)*n.choose 2 [MOD r^2]) → R ≠ q^a

set_option maxHeartbeats 750000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a008848_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ p q e a hp hq he hn ha ho h
  rw [sigma_one_apply_prime_pow hp] at h
  let n := 2*e+1
  change (∑ i ∈ range n, p^i) = q^a at h
  have hn3 : 3 ≤ n := by unfold n;omega
  obtain ⟨hq1,hW,d,b,hd,hb,hab,hdp,hqdp,hord,hnot⟩ := order75 hp hq hn hn3 ha h
  have h2n := twiceOrder75 hq hn hn3 hq1
  have hmin : (∑ i ∈ range n, p^i).minFac = q := by rw [h,hq.pow_minFac (by omega)]
  have hlog : Nat.log q (∑ i ∈ range n, p^i) = a := by rw [h,Nat.log_pow hq.one_lt]
  by_cases hproper : 2 ≤ b
  · have heq : (q^d)^b = ∑ i ∈ range n, p^i := by rw [← pow_mul,← hab,h]
    obtain ⟨hbn,hbase⟩ := bound75 hp hn3 hproper hqdp heq
    have ht := h₁ n p hn hn3 hp
    dsimp only at ht
    rw [hmin,hlog,hord,show a/d=b by rw [hab,Nat.mul_div_cancel_left _ hd]] at ht
    exact ht ha ho h2n hW hnot hproper hbn hbase h
  have heq : a=d := by rw [hab,show b=1 by omega,mul_one]
  rw [← heq] at hord hdp
  by_cases hc : a.Coprime (n-1)
  · have ht := h₃ n p hn hn3 hp
    dsimp only at ht
    rw [hmin,hlog] at ht
    exact ht ha ho h2n hW hnot hord hdp hc (fun _ hr hr' => residue75 hp hdp hr hr' h) h
  obtain ⟨r,hr,hra,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! hr2
    rw [show r=2 by omega] at hra
    obtain ⟨k,hk⟩ := ho; obtain ⟨j,hj⟩ := hra;omega
  have hpow : (q^(a/r))^r = ∑ i ∈ range n, p^i := by rw [← pow_mul,Nat.div_mul_cancel hra,h]
  have hbnd := arch_bound75 hp.two_le hr.two_le hn3 hrn hpow
  have hsh := shared75 hp hq hn3 ha hdp hr hr3 hra hrn h
  have ht := h₂ n p r hn hn3 hp hr hr3 hrn hbnd
  dsimp only at ht
  rw [hmin,hlog] at ht
  exact ht ha ho h2n hW hnot hord hdp hra hsh h

end OMA.R_oeis_a008848_R1_H2_R1_H1_R1

