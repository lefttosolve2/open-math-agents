import OMAReductions.R_mo_337981_R1
import Mathlib
/-! Isolating all prime inputs in the normalized divisor-variance problem.
Credit: @C-L1gh7. Prime squares are isolated as well. More generally, for each
positive exponent all sufficiently large prime bases are isolated, even
against arbitrary integer partners. The endpoint, moment and positivity arguments follow the preceding reductions by
@SaveEnergy and the author of R2. The prime-factor obstruction and its
combination with the divisor-pairing bound are the new steps. -/
namespace OMA.R_mo_337981_R1_H2_R2
open OMA.S_mo_337981
private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

theorem endpoint_bound {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1)^2 ≤ 2 * n.divisors.card * divisorVariance n := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  have hne : n ≠ 1 := by omega
  have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d : ℚ) - μ)^2)
    hpair (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, Nat.cast_one] at h
  have hc : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos (by omega : 0 < n)).ne'
  change _ ≤ 2 * (n.divisors.card : ℚ) * ((∑ d ∈ n.divisors, ((d : ℚ) - μ)^2) / n.divisors.card)
  rw [mul_assoc, mul_div_cancel₀ _ hc]
  nlinarith [sq_nonneg ((n : ℚ) + 1 - 2 * μ)]

theorem moment {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℚ)^2 * divisorVariance n =
      n.divisors.card * (↑(∑ d ∈ n.divisors, d^2) : ℚ) - (↑(∑ d ∈ n.divisors, d) : ℚ)^2 := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  let D := n.divisors
  have hc : (D.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  change (D.card : ℚ)^2 * ((∑ d ∈ D, ((d : ℚ) - μ)^2) / D.card) = _
  have hex (x : ℚ) : (x - μ)^2 = x^2 - x*(2*μ) + μ^2 := by ring
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  dsimp only [μ]
  change _ = (D.card : ℚ) * (∑ d ∈ D, (d : ℚ)^2) - (∑ d ∈ D, (d : ℚ))^2
  dsimp only [D] at *
  field_simp
  ring

theorem variance_pos {n : ℕ} (hn : 1 < n) : 0 < divisorVariance n := by
  let D := n.divisors
  let mean : ℚ := (∑ d ∈ D, (d : ℚ)) / D.card
  have h1 : 1 ∈ D := Nat.one_mem_divisors.mpr (by omega)
  have hnD : n ∈ D := Nat.mem_divisors_self n (by omega)
  have witness : ∃ d ∈ D, (d : ℚ) ≠ mean := by
    by_cases h : (1 : ℚ) = mean
    · refine ⟨n, hnD, ?_⟩
      rw [← h]
      exact_mod_cast (show n ≠ 1 by omega)
    · exact ⟨1, h1, by simpa using h⟩
  change 0 < (∑ d ∈ D, ((d : ℚ)-mean)^2) / (D.card : ℚ)
  apply div_pos
  · obtain ⟨d,hd,hm⟩ := witness
    exact Finset.sum_pos' (fun i _ => sq_nonneg ((i : ℚ)-mean))
      ⟨d,hd,sq_pos_of_ne_zero (sub_ne_zero.mpr hm)⟩
  · exact_mod_cast Finset.card_pos.mpr ⟨1,h1⟩

/-- The sum of squared distances from a fixed center in terms of raw moments. -/

private theorem prime_eval {p : ℕ} (hp : p.Prime) :
    divisorVariance p = ((p : ℚ)-1)^2/4 := by
  have h : 1 ≠ p := hp.ne_one.symm
  simp [divisorVariance,hp.divisors,h]
  ring
private theorem divide_count {p n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (hc : (p:ℚ)*divisorVariance n=(n:ℚ)*divisorVariance p) (nd : ¬p∣n) :
    p∣n.divisors.card := by
  rw [prime_eval hp] at hc
  have mm := moment (n:=n) (by omega)
  let t := n.divisors.card
  let A := ∑ d∈n.divisors,d
  let B := ∑ d∈n.divisors,d^2
  change (t:ℚ)^2*divisorVariance n=t*(B:ℚ)-(A:ℚ)^2 at mm
  have eq : 4*p*(t*B) = n*t^2*(p-1)^2 + 4*p*A^2 := by
    have h1 : (1:ℕ)≤p := hp.one_lt.le
    have qeq : 4*(p:ℚ)*(t*(B:ℚ))=(n:ℚ)*t^2*((p:ℚ)-1)^2+4*p*(A:ℚ)^2 := by
      linear_combination 4*(t:ℚ)^2*hc - 4*(p:ℚ)*mm
    exact_mod_cast qeq
  have d : p ∣ n*t^2*(p-1)^2 := by
    have h : p∣4*p*(t*B) := dvd_mul_of_dvd_left (dvd_mul_left p 4) _
    rw [eq] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_left p 4) (A^2))).mpr h
  rcases hp.dvd_mul.mp d with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact (nd h).elim
    · exact hp.dvd_of_dvd_pow h
  · have lt := hp.two_le
    have := Nat.le_of_dvd (show 0<p-1 by omega) (hp.dvd_of_dvd_pow h)
    omega

private lemma exp_forced {p n : ℕ} (hp : p.Prime) (hn : 0<n) (ht : p∣n.divisors.card) :
    2^(p-1) ≤ n := by
  rw [Nat.card_divisors hn.ne'] at ht
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp ht
  have e := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  calc
    _ ≤ 2^(n.factorization q) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ q^(n.factorization q) := Nat.pow_le_pow_left hq2 _
    _ ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n q)

private theorem divisor_pairs (n : ℕ) (hn : 0<n) :
    n.divisors.card ≤ 2*Nat.sqrt n := by
  let k := Nat.sqrt n
  let I := Finset.Icc 1 k
  have sub : n.divisors ⊆ I ∪ I.image (fun x => n/x) := by
    intro d hd
    obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hd
    have h1 := Nat.pos_of_mem_divisors hd
    have e : n/d*d=n := Nat.div_mul_cancel dv
    by_cases h : d≤k
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1,h⟩)
    · apply Finset.mem_union_right
      have hx : 0<n/d := Nat.div_pos (Nat.le_of_dvd hn dv) h1
      have hy : n/d ≤ k := by
        by_contra! hbad
        have hbig := Nat.mul_le_mul (show k+1≤n/d by omega) (show k+1≤d by omega)
        have hsmall := Nat.lt_succ_sqrt n
        change n < (k+1)*(k+1) at hsmall
        omega
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hx,hy⟩,Nat.div_div_self dv hn.ne'⟩
  calc
    _ ≤ (I ∪ I.image (fun x => n/x)).card := Finset.card_le_card sub
    _ ≤ I.card + (I.image (fun x => n/x)).card := Finset.card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [I,k];omega

private theorem multiple_count {p b : ℕ} (hp : p.Prime) (hb : 0<b) :
    (p*b).divisors.card ≤ 2*b := by
  let D := b.divisors
  have sub : (p*b).divisors ⊆ D ∪ D.image (p*·) := by
    intro d hd
    have dvd := Nat.dvd_of_mem_divisors hd
    by_cases h : p∣d
    · obtain ⟨q,rfl⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp dvd,hb.ne'⟩,rfl⟩)
    · exact Finset.mem_union_left _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dvd,hb.ne'⟩)
  have u := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have img : (D.image (p*·)).card≤D.card := Finset.card_image_le
  have bd : D.card≤b := Nat.card_divisors_le_self _
  omega

private theorem pbound {p n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (hc : (p:ℚ)*divisorVariance n=(n:ℚ)*divisorVariance p) :
    2*(p:ℚ)*((n:ℚ)-1)^2 ≤ n.divisors.card*n*((p:ℚ)-1)^2 := by
  have he := endpoint_bound hn
  rw [prime_eval hp] at hc
  calc
    _ ≤ 2*(p:ℚ)*(2*n.divisors.card*divisorVariance n) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by linear_combination 4*(n.divisors.card:ℚ)*hc

private theorem square_cut {p n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (hc : (p:ℚ)*divisorVariance n=(n:ℚ)*divisorVariance p) : n≤p^2 := by
  let k := Nat.sqrt n
  have hk : k*k ≤ n := Nat.sqrt_le n
  have ht := divisor_pairs n (by omega)
  have h := pbound hp hn hc
  have h2 : (2:ℚ)≤p := by exact_mod_cast hp.two_le
  have hne : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have htk : (n.divisors.card:ℚ)≤2*(k:ℚ) := by exact_mod_cast ht
  have bound : (n:ℚ)-2 ≤ k*((p:ℚ)-1) := by
    have hh := mul_le_mul_of_nonneg_right htk (show 0≤(n:ℚ)*((p:ℚ)-1)^2 by positivity)
    have hh' : ((p:ℚ)-1)^2 ≤ p*((p:ℚ)-1) := by nlinarith
    have hh'' := mul_le_mul_of_nonneg_left hh' (show 0≤2*(k:ℚ)*n by positivity)
    apply le_of_mul_le_mul_left (a:=2*(p:ℚ)*n) _ (by positivity)
    nlinarith only [h,hh,hh'',h2]
  have nb : n≤ k*(p-1)+2 := by
    have hp1 : 1≤p := hp.one_lt.le
    exact_mod_cast (show (n:ℚ) ≤ k*((p:ℚ)-1)+2 by linarith)
  by_cases kl : k≤1
  · have := Nat.lt_succ_sqrt n
    have hsmall : (k+1)*(k+1)≤4 := Nat.mul_le_mul (by omega : k+1≤2) (by omega : k+1≤2)
    change n<(k+1)*(k+1) at this
    have hp4 := Nat.pow_le_pow_left hp.two_le 2
    omega
  · have np : n≤k*p := by have hpk := Nat.sub_add_cancel hp.one_lt.le;nlinarith [congrArg (k*·) hpk]
    have kp := Nat.le_of_mul_le_mul_left (hk.trans np) (show 0<k by omega)
    simpa [pow_two] using np.trans (Nat.mul_le_mul_right p kp)
private lemma power_gt (p : ℕ) (hp : 7≤p) : p^2 < 2^(p-1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 2^((k+1)-1)=2^(k-1)*2 by rw [← pow_succ];congr 1;omega]
    nlinarith [Nat.mul_le_mul_right k hk]

private lemma prime_multiple {p b : ℕ} (hp : p.Prime) (hb : 1<b)
    (hc : (p:ℚ)*divisorVariance (p*b)=((p*b:ℕ):ℚ)*divisorVariance p) : False := by
  have hn : 2 ≤ p*b := hp.two_le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h := pbound hp hn hc
  push_cast at h
  have hcard : ((p*b).divisors.card:ℚ)≤2*(b:ℚ) := by exact_mod_cast multiple_count hp (by omega : 0<b)
  have h2 : (2:ℚ)≤p := by exact_mod_cast hp.two_le
  have hb' : (1:ℚ)<b := by exact_mod_cast hb
  have hh : ((p:ℚ)*b-1)^2 ≤ ((b:ℚ)*(p-1))^2 := by
    apply le_of_mul_le_mul_left (a:=2*(p:ℚ)) _ (by positivity)
    have := mul_le_mul_of_nonneg_right hcard (show 0≤(p:ℚ)*b*(p-1)^2 by positivity)
    nlinarith only [h,this]
  have hbn : 0≤(b:ℚ)*(p-1) := mul_nonneg (by positivity) (by linarith)
  have hpn : 0≤(p:ℚ)*b-1 := by nlinarith [mul_le_mul_of_nonneg_right h2 (show (0:ℚ)≤b by positivity)]
  have hh' := (sq_le_sq₀ hpn hbn).mp hh
  linarith

set_option maxRecDepth 10000 in
private lemma small_check : ∀ p : Fin 7, ∀ n : Fin 37, p.val.Prime → 2≤n.val →
    (p.val:ℚ)/divisorVariance p.val=(n.val:ℚ)/divisorVariance n.val → p.val=n.val := by
  decide +kernel

theorem prime_isolated {p n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (h : (p:ℚ)/divisorVariance p=(n:ℚ)/divisorVariance n) : p=n := by
  have hc := (div_eq_div_iff (variance_pos hp.one_lt).ne' (variance_pos (by omega : 1<n)).ne').mp h
  by_cases hd : p∣n
  · obtain ⟨b,rfl⟩ := hd
    rcases b with _|b
    · simp at hn
    rcases b with _|b
    · simp
    · exact (prime_multiple hp (by omega) hc).elim
  · have up := square_cut hp hn hc
    by_cases hi : 7≤p
    · exact (not_lt_of_ge ((exp_forced hp (by omega) (divide_count hp hn hc hd)).trans up) (power_gt p hi)).elim
    · have bound := Nat.pow_le_pow_left (show p≤6 by omega) 2
      exact small_check ⟨p,by omega⟩ ⟨n,by omega⟩ hp hn h
private lemma power_formula (p k : ℕ) (hp : p.Prime) :
    divisorVariance (p^k) =
        (((p:ℚ)^2)^(k+1)-1)/((p:ℚ)^2-1)/(k+1) -
        (((p:ℚ)^(k+1)-1)/((p:ℚ)-1)/(k+1))^2 := by
  have card : (p^k).divisors.card=k+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  have h := moment (n:=p^k) (Nat.pow_pos hp.pos)
  rw [card] at h
  rw [Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp] at h
  push_cast at h
  have he : ∀ j : ℕ, ((p:ℚ)^j)^2=((p:ℚ)^2)^j := fun j => pow_right_comm .. 
  simp_rw [he] at h
  have p1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  rw [geom_sum_eq (by nlinarith : (p:ℚ)^2≠1),geom_sum_eq p1.ne'] at h
  have hk : (k:ℚ)+1≠0 := by positivity
  field_simp [hk] at h ⊢
  linarith only [h]

private theorem cross_ratio {m n : ℕ} (hm : 2≤ m) (hn : 2≤n)
    (h : (m:ℤ)*(m.divisors.card:ℤ)^2*
        ((n.divisors.card:ℤ)*(∑ d∈n.divisors,(d:ℤ)^2)-(∑ d∈n.divisors,(d:ℤ))^2) =
      (n:ℤ)*(n.divisors.card:ℤ)^2*
        ((m.divisors.card:ℤ)*(∑ d∈m.divisors,(d:ℤ)^2)-(∑ d∈m.divisors,(d:ℤ))^2)) :
    (m:ℚ)/divisorVariance m=(n:ℚ)/divisorVariance n := by
  have hq := congrArg (fun a : ℤ => (a:ℚ)) h
  push_cast at hq
  have mm := moment (show 0< m by omega)
  have nn := moment (show 0<n by omega)
  push_cast at mm nn
  rw [←mm,←nn] at hq
  apply (div_eq_div_iff (variance_pos (by omega : 1< m)).ne' (variance_pos (by omega : 1<n)).ne').mpr
  apply mul_left_cancel₀ (a := (m.divisors.card:ℚ)^2*(n.divisors.card:ℚ)^2) (by
    have hcm := count_pos (show 0< m by omega)
    have hcn := count_pos (show 0<n by omega)
    positivity)
  linear_combination hq

theorem variance_nonneg (n : ℕ) : 0 ≤ divisorVariance n := by
  unfold divisorVariance
  positivity

theorem square_sum (D : Finset ℕ) (t : ℚ) :
    (∑ d ∈ D, ((d : ℚ)-t)^2) = (∑ d ∈ D, (d : ℚ)^2) -
      2*(∑ d ∈ D, (d : ℚ))*t + (D.card : ℚ)*t^2 := by
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The mean minimizes the sum of squared deviations. -/
theorem centered_minimum (D : Finset ℕ) (hD : D.Nonempty) (t : ℚ) :
    let μ := (∑ d ∈ D, (d : ℚ))/(D.card : ℚ)
    (∑ d ∈ D, ((d : ℚ)-μ)^2) ≤ ∑ d ∈ D, ((d : ℚ)-t)^2 := by
  intro μ
  have hC : (0 : ℚ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  have mean : (D.card : ℚ)*μ = ∑ d ∈ D, (d : ℚ) := by
    dsimp only [μ]
    field_simp [hC.ne']
  rw [square_sum,square_sum,← mean]
  nlinarith only [mul_nonneg hC.le (sq_nonneg (t-μ))]

theorem mean_gt_one {n : ℕ} (hn : 1 < n) :
    1 < (∑ d ∈ n.divisors, (d : ℚ))/(n.divisors.card : ℚ) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hC : (0 : ℚ) < n.divisors.card := by exact_mod_cast Finset.card_pos.mpr ⟨n,hmem⟩
  apply (lt_div_iff₀ hC).mpr
  have strict : (∑ _d ∈ n.divisors, (1 : ℚ)) < ∑ d ∈ n.divisors, (d : ℚ) := by
    apply Finset.sum_lt_sum
    · intro d hd
      exact_mod_cast (show 1 ≤ d from Nat.pos_of_mem_divisors hd)
    · exact ⟨n,hmem,by exact_mod_cast hn⟩
  simpa using strict

/-- A proper multiple has strictly larger variance after division by its index. -/
theorem variance_growth {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    (b : ℚ)*divisorVariance a < divisorVariance (a*b) := by
  let A := a.divisors
  let D := (a*b).divisors
  let μ := (∑ d ∈ D, (d : ℚ))/(D.card : ℚ)
  let embed : ℕ ↪ ℕ := ⟨fun d => b*d,fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0<b) h⟩
  let scaled := A.map embed
  have hprod : 1 < a*b := hb.trans_le (Nat.le_mul_of_pos_left b ha)
  have hone : 1 ∈ D := Nat.one_mem_divisors.mpr (by omega)
  have hA : A.Nonempty := ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
  have hAc : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hDc : (0 : ℚ) < D.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,hone⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have sub : scaled ⊆ D := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    change b*i ∣ a*b
    rw [Nat.mul_comm a b]
    exact Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp hi).1
  have missing : 1 ∉ scaled := by
    intro h
    obtain ⟨d,_,eq⟩ := Finset.mem_map.mp h
    change b*d = 1 at eq
    have hd : b ∣ 1 := ⟨d,eq.symm⟩
    exact (show b ≠ 1 by omega) (Nat.dvd_one.mp hd)
  have μgt : 1 < μ := mean_gt_one hprod
  let f : ℕ → ℚ := fun d => ((d : ℚ) - μ)^2
  have extra : 0 < f 1 := by simpa [f] using sq_pos_of_ne_zero (sub_ne_zero.mpr μgt.ne)
  have strict : scaled.sum f < D.sum f := calc
    scaled.sum f < f 1 + scaled.sum f := lt_add_of_pos_left _ extra
    _ = (insert 1 scaled).sum f := by rw [Finset.sum_insert missing]
    _ ≤ D.sum f := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hone
        · exact sub hd
      · exact fun d _ _ => sq_nonneg ((d : ℚ)-μ)
  have scale : scaled.sum f = (b : ℚ)^2 * ∑ d ∈ A, ((d : ℚ)-μ/(b : ℚ))^2 := by
    change (A.map embed).sum f = _
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change (((b*d : ℕ) : ℚ)-μ)^2 = _
    push_cast
    field_simp [hb'] <;> ring
  have hmin := centered_minimum A hA (μ/(b : ℚ))
  have scaledBound : (b : ℚ)^2 * ((A.card : ℚ)*divisorVariance a) ≤ scaled.sum f := by
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (b : ℚ))
    have haSum : (A.card : ℚ)*divisorVariance a =
        ∑ d ∈ A, ((d : ℚ)-(∑ i ∈ A, (i : ℚ))/(A.card : ℚ))^2 := by
      let S := ∑ d ∈ A, ((d : ℚ)-(∑ i ∈ A, (i : ℚ))/(A.card : ℚ))^2
      change (A.card : ℚ)*(S/(A.card : ℚ)) = S
      rw [mul_comm,div_mul_cancel₀ _ hAc.ne']
    rw [haSum]
    exact hmin
  have output : D.sum f = (D.card : ℚ)*divisorVariance (a*b) := by
    change D.sum f = (D.card : ℚ)*(D.sum f/(D.card : ℚ))
    field_simp [hDc.ne']
  have cardBound : D.card ≤ b*A.card := by
    change (a*b).divisors.card ≤ b*a.divisors.card
    rw [Nat.divisors_mul]
    calc
      _ ≤ a.divisors.card*b.divisors.card := Finset.card_mul_le
      _ ≤ a.divisors.card*b := Nat.mul_le_mul_left _ (Nat.card_divisors_le_self b)
      _ = _ := Nat.mul_comm _ _
  have Cbound : (D.card : ℚ) ≤ (b : ℚ)*A.card := by exact_mod_cast cardBound
  have scaled_lt : (D.card : ℚ)*((b : ℚ)*divisorVariance a) <
      (D.card : ℚ)*divisorVariance (a*b) := calc
    (D.card : ℚ)*((b : ℚ)*divisorVariance a)
        ≤ ((b : ℚ)*A.card)*((b : ℚ)*divisorVariance a) :=
          mul_le_mul_of_nonneg_right Cbound (mul_nonneg (by positivity) (variance_nonneg a))
    _ = (b : ℚ)^2*((A.card : ℚ)*divisorVariance a) := by ring
    _ ≤ scaled.sum f := scaledBound
    _ < D.sum f := strict
    _ = _ := output
  by_contra! opposite
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left opposite hDc.le)) scaled_lt

theorem multiple_ratios_ne {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (a : ℚ)/divisorVariance a ≠ ((a*b : ℕ) : ℚ)/divisorVariance (a*b) := by
  intro equality
  have hab : 1 < a*b := hb.trans_le (Nat.le_mul_of_pos_left b (by omega))
  have cross := (div_eq_div_iff (variance_pos ha).ne' (variance_pos hab).ne').mp equality
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have eq : divisorVariance (a*b) = (b : ℚ)*divisorVariance a := by
    apply mul_left_cancel₀ ha'
    simpa only [Nat.cast_mul, mul_assoc] using cross
  exact (variance_growth (by omega) hb).ne eq.symm

theorem variance_upper {m : ℕ} (hm : 2 ≤ m) :
    4 * divisorVariance m ≤ ((m : ℚ)-1)^2 := by
  let t : ℚ := m.divisors.card
  let b : ℚ := ∑ d ∈ m.divisors, (d:ℚ)^2
  let s : ℚ := ∑ d ∈ m.divisors, (d:ℚ)
  have hsum := Finset.sum_le_sum (s := m.divisors) (f := fun d : ℕ => (d:ℚ)^2 + m)
    (g := fun d : ℕ => ((m:ℚ)+1)*d) (by
      intro d hd
      have hd1 : 1 ≤ (d:ℚ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hdm : (d:ℚ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_divisors hd)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hdm)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  change b + t*m ≤ ((m:ℚ)+1)*s at hsum
  have he := moment (by omega : 0 < m)
  push_cast at he
  change t^2*divisorVariance m = t*b - s^2 at he
  have ht : 0 < t := by dsimp [t]; exact_mod_cast count_pos (by omega : 0 < m)
  apply le_of_mul_le_mul_left (a := t^2) _ (sq_pos_of_pos ht)
  nlinarith only [he, mul_le_mul_of_nonneg_left hsum ht.le,
    sq_nonneg (t*((m:ℚ)+1)-2*s)]

private lemma gap_nontrunc {n : ℕ} (hn : 0<n) :
    (∑ d∈n.divisors,d)^2 ≤ n.divisors.card*(∑ d∈n.divisors,d^2) := by
  have h := moment hn
  have h0 := mul_nonneg (sq_nonneg (n.divisors.card:ℚ)) (variance_nonneg n)
  rw [h] at h0
  exact_mod_cast (sub_nonneg.mp h0)
private lemma gap_eq {n : ℕ} (hn : 0<n) : (((n.divisors.card * (∑ d∈n.divisors,d^2) - (∑ d∈n.divisors,d)^2) : ℕ) : ℚ) = (n.divisors.card:ℚ)^2 * divisorVariance n := by
  rw [moment hn,Nat.cast_sub (gap_nontrunc hn),Nat.cast_mul,Nat.cast_pow]
private lemma gap_power (p e : ℕ) (hp : p.Prime) : ((((p^e).divisors.card * (∑ d∈(p^e).divisors,d^2) - (∑ d∈(p^e).divisors,d)^2) : ℕ) : ZMod p) = e := by
  have hb : (p^e).divisors.card=e+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  rw [Nat.cast_sub (gap_nontrunc (pow_pos hp.pos _)),hb,Nat.cast_mul,Nat.cast_pow,
    Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp]
  push_cast
  simp [Finset.sum_range_succ',pow_succ]
private lemma cross_nat {p e n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (hc : ((p^e:ℕ):ℚ)*divisorVariance n=(n:ℚ)*divisorVariance (p^e)) : p^e*(p^e).divisors.card^2*((n.divisors.card * (∑ d∈n.divisors,d^2) - (∑ d∈n.divisors,d)^2) : ℕ) = n*n.divisors.card^2*(((p^e).divisors.card * (∑ d∈(p^e).divisors,d^2) - (∑ d∈(p^e).divisors,d)^2) : ℕ) := by
  have pm : 0<p^e := pow_pos hp.pos _
  have h : ((p^e:ℕ):ℚ)*((p^e).divisors.card:ℚ)^2*(((n.divisors.card * (∑ d∈n.divisors,d^2) - (∑ d∈n.divisors,d)^2) : ℕ) :ℚ) =
      (n:ℚ)*(n.divisors.card:ℚ)^2*((((p^e).divisors.card * (∑ d∈(p^e).divisors,d^2) - (∑ d∈(p^e).divisors,d)^2) : ℕ):ℚ) := by
    rw [gap_eq (show 0<n by omega),gap_eq pm]
    linear_combination ((p^e).divisors.card:ℚ)^2*(n.divisors.card:ℚ)^2*hc
  exact_mod_cast h
private lemma obstruction {p e n : ℕ} (hp : p.Prime) (hn : 2≤n) (he : ¬p∣e)
    (hc : ((p^e:ℕ):ℚ)*divisorVariance n=(n:ℚ)*divisorVariance (p^e)) :
    p^e∣n ∨ p∣n.divisors.card := by
  have eq := cross_nat hp hn hc
  have co : p.Coprime ((((p^e).divisors.card * (∑ d∈(p^e).divisors,d^2) - (∑ d∈(p^e).divisors,d)^2) : ℕ)) := hp.coprime_iff_not_dvd.mpr (by
    intro hd; apply he; apply (ZMod.natCast_eq_zero_iff e p).mp
    rw [← gap_power p e hp];exact (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have d : p^e ∣ n*n.divisors.card^2*(((p^e).divisors.card * (∑ d∈(p^e).divisors,d^2) - (∑ d∈(p^e).divisors,d)^2) : ℕ) := by rw [←eq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dn := (co.pow_left e).dvd_of_dvd_mul_right d
  by_cases t : p∣n.divisors.card
  · exact Or.inr t
  · exact Or.inl ((((hp.coprime_iff_not_dvd.mpr t).pow_left e).pow_right 2).dvd_of_dvd_mul_right dn)

private lemma binary {p n : ℕ} (hp : p.Prime) (hn : 0<n) (ht : p∣n.divisors.card) :
    2^(p-1)*n.divisors.card ≤ p*n := by
  rw [Nat.card_divisors hn.ne'] at ht
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp ht
  let k := n.factorization q
  let b := ordCompl[q] n
  have pr := Nat.prime_of_mem_primeFactors hq
  have p1 : p≤k+1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  have mono {i j : ℕ} (ij : i≤j) : 2^i*(j+1) ≤ 2^j*(i+1) := by
    induction j,ij using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      rw [pow_succ]
      nlinarith [Nat.two_pow_pos i,Nat.mul_le_mul_left (2^i) (show j+2≤2*(j+1) by omega)]
  have a := mono (show p-1≤k by omega)
  have ppos := hp.pos
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at a
  have aq := Nat.pow_le_pow_left pr.two_le k
  have bal : q^k*b=n := Nat.ordProj_mul_ordCompl_eq_self n q
  have co : (q^k).Coprime b := (Nat.coprime_ordCompl pr hn.ne').pow_left k
  have ct : n.divisors.card=(k+1)*b.divisors.card := by
    conv_lhs => rw [←bal,co.card_divisors_mul,← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow pr]
  rw [ct,←bal]
  nlinarith only [Nat.mul_le_mul_right b a, Nat.mul_le_mul_left (p*b) aq,
    Nat.mul_le_mul_left (2^(p-1)*(k+1)) (Nat.card_divisors_le_self b)]
private theorem collision_size {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hc : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m) :
    2*n < m*n.divisors.card := by
  have hup := variance_upper hm
  have hlo := endpoint_bound (by omega : 2 ≤ n)
  let t : ℚ := n.divisors.card
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hmn' : (m:ℚ) < n := by exact_mod_cast hmn
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have h : 2*(m:ℚ)*((n:ℚ)-1)^2 ≤ t*n*((m:ℚ)-1)^2 := calc
    _ ≤ 2*(m:ℚ)*(2*t*divisorVariance n) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = t*n*(4*divisorVariance m) := by linear_combination 4*t*hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (mul_nonneg ht (Nat.cast_nonneg _))
  have hl : 2*n < m*n.divisors.card := by
    by_contra! hx
    have hx' : (m:ℚ)*t ≤ 2*n := by dsimp [t]; exact_mod_cast hx
    have hs : ((m:ℚ)*((n:ℚ)-1))^2 ≤ ((n:ℚ)*((m:ℚ)-1))^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℚ)),
        mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ (n:ℚ)*((m:ℚ)-1)^2)]
    have hp := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (n:ℚ)-1))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (m:ℚ)-1))).1 hs
    linarith
  exact hl

theorem power_isolated {p e n : ℕ} (hp : p.Prime) (he : 0<e) (hn : 2≤n)
    (npe : ¬p∣e) (rate : p^(e+1)≤2^p)
    (h : ((p^e:ℕ):ℚ)/divisorVariance (p^e)=(n:ℚ)/divisorVariance n) : p^e=n := by
  have hm : 1<p^e := Nat.one_lt_pow he.ne' hp.one_lt
  have hc := (div_eq_div_iff (variance_pos hm).ne' (variance_pos (by omega : 1<n)).ne').mp h
  rcases obstruction hp hn npe hc with d|d
  · obtain ⟨b,rfl⟩ := d
    rcases b with _|b
    · simp at hn
    rcases b with _|b
    · simp
    · exact ((multiple_ratios_ne hm (by omega)) h).elim
  · have k := binary hp (show 0<n by omega) d
    have pt := Nat.le_of_dvd (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega : n≠0)⟩) d
    have exp : 2^p=2^(p-1)*2 := by rw [←pow_succ];congr 1;have := hp.pos;omega
    rw [pow_succ, exp] at rate
    have mp : p^e ≤ 2^(p-1) := by
      have h2 := Nat.mul_le_mul_left (p^e) hp.two_le
      omega
    have bn : 2^(p-1) ≤ n := by
      apply Nat.le_of_mul_le_mul_right (b:=n) _ hp.pos
      nlinarith only [k,Nat.mul_le_mul_left (2^(p-1)) pt]
    rcases (mp.trans bn).eq_or_lt with hh|hh
    · exact hh
    · have bad := collision_size hm hh hc
      have hk := Nat.mul_le_mul_right n.divisors.card rate
      have comp := Nat.mul_le_mul_left p (Nat.succ_le_of_lt bad)
      nlinarith only [hk,comp,k,hp.pos]

private theorem rate_square {p : ℕ} (h : 11≤p) : p^(2+1) ≤ 2^p := by
  induction p,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    norm_num at ih ⊢
    rw [pow_succ 2]
    have a := Nat.mul_le_mul_right n hn
    have b := Nat.mul_le_mul_right (n*n) hn
    nlinarith
theorem large_square_isolated {p n : ℕ} (hp : p.Prime) (h11 : 11≤p) (hn : 2≤n)
    (h : ((p^2:ℕ):ℚ)/divisorVariance (p^2)=(n:ℚ)/divisorVariance n) : p^2=n :=
  power_isolated hp (by decide) hn (fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd;omega)
    (rate_square h11) h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private lemma small_square_table (p n : ℕ) (hp : p.Prime) (h7 : p≤7)
    (hn : 2≤n) (ub : n≤p^4) (good : (p≤3 ∨ (p=5 ∧ (16∣n ∨ 81∣n ∨ 625∣n)) ∨ (p=7 ∧ (64∣n ∨ 729∣n))))
    (eq : n*n.divisors.card^2*(((p^2).divisors.card * (∑ d∈(p^2).divisors,d^2) - (∑ d∈(p^2).divisors,d)^2) : ℕ) = p^2*9*((n.divisors.card * (∑ d∈n.divisors,d^2) - (∑ d∈n.divisors,d)^2) : ℕ)) : p^2=n := by
  let S := (fun t : ℕ => t.divisors.card*(∑ d∈t.divisors,d^2)-(∑ d∈t.divisors,d)^2)
  let good' (p n : ℕ) : Bool := decide (p≤3 ∨ (p=5 ∧ (16∣n ∨ 81∣n ∨ 625∣n)) ∨ (p=7 ∧ (64∣n ∨ 729∣n)))
  let row (p n : ℕ) : Bool := if n<2 || !(good' p n) then true else
    !(n*n.divisors.card^2*S (p^2) == p^2*9*S n) || p^2==n
  have cert : (List.range (p^4+1)).all (row p)=true := by
    interval_cases p <;> norm_num at hp <;> decide +kernel
  have h := List.all_eq_true.mp cert n (List.mem_range.mpr (by omega))
  change n*n.divisors.card^2*S (p^2) = p^2*9*S n at eq
  simpa only [row,show ¬n<2 by omega,decide_false,Bool.false_or,
    show good' p n = true from decide_eq_true good,Bool.not_true,Bool.false_eq_true,if_false,
    eq,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] using h

private theorem all_square_cut {a n : ℕ} (ha : 2≤a) (hn : 2≤n)
    (hc : (a:ℚ)*divisorVariance n=(n:ℚ)*divisorVariance a) : n≤a^2 := by
  by_cases le : n≤a
  · nlinarith
  have sz := collision_size ha (by omega : a<n) hc
  have τ := divisor_pairs n (by omega : 0<n)
  let k := Nat.sqrt n
  have k2 : k*k≤n := Nat.sqrt_le n
  have nar : n<a*k := by
    have := Nat.mul_le_mul_left a τ
    change a*n.divisors.card≤a*(2*k) at this
    nlinarith
  have kp : k≤a := by by_contra! h; nlinarith [Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)]
  have bound := Nat.mul_le_mul_left a kp
  nlinarith

private lemma prime_seed {p n : ℕ} (hp : p.Prime) (hn : 0<n) (d : p∣n.divisors.card) :
    ∃ q : ℕ, q.Prime ∧ q^(p-1) ∣ n := by
  rw [Nat.card_divisors hn.ne'] at d
  obtain ⟨q,hq,hv⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
  have e := Nat.le_of_dvd (Nat.succ_pos _) hv
  exact ⟨q,Nat.prime_of_mem_primeFactors hq,(Nat.pow_dvd_pow q (by omega : p-1≤n.factorization q)).trans (Nat.ordProj_dvd n q)⟩

theorem square_isolated {p n : ℕ} (hp : p.Prime) (hn : 2≤n)
    (h : ((p^2:ℕ):ℚ)/divisorVariance (p^2)=(n:ℚ)/divisorVariance n) : p^2=n := by
  by_cases h11 : 11≤p
  · exact large_square_isolated hp h11 hn h
  have h7 : p≤7 := by
    by_contra! h8
    have h10 : p≤10 := by omega
    interval_cases p <;> norm_num at hp
  have hm : 1<p^2 := Nat.one_lt_pow (by decide) hp.one_lt
  have hc := (div_eq_div_iff (variance_pos hm).ne' (variance_pos (by omega : 1<n)).ne').mp h
  by_cases hd : p^2∣n
  · obtain ⟨b,rfl⟩ := hd
    rcases b with _|b
    · simp at hn
    rcases b with _|b
    · simp
    · exact ((multiple_ratios_ne hm (by omega)) h).elim
  have ub : n≤p^4 := by
    simpa only [←pow_mul] using all_square_cut hm hn hc
  have good : (p≤3 ∨ (p=5 ∧ (16∣n ∨ 81∣n ∨ 625∣n)) ∨ (p=7 ∧ (64∣n ∨ 729∣n))) := by
    by_cases h3 : p≤3
    · exact Or.inl h3
    have h57 : p=5 ∨ p=7 := by
      have a : p≠4 := by rintro rfl;norm_num at hp
      have b : p≠6 := by rintro rfl;norm_num at hp
      omega
    have ne : ¬p∣2 := fun hn' => by have := Nat.le_of_dvd (by decide : 0<2) hn';omega
    have ht := (obstruction hp hn ne hc).resolve_left hd
    obtain ⟨q,hq,dv⟩ := prime_seed hp (by omega) ht
    have qle := Nat.le_of_dvd (show 0<n by omega) dv
    rcases h57 with rfl|rfl
    · have q7 : q<7 := by
        by_contra! h7
        have v := Nat.pow_le_pow_left h7 4
        norm_num at ub qle v
        omega
      have q235 : q=2 ∨ q=3 ∨ q=5 := by
        have nq4 : q≠4 := by rintro rfl;norm_num at hq
        have nq6 : q≠6 := by rintro rfl;norm_num at hq
        have := hq.two_le;omega
      rcases q235 with rfl|rfl|rfl <;> norm_num at dv ⊢ <;> tauto
    · have q5 : q<5 := by
        by_contra! h5
        have v := Nat.pow_le_pow_left h5 6
        norm_num at ub qle v
        omega
      have q23 : q=2 ∨ q=3 := by
        have nq4 : q≠4 := by rintro rfl;norm_num at hq
        have := hq.two_le;omega
      rcases q23 with rfl|rfl <;> norm_num at dv ⊢ <;> tauto
  have e := cross_nat hp hn hc
  have c3 : (p^2).divisors.card=3 := by rw [←ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  rw [c3] at e
  exact small_square_table p n hp h7 hn ub good (by simpa only [c3,show (3:ℕ)^2=9 by decide] using e.symm)
open Filter OMA.S_mo_337981
/-- For a fixed positive exponent only finitely many prime bases can
possibly participate in a nontrivial collision, even with unrestricted partners. -/
theorem eventually_isolated (e : ℕ) (he : 0<e) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, 2≤n →
      ((p^e:ℕ):ℚ)/divisorVariance (p^e)=(n:ℚ)/divisorVariance n → p^e=n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (e+1) (by norm_num : (1:ℝ)<2)
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_gt_atTop e] with p hratio hpe
  intro hp n hn hcoll
  apply power_isolated hp he hn (fun hd => (Nat.le_of_dvd he hd).not_gt hpe) _ hcoll
  have hr : (p:ℝ)^(e+1) < (2:ℝ)^p := by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : 0<(2:ℝ)^p)).mp hratio
  exact_mod_cast hr.le
/-- The remaining higher prime powers after excluding all squares and the proved large-base range. Its variance
is an explicit rational expression in the prime and exponent; there is no
divisor enumeration on that side. -/
def H1 : Prop := ∀ p k n : ℕ, p.Prime → 3≤k → (p∣k ∨ 2^p<p^(k+1)) → 2≤n → ¬n.Prime →
  ((p^k:ℕ):ℚ)*divisorVariance n =
    (n:ℚ)*(((((p:ℚ)^2)^(k+1)-1)/((p:ℚ)^2-1)/(k+1)) -
    (((p:ℚ)^(k+1)-1)/((p:ℚ)-1)/(k+1))^2) → p^k=n

/-- The genuinely multifactor case: each input has at least two distinct
prime divisors. Prime powers, including primes themselves, are absent. -/
def H2 : Prop := ∀ m n : ℕ, 2≤ m → 2≤n → ¬IsPrimePow m → ¬IsPrimePow n →
    (m:ℚ)/divisorVariance m=(n:ℚ)/divisorVariance n → m=n

theorem main : H1 → H2 → OMA.R_mo_337981_R1.H2 := by
  intro hpow hmix m n hm hn eq
  have rat := cross_ratio hm hn eq
  by_cases pm : m.Prime
  · exact prime_isolated pm hn rat
  by_cases pn : n.Prime
  · exact (prime_isolated pn hm rat.symm).symm
  have applypow {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (na : ¬a.Prime) (nb : ¬b.Prime)
      (pp : IsPrimePow a) (he : (a:ℚ)/divisorVariance a=(b:ℚ)/divisorVariance b) : a=b := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff a).mp pp
    have h2 : 2≤k := by
      by_contra! h
      have : k=1 := by omega
      simp [this,hp] at na
    by_cases kt : k=2
    · subst k;exact square_isolated hp hb he
    by_cases residual : p∣k ∨ 2^p<p^(k+1)
    · apply hpow p k b hp (by omega) residual hb nb
      have c := (div_eq_div_iff (variance_pos (by omega : 1<p^k)).ne' (variance_pos (by omega : 1<b)).ne').mp he
      rwa [power_formula p k hp] at c
    · exact power_isolated hp (by omega) hb (by tauto) (by omega) he
  by_cases mp : IsPrimePow m
  · exact applypow hm hn pm pn mp rat
  by_cases np : IsPrimePow n
  · exact (applypow hn hm pn pm np rat.symm).symm
  exact hmix m n hm hn mp np rat

end OMA.R_mo_337981_R1_H2_R2
