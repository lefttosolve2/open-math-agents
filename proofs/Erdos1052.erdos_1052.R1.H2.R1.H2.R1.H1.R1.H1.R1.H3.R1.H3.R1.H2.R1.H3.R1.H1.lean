import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
set_option maxHeartbeats 5000000 in
section
set_option maxRecDepth 16000 in
section

/-! Rank two in the higher dyadic branch. The initial Fermat-prime and rank-two size bounds
are due to BCtopics, PR #69530, commit 0a7fe8dae98f8ddd81687e01f368c066de90bbf4.
The forest mass bound, the unique binary carrier and the finite factor paths are given below. -/

theorem OMA.pq {fs : List ℕ} {q : ℕ} (hq : q.Prime) (h : ∀ p ∈ fs, p = q ∨ p.Prime := by decide +kernel) :
    ∀ p ∈ fs, p.Prime := fun p hp => (h p hp).elim (· ▸ hq) id

theorem OMA.pq2 {fs : List ℕ} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h : ∀ p ∈ fs, p = q ∨ p = r ∨ p.Prime := by decide +kernel) :
    ∀ p ∈ fs, p.Prime := fun p hp => (h p hp).elim (· ▸ hq) fun h => h.elim (· ▸ hr) id

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2

-- The Fermat membership proof adapts FermatKernel.mem_of_fermat_dvd from
-- the merged thin 8191/16381 branch, weakening its minimum-prime assumption.
theorem mem_of_fermat_dvd {n k t p : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t)
    (hp : p.Prime) (hmod : p % 3 = 2) (hF : p ∣ Nat.fermatNumber k) : p ∈ S := by
  have hn : n ≠ 0 := hu.2.ne'
  have hp2 : p ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hF)
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hc := Nat.coprime_fermatNumber_fermatNumber (show 1 ≠ k by omega)
    have h1 := Nat.eq_one_of_dvd_coprimes hc (show 5 ∣ Nat.fermatNumber 1 by decide) hF
    omega
  have hdiv : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm]
    exact hF.trans (by simpa [Nat.fermatNumber] using
      (Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht))
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hpn : p ∣ n := by
    have hfg := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    rw [balance] at hfg
    exact (hp.dvd_mul.mp (hdiv.trans hfg)).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_contra hnot
  have hsimp (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn hqn
    have hle : ¬ 2 ≤ n.factorization q := fun e =>
      hnotS ((hS q).mpr ⟨hq, hneq, (hq.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have h5not : 5 ∉ S := fun h => by have := hge 5 h; omega
  have hf5 : f 5 = 6 := by
    simp [f, hsimp 5 (by decide) (by decide) h5 h5not]
  have hfp : f p = 1 + p := by
    simp [f, hsimp p hp hp2 hpn hnot]
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hp5, hfp, hf5, balance] at hpair
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul (show 3 ∣ 1 + p by omega) (show 3 ∣ 6 by decide)).trans hpair
  have h9n : 9 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have h3mem := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := hge 3 h3mem
  omega


-- A prime factor of F_k has the form 1 + j * 2^(k+2).
-- The table covers all such integers up to the first new prime at 974849.
lemma small_factor_table :
    ∀ i : Fin 11, ∀ j : Fin (974848 / 2 ^ (i.val + 9) + 1),
      let k := i.val + 7
      let q := j.val * 2 ^ (i.val + 9) + 1
      2622 ≤ q → q ≤ 974848 → q % 3 = 2 → Nat.fermatNumber k % q = 0 →
        k = 12 ∧ q = 114689 := by
  decide +kernel

lemma small_factor {k q : ℕ} (hk : 7 ≤ k) (hp : q.Prime) (hlo : 2622 ≤ q)
    (hhi : q ≤ 974848) (h3 : q % 3 = 2) (hd : q ∣ Nat.fermatNumber k) :
    k = 12 ∧ q = 114689 := by
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) hp hd
  have hjpos : 1 ≤ j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  have hkhi : k < 18 := by
    by_contra! h
    have hpow : 2 ^ 20 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod := Nat.mul_le_mul hjpos hpow
    norm_num at hprod
    omega
  let i : Fin 11 := ⟨k - 7, by omega⟩
  have hi : i.val + 7 = k := by dsimp [i]; omega
  have hi' : i.val + 9 = k + 2 := by omega
  have hjhi : j < 974848 / 2 ^ (i.val + 9) + 1 := by
    rw [hi']
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    omega
  have h := small_factor_table i ⟨j, hjhi⟩
  dsimp only at h
  rw [hi, hi', ← hj] at h
  exact h hlo hhi h3 (Nat.mod_eq_zero_of_dvd hd)

lemma large_factor_twelve :
    Nat.Prime 26017793 ∧ 26017793 % 3 = 2 ∧ 26017793 ∣ Nat.fermatNumber 12 := by
  exact ⟨by norm_num1, by decide, by decide +kernel⟩

lemma rank_two_min_bound {S : Finset ℕ} {z q : ℕ}
    (hcard : S.card = 2) (hz : z ∈ S) (hq : q ∈ S)
    (hzhi : z < 250100) (hqlo : 974849 ≤ q)
    (hmass : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    z ≤ 12662 := by
  have hne : z ≠ q := by omega
  have hsub : ({z, q} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hz
    · exact hq
  have hpair : ({z, q} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hne])
  rw [← hpair, Finset.prod_pair hne] at hmass
  by_contra! hzlo
  have hz' : (12663 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hq' : (974849 : ℚ) ≤ q := by exact_mod_cast hqlo
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hz'
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hq'
  have hbound : (1 + 5 / (z : ℚ)) * (1 + 5 / (q : ℚ)) ≤
      (1 + 5 / 12663) * (1 + 5 / 974849) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  exact (not_lt_of_ge (hbound.trans (by norm_num : (1 + 5 / 12663 : ℚ) *
    (1 + 5 / 974849) ≤ 2501 / 2500))) hmass


-- Take a = 2^k t with t odd. A prime that is 2 mod 3 divides F_k, and all
-- such primes must occur in S. The only small possibility has k = 12,
-- when F_k also has the larger prime factor 26017793.
theorem large_fermat_prime {n : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hpos : 0 < padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n) :
    ∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat hpos
  obtain ⟨k, t, ht, ha⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hk : 7 ≤ k := by
    by_contra! h
    obtain ⟨u, hu'⟩ := ht
    interval_cases k <;> norm_num at ha <;> omega
  have hseed : Nat.fermatNumber k ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    simpa [Nat.fermatNumber] using ht.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  have hmod : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨j, heq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [heq, Nat.fermatNumber, pow_add, pow_one, mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hd, h3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hmod
  have hm := mem_of_fermat_dvd hu h2 h5 hS hge (by omega : 4 ≤ k) ha ht hp h3 hd
  by_cases hbig : 974849 ≤ p
  · exact ⟨p, hm, hbig, h3, hd.trans hseed⟩
  obtain ⟨rfl, rfl⟩ := small_factor hk hp (hge p hm) (by omega) h3 hd
  obtain ⟨hl, hl3, hld⟩ := large_factor_twelve
  exact ⟨26017793, mem_of_fermat_dvd hu h2 h5 hS hge (by decide : 4 ≤ 12) ha ht hl hl3 hld,
    by decide, hl3, hld.trans hseed⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2

/-! A dyadic prime leaf forced by a kernel consisting of one small minimum and one large prime. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

def First (z q : ℕ) : Prop :=
  q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)

def weight (z u : ℕ) : ℚ :=
  if u=z then 1/9500 else if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

theorem fiber_bound {z u : ℕ} (zlo : 2622≤z) (hu : 3≤u) (h3 : u%3≠0) (Q : Finset ℕ)
    (hQ : ∀q∈Q, ¬First z q ∧ (q+1)%3=2 ∧ ∃k, 1≤k ∧ q+1=2^k*u) :
    ∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+weight z u := by
  by_cases e : u=z
  · subst u
    have shifted (j c : ℕ) (ec : 2^j=c) (clo : 12800≤c*z) (nc : (c*z)%3≠0)
        (skip : ∀ q∈Q, ∀ k, 1≤k → q+1=2^k*z → j<k) :
        (∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1))) ≤ 1+1/9500 := by
      have tail := fiber3 (u:=c*z) ((by decide : 3≤12800).trans clo) nc Q (by
        intro q hq
        obtain ⟨_,res,k,hk,eq⟩ := hQ q hq
        have jk := skip q hq k hk eq
        refine ⟨res,k-j,by omega,?_⟩
        calc q+1=2^((k-j)+j)*z := by rwa [show k-j+j=k by omega]
             _ = 2^(k-j)*(c*z) := by rw [pow_add,ec]; ring)
      refine tail.trans ?_
      have large : (12800:ℚ)≤((c*z:ℕ):ℚ) := by exact_mod_cast clo
      split_ifs
      · apply add_le_add_right
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      · apply add_le_add_right
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
    rw [weight,if_pos rfl]
    by_cases large : 3200≤z
    · apply shifted 2 4 (by decide) (by omega) (by omega)
      intro q hq k hk eq
      have no := (hQ q hq).1
      by_contra! small
      interval_cases k
      · exact no (Or.inl (by simpa using eq))
      · exact no (Or.inr (Or.inl (by simpa using eq)))
    · apply shifted 3 8 (by decide) (by omega) (by omega)
      intro q hq k hk eq
      have no := (hQ q hq).1
      by_contra! small
      interval_cases k
      · exact no (Or.inl (by simpa using eq))
      · exact no (Or.inr (Or.inl (by simpa using eq)))
      · exact no (Or.inr (Or.inr ⟨by omega,by simpa using eq⟩))
  · simpa [weight,e] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

private theorem reciprocal_cap {z r : ℕ} (lo : 2622≤z) (hi : 974849≤r)
    (ne : z≠r) :
    (∏t∈({z,r}:Finset ℕ),((t:ℚ)/(t-1))) ≤ 1+1/(z:ℚ)+1/500000 := by
  rw [prod_pair ne]
  have zl : (2622:ℚ)≤z := by exact_mod_cast lo
  have rl : (974849:ℚ)≤r := by exact_mod_cast hi
  have zpos : 0<(z:ℚ) := by linarith
  have zden : 0<(z:ℚ)-1 := by linarith
  have rden : 0<(r:ℚ)-1 := by linarith
  have ez : (z:ℚ)/(z-1)=1+1/(z:ℚ)+1/(z*(z-1)) := by field_simp; ring
  have er : (r:ℚ)/(r-1)=1+1/((r:ℚ)-1) := by field_simp; ring
  have zcap : (z:ℚ)/(z-1)≤2622/2621 := by rw [div_le_iff₀ zden]; linarith
  have dr : 1/((r:ℚ)-1)≤1/974848 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have dz : 1/((z:ℚ)*(z-1))≤1/(2622*2621) := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact mul_le_mul zl (by linarith) (by norm_num) zpos.le
  have cross := mul_le_mul zcap dr (by positivity) (by norm_num : (0:ℚ)≤2622/2621)
  rw [er,mul_add,mul_one]
  linarith

theorem weighted_mass {z r : ℕ} (zp : z.Prime) (rp : r.Prime) (lo : 2622≤z) (zr : z<r)
    (hi : 974849≤r) (U : Finset ℕ)
    (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀d,d.Prime → d∣u → d∈({z,r}:Finset ℕ)) :
    ∑u∈U,weight z u ≤ 1/9100 := by
  let T := U.erase z
  have only (u : ℕ) (hu : u∈T) : u≠z ∧ u∈U := mem_erase.mp hu
  have hpr : ∀d∈({z,r}:Finset ℕ),d.Prime ∧ 2622≤d := by
    intro d hd
    rcases mem_insert.mp hd with e|e
    · exact e ▸ ⟨zp,lo⟩
    · exact (mem_singleton.mp e) ▸ ⟨rp,lo.trans zr.le⟩
  have low (u : ℕ) (hu : u∈T) : 2622≤u := by
    obtain ⟨nz,one,fac⟩ := smooth u (only u hu).2
    exact (hpr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans
      (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have one : 1∉T := fun h => (smooth 1 (only 1 h).2).2.1 rfl
  have absent : z∉T := by simp [T]
  have recips := smooth_recip ({z,r}:Finset ℕ) (fun d hd => (hpr d hd).1) (insert 1 (insert z T)) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | rest
    · exact ⟨one_ne_zero,fun _ pp h => (pp.not_dvd_one h).elim⟩
    rcases mem_insert.mp rest with rfl | h
    · refine ⟨zp.ne_zero, fun d pp hits => ?_⟩
      exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp zp).mp hits))
    · exact ⟨(smooth u (only u h).2).1,(smooth u (only u h).2).2.2⟩)
  have cap := reciprocal_cap lo hi zr.ne
  rw [sum_insert (by simp [one,show 1≠z by omega]), sum_insert absent] at recips
  norm_num only [Nat.cast_one,div_one] at recips
  have mass : (∑u∈T,1/(u:ℚ)) ≤ 1/500000 := by linarith
  have each : (∑u∈T,weight z u) ≤ ∑u∈T,4/3*(3*(2622:ℚ)/(3*2622-4))*(1/(u:ℚ)) := by
    apply sum_le_sum
    intro u hu
    rw [weight,if_neg (only u hu).1]
    exact xw_le (c:=2622) (by decide) (low u hu)
  rw [←mul_sum] at each
  have both : (∑u∈U,weight z u) ≤ 1/9500+∑u∈T,weight z u := by
    by_cases h : z∈U
    · rw [← Finset.add_sum_erase U (weight z) h]
      simp [weight,T]
    · simp [T,Finset.erase_eq_of_notMem h]
  linarith

end OMA.HigherPair

/-! The Graham path estimate of the registered C11 module, using the 7927-specific
fiber bound. The changed bound applies only to actual prime leaves. -/

namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

private theorem pair_leaf {z : ℕ} (zlo : 2622≤z) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight z u ≤ D)
    (L : Finset ℕ) (avoid : ∀q∈L,¬First z q)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ weight z u := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    unfold weight
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + weight z u)
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound zlo (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨avoid q hqL, (hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => weight z u) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + weight z u) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, weight z u := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem pair_master {z m K K' : ℕ} {N P : Finset ℕ} (zlo : 2622≤z) (avoid : ∀q∈P,¬First z q) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight z u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine pair_leaf zlo (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => avoid q (hLP _ (Finset.mem_filter.mp hq).1)) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end OMA.HigherPair

/-! Excluding two ordinary suppliers changes the Graham predecessor weights at 19 and 991.
The universal master inequality and the other fixed predecessor estimates are those of
the registered C7, C11 and C16 reductions. -/
namespace OMA.HigherPair
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

private theorem floor7927 {p : ℕ} (hp : p.Prime) (hd : 7927∣p+1)
    (hmin : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → 65≤r) : 1014655≤p := by
  obtain ⟨e,m,odd,form⟩ := split_odd hp (by intro eq; subst p; norm_num at hd) (by decide) hd
  have positive : 1≤2^e := Nat.one_le_two_pow
  by_contra! top
  by_cases unit : m=1
  · subst m
    rw [mul_one] at form
    have e6 : e<6 := by
      by_contra! more
      have pow := Nat.pow_le_pow_right (by decide : 0<2) more
      change 64≤2^e at pow
      clear * - form pow top
      omega
    have tab : ∀k∈Finset.range 6,∃d∈({3,5,29,83}:Finset ℕ),
        1<d ∧ d<15854*2^k-1 ∧ d∣15854*2^k-1 := by decide +kernel
    have eq : 15854*2^e-1=p := by clear * - form; omega
    have h:=tab e (Finset.mem_range.mpr e6)
    rw [eq] at h
    obtain ⟨d,_,lo,hi,hit⟩ := h
    rcases (Nat.dvd_prime hp).mp hit with h|h <;> omega
  · obtain ⟨r,k,rp,neq,rfl,hk⟩ := odd_prime_factor odd unit
    have hit : r∣p+1 := ⟨2*7927*2^e*k,by rw [form]; ring⟩
    have amin := hmin r rp neq hit
    have lower : r≤2^e*(r*k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ positive)
    generalize 2^e*(r*k)=j at form lower
    clear * - amin form lower top
    omega

theorem exclude {z m K K' : ℕ} {N P : Finset ℕ} (zlo : 2622≤z) (avoid : ∀q∈P,¬First z q) (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 2622≤z) (geom : ∀z∈N,N.card+3≤z)
    (mass : ∀ U : Finset ℕ, (∀u∈U,u≠0 ∧ u≠1 ∧ ∀d,d.Prime → d∣u → d∈N) →
      ∑u∈U,weight z u ≤ 1/9100)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (donor19 : ∀p∈P,19∣p+1 → 34959≤p)
     : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine pair_master zlo avoid hP hN hK hKr hNb (1/9100) (by norm_num) mass E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := donor19 p hp hd
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      by_cases ep : p=7927
      · subst p
        rw [b991,b7927]
        norm_num
      · have hge := T991c (hP p hp).1 hd
          (S4b 991 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
          (fun r hr r2 hit => if mr : r∈N then (by decide : 991≤2622).trans (large r mr).2
            else hmin r hr r2 mr hit) ep
        rw [b991]
        exact step_ge (t:=126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := floor7927 (hP p hp).1 hd (fun r hr r2 hit =>
        if mr : r∈N then (by decide : 65≤2622).trans (large r mr).2
        else (by decide : 65≤7927).trans (hmin r hr r2 mr hit))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


end OMA.HigherPair

/-! The dyadic leaf occurs in the actual unitary-perfect support. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem unavoidable {n z r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pair : S=({z,r}:Finset ℕ)) (lo : 2622≤z) (zr : z<r) (hi : 974849≤r)
    (geom : ∀p∈S,S.card+3≤p)
    (adm : ∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (hm : 20≤padicValNat 2 n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (known : ∀q∈([3,5,7,19,31,223,991,1783]:List ℕ),q∣n) :
    ∃q∈n.primeFactors,n.factorization q=1 ∧ First z q := by
  have zp := ((hS z).mp (pair ▸ (by simp : z∈({z,r}:Finset ℕ)))).1
  have rp := ((hS r).mp (pair ▸ (by simp : r∈({z,r}:Finset ℕ)))).1
  have big (q : ℕ) (hq : q∈S) : 2622≤q := by
    rw [pair] at hq
    rcases mem_insert.mp hq with eq|eq
    · exact eq ▸ lo
    · exact (mem_singleton.mp eq) ▸ lo.trans zr.le
  have large (q : ℕ) (hq : q∈S) := And.intro ((hS q).mp hq).1 (big q hq)
  have low (q : ℕ) (hq : q∈S) := (by decide : 2100≤2622).trans (big q hq)
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  obtain ⟨K,K',P,pr,pK,_,ratio,E,mem⟩ := setup7 hn hS h2
  have ad (q : ℕ) (hq : q∈S) : q.Prime ∧ 128≤q ∧ S.card+3≤q :=
    ⟨(large q hq).1,(by decide : 128≤2622).trans (big q hq),geom q hq⟩
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q<2100) : q∉S := fun h => (not_le_of_gt hq) (low q h)
  have inside {p : ℕ} (pp : p.Prime) (pd : p∣n) (lt : p<2100) (p2 : p≠2) : p∈P :=
    (mem p).mpr ⟨pp,p2,pd,ns p lt⟩
  obtain ⟨closure,_,uniq,_,_,nosquare,_,_⟩ := facts pr pK E
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q≠2) (t2 : t≠2)
      (ql : q<2100) (tl : t<2100) (tn : t∣n) (edge : q∣t+1) :
      ∀p∈P,q∣p+1 → p=t :=
    fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 5 (by decide)) (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 19 (by decide)) (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 223 (by decide)) (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 991 (by decide)) (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 1783 (by decide)) (by decide)
  have nt : 127∉P := fun h => (by decide : 127∉([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (small 127 (pr _ h).1 ((mem _).mp h).2.2.1 (by decide))
  by_contra absent
  have avoid (q : ℕ) (hq : q∈P) : ¬First z q := by
    intro first
    obtain ⟨qp,q2,div,notS⟩ := (mem q).mp hq
    have pos := qp.factorization_pos_of_dvd hn.2.ne' div
    have no : ¬2≤n.factorization q := fun e =>
      notS ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
    exact absent ⟨q,qp.mem_primeFactors div hn.2.ne',by clear * - pos no; omega,first⟩
  apply exclude lo avoid pr large geom (by rw [pair]; exact weighted_mass zp rp lo zr hi) pK upper E hm t3 t5 t7 t31 t223 nt
  intro p hp hit
  have p1899 : 1899≤p := by
    by_contra! psmall
    have opt := small p (pr _ hp).1 ((mem p).mp hp).2.2.1 psmall
    clear * - opt hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
    rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hit
  apply T19a (pr _ hp).1 hit (nosquare 19 (by decide) (by decide) (ns 19 (by decide)) p hp) _
    ((by decide : 152≤1899).trans p1899) (fun e => (by decide : ¬1899≤607) (e ▸ p1899))
  intro d dp d2 edge
  by_cases lb : 920≤d
  · exact Or.inr (Or.inr lb)
  have ds := Nat.lt_of_not_ge lb
  have dm := closure d dp d2 (ns _ (ds.trans (by decide : 920<2100))) p hp edge
  have opt := small d dp ((mem d).mp dm).2.2.1 (ds.trans (by decide : 920<1899))
  have different (c : ℕ) (lt : c<1899) (eq : p=c) : False :=
    (Nat.not_le_of_gt lt) (eq ▸ p1899)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
  rcases opt with e|e|e|e|e|e|e|e|e
  · exact (d2 e).elim
  · exact (different 5 (by decide) (t3 p hp (e ▸ edge))).elim
  · exact (different 19 (by decide) (t5 p hp (e ▸ edge))).elim
  · exact (different 223 (by decide) (t7 p hp (e ▸ edge))).elim
  · exact Or.inl e
  · exact (different 991 (by decide) (t31 p hp (e ▸ edge))).elim
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (e ▸ (by decide : 920≤991)))
  · exact Or.inr (Or.inr (e ▸ (by decide : 920≤1783)))

end OMA.HigherPair

/-! An actual simple prime of 2-adic successor exponent at most three for every rank-two H3 support.
The large Fermat prime and the earlier size window are due to , PR #69530. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2 (large_fermat_prime rank_two_min_bound)

def Outcome (n z : ℕ) (S : Finset ℕ) : Prop :=
  ∃ r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^padicValNat 2 n+1 ∧
    z≤12662 ∧ ∃q∈n.primeFactors, n.factorization q=1 ∧ First z q ∧
      (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧ (z%3=2 → q+1=4*z)

theorem registered_pair {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mz : z∈S)
    (lo : 2622≤z) (up : z<250100) (minz : ∀p∈S,z≤p) (paircard : S.card=2)
    (geo : ∀p∈S,128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097)
    (thick : 2501/2500<(∏p∈S,(1+5/(p:ℚ)))) (h128 : 128∣padicValNat 2 n)
    (allN : ∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^(padicValNat 2 n)+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p))
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (known : ∀q∈([3,5,7,19,31,223,991,1783]:List ℕ),q∣n) : Outcome n z S := by
  have pos : 0<padicValNat 2 n := by
    by_contra! no
    have az : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero no
    obtain ⟨p,hp,hit,_⟩ := (allN S Subset.rfl (fun p hp => ⟨((hs p).mp hp).1,geo p hp⟩) adm).1
    rw [az] at hit
    have p2 : p≤2 := Nat.le_of_dvd (by decide : 0<2) hit
    have gp := (geo p hp).1
    clear * - gp p2
    omega
  have hm : 20≤padicValNat 2 n := (by decide : 20≤128).trans (Nat.le_of_dvd pos h128)
  obtain ⟨r,mr,large,rclass,root⟩ := large_fermat_prime hn (known 5 (by decide)) hs
    (fun p hp => lo.trans (minz p hp)) pos h128
  have zr : z<r := up.trans_le ((by decide : 250100≤974849).trans large)
  have eq : ({z,r}:Finset ℕ)=S := Finset.eq_of_subset_of_card_le
    (by intro p hp; rcases mem_insert.mp hp with e|e
        · exact e ▸ mz
        · exact (mem_singleton.mp e) ▸ mr) (by simp [zr.ne,paircard])
  have bound := rank_two_min_bound paircard mz mr up large thick
  obtain ⟨q,hq,one,first⟩ := unavoidable hn hs eq.symm lo zr large
    (fun p hp => (geo p hp).2) adm hm small known
  refine ⟨r,mr,eq.symm,large,rclass,root,bound,q,hq,one,first,?_⟩
  have qp := Nat.prime_of_mem_primeFactors hq
  have q3 : q≠3 := by
    rcases first with h|h|⟨_,h⟩ <;> clear * - z h lo <;> omega
  have non : ¬3∣q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp h).symm
  rcases first with h|h|⟨cut,h⟩
  · refine ⟨fun _ => Or.inl h,fun hc => False.elim (non ?_)⟩
    clear * - h hc
    omega
  · refine ⟨fun hc => False.elim (non ?_),fun _ => h⟩
    clear * - h hc
    omega
  · refine ⟨fun _ => Or.inr ⟨cut,h⟩,fun hc => False.elim (non ?_)⟩
    clear * - h hc
    omega

end OMA.HigherPair

/-! Physical rules for checking finite divisibility paths in a rank-two support. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (block_dvd unique_supply binary_phase)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

def shell (z b : ℕ) := (z^(2^b)+1)/2

def Regular (z p : ℕ) : Prop :=
  p≠2 ∧ p≠z ∧ (p<974849 ∨ p%3≠2 ∨ ¬256∣p-1)
instance (z p : ℕ) : Decidable (Regular z p) := by unfold Regular; infer_instance

def fixed : List (ℕ×ℕ) := [(3,5),(5,19),(7,223),(31,991),(223,1783)]
def smallPrimes : List ℕ := [2,3,5,7,19,31,223,991,1783]

structure Ledger (n z b : ℕ) : Prop where
  root : shell z b ∣ n
  above : ∀p∈(shell z b).primeFactors,z<p
  small : ∀p,p.Prime → p∣n → p<1899 → p∈smallPrimes
  next : ∀ p c,p.Prime → p∣n → Regular z p → c.Prime → c≠2 → c∣p+1 → c∣n
  used : ∀ p c s,p.Prime → p∣n → Regular z p → c.Prime → s.Prime → (c,s)∈fixed →
    p≠s → c∣p+1 → False
  sq : ∀ p c,p.Prime → p∣n → Regular z p → c.Prime → c≠2 → c<1899 → c^2∣p+1 → False

theorem ledger {n z r b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pair : S=({z,r}:Finset ℕ)) (lo : 2622≤z) (hi : 974849≤r)
    (three : r%3=2) (phase : 256∣r-1)
    (small : ∀p,p.Prime → p∣n → p<1899 → p∈smallPrimes)
    (known : ∀p∈([3,5,7,19,31,223,991,1783]:List ℕ),p∣n)
    (md : shell z b∣n) (ab : ∀p∈(shell z b).primeFactors,z<p) : Ledger n z b := by
  have alone (p : ℕ) (pp : p.Prime) (div : p∣n) (reg : Regular z p) : n.factorization p=1 := by
    have neq : p≠r := by
      rintro rfl
      rcases reg.2.2 with h|h|h
      · exact (Nat.not_le_of_gt h) hi
      · exact h three
      · exact h phase
    have noMem : p∉S := by
      rw [pair]
      simp [reg.2.1,neq]
    have p2 (h : p^2∣n) : p=2 := by
      by_contra no
      exact noMem ((hs p).mpr ⟨pp,no,h⟩)
    have sq : ¬2≤n.factorization p := fun h => reg.1 (p2 ((pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h))
    have pos := pp.factorization_pos_of_dvd hn.2.ne' div
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge sq)) pos
  have little (p : ℕ) (pp : p.Prime) (odd : p≠2) (pd : p∣n) (lt : p<1899) :
      n.factorization p=1 := alone p pp pd ⟨odd,by clear * - lo lt; omega, Or.inl (lt.trans (by decide))⟩
  have block (p : ℕ) (pp : p.Prime) (pd : p∣n) (reg : Regular z p) : p+1∣2*n := by
    have dv := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q)
      (pp.mem_primeFactors pd hn.2.ne')
    rw [prod_eq_two_mul hn,alone p pp pd reg,pow_one,Nat.add_comm] at dv
    exact dv
  refine ⟨md,ab,small,?_,?_,?_⟩
  · intro p c pp pd reg cp c2 hit
    exact ((Nat.coprime_primes cp Nat.prime_two).mpr c2).dvd_of_dvd_mul_left (hit.trans (block p pp pd reg))
  · intro p c s pp pd reg cp sp row diff hit
    have verify : ∀e∈fixed, e.1≠2 ∧ e.2≠2 ∧ e.1<1899 ∧ e.2<1899 ∧
        e.1∣e.2+1 ∧ e.1∈([3,5,7,19,31,223,991,1783]:List ℕ) ∧
        e.2∈([3,5,7,19,31,223,991,1783]:List ℕ) := by decide +kernel
    obtain ⟨c2,s2,cl,sl,edge,cn,sn⟩ := verify (c,s) row
    have cdiv := known c cn
    have sdiv := known s sn
    have oneS := little s sp s2 sdiv sl
    have oneC := little c cp c2 cdiv cl
    have oneP := alone p pp pd reg
    exact unique_supply hn cp c2 oneC (sp.mem_primeFactors sdiv hn.2.ne') (pp.mem_primeFactors pd hn.2.ne')
      diff (by rwa [oneS,pow_one]) (by rwa [oneP,pow_one])
  · intro p c pp pd reg cp c2 cl hit
    have both := ((Nat.coprime_primes cp Nat.prime_two).mpr c2).pow_left 2
    have cm := (hs c).mpr ⟨cp,c2,both.dvd_of_dvd_mul_left (hit.trans (block p pp pd reg))⟩
    rw [pair] at cm
    rcases mem_insert.mp cm with e|e
    · clear * - cl lo e; omega
    · have eq := mem_singleton.mp e
      clear * - cl hi eq; omega

theorem Ledger.low {n z b d : ℕ} (h : Ledger n z b) (big : 1<d := by decide) (le : d≤z := by decide)
    (hit : d∣shell z b := by decide +kernel) (nz : shell z b≠0 := by decide +kernel) : False := by
  have dp := Nat.minFac_prime (Nat.ne_of_gt big)
  have mem := dp.mem_primeFactors ((Nat.minFac_dvd d).trans hit) nz
  exact (Nat.not_le_of_gt (h.above _ mem)) ((Nat.minFac_le (by omega)).trans le)

end OMA.HigherPair

/-! Kernel-checked arithmetic certificates for the explicit successor paths. -/
namespace OMA.HigherPair
namespace Pratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify {n : ℕ} (g bits : ℕ) (fs : List ℕ) (primes : ∀ p ∈ fs, Nat.Prime p := by decide +kernel)
    (hn : 1<n := by decide) (power : n-1 < 2^bits := by decide +kernel) (decomp : fs.prod = n-1 := by decide +kernel)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true := by decide +kernel) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end Pratt
end OMA.HigherPair

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p2 : Nat.Prime 2 := by norm_num

theorem p3 : Nat.Prime 3 := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem p11 : Nat.Prime 11 := by norm_num

theorem p13 : Nat.Prime 13 := by norm_num

theorem p17 : Nat.Prime 17 := by norm_num

theorem p19 : Nat.Prime 19 := by norm_num

theorem p23 : Nat.Prime 23 := by norm_num

theorem p29 : Nat.Prime 29 := by norm_num

theorem p31 : Nat.Prime 31 := by norm_num

theorem p37 : Nat.Prime 37 := by norm_num

theorem p41 : Nat.Prime 41 := by norm_num

theorem p43 : Nat.Prime 43 := by norm_num

theorem p47 : Nat.Prime 47 := by norm_num

theorem p53 : Nat.Prime 53 := by norm_num

theorem p59 : Nat.Prime 59 := by norm_num

theorem p61 : Nat.Prime 61 := by norm_num

theorem p67 : Nat.Prime 67 := by norm_num

theorem p71 : Nat.Prime 71 := by norm_num

theorem p73 : Nat.Prime 73 := by norm_num

theorem p79 : Nat.Prime 79 := by norm_num

theorem p83 : Nat.Prime 83 := by norm_num

theorem p89 : Nat.Prime 89 := by norm_num

theorem p97 : Nat.Prime 97 := by norm_num

theorem p101 : Nat.Prime 101 := by norm_num

theorem p103 : Nat.Prime 103 := by norm_num

theorem p107 : Nat.Prime 107 := by norm_num

theorem p109 : Nat.Prime 109 := by norm_num

theorem p113 : Nat.Prime 113 := by norm_num

theorem p127 : Nat.Prime 127 := by norm_num

theorem p131 : Nat.Prime 131 := by norm_num

theorem p137 : Nat.Prime 137 := by norm_num

theorem p139 : Nat.Prime 139 := by norm_num

theorem p149 : Nat.Prime 149 := by norm_num

theorem p151 : Nat.Prime 151 := by norm_num

theorem p157 : Nat.Prime 157 := by norm_num

theorem p167 : Nat.Prime 167 := by norm_num

theorem p173 : Nat.Prime 173 := by norm_num

theorem p179 : Nat.Prime 179 := by norm_num

theorem p181 : Nat.Prime 181 := by norm_num

theorem p191 : Nat.Prime 191 := by norm_num

theorem p193 : Nat.Prime 193 := by norm_num

theorem p197 : Nat.Prime 197 := by norm_num

theorem p211 : Nat.Prime 211 := by norm_num

theorem p223 : Nat.Prime 223 := by norm_num

theorem p227 : Nat.Prime 227 := by norm_num

theorem p229 : Nat.Prime 229 := by norm_num

theorem p233 : Nat.Prime 233 := by norm_num

theorem p239 : Nat.Prime 239 := by norm_num

theorem p241 : Nat.Prime 241 := by norm_num

theorem p263 : Nat.Prime 263 := by norm_num

theorem p271 : Nat.Prime 271 := by norm_num

theorem p277 : Nat.Prime 277 := by norm_num

theorem p281 : Nat.Prime 281 := by norm_num

theorem p283 : Nat.Prime 283 := by norm_num

theorem p293 : Nat.Prime 293 := by norm_num

theorem p307 : Nat.Prime 307 := by norm_num

theorem p311 : Nat.Prime 311 := by norm_num

theorem p313 : Nat.Prime 313 := by norm_num

theorem p317 : Nat.Prime 317 := by norm_num

theorem p331 : Nat.Prime 331 := by norm_num

theorem p337 : Nat.Prime 337 := by norm_num

theorem p347 : Nat.Prime 347 := by norm_num

theorem p349 : Nat.Prime 349 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p353 : Nat.Prime 353 := by norm_num

theorem p359 : Nat.Prime 359 := by norm_num

theorem p367 : Nat.Prime 367 := by norm_num

theorem p379 : Nat.Prime 379 := by norm_num

theorem p389 : Nat.Prime 389 := by norm_num

theorem p397 : Nat.Prime 397 := by norm_num

theorem p401 : Nat.Prime 401 := by norm_num

theorem p409 : Nat.Prime 409 := by norm_num

theorem p421 : Nat.Prime 421 := by norm_num

theorem p433 : Nat.Prime 433 := by norm_num

theorem p439 : Nat.Prime 439 := by norm_num

theorem p443 : Nat.Prime 443 := by norm_num

theorem p449 : Nat.Prime 449 := by norm_num

theorem p457 : Nat.Prime 457 := by norm_num

theorem p467 : Nat.Prime 467 := by norm_num

theorem p479 : Nat.Prime 479 := by norm_num

theorem p491 : Nat.Prime 491 := by norm_num

theorem p509 : Nat.Prime 509 := by norm_num

theorem p521 : Nat.Prime 521 := by norm_num

theorem p523 : Nat.Prime 523 := by norm_num

theorem p547 : Nat.Prime 547 := by norm_num

theorem p557 : Nat.Prime 557 := by norm_num

theorem p563 : Nat.Prime 563 := by norm_num

theorem p569 : Nat.Prime 569 := by norm_num

theorem p571 : Nat.Prime 571 := by norm_num

theorem p577 : Nat.Prime 577 := by norm_num

theorem p587 : Nat.Prime 587 := by norm_num

theorem p601 : Nat.Prime 601 := by norm_num

theorem p613 : Nat.Prime 613 := by norm_num

theorem p619 : Nat.Prime 619 := by norm_num

theorem p631 : Nat.Prime 631 := by norm_num

theorem p641 : Nat.Prime 641 := by norm_num

theorem p653 : Nat.Prime 653 := by norm_num

theorem p659 : Nat.Prime 659 := by norm_num

theorem p661 : Nat.Prime 661 := by norm_num

theorem p673 : Nat.Prime 673 := by norm_num

theorem p677 : Nat.Prime 677 := by norm_num

theorem p691 : Nat.Prime 691 := by norm_num

theorem p701 : Nat.Prime 701 := by norm_num

theorem p709 : Nat.Prime 709 := by norm_num

theorem p719 : Nat.Prime 719 := by norm_num

theorem p727 : Nat.Prime 727 := by norm_num

theorem p733 : Nat.Prime 733 := by norm_num

theorem p739 : Nat.Prime 739 := by norm_num

theorem p743 : Nat.Prime 743 := by norm_num

theorem p761 : Nat.Prime 761 := by norm_num

theorem p773 : Nat.Prime 773 := by norm_num

theorem p787 : Nat.Prime 787 := by norm_num

theorem p797 : Nat.Prime 797 := by norm_num

theorem p809 : Nat.Prime 809 := by norm_num

theorem p821 : Nat.Prime 821 := by norm_num

theorem p863 : Nat.Prime 863 := by norm_num

theorem p883 : Nat.Prime 883 := by norm_num

theorem p929 : Nat.Prime 929 := by norm_num

theorem p937 : Nat.Prime 937 := by norm_num

theorem p941 : Nat.Prime 941 := by norm_num

theorem p967 : Nat.Prime 967 := by norm_num

theorem p977 : Nat.Prime 977 := by norm_num

theorem p991 : Nat.Prime 991 := by norm_num

theorem p1013 : Nat.Prime 1013 := by norm_num

theorem p1021 : Nat.Prime 1021 := by norm_num

theorem p1039 : Nat.Prime 1039 := by norm_num

theorem p1049 : Nat.Prime 1049 := by norm_num

theorem p1063 : Nat.Prime 1063 := by norm_num

theorem p1117 : Nat.Prime 1117 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p1129 : Nat.Prime 1129 := by norm_num

theorem p1151 : Nat.Prime 1151 := by norm_num

theorem p1153 : Nat.Prime 1153 := by norm_num

theorem p1163 : Nat.Prime 1163 := by norm_num

theorem p1213 : Nat.Prime 1213 := by norm_num

theorem p1223 : Nat.Prime 1223 := by norm_num

theorem p1231 : Nat.Prime 1231 := by norm_num

theorem p1249 : Nat.Prime 1249 := by norm_num

theorem p1291 : Nat.Prime 1291 := by norm_num

theorem p1367 : Nat.Prime 1367 := by norm_num

theorem p1423 : Nat.Prime 1423 := by norm_num

theorem p1439 : Nat.Prime 1439 := by norm_num

theorem p1471 : Nat.Prime 1471 := by norm_num

theorem p1511 : Nat.Prime 1511 :=
  Pratt.certify 11 11 [2,5,151]

theorem p1553 : Nat.Prime 1553 :=
  Pratt.certify 3 11 [2,2,2,2,97]

theorem p1559 : Nat.Prime 1559 :=
  Pratt.certify 19 11 [2,19,41]

theorem p1609 : Nat.Prime 1609 :=
  Pratt.certify 7 11 [2,2,2,3,67]

theorem p1613 : Nat.Prime 1613 :=
  Pratt.certify 3 11 [2,2,13,31]

theorem p1621 : Nat.Prime 1621 :=
  Pratt.certify 2 11 [2,2,3,3,3,3,5]

theorem p1657 : Nat.Prime 1657 :=
  Pratt.certify 11 11 [2,2,2,3,3,23]

theorem p1667 : Nat.Prime 1667 :=
  Pratt.certify 2 11 [2,7,7,17]

theorem p1697 : Nat.Prime 1697 :=
  Pratt.certify 3 11 [2,2,2,2,2,53]

theorem p1759 : Nat.Prime 1759 :=
  Pratt.certify 6 11 [2,3,293]

theorem p1801 : Nat.Prime 1801 :=
  Pratt.certify 11 11 [2,2,2,3,3,5,5]

theorem p1933 : Nat.Prime 1933 :=
  Pratt.certify 5 11 [2,2,3,7,23]

theorem p2017 : Nat.Prime 2017 :=
  Pratt.certify 5 11 [2,2,2,2,2,3,3,7]

theorem p2069 : Nat.Prime 2069 :=
  Pratt.certify 2 12 [2,2,11,47]

theorem p2087 : Nat.Prime 2087 :=
  Pratt.certify 5 12 [2,7,149]

theorem p2089 : Nat.Prime 2089 :=
  Pratt.certify 7 12 [2,2,2,3,3,29]

theorem p2131 : Nat.Prime 2131 :=
  Pratt.certify 2 12 [2,3,5,71]

theorem p2179 : Nat.Prime 2179 :=
  Pratt.certify 7 12 [2,3,3,11,11]

theorem p2213 : Nat.Prime 2213 :=
  Pratt.certify 2 12 [2,2,7,79]

theorem p2267 : Nat.Prime 2267 :=
  Pratt.certify 2 12 [2,11,103]

theorem p2269 : Nat.Prime 2269 :=
  Pratt.certify 2 12 [2,2,3,3,3,3,7]

theorem p2293 : Nat.Prime 2293 :=
  Pratt.certify 2 12 [2,2,3,191]

theorem p2357 : Nat.Prime 2357 :=
  Pratt.certify 2 12 [2,2,19,31]

theorem p2377 : Nat.Prime 2377 :=
  Pratt.certify 5 12 [2,2,2,3,3,3,11]

theorem p2393 : Nat.Prime 2393 :=
  Pratt.certify 3 12 [2,2,2,13,23]

theorem p2467 : Nat.Prime 2467 :=
  Pratt.certify 2 12 [2,3,3,137]

theorem p2477 : Nat.Prime 2477 :=
  Pratt.certify 2 12 [2,2,619]

theorem p2617 : Nat.Prime 2617 :=
  Pratt.certify 5 12 [2,2,2,3,109]

theorem p2647 : Nat.Prime 2647 :=
  Pratt.certify 3 12 [2,3,3,3,7,7]

theorem p2657 : Nat.Prime 2657 :=
  Pratt.certify 3 12 [2,2,2,2,2,83]

theorem p2683 : Nat.Prime 2683 :=
  Pratt.certify 2 12 [2,3,3,149]

theorem p2687 : Nat.Prime 2687 :=
  Pratt.certify 5 12 [2,17,79]

theorem p2729 : Nat.Prime 2729 :=
  Pratt.certify 3 12 [2,2,2,11,31]

theorem p2789 : Nat.Prime 2789 :=
  Pratt.certify 2 12 [2,2,17,41]

theorem p2879 : Nat.Prime 2879 :=
  Pratt.certify 7 12 [2,1439]

theorem p2927 : Nat.Prime 2927 :=
  Pratt.certify 5 12 [2,7,11,19]

theorem p3037 : Nat.Prime 3037 :=
  Pratt.certify 2 12 [2,2,3,11,23]

theorem p3169 : Nat.Prime 3169 :=
  Pratt.certify 7 12 [2,2,2,2,2,3,3,11]

theorem p3209 : Nat.Prime 3209 :=
  Pratt.certify 3 12 [2,2,2,401]

theorem p3217 : Nat.Prime 3217 :=
  Pratt.certify 5 12 [2,2,2,2,3,67]

theorem p3491 : Nat.Prime 3491 :=
  Pratt.certify 2 12 [2,5,349]

theorem p3517 : Nat.Prime 3517 :=
  Pratt.certify 2 12 [2,2,3,293]

theorem p3607 : Nat.Prime 3607 :=
  Pratt.certify 5 12 [2,3,601]

theorem p3691 : Nat.Prime 3691 :=
  Pratt.certify 2 12 [2,3,3,5,41]

theorem p3719 : Nat.Prime 3719 :=
  Pratt.certify 7 12 [2,11,13,13]

theorem p3793 : Nat.Prime 3793 :=
  Pratt.certify 5 12 [2,2,2,2,3,79]

theorem p3847 : Nat.Prime 3847 :=
  Pratt.certify 5 12 [2,3,641]

theorem p3907 : Nat.Prime 3907 :=
  Pratt.certify 2 12 [2,3,3,7,31]

theorem p4057 : Nat.Prime 4057 :=
  Pratt.certify 5 12 [2,2,2,3,13,13]

theorem p4201 : Nat.Prime 4201 :=
  Pratt.certify 11 13 [2,2,2,3,5,5,7]

theorem p4231 : Nat.Prime 4231 :=
  Pratt.certify 3 13 [2,3,3,5,47]

theorem p4253 : Nat.Prime 4253 :=
  Pratt.certify 2 13 [2,2,1063]

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p4273 : Nat.Prime 4273 :=
  Pratt.certify 5 13 [2,2,2,2,3,89]

theorem p4289 : Nat.Prime 4289 :=
  Pratt.certify 3 13 [2,2,2,2,2,2,67]

theorem p4339 : Nat.Prime 4339 :=
  Pratt.certify 10 13 [2,3,3,241]

theorem p4513 : Nat.Prime 4513 :=
  Pratt.certify 7 13 [2,2,2,2,2,3,47]

theorem p4663 : Nat.Prime 4663 :=
  Pratt.certify 3 13 [2,3,3,7,37]

theorem p4673 : Nat.Prime 4673 :=
  Pratt.certify 3 13 [2,2,2,2,2,2,73]

theorem p4723 : Nat.Prime 4723 :=
  Pratt.certify 2 13 [2,3,787]

theorem p4787 : Nat.Prime 4787 :=
  Pratt.certify 2 13 [2,2393]

theorem p4831 : Nat.Prime 4831 :=
  Pratt.certify 3 13 [2,3,5,7,23]

theorem p4861 : Nat.Prime 4861 :=
  Pratt.certify 11 13 [2,2,3,3,3,3,3,5]

theorem p4903 : Nat.Prime 4903 :=
  Pratt.certify 3 13 [2,3,19,43]

theorem p4933 : Nat.Prime 4933 :=
  Pratt.certify 2 13 [2,2,3,3,137]

theorem p4993 : Nat.Prime 4993 :=
  Pratt.certify 5 13 [2,2,2,2,2,2,2,3,13]

theorem p5077 : Nat.Prime 5077 :=
  Pratt.certify 2 13 [2,2,3,3,3,47]

theorem p5081 : Nat.Prime 5081 :=
  Pratt.certify 3 13 [2,2,2,5,127]

theorem p5113 : Nat.Prime 5113 :=
  Pratt.certify 19 13 [2,2,2,3,3,71]

theorem p5209 : Nat.Prime 5209 :=
  Pratt.certify 17 13 [2,2,2,3,7,31]

theorem p5231 : Nat.Prime 5231 :=
  Pratt.certify 7 13 [2,5,523]

theorem p5233 : Nat.Prime 5233 :=
  Pratt.certify 10 13 [2,2,2,2,3,109]

theorem p5471 : Nat.Prime 5471 :=
  Pratt.certify 7 13 [2,5,547]

theorem p5741 : Nat.Prime 5741 :=
  Pratt.certify 2 13 [2,2,5,7,41]

theorem p5857 : Nat.Prime 5857 :=
  Pratt.certify 7 13 [2,2,2,2,2,3,61]

theorem p6323 : Nat.Prime 6323 :=
  Pratt.certify 2 13 [2,29,109]

theorem p6763 : Nat.Prime 6763 :=
  Pratt.certify 2 13 [2,3,7,7,23]

theorem p6869 : Nat.Prime 6869 :=
  Pratt.certify 2 13 [2,2,17,101]

theorem p7573 : Nat.Prime 7573 :=
  Pratt.certify 2 13 [2,2,3,631]

theorem p7789 : Nat.Prime 7789 :=
  Pratt.certify 2 13 [2,2,3,11,59]

theorem p7937 : Nat.Prime 7937 :=
  Pratt.certify 3 13 [2,2,2,2,2,2,2,2,31]

theorem p8101 : Nat.Prime 8101 :=
  Pratt.certify 6 13 [2,2,3,3,3,3,5,5]

theorem p8737 : Nat.Prime 8737 :=
  Pratt.certify 5 14 [2,2,2,2,2,3,7,13]

theorem p8837 : Nat.Prime 8837 :=
  Pratt.certify 2 14 [2,2,47,47]

theorem p8893 : Nat.Prime 8893 :=
  Pratt.certify 5 14 [2,2,3,3,13,19]

theorem p9281 : Nat.Prime 9281 :=
  Pratt.certify 3 14 [2,2,2,2,2,2,5,29]

theorem p9437 : Nat.Prime 9437 :=
  Pratt.certify 2 14 [2,2,7,337]

theorem p9479 : Nat.Prime 9479 :=
  Pratt.certify 7 14 [2,7,677]

theorem p9631 : Nat.Prime 9631 :=
  Pratt.certify 3 14 [2,3,3,5,107]

theorem p10009 : Nat.Prime 10009 :=
  Pratt.certify 11 14 [2,2,2,3,3,139]

theorem p10529 : Nat.Prime 10529 :=
  Pratt.certify 3 14 [2,2,2,2,2,7,47]

theorem p10739 : Nat.Prime 10739 :=
  Pratt.certify 6 14 [2,7,13,59]

theorem p11369 : Nat.Prime 11369 :=
  Pratt.certify 3 14 [2,2,2,7,7,29]

theorem p11617 : Nat.Prime 11617 :=
  Pratt.certify 10 14 [2,2,2,2,2,3,11,11]

theorem p11909 : Nat.Prime 11909 :=
  Pratt.certify 2 14 [2,2,13,229]

theorem p12473 : Nat.Prime 12473 :=
  Pratt.certify 3 14 [2,2,2,1559]

theorem p12491 : Nat.Prime 12491 :=
  Pratt.certify 2 14 [2,5,1249]

theorem p12841 : Nat.Prime 12841 :=
  Pratt.certify 21 14 [2,2,2,3,5,107]

theorem p13009 : Nat.Prime 13009 :=
  Pratt.certify 7 14 [2,2,2,2,3,271]

theorem p13049 : Nat.Prime 13049 :=
  Pratt.certify 3 14 [2,2,2,7,233]

theorem p13337 : Nat.Prime 13337 :=
  Pratt.certify 3 14 [2,2,2,1667]

theorem p14249 : Nat.Prime 14249 :=
  Pratt.certify 3 14 [2,2,2,13,137]

theorem p14561 : Nat.Prime 14561 :=
  Pratt.certify 6 14 [2,2,2,2,2,5,7,13]

theorem p14639 : Nat.Prime 14639 :=
  Pratt.certify 11 14 [2,13,563]

theorem p14897 : Nat.Prime 14897 :=
  Pratt.certify 3 14 [2,2,2,2,7,7,19]

theorem p15137 : Nat.Prime 15137 :=
  Pratt.certify 3 14 [2,2,2,2,2,11,43]

theorem p17681 : Nat.Prime 17681 :=
  Pratt.certify 3 15 [2,2,2,2,5,13,17]

theorem p17761 : Nat.Prime 17761 :=
  Pratt.certify 19 15 [2,2,2,2,2,3,5,37]

theorem p18289 : Nat.Prime 18289 :=
  Pratt.certify 13 15 [2,2,2,2,3,3,127]

theorem p18401 : Nat.Prime 18401 :=
  Pratt.certify 3 15 [2,2,2,2,2,5,5,23]

theorem p18433 : Nat.Prime 18433 :=
  Pratt.certify 5 15 [2,2,2,2,2,2,2,2,2,2,2,3,3]

theorem p19553 : Nat.Prime 19553 :=
  Pratt.certify 3 15 [2,2,2,2,2,13,47]

theorem p19697 : Nat.Prime 19697 :=
  Pratt.certify 3 15 [2,2,2,2,1231]

theorem p20719 : Nat.Prime 20719 :=
  Pratt.certify 3 15 [2,3,3,1151]

theorem p21059 : Nat.Prime 21059 :=
  Pratt.certify 2 15 [2,10529] (pq p10529)

theorem p21379 : Nat.Prime 21379 :=
  Pratt.certify 2 15 [2,3,7,509]

theorem p22147 : Nat.Prime 22147 :=
  Pratt.certify 5 15 [2,3,3691] (pq p3691)

theorem p22369 : Nat.Prime 22369 :=
  Pratt.certify 11 15 [2,2,2,2,2,3,233]

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p23041 : Nat.Prime 23041 :=
  Pratt.certify 11 15 [2,2,2,2,2,2,2,2,2,3,3,5]

theorem p23371 : Nat.Prime 23371 :=
  Pratt.certify 2 15 [2,3,5,19,41]

theorem p23417 : Nat.Prime 23417 :=
  Pratt.certify 3 15 [2,2,2,2927] (pq p2927)

theorem p23833 : Nat.Prime 23833 :=
  Pratt.certify 5 15 [2,2,2,3,3,331]

theorem p25639 : Nat.Prime 25639 :=
  Pratt.certify 3 15 [2,3,4273] (pq p4273)

theorem p25673 : Nat.Prime 25673 :=
  Pratt.certify 3 15 [2,2,2,3209] (pq p3209)

theorem p26449 : Nat.Prime 26449 :=
  Pratt.certify 7 15 [2,2,2,2,3,19,29]

theorem p26641 : Nat.Prime 26641 :=
  Pratt.certify 7 15 [2,2,2,2,3,3,5,37]

theorem p26669 : Nat.Prime 26669 :=
  Pratt.certify 2 15 [2,2,59,113]

theorem p26993 : Nat.Prime 26993 :=
  Pratt.certify 3 15 [2,2,2,2,7,241]

theorem p27061 : Nat.Prime 27061 :=
  Pratt.certify 2 15 [2,2,3,5,11,41]

theorem p29363 : Nat.Prime 29363 :=
  Pratt.certify 2 15 [2,53,277]

theorem p30313 : Nat.Prime 30313 :=
  Pratt.certify 5 15 [2,2,2,3,3,421]

theorem p32363 : Nat.Prime 32363 :=
  Pratt.certify 2 15 [2,11,1471]

theorem p32999 : Nat.Prime 32999 :=
  Pratt.certify 7 16 [2,7,2357]

theorem p33013 : Nat.Prime 33013 :=
  Pratt.certify 5 16 [2,2,3,3,7,131]

theorem p33349 : Nat.Prime 33349 :=
  Pratt.certify 2 16 [2,2,3,7,397]

theorem p34033 : Nat.Prime 34033 :=
  Pratt.certify 7 16 [2,2,2,2,3,709]

theorem p35521 : Nat.Prime 35521 :=
  Pratt.certify 7 16 [2,2,2,2,2,2,3,5,37]

theorem p36809 : Nat.Prime 36809 :=
  Pratt.certify 3 16 [2,2,2,43,107]

theorem p39233 : Nat.Prime 39233 :=
  Pratt.certify 3 16 [2,2,2,2,2,2,613]

theorem p39733 : Nat.Prime 39733 :=
  Pratt.certify 2 16 [2,2,3,7,11,43]

theorem p40961 : Nat.Prime 40961 :=
  Pratt.certify 3 16 [2,2,2,2,2,2,2,2,2,2,2,2,2,5]

theorem p42373 : Nat.Prime 42373 :=
  Pratt.certify 5 16 [2,2,3,3,11,107]

theorem p42409 : Nat.Prime 42409 :=
  Pratt.certify 14 16 [2,2,2,3,3,19,31]

theorem p42929 : Nat.Prime 42929 :=
  Pratt.certify 3 16 [2,2,2,2,2683]

theorem p49369 : Nat.Prime 49369 :=
  Pratt.certify 13 16 [2,2,2,3,11,11,17]

theorem p51521 : Nat.Prime 51521 :=
  Pratt.certify 3 16 [2,2,2,2,2,2,5,7,23]

theorem p52289 : Nat.Prime 52289 :=
  Pratt.certify 3 16 [2,2,2,2,2,2,19,43]

theorem p52721 : Nat.Prime 52721 :=
  Pratt.certify 3 16 [2,2,2,2,5,659]

theorem p54521 : Nat.Prime 54521 :=
  Pratt.certify 3 16 [2,2,2,5,29,47]

theorem p57787 : Nat.Prime 57787 :=
  Pratt.certify 2 16 [2,3,9631] (pq p9631)

theorem p58073 : Nat.Prime 58073 :=
  Pratt.certify 5 16 [2,2,2,7,17,61]

theorem p60661 : Nat.Prime 60661 :=
  Pratt.certify 2 16 [2,2,3,3,5,337]

theorem p60689 : Nat.Prime 60689 :=
  Pratt.certify 3 16 [2,2,2,2,3793] (pq p3793)

theorem p61151 : Nat.Prime 61151 :=
  Pratt.certify 31 16 [2,5,5,1223]

theorem p61553 : Nat.Prime 61553 :=
  Pratt.certify 3 16 [2,2,2,2,3847] (pq p3847)

theorem p62213 : Nat.Prime 62213 :=
  Pratt.certify 2 16 [2,2,103,151]

theorem p62761 : Nat.Prime 62761 :=
  Pratt.certify 7 16 [2,2,2,3,5,523]

theorem p66697 : Nat.Prime 66697 :=
  Pratt.certify 5 17 [2,2,2,3,7,397]

theorem p68473 : Nat.Prime 68473 :=
  Pratt.certify 10 17 [2,2,2,3,3,3,317]

theorem p72313 : Nat.Prime 72313 :=
  Pratt.certify 5 17 [2,2,2,3,23,131]

theorem p74941 : Nat.Prime 74941 :=
  Pratt.certify 6 17 [2,2,3,5,1249]

theorem p75833 : Nat.Prime 75833 :=
  Pratt.certify 3 17 [2,2,2,9479] (pq p9479)

theorem p76081 : Nat.Prime 76081 :=
  Pratt.certify 7 17 [2,2,2,2,3,5,317]

theorem p78467 : Nat.Prime 78467 :=
  Pratt.certify 2 17 [2,39233] (pq p39233)

theorem p91153 : Nat.Prime 91153 :=
  Pratt.certify 7 17 [2,2,2,2,3,3,3,211]

theorem p98737 : Nat.Prime 98737 :=
  Pratt.certify 5 17 [2,2,2,2,3,11,11,17]

theorem p98897 : Nat.Prime 98897 :=
  Pratt.certify 3 17 [2,2,2,2,7,883]

theorem p106129 : Nat.Prime 106129 :=
  Pratt.certify 23 17 [2,2,2,2,3,3,11,67]

theorem p112097 : Nat.Prime 112097 :=
  Pratt.certify 3 17 [2,2,2,2,2,31,113]

theorem p120641 : Nat.Prime 120641 :=
  Pratt.certify 6 17 [2,2,2,2,2,2,5,13,29]

theorem p123719 : Nat.Prime 123719 :=
  Pratt.certify 7 17 [2,7,8837] (pq p8837)

theorem p134161 : Nat.Prime 134161 :=
  Pratt.certify 7 18 [2,2,2,2,3,5,13,43]

theorem p138401 : Nat.Prime 138401 :=
  Pratt.certify 3 18 [2,2,2,2,2,5,5,173]

theorem p147089 : Nat.Prime 147089 :=
  Pratt.certify 3 18 [2,2,2,2,29,317]

theorem p150151 : Nat.Prime 150151 :=
  Pratt.certify 6 18 [2,3,5,5,7,11,13]

theorem p170057 : Nat.Prime 170057 :=
  Pratt.certify 3 18 [2,2,2,29,733]

theorem p172127 : Nat.Prime 172127 :=
  Pratt.certify 5 18 [2,89,967]

theorem p172993 : Nat.Prime 172993 :=
  Pratt.certify 5 18 [2,2,2,2,2,2,3,17,53]

theorem p174877 : Nat.Prime 174877 :=
  Pratt.certify 5 18 [2,2,3,13,19,59]

theorem p177553 : Nat.Prime 177553 :=
  Pratt.certify 7 18 [2,2,2,2,3,3,3,3,137]

theorem p199721 : Nat.Prime 199721 :=
  Pratt.certify 3 18 [2,2,2,5,4993] (pq p4993)

theorem p204667 : Nat.Prime 204667 :=
  Pratt.certify 11 18 [2,3,7,11,443]

theorem p206177 : Nat.Prime 206177 :=
  Pratt.certify 3 18 [2,2,2,2,2,17,379]

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p219829 : Nat.Prime 219829 :=
  Pratt.certify 2 18 [2,2,3,7,2617]

theorem p219937 : Nat.Prime 219937 :=
  Pratt.certify 5 18 [2,2,2,2,2,3,29,79]

theorem p226433 : Nat.Prime 226433 :=
  Pratt.certify 3 18 [2,2,2,2,2,2,2,29,61]

theorem p232153 : Nat.Prime 232153 :=
  Pratt.certify 5 18 [2,2,2,3,17,569]

theorem p238673 : Nat.Prime 238673 :=
  Pratt.certify 3 18 [2,2,2,2,7,2131]

theorem p248851 : Nat.Prime 248851 :=
  Pratt.certify 2 18 [2,3,3,5,5,7,79]

theorem p252869 : Nat.Prime 252869 :=
  Pratt.certify 2 18 [2,2,7,11,821]

theorem p268529 : Nat.Prime 268529 :=
  Pratt.certify 3 19 [2,2,2,2,13,1291]

theorem p269473 : Nat.Prime 269473 :=
  Pratt.certify 5 19 [2,2,2,2,2,3,7,401]

theorem p270913 : Nat.Prime 270913 :=
  Pratt.certify 7 19 [2,2,2,2,2,2,3,17,83]

theorem p316201 : Nat.Prime 316201 :=
  Pratt.certify 11 19 [2,2,2,3,5,5,17,31]

theorem p319681 : Nat.Prime 319681 :=
  Pratt.certify 7 19 [2,2,2,2,2,2,3,3,3,5,37]

theorem p323233 : Nat.Prime 323233 :=
  Pratt.certify 5 19 [2,2,2,2,2,3,7,13,37]

theorem p340519 : Nat.Prime 340519 :=
  Pratt.certify 3 19 [2,3,19,29,103]

theorem p369013 : Nat.Prime 369013 :=
  Pratt.certify 6 19 [2,2,3,7,23,191]

theorem p370241 : Nat.Prime 370241 :=
  Pratt.certify 3 19 [2,2,2,2,2,2,5,13,89]

theorem p393697 : Nat.Prime 393697 :=
  Pratt.certify 5 19 [2,2,2,2,2,3,3,1367]

theorem p394721 : Nat.Prime 394721 :=
  Pratt.certify 3 19 [2,2,2,2,2,5,2467]

theorem p397297 : Nat.Prime 397297 :=
  Pratt.certify 5 19 [2,2,2,2,3,3,31,89]

theorem p403061 : Nat.Prime 403061 :=
  Pratt.certify 3 19 [2,2,5,7,2879]

theorem p428161 : Nat.Prime 428161 :=
  Pratt.certify 22 19 [2,2,2,2,2,2,2,3,5,223]

theorem p487049 : Nat.Prime 487049 :=
  Pratt.certify 3 19 [2,2,2,23,2647]

theorem p498301 : Nat.Prime 498301 :=
  Pratt.certify 10 19 [2,2,3,5,5,11,151]

theorem p515149 : Nat.Prime 515149 :=
  Pratt.certify 7 19 [2,2,3,42929] (pq p42929)

theorem p615337 : Nat.Prime 615337 :=
  Pratt.certify 5 20 [2,2,2,3,25639] (pq p25639)

theorem p620033 : Nat.Prime 620033 :=
  Pratt.certify 3 20 [2,2,2,2,2,2,2,2,2,7,173]

theorem p623041 : Nat.Prime 623041 :=
  Pratt.certify 7 20 [2,2,2,2,2,2,3,5,11,59]

theorem p639361 : Nat.Prime 639361 :=
  Pratt.certify 11 20 [2,2,2,2,2,2,2,3,3,3,5,37]

theorem p647261 : Nat.Prime 647261 :=
  Pratt.certify 2 20 [2,2,5,32363] (pq p32363)

theorem p653929 : Nat.Prime 653929 :=
  Pratt.certify 7 20 [2,2,2,3,11,2477]

theorem p711397 : Nat.Prime 711397 :=
  Pratt.certify 5 20 [2,2,3,3,3,7,941]

theorem p733813 : Nat.Prime 733813 :=
  Pratt.certify 5 20 [2,2,3,61151] (pq p61151)

theorem p736181 : Nat.Prime 736181 :=
  Pratt.certify 2 20 [2,2,5,36809] (pq p36809)

theorem p752819 : Nat.Prime 752819 :=
  Pratt.certify 2 20 [2,11,19,1801]

theorem p788429 : Nat.Prime 788429 :=
  Pratt.certify 2 20 [2,2,53,3719] (pq p3719)

theorem p836971 : Nat.Prime 836971 :=
  Pratt.certify 3 20 [2,3,5,23,1213]

theorem p961633 : Nat.Prime 961633 :=
  Pratt.certify 5 20 [2,2,2,2,2,3,3,3,3,7,53]

theorem p971561 : Nat.Prime 971561 :=
  Pratt.certify 3 20 [2,2,2,5,107,227]

theorem p984491 : Nat.Prime 984491 :=
  Pratt.certify 2 20 [2,5,13,7573] (pq p7573)

theorem p989753 : Nat.Prime 989753 :=
  Pratt.certify 3 20 [2,2,2,123719] (pq p123719)

theorem p996601 : Nat.Prime 996601 :=
  Pratt.certify 17 20 [2,2,2,3,5,5,11,151]

theorem p1030297 : Nat.Prime 1030297 :=
  Pratt.certify 5 20 [2,2,2,3,42929] (pq p42929)

theorem p1095569 : Nat.Prime 1095569 :=
  Pratt.certify 3 21 [2,2,2,2,68473] (pq p68473)

theorem p1125433 : Nat.Prime 1125433 :=
  Pratt.certify 5 21 [2,2,2,3,3,7,7,11,29]

theorem p1141027 : Nat.Prime 1141027 :=
  Pratt.certify 2 21 [2,3,19,10009] (pq p10009)

theorem p1177291 : Nat.Prime 1177291 :=
  Pratt.certify 2 21 [2,3,3,5,103,127]

theorem p1196813 : Nat.Prime 1196813 :=
  Pratt.certify 2 21 [2,2,433,691]

theorem p1256009 : Nat.Prime 1256009 :=
  Pratt.certify 3 21 [2,2,2,13,13,929]

theorem p1257953 : Nat.Prime 1257953 :=
  Pratt.certify 3 21 [2,2,2,2,2,19,2069]

theorem p1276603 : Nat.Prime 1276603 :=
  Pratt.certify 2 21 [2,3,263,809]

theorem p1389697 : Nat.Prime 1389697 :=
  Pratt.certify 5 21 [2,2,2,2,2,2,2,3,7,11,47]

theorem p1414697 : Nat.Prime 1414697 :=
  Pratt.certify 3 21 [2,2,2,181,977]

theorem p1421317 : Nat.Prime 1421317 :=
  Pratt.certify 2 21 [2,2,3,3,13,3037] (pq p3037)

theorem p1534289 : Nat.Prime 1534289 :=
  Pratt.certify 3 21 [2,2,2,2,7,7,19,103]

theorem p1573709 : Nat.Prime 1573709 :=
  Pratt.certify 2 21 [2,2,397,991]

theorem p1605761 : Nat.Prime 1605761 :=
  Pratt.certify 3 21 [2,2,2,2,2,2,2,5,13,193]

theorem p1607513 : Nat.Prime 1607513 :=
  Pratt.certify 3 21 [2,2,2,43,4673] (pq p4673)

theorem p1744733 : Nat.Prime 1744733 :=
  Pratt.certify 2 21 [2,2,11,19,2087]

theorem p1870951 : Nat.Prime 1870951 :=
  Pratt.certify 11 21 [2,3,5,5,12473] (pq p12473)

theorem p1972777 : Nat.Prime 1972777 :=
  Pratt.certify 5 21 [2,2,2,3,13,6323] (pq p6323)

theorem p1977581 : Nat.Prime 1977581 :=
  Pratt.certify 2 21 [2,2,5,11,89,101]

theorem p2055953 : Nat.Prime 2055953 :=
  Pratt.certify 3 21 [2,2,2,2,19,6763] (pq p6763)

theorem p2075257 : Nat.Prime 2075257 :=
  Pratt.certify 10 21 [2,2,2,3,3,19,37,41]

theorem p2472209 : Nat.Prime 2472209 :=
  Pratt.certify 6 22 [2,2,2,2,17,61,149]

theorem p2735809 : Nat.Prime 2735809 :=
  Pratt.certify 11 22 [2,2,2,2,2,2,3,14249] (pq p14249)

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p2788529 : Nat.Prime 2788529 :=
  Pratt.certify 3 22 [2,2,2,2,397,439]

theorem p3213377 : Nat.Prime 3213377 :=
  Pratt.certify 3 22 [2,2,2,2,2,2,23,37,59]

theorem p3436481 : Nat.Prime 3436481 :=
  Pratt.certify 3 22 [2,2,2,2,2,2,5,10739] (pq p10739)

theorem p3743737 : Nat.Prime 3743737 :=
  Pratt.certify 11 22 [2,2,2,3,389,401]

theorem p3763483 : Nat.Prime 3763483 :=
  Pratt.certify 2 22 [2,3,19,33013] (pq p33013)

theorem p3766417 : Nat.Prime 3766417 :=
  Pratt.certify 5 22 [2,2,2,2,3,78467] (pq p78467)

theorem p4100177 : Nat.Prime 4100177 :=
  Pratt.certify 3 22 [2,2,2,2,61,4201] (pq p4201)

theorem p4388413 : Nat.Prime 4388413 :=
  Pratt.certify 2 23 [2,2,3,7,89,587]

theorem p4501733 : Nat.Prime 4501733 :=
  Pratt.certify 2 23 [2,2,1125433] (pq p1125433)

theorem p4736653 : Nat.Prime 4736653 :=
  Pratt.certify 2 23 [2,2,3,394721] (pq p394721)

theorem p5091241 : Nat.Prime 5091241 :=
  Pratt.certify 46 23 [2,2,2,3,5,7,11,19,29]

theorem p6022553 : Nat.Prime 6022553 :=
  Pratt.certify 3 23 [2,2,2,752819] (pq p752819)

theorem p6598313 : Nat.Prime 6598313 :=
  Pratt.certify 3 23 [2,2,2,7,17,29,239]

theorem p7320437 : Nat.Prime 7320437 :=
  Pratt.certify 2 23 [2,2,1129,1621]

theorem p7325779 : Nat.Prime 7325779 :=
  Pratt.certify 10 23 [2,3,37,32999] (pq p32999)

theorem p7652273 : Nat.Prime 7652273 :=
  Pratt.certify 3 23 [2,2,2,2,137,3491] (pq p3491)

theorem p9985057 : Nat.Prime 9985057 :=
  Pratt.certify 5 24 [2,2,2,2,2,3,47,2213]

theorem p10932881 : Nat.Prime 10932881 :=
  Pratt.certify 6 24 [2,2,2,2,5,7,7,2789]

theorem p10947437 : Nat.Prime 10947437 :=
  Pratt.certify 2 24 [2,2,523,5233] (pq p5233)

theorem p11382353 : Nat.Prime 11382353 :=
  Pratt.certify 3 24 [2,2,2,2,711397] (pq p711397)

theorem p11524801 : Nat.Prime 11524801 :=
  Pratt.certify 11 24 [2,2,2,2,2,2,3,5,5,7,7,7,7]

theorem p12739637 : Nat.Prime 12739637 :=
  Pratt.certify 2 24 [2,2,7,13,31,1129]

theorem p14023649 : Nat.Prime 14023649 :=
  Pratt.certify 3 24 [2,2,2,2,2,101,4339] (pq p4339)

theorem p14651557 : Nat.Prime 14651557 :=
  Pratt.certify 5 24 [2,2,3,37,32999] (pq p32999)

theorem p17537857 : Nat.Prime 17537857 :=
  Pratt.certify 10 25 [2,2,2,2,2,2,3,7,13049] (pq p13049)

theorem p17877289 : Nat.Prime 17877289 :=
  Pratt.certify 14 25 [2,2,2,3,11,13,5209] (pq p5209)

theorem p18693601 : Nat.Prime 18693601 :=
  Pratt.certify 17 25 [2,2,2,2,2,3,5,5,7789] (pq p7789)

theorem p19443133 : Nat.Prime 19443133 :=
  Pratt.certify 2 25 [2,2,3,3,3,67,2687]

theorem p19761697 : Nat.Prime 19761697 :=
  Pratt.certify 5 25 [2,2,2,2,2,3,3,59,1163]

theorem p20216641 : Nat.Prime 20216641 :=
  Pratt.certify 17 25 [2,2,2,2,2,2,3,5,21059] (pq p21059)

theorem p23211889 : Nat.Prime 23211889 :=
  Pratt.certify 22 25 [2,2,2,2,3,7,7,71,139]

theorem p26801633 : Nat.Prime 26801633 :=
  Pratt.certify 3 25 [2,2,2,2,2,11,13,5857] (pq p5857)

theorem p27027181 : Nat.Prime 27027181 :=
  Pratt.certify 7 25 [2,2,3,3,5,150151] (pq p150151)

theorem p31436129 : Nat.Prime 31436129 :=
  Pratt.certify 3 25 [2,2,2,2,2,17,57787] (pq p57787)

theorem p31709089 : Nat.Prime 31709089 :=
  Pratt.certify 7 25 [2,2,2,2,2,3,3,23,4787] (pq p4787)

theorem p33735071 : Nat.Prime 33735071 :=
  Pratt.certify 13 26 [2,5,19,177553] (pq p177553)

theorem p34686121 : Nat.Prime 34686121 :=
  Pratt.certify 13 26 [2,2,2,3,5,7,7,17,347]

theorem p39970741 : Nat.Prime 39970741 :=
  Pratt.certify 7 26 [2,2,3,5,17,149,263]

theorem p46528529 : Nat.Prime 46528529 :=
  Pratt.certify 3 26 [2,2,2,2,29,149,673]

theorem p47248921 : Nat.Prime 47248921 :=
  Pratt.certify 7 26 [2,2,2,3,3,3,3,3,5,4861] (pq p4861)

theorem p52439927 : Nat.Prime 52439927 :=
  Pratt.certify 5 26 [2,7,11,340519] (pq p340519)

theorem p54808417 : Nat.Prime 54808417 :=
  Pratt.certify 10 26 [2,2,2,2,2,3,3,13,14639] (pq p14639)

theorem p56524249 : Nat.Prime 56524249 :=
  Pratt.certify 14 26 [2,2,2,3,3,11,23,29,107]

theorem p57306761 : Nat.Prime 57306761 :=
  Pratt.certify 3 26 [2,2,2,5,7,204667] (pq p204667)

theorem p63609797 : Nat.Prime 63609797 :=
  Pratt.certify 2 26 [2,2,19,836971] (pq p836971)

theorem p63926413 : Nat.Prime 63926413 :=
  Pratt.certify 2 26 [2,2,3,11,19,71,359]

theorem p64991321 : Nat.Prime 64991321 :=
  Pratt.certify 3 26 [2,2,2,5,29,179,313]

theorem p70214609 : Nat.Prime 70214609 :=
  Pratt.certify 3 27 [2,2,2,2,4388413] (pq p4388413)

theorem p83459329 : Nat.Prime 83459329 :=
  Pratt.certify 13 27 [2,2,2,2,2,2,2,2,3,271,401]

theorem p94231169 : Nat.Prime 94231169 :=
  Pratt.certify 3 27 [2,2,2,2,2,2,2,736181] (pq p736181)

theorem p98406593 : Nat.Prime 98406593 :=
  Pratt.certify 3 27 [2,2,2,2,2,2,379,4057] (pq p4057)

theorem p148807921 : Nat.Prime 148807921 :=
  Pratt.certify 7 28 [2,2,2,2,3,5,620033] (pq p620033)

theorem p165796129 : Nat.Prime 165796129 :=
  Pratt.certify 13 28 [2,2,2,2,2,3,3,19,41,739]

theorem p178371481 : Nat.Prime 178371481 :=
  Pratt.certify 19 28 [2,2,2,3,5,7,17,12491] (pq p12491)

theorem p324326173 : Nat.Prime 324326173 :=
  Pratt.certify 2 29 [2,2,3,27027181] (pq p27027181)

theorem p458352053 : Nat.Prime 458352053 :=
  Pratt.certify 2 29 [2,2,4903,23371] (pq2 p4903 p23371)

theorem p784978609 : Nat.Prime 784978609 :=
  Pratt.certify 11 30 [2,2,2,2,3,283,57787] (pq p57787)

theorem p1020955777 : Nat.Prime 1020955777 :=
  Pratt.certify 15 30 [2,2,2,2,2,2,2,3,83,103,311]

theorem p1022822609 : Nat.Prime 1022822609 :=
  Pratt.certify 3 30 [2,2,2,2,63926413] (pq p63926413)

theorem p2007689329 : Nat.Prime 2007689329 :=
  Pratt.certify 11 31 [2,2,2,2,3,3,3,3,3,3,172127] (pq p172127)

theorem p2042497409 : Nat.Prime 2042497409 :=
  Pratt.certify 6 31 [2,2,2,2,2,2,2,7,449,5077] (pq p5077)

theorem p4565311649 : Nat.Prime 4565311649 :=
  Pratt.certify 3 33 [2,2,2,2,2,17,107,107,733]

theorem p4687686217 : Nat.Prime 4687686217 :=
  Pratt.certify 5 33 [2,2,2,3,3,3,17,1276603] (pq p1276603)

theorem p9435632369 : Nat.Prime 9435632369 :=
  Pratt.certify 3 34 [2,2,2,2,131,4501733] (pq p4501733)

theorem p33419729041 : Nat.Prime 33419729041 :=
  Pratt.certify 7 35 [2,2,2,2,3,5,37,3763483] (pq p3763483)

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p53942587081 : Nat.Prime 53942587081 :=
  Pratt.certify 21 36 [2,2,2,3,5,67,109,61553] (pq p61553)

theorem p136309868281 : Nat.Prime 136309868281 :=
  Pratt.certify 7 37 [2,2,2,3,3,3,3,3,5,14023649] (pq p14023649)

theorem p176007188353 : Nat.Prime 176007188353 :=
  Pratt.certify 5 38 [2,2,2,2,2,2,2,3,458352053] (pq p458352053)

theorem p220778013697 : Nat.Prime 220778013697 :=
  Pratt.certify 7 38 [2,2,2,2,2,2,2,2,2,2,3,73,984491] (pq p984491)

theorem p272619736561 : Nat.Prime 272619736561 :=
  Pratt.certify 11 38 [2,2,2,2,3,3,3,3,3,5,14023649] (pq p14023649)

theorem p306550619813 : Nat.Prime 306550619813 :=
  Pratt.certify 3 39 [2,2,19,19,29,7320437] (pq p7320437)

theorem p497046953759 : Nat.Prime 497046953759 :=
  Pratt.certify 11 39 [2,3907,63609797] (pq2 p3907 p63609797)

theorem p575792691433 : Nat.Prime 575792691433 :=
  Pratt.certify 13 40 [2,2,2,3,7,151,773,29363] (pq p29363)

theorem p613101239627 : Nat.Prime 613101239627 :=
  Pratt.certify 2 40 [2,306550619813] (pq p306550619813)

theorem p1204746855553 : Nat.Prime 1204746855553 :=
  Pratt.certify 5 41 [2,2,2,2,2,2,2,3,3,31,33735071] (pq p33735071)

theorem p1213250151073 : Nat.Prime 1213250151073 :=
  Pratt.certify 5 41 [2,2,2,2,2,3,241,52439927] (pq p52439927)

theorem p4846730329313 : Nat.Prime 4846730329313 :=
  Pratt.certify 3 43 [2,2,2,2,2,467,324326173] (pq p324326173)

theorem p9084272768177 : Nat.Prime 9084272768177 :=
  Pratt.certify 3 44 [2,2,2,2,103,4831,1141027] (pq2 p4831 p1141027)

theorem p11126021519009 : Nat.Prime 11126021519009 :=
  Pratt.certify 3 44 [2,2,2,2,2,11,31,1657,615337] (pq p615337)

theorem p27908196453877 : Nat.Prime 27908196453877 :=
  Pratt.certify 2 45 [2,2,3,73,27061,1177291] (pq2 p27061 p1177291)

theorem p33033825748201 : Nat.Prime 33033825748201 :=
  Pratt.certify 7 45 [2,2,2,3,5,5,19,23,31,457,8893] (pq p8893)

theorem p33499739936521 : Nat.Prime 33499739936521 :=
  Pratt.certify 14 45 [2,2,2,3,3,3,5,11,13,41,53,173,577]

theorem p33684378826801 : Nat.Prime 33684378826801 :=
  Pratt.certify 11 45 [2,2,2,2,3,5,5,13,71,131,232153] (pq p232153)

theorem p49326528224101 : Nat.Prime 49326528224101 :=
  Pratt.certify 6 46 [2,2,3,5,5,557,743,397297] (pq p397297)

theorem p51841459657681 : Nat.Prime 51841459657681 :=
  Pratt.certify 13 46 [2,2,2,2,3,5,7,11,19,29,5091241] (pq p5091241)

theorem p59228960614939 : Nat.Prime 59228960614939 :=
  Pratt.certify 2 46 [2,3,3,61,53942587081] (pq p53942587081)

theorem p60673495204561 : Nat.Prime 60673495204561 :=
  Pratt.certify 11 46 [2,2,2,2,3,5,7,17,79,83,281,1153]

theorem p61913992548481 : Nat.Prime 61913992548481 :=
  Pratt.certify 11 46 [2,2,2,2,2,2,2,3,5,31,661,1573709] (pq p1573709)

theorem p62737742813617 : Nat.Prime 62737742813617 :=
  Pratt.certify 5 46 [2,2,2,2,3,3,3,3,13,4723,788429] (pq2 p4723 p788429)

theorem p67326956295301 : Nat.Prime 67326956295301 :=
  Pratt.certify 11 46 [2,2,3,3,3,3,5,5,13,53,1013,11909] (pq p11909)

theorem p67368757653601 : Nat.Prime 67368757653601 :=
  Pratt.certify 17 46 [2,2,2,2,2,3,5,5,13,71,131,232153] (pq p232153)

theorem p88286578506289 : Nat.Prime 88286578506289 :=
  Pratt.certify 13 47 [2,2,2,2,3,3,613101239627] (pq p613101239627)

theorem p90804535745041 : Nat.Prime 90804535745041 :=
  Pratt.certify 14 47 [2,2,2,2,3,3,3,5,13,17,29,61,293,367]

theorem p97721891587321 : Nat.Prime 97721891587321 :=
  Pratt.certify 31 47 [2,2,2,3,5,7,11,13,17,89,109,4933] (pq p4933)

theorem p98653056448201 : Nat.Prime 98653056448201 :=
  Pratt.certify 13 47 [2,2,2,3,5,5,557,743,397297] (pq p397297)

theorem p117702121433161 : Nat.Prime 117702121433161 :=
  Pratt.certify 7 47 [2,2,2,3,5,11,89,653,1534289] (pq p1534289)

theorem p123827985096961 : Nat.Prime 123827985096961 :=
  Pratt.certify 7 47 [2,2,2,2,2,2,2,2,3,5,31,661,1573709] (pq p1573709)

theorem p134653912590601 : Nat.Prime 134653912590601 :=
  Pratt.certify 11 47 [2,2,2,3,3,3,3,5,5,13,53,1013,11909] (pq p11909)

theorem p152204644617121 : Nat.Prime 152204644617121 :=
  Pratt.certify 7 48 [2,2,2,2,2,3,3,5,29,2089,1744733] (pq p1744733)

theorem p180185667967801 : Nat.Prime 180185667967801 :=
  Pratt.certify 13 48 [2,2,2,3,3,5,5,11,11,313,1213,2179]

theorem p195541310802241 : Nat.Prime 195541310802241 :=
  Pratt.certify 11 48 [2,2,2,2,2,2,3,3,5,13,19,139,1977581] (pq p1977581)

theorem p197306112896401 : Nat.Prime 197306112896401 :=
  Pratt.certify 7 48 [2,2,2,2,3,5,5,557,743,397297] (pq p397297)

theorem p214724284023889 : Nat.Prime 214724284023889 :=
  Pratt.certify 14 48 [2,2,2,2,3,3,3,497046953759] (pq p497046953759)

theorem p217517423692561 : Nat.Prime 217517423692561 :=
  Pratt.certify 14 48 [2,2,2,2,3,5,571,761,797,2617]

theorem p265642053129601 : Nat.Prime 265642053129601 :=
  Pratt.certify 17 48 [2,2,2,2,2,2,2,3,5,5,7,7,7,7,11524801] (pq p11524801)

theorem p273092166775501 : Nat.Prime 273092166775501 :=
  Pratt.certify 6 48 [2,2,3,5,5,5,23,41,479,403061] (pq p403061)

theorem p290363573577481 : Nat.Prime 290363573577481 :=
  Pratt.certify 7 49 [2,2,2,3,5,13,17,409,491,54521] (pq p54521)

theorem p393631546143841 : Nat.Prime 393631546143841 :=
  Pratt.certify 13 49 [2,2,2,2,2,3,5,37,331,883,75833] (pq p75833)

theorem p413952411818221 : Nat.Prime 413952411818221 :=
  Pratt.certify 6 49 [2,2,3,5,11,17,29,1063,1196813] (pq p1196813)

theorem p429448568047777 : Nat.Prime 429448568047777 :=
  Pratt.certify 7 49 [2,2,2,2,2,3,3,3,497046953759] (pq p497046953759)

theorem p546184333551001 : Nat.Prime 546184333551001 :=
  Pratt.certify 13 49 [2,2,2,3,5,5,5,23,41,479,403061] (pq p403061)

theorem p652765083979321 : Nat.Prime 652765083979321 :=
  Pratt.certify 7 50 [2,2,2,3,3,5,13,167,601,1389697] (pq p1389697)

theorem p682807963943041 : Nat.Prime 682807963943041 :=
  Pratt.certify 7 50 [2,2,2,2,2,2,2,3,5,13,19,1013,1421317] (pq p1421317)

theorem p744073986231721 : Nat.Prime 744073986231721 :=
  Pratt.certify 7 50 [2,2,2,3,3,3,5,23,61,1553,316201] (pq p316201)

theorem p827904823636441 : Nat.Prime 827904823636441 :=
  Pratt.certify 26 50 [2,2,2,3,5,11,17,29,1063,1196813] (pq p1196813)

theorem p1012980702041881 : Nat.Prime 1012980702041881 :=
  Pratt.certify 7 50 [2,2,2,3,5,11,13,43,61,89,252869] (pq p252869)

theorem p1915166802258361 : Nat.Prime 1915166802258361 :=
  Pratt.certify 13 51 [2,2,2,3,3,5,7,17,19,23,53,281,6869] (pq p6869)

theorem p2065463566649761 : Nat.Prime 2065463566649761 :=
  Pratt.certify 17 51 [2,2,2,2,2,3,5,19,167,211,241,26669] (pq p26669)

theorem p2176886656315321 : Nat.Prime 2176886656315321 :=
  Pratt.certify 17 51 [2,2,2,3,5,31,131,677,6598313] (pq p6598313)

theorem p2250700503367681 : Nat.Prime 2250700503367681 :=
  Pratt.certify 19 51 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,41,101,8101] (pq p8101)

theorem p2342189887957921 : Nat.Prime 2342189887957921 :=
  Pratt.certify 53 52 [2,2,2,2,2,3,5,7,11,13,41,47,197,12841] (pq p12841)

theorem p2562458169483721 : Nat.Prime 2562458169483721 :=
  Pratt.certify 13 52 [2,2,2,3,3,5,47,97,4231,369013] (pq2 p4231 p369013)

theorem p2658263686329721 : Nat.Prime 2658263686329721 :=
  Pratt.certify 11 52 [2,2,2,3,5,7,61,601,1423,60661] (pq p60661)

theorem p2772119068924441 : Nat.Prime 2772119068924441 :=
  Pratt.certify 14 52 [2,2,2,3,5,719,863,937,39733] (pq p39733)

theorem p2795321985115441 : Nat.Prime 2795321985115441 :=
  Pratt.certify 26 52 [2,2,2,2,3,5,11,23,47,131,277,26993] (pq p26993)

theorem p3379282250809561 : Nat.Prime 3379282250809561 :=
  Pratt.certify 13 52 [2,2,2,3,5,1511,1933,2267,4253] (pq p4253)

theorem p3540100393778521 : Nat.Prime 3540100393778521 :=
  Pratt.certify 14 52 [2,2,2,3,5,11,13,139,2293,647261] (pq p647261)

theorem p3757987324633921 : Nat.Prime 3757987324633921 :=
  Pratt.certify 17 52 [2,2,2,2,2,2,3,5,7,7,19,89,97,487049] (pq p487049)

theorem p4057120416902281 : Nat.Prime 4057120416902281 :=
  Pratt.certify 31 52 [2,2,2,3,5,7,13,73,113,601,74941] (pq p74941)

theorem p4384630176930121 : Nat.Prime 4384630176930121 :=
  Pratt.certify 7 52 [2,2,2,3,5,13,17,41,59,1613,42373] (pq p42373)

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p4464920976830641 : Nat.Prime 4464920976830641 :=
  Pratt.certify 11 52 [2,2,2,2,3,3,3,3,3,5,4861,47248921] (pq2 p4861 p47248921)

theorem p5363510095413121 : Nat.Prime 5363510095413121 :=
  Pratt.certify 17 53 [2,2,2,2,2,2,2,3,5,7,41,53,157,727,1609]

theorem p6343408229110681 : Nat.Prime 6343408229110681 :=
  Pratt.certify 23 53 [2,2,2,3,5,7,13,29,37,61,379,23417] (pq p23417)

theorem p7962616330541333 : Nat.Prime 7962616330541333 :=
  Pratt.certify 2 53 [2,2,17,6022553,19443133] (pq2 p6022553 p19443133)

theorem p8114917417192081 : Nat.Prime 8114917417192081 :=
  Pratt.certify 14 53 [2,2,2,2,3,3,3,5,11,17,19,83,12739637] (pq p12739637)

theorem p8300542910365201 : Nat.Prime 8300542910365201 :=
  Pratt.certify 21 53 [2,2,2,2,3,5,5,11,29,43,227,701,3169] (pq p3169)

theorem p9424009690635961 : Nat.Prime 9424009690635961 :=
  Pratt.certify 13 54 [2,2,2,3,3,3,5,7,17,29,31,41,101,19697] (pq p19697)

theorem p11263053934587001 : Nat.Prime 11263053934587001 :=
  Pratt.certify 17 54 [2,2,2,3,5,5,5,7,7,13,1021,1129,5113] (pq p5113)

theorem p4395364214458815817 : Nat.Prime 4395364214458815817 :=
  Pratt.certify 10 62 [2,2,2,3,23,7962616330541333] (pq p7962616330541333)

theorem p10897905123110174382401 : Nat.Prime 10897905123110174382401 :=
  Pratt.certify 13 74 [2,2,2,2,2,2,5,5,11,11,2017,27908196453877] (pq p27908196453877)

theorem p1461337755163843928470427401 : Nat.Prime 1461337755163843928470427401 :=
  Pratt.certify 11 91 [2,2,2,3,5,5,17,29,97,739,2377,174877,165796129] (pq2 p174877 p165796129)

theorem p2922675510327687856940854801 : Nat.Prime 2922675510327687856940854801 :=
  Pratt.certify 7 92 [2,2,2,2,3,5,5,17,29,97,739,2377,174877,165796129] (pq2 p174877 p165796129)

theorem p6238867471966995629304138001 : Nat.Prime 6238867471966995629304138001 :=
  Pratt.certify 11 93 [2,2,2,2,3,5,5,5,13,17,97,137,271,2269,575792691433] (pq p575792691433)

theorem p7433831871304980212936333041 : Nat.Prime 7433831871304980212936333041 :=
  Pratt.certify 7 93 [2,2,2,2,3,5,11,13,17,29,29,101,151,277,2657,7937,170057] (pq2 p7937 p170057)

theorem p180515049583689406175358304801 : Nat.Prime 180515049583689406175358304801 := by
  refine Pratt.certify 7 98 [2,2,2,2,2,3,3,5,5,11,17,17,619,42409,147089,2042497409] ?_
  · intro p h
    have cases : ∀p∈([2,2,2,2,2,3,3,5,5,11,17,17,619,42409,147089,2042497409]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=619 ∨ p=42409 ∨ p=147089 ∨ p=2042497409 := by decide +kernel
    rcases cases p h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p11
    · exact p17
    · exact p619
    · exact p42409
    · exact p147089
    · exact p2042497409

theorem p641199135402615924239606983201 : Nat.Prime 641199135402615924239606983201 := by
  refine Pratt.certify 7 100 [2,2,2,2,2,3,5,5,17,29,967,3217,989753,176007188353] ?_
  · intro p h
    have cases : ∀p∈([2,2,2,2,2,3,5,5,17,29,967,3217,989753,176007188353]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=29 ∨ p=967 ∨ p=3217 ∨ p=989753 ∨ p=176007188353 := by decide +kernel
    rcases cases p h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p17
    · exact p29
    · exact p967
    · exact p3217
    · exact p989753
    · exact p176007188353

theorem p4347488646554996077315997673121 : Nat.Prime 4347488646554996077315997673121 := by
  refine Pratt.certify 14 102 [2,2,2,2,2,3,5,11,17,37,67,307,641,17681,733813,7652273] ?_
  · intro p h
    have cases : ∀p∈([2,2,2,2,2,3,5,11,17,37,67,307,641,17681,733813,7652273]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=37 ∨ p=67 ∨ p=307 ∨ p=641 ∨ p=17681 ∨ p=733813 ∨ p=7652273 := by decide +kernel
    rcases cases p h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p11
    · exact p17
    · exact p37
    · exact p67
    · exact p307
    · exact p641
    · exact p17681
    · exact p733813
    · exact p7652273

theorem p11580115765335601664901052325281 : Nat.Prime 11580115765335601664901052325281 :=
  Pratt.certify 23 104 [2,2,2,2,2,3,5,7,7,17,89,347,809,34686121,33419729041] (pq2 p34686121 p33419729041)

theorem p20420142261830913650922659318161 : Nat.Prime 20420142261830913650922659318161 :=
  Pratt.certify 14 105 [2,2,2,2,3,5,17,41,149,263,353,39970741,220778013697] (pq2 p39970741 p220778013697)

theorem p61733158903974217707034582596721 : Nat.Prime 61733158903974217707034582596721 := by
  refine Pratt.certify 7 106 [2,2,2,2,3,5,17,29,59,151,1049,1117,9437,1414697,3743737] ?_
  · intro p h
    have cases : ∀p∈([2,2,2,2,3,5,17,29,59,151,1049,1117,9437,1414697,3743737]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=29 ∨ p=59 ∨ p=151 ∨ p=1049 ∨ p=1117 ∨ p=9437 ∨ p=1414697 ∨ p=3743737 := by decide +kernel
    rcases cases p h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p17
    · exact p29
    · exact p59
    · exact p151
    · exact p1049
    · exact p1117
    · exact p9437
    · exact p1414697
    · exact p3743737

theorem p71815767619073453890297691640961 : Nat.Prime 71815767619073453890297691640961 := by
  refine Pratt.certify 7 106 [2,2,2,2,2,2,2,3,5,17,109,521,3793,5231,10947437,178371481] ?_
  · intro p h
    have cases : ∀p∈([2,2,2,2,2,2,2,3,5,17,109,521,3793,5231,10947437,178371481]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=109 ∨ p=521 ∨ p=3793 ∨ p=5231 ∨ p=10947437 ∨ p=178371481 := by decide +kernel
    rcases cases p h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p17
    · exact p109
    · exact p521
    · exact p3793
    · exact p5231
    · exact p10947437
    · exact p178371481

end OMA.HigherPair.Primes

/-! A wheel of small primes compresses the finite minimum check. -/
namespace OMA.HigherPair
def wheel : ℕ := 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570
def Allowed (z : ℕ) : Prop :=
  z.Coprime wheel ∧ ((2*z-1).Coprime wheel ∨ (4*z-1).Coprime wheel ∨
    (z<3200 ∧ (8*z-1).Coprime wheel))
instance (z : ℕ) : Decidable (Allowed z) := by unfold Allowed; infer_instance

theorem allowed_of_first {z q : ℕ} (zp : z.Prime) (qp : q.Prime) (lo : 2622≤z) (h : First z q) :
    Allowed z := by
  have wheelD : wheel∣Nat.factorial 317 := by decide +kernel
  have cp (d : ℕ) (dp : d.Prime) (lt : 317<d) : d.Coprime wheel :=
    (dp.coprime_factorial_of_lt lt).of_dvd_right wheelD
  refine ⟨cp z zp (by omega),?_⟩
  rcases h with eq|eq|⟨lt,eq⟩
  · exact Or.inl ((show 2*z-1=q by omega) ▸ cp q qp (by omega))
  · exact Or.inr (Or.inl ((show 4*z-1=q by omega) ▸ cp q qp (by omega)))
  · exact Or.inr (Or.inr ⟨lt,(show 8*z-1=q by omega) ▸ cp q qp (by omega)⟩)

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row2633_2 {n : ℕ} (h : Ledger n 2633 2) : False :=
  h.low (d:=17)

private theorem row2633_3 {n : ℕ} (h : Ledger n 2633 3) : False := by
  have h0 : 9435632369∣n := (show 9435632369∣shell 2633 3 by decide +kernel).trans h.root
  exact h.used 9435632369 3 5 p9435632369 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row2657_2 {n : ℕ} (h : Ledger n 2657 2) : False := by
  have h0 : 66697∣n := (show 66697∣shell 2657 2 by decide +kernel).trans h.root
  have h1 := h.next 66697 33349 p66697 h0 (by decide +kernel) p33349 (by decide) (by decide +kernel)
  exact h.used 33349 5 19 p33349 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row2657_3 {n : ℕ} (h : Ledger n 2657 3) : False :=
  h.low (d:=17)

private theorem row2663_2 {n : ℕ} (h : Ledger n 2663 2) : False := by
  have h0 : 2729∣n := (show 2729∣shell 2663 2 by decide +kernel).trans h.root
  exact h.used 2729 3 5 p2729 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row2663_3 {n : ℕ} (h : Ledger n 2663 3) : False :=
  h.low (d:=17)

private theorem row2693_2 {n : ℕ} (h : Ledger n 2693 2) : False :=
  h.low (d:=193)

private theorem row2693_3 {n : ℕ} (h : Ledger n 2693 3) : False :=
  h.low (d:=17)

private theorem row2707_2 {n : ℕ} (h : Ledger n 2707 2) : False :=
  h.low (d:=89)

private theorem row2707_3 {n : ℕ} (h : Ledger n 2707 3) : False := by
  have h0 : 9084272768177∣n := (show 9084272768177∣shell 2707 3 by decide +kernel).trans h.root
  exact h.used 9084272768177 3 5 p9084272768177 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row2719_2 {n : ℕ} (h : Ledger n 2719 2) : False := by
  have h0 : 76081∣n := (show 76081∣shell 2719 2 by decide +kernel).trans h.root
  have child := h.next 76081 109 p76081 h0 (by decide +kernel) p109 (by decide) (by decide +kernel)
  exact (by decide : 109∉smallPrimes) (h.small 109 p109 child (by decide))

private theorem row2719_3 {n : ℕ} (h : Ledger n 2719 3) : False :=
  h.low (d:=1153)

private theorem row2749_2 {n : ℕ} (h : Ledger n 2749 2) : False :=
  h.low (d:=97)

private theorem row2749_3 {n : ℕ} (h : Ledger n 2749 3) : False :=
  h.low (d:=17)

private theorem row2791_2 {n : ℕ} (h : Ledger n 2791 2) : False :=
  h.low (d:=41)

private theorem row2791_3 {n : ℕ} (h : Ledger n 2791 3) : False :=
  h.low (d:=17)

private theorem row2851_2 {n : ℕ} (h : Ledger n 2851 2) : False := by
  have h0 : 33033825748201∣n := (show 33033825748201∣shell 2851 2 by decide +kernel).trans h.root
  have h1 := h.next 33033825748201 20719 p33033825748201 h0 (by decide +kernel) p20719 (by decide) (by decide +kernel)
  exact h.used 20719 5 19 p20719 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row2851_3 {n : ℕ} (h : Ledger n 2851 3) : False :=
  h.low (d:=17)

private theorem row2861_2 {n : ℕ} (h : Ledger n 2861 2) : False := by
  have h0 : 33499739936521∣n := (show 33499739936521∣shell 2861 2 by decide +kernel).trans h.root
  have child := h.next 33499739936521 43 p33499739936521 h0 (by decide +kernel) p43 (by decide) (by decide +kernel)
  exact (by decide : 43∉smallPrimes) (h.small 43 p43 child (by decide))

private theorem row2861_3 {n : ℕ} (h : Ledger n 2861 3) : False :=
  h.low (d:=17)

theorem span2622 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2622≤z) (hi : z<2878) : False := by
  have table : ∀i : Fin 256, Allowed (2622+i.val) →
      2622+i.val=2633 ∨ 2622+i.val=2657 ∨ 2622+i.val=2663 ∨ 2622+i.val=2693 ∨ 2622+i.val=2707 ∨ 2622+i.val=2719 ∨ 2622+i.val=2749 ∨ 2622+i.val=2791 ∨ 2622+i.val=2851 ∨ 2622+i.val=2861 := by decide +kernel
  let i : Fin 256 := ⟨z-2622,by omega⟩
  have eq : 2622+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row2633_2 h
    · exact row2633_3 h
  · rcases hb with rfl|rfl
    · exact row2657_2 h
    · exact row2657_3 h
  · rcases hb with rfl|rfl
    · exact row2663_2 h
    · exact row2663_3 h
  · rcases hb with rfl|rfl
    · exact row2693_2 h
    · exact row2693_3 h
  · rcases hb with rfl|rfl
    · exact row2707_2 h
    · exact row2707_3 h
  · rcases hb with rfl|rfl
    · exact row2719_2 h
    · exact row2719_3 h
  · rcases hb with rfl|rfl
    · exact row2749_2 h
    · exact row2749_3 h
  · rcases hb with rfl|rfl
    · exact row2791_2 h
    · exact row2791_3 h
  · rcases hb with rfl|rfl
    · exact row2851_2 h
    · exact row2851_3 h
  · rcases hb with rfl|rfl
    · exact row2861_2 h
    · exact row2861_3 h

private theorem row2897_2 {n : ℕ} (h : Ledger n 2897 2) : False :=
  h.low (d:=41)

private theorem row2897_3 {n : ℕ} (h : Ledger n 2897 3) : False :=
  h.low (d:=17)

private theorem row2953_2 {n : ℕ} (h : Ledger n 2953 2) : False :=
  h.low (d:=1993)

private theorem row2953_3 {n : ℕ} (h : Ledger n 2953 3) : False :=
  h.low (d:=17)

private theorem row2957_2 {n : ℕ} (h : Ledger n 2957 2) : False :=
  h.low (d:=97)

private theorem row2957_3 {n : ℕ} (h : Ledger n 2957 3) : False := by
  have h0 : 2922675510327687856940854801∣n := (show 2922675510327687856940854801∣shell 2957 3 by decide +kernel).trans h.root
  have h1 := h.next 2922675510327687856940854801 1461337755163843928470427401 p2922675510327687856940854801 h0 (by decide +kernel) p1461337755163843928470427401 (by decide) (by decide +kernel)
  have h2 := h.next 1461337755163843928470427401 4395364214458815817 p1461337755163843928470427401 h1 (by decide +kernel) p4395364214458815817 (by decide) (by decide +kernel)
  have child := h.next 4395364214458815817 11 p4395364214458815817 h2 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row2971_2 {n : ℕ} (h : Ledger n 2971 2) : False :=
  h.low (d:=73)

private theorem row2971_3 {n : ℕ} (h : Ledger n 2971 3) : False := by
  have h0 : 52721∣n := (show 52721∣shell 2971 3 by decide +kernel).trans h.root
  exact h.used 52721 3 5 p52721 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3001_2 {n : ℕ} (h : Ledger n 3001 2) : False :=
  h.low (d:=17)

private theorem row3001_3 {n : ℕ} (h : Ledger n 3001 3) : False := by
  have h0 : 219937∣n := (show 219937∣shell 3001 3 by decide +kernel).trans h.root
  have child := h.next 219937 277 p219937 h0 (by decide +kernel) p277 (by decide) (by decide +kernel)
  exact (by decide : 277∉smallPrimes) (h.small 277 p277 child (by decide))

private theorem row3011_2 {n : ℕ} (h : Ledger n 3011 2) : False :=
  h.low (d:=17)

private theorem row3011_3 {n : ℕ} (h : Ledger n 3011 3) : False :=
  h.low (d:=113)

private theorem row3019_2 {n : ℕ} (h : Ledger n 3019 2) : False := by
  have h0 : 971561∣n := (show 971561∣shell 3019 2 by decide +kernel).trans h.root
  exact h.used 971561 3 5 p971561 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3019_3 {n : ℕ} (h : Ledger n 3019 3) : False :=
  h.low (d:=17)

private theorem row3037_2 {n : ℕ} (h : Ledger n 3037 2) : False :=
  h.low (d:=41)

private theorem row3037_3 {n : ℕ} (h : Ledger n 3037 3) : False :=
  h.low (d:=17)

private theorem row3041_2 {n : ℕ} (h : Ledger n 3041 2) : False :=
  h.low (d:=17)

private theorem row3041_3 {n : ℕ} (h : Ledger n 3041 3) : False := by
  have h0 : 4565311649∣n := (show 4565311649∣shell 3041 3 by decide +kernel).trans h.root
  exact h.used 4565311649 3 5 p4565311649 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3049_2 {n : ℕ} (h : Ledger n 3049 2) : False := by
  have h0 : 1972777∣n := (show 1972777∣shell 3049 2 by decide +kernel).trans h.root
  exact h.used 1972777 31 991 p1972777 h0 (by decide +kernel) p31 p991 (by decide) (by decide) (by decide +kernel)

private theorem row3049_3 {n : ℕ} (h : Ledger n 3049 3) : False :=
  h.low (d:=17)

private theorem row3061_2 {n : ℕ} (h : Ledger n 3061 2) : False :=
  h.low (d:=41)

private theorem row3061_3 {n : ℕ} (h : Ledger n 3061 3) : False :=
  h.low (d:=193)

private theorem row3067_2 {n : ℕ} (h : Ledger n 3067 2) : False := by
  have h0 : 40961∣n := (show 40961∣shell 3067 2 by decide +kernel).trans h.root
  exact h.used 40961 3 5 p40961 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3067_3 {n : ℕ} (h : Ledger n 3067 3) : False :=
  h.low (d:=17)

private theorem row3079_2 {n : ℕ} (h : Ledger n 3079 2) : False :=
  h.low (d:=17)

private theorem row3079_3 {n : ℕ} (h : Ledger n 3079 3) : False := by
  have h0 : 4289∣n := (show 4289∣shell 3079 3 by decide +kernel).trans h.root
  exact h.used 4289 3 5 p4289 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3109_2 {n : ℕ} (h : Ledger n 3109 2) : False :=
  h.low (d:=17)

private theorem row3109_3 {n : ℕ} (h : Ledger n 3109 3) : False := by
  have h0 : 272619736561∣n := (show 272619736561∣shell 3109 3 by decide +kernel).trans h.root
  have h1 := h.next 272619736561 136309868281 p272619736561 h0 (by decide +kernel) p136309868281 (by decide) (by decide +kernel)
  exact h.used 136309868281 7 223 p136309868281 h1 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row3121_2 {n : ℕ} (h : Ledger n 3121 2) : False := by
  have h0 : 23833∣n := (show 23833∣shell 3121 2 by decide +kernel).trans h.root
  have child := h.next 23833 17 p23833 h0 (by decide +kernel) p17 (by decide) (by decide +kernel)
  exact (by decide : 17∉smallPrimes) (h.small 17 p17 child (by decide))

private theorem row3121_3 {n : ℕ} (h : Ledger n 3121 3) : False :=
  h.low (d:=17)

theorem span2878 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2878≤z) (hi : z<3134) : False := by
  have table : ∀i : Fin 256, Allowed (2878+i.val) →
      2878+i.val=2897 ∨ 2878+i.val=2953 ∨ 2878+i.val=2957 ∨ 2878+i.val=2971 ∨ 2878+i.val=3001 ∨ 2878+i.val=3011 ∨ 2878+i.val=3019 ∨ 2878+i.val=3037 ∨ 2878+i.val=3041 ∨ 2878+i.val=3049 ∨ 2878+i.val=3061 ∨ 2878+i.val=3067 ∨ 2878+i.val=3079 ∨ 2878+i.val=3109 ∨ 2878+i.val=3121 := by decide +kernel
  let i : Fin 256 := ⟨z-2878,by omega⟩
  have eq : 2878+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row2897_2 h
    · exact row2897_3 h
  · rcases hb with rfl|rfl
    · exact row2953_2 h
    · exact row2953_3 h
  · rcases hb with rfl|rfl
    · exact row2957_2 h
    · exact row2957_3 h
  · rcases hb with rfl|rfl
    · exact row2971_2 h
    · exact row2971_3 h
  · rcases hb with rfl|rfl
    · exact row3001_2 h
    · exact row3001_3 h
  · rcases hb with rfl|rfl
    · exact row3011_2 h
    · exact row3011_3 h
  · rcases hb with rfl|rfl
    · exact row3019_2 h
    · exact row3019_3 h
  · rcases hb with rfl|rfl
    · exact row3037_2 h
    · exact row3037_3 h
  · rcases hb with rfl|rfl
    · exact row3041_2 h
    · exact row3041_3 h
  · rcases hb with rfl|rfl
    · exact row3049_2 h
    · exact row3049_3 h
  · rcases hb with rfl|rfl
    · exact row3061_2 h
    · exact row3061_3 h
  · rcases hb with rfl|rfl
    · exact row3067_2 h
    · exact row3067_3 h
  · rcases hb with rfl|rfl
    · exact row3079_2 h
    · exact row3079_3 h
  · rcases hb with rfl|rfl
    · exact row3109_2 h
    · exact row3109_3 h
  · rcases hb with rfl|rfl
    · exact row3121_2 h
    · exact row3121_3 h

private theorem row3137_2 {n : ℕ} (h : Ledger n 3137 2) : False :=
  h.low (d:=17)

private theorem row3137_3 {n : ℕ} (h : Ledger n 3137 3) : False := by
  have h0 : 1020955777∣n := (show 1020955777∣shell 3137 3 by decide +kernel).trans h.root
  have child := h.next 1020955777 353 p1020955777 h0 (by decide +kernel) p353 (by decide) (by decide +kernel)
  exact (by decide : 353∉smallPrimes) (h.small 353 p353 child (by decide))

private theorem row3163_2 {n : ℕ} (h : Ledger n 3163 2) : False :=
  h.low (d:=241)

private theorem row3163_3 {n : ℕ} (h : Ledger n 3163 3) : False := by
  have h0 : 18401∣n := (show 18401∣shell 3163 3 by decide +kernel).trans h.root
  exact h.used 18401 3 5 p18401 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3169_2 {n : ℕ} (h : Ledger n 3169 2) : False :=
  h.low (d:=521)

private theorem row3169_3 {n : ℕ} (h : Ledger n 3169 3) : False :=
  h.low (d:=17)

private theorem row3181_2 {n : ℕ} (h : Ledger n 3181 2) : False :=
  h.low (d:=17)

private theorem row3181_3 {n : ℕ} (h : Ledger n 3181 3) : False :=
  h.low (d:=2609)

private theorem row3187_2 {n : ℕ} (h : Ledger n 3187 2) : False :=
  h.low (d:=17)

private theorem row3187_3 {n : ℕ} (h : Ledger n 3187 3) : False := by
  have h0 : 19553∣n := (show 19553∣shell 3187 3 by decide +kernel).trans h.root
  exact h.used 19553 3 5 p19553 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3191_2 {n : ℕ} (h : Ledger n 3191 2) : False := by
  have h0 : 51841459657681∣n := (show 51841459657681∣shell 3191 2 by decide +kernel).trans h.root
  have child := h.next 51841459657681 1039 p51841459657681 h0 (by decide +kernel) p1039 (by decide) (by decide +kernel)
  exact (by decide : 1039∉smallPrimes) (h.small 1039 p1039 child (by decide))

private theorem row3191_3 {n : ℕ} (h : Ledger n 3191 3) : False :=
  h.low (d:=17)

private theorem row3251_2 {n : ℕ} (h : Ledger n 3251 2) : False :=
  h.low (d:=97)

private theorem row3251_3 {n : ℕ} (h : Ledger n 3251 3) : False := by
  have h0 : 6238867471966995629304138001∣n := (show 6238867471966995629304138001∣shell 3251 3 by decide +kernel).trans h.root
  have h1 := h.next 6238867471966995629304138001 14651557 p6238867471966995629304138001 h0 (by decide +kernel) p14651557 (by decide) (by decide +kernel)
  have h2 := h.next 14651557 7325779 p14651557 h1 (by decide +kernel) p7325779 (by decide) (by decide +kernel)
  exact h.used 7325779 5 19 p7325779 h2 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row3319_2 {n : ℕ} (h : Ledger n 3319 2) : False := by
  have h0 : 60673495204561∣n := (show 60673495204561∣shell 3319 2 by decide +kernel).trans h.root
  have h1 := h.next 60673495204561 3517 p60673495204561 h0 (by decide +kernel) p3517 (by decide) (by decide +kernel)
  have child := h.next 3517 1759 p3517 h1 (by decide +kernel) p1759 (by decide) (by decide +kernel)
  exact (by decide : 1759∉smallPrimes) (h.small 1759 p1759 child (by decide))

private theorem row3319_3 {n : ℕ} (h : Ledger n 3319 3) : False :=
  h.low (d:=113)

private theorem row3323_2 {n : ℕ} (h : Ledger n 3323 2) : False :=
  h.low (d:=17)

private theorem row3323_3 {n : ℕ} (h : Ledger n 3323 3) : False := by
  have h0 : 7433831871304980212936333041∣n := (show 7433831871304980212936333041∣shell 3323 3 by decide +kernel).trans h.root
  exact h.used 7433831871304980212936333041 7 223 p7433831871304980212936333041 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row3331_2 {n : ℕ} (h : Ledger n 3331 2) : False :=
  h.low (d:=97)

private theorem row3331_3 {n : ℕ} (h : Ledger n 3331 3) : False :=
  h.low (d:=193)

theorem span3134 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3134≤z) (hi : z<3390) : False := by
  have table : ∀i : Fin 256, Allowed (3134+i.val) →
      3134+i.val=3137 ∨ 3134+i.val=3163 ∨ 3134+i.val=3169 ∨ 3134+i.val=3181 ∨ 3134+i.val=3187 ∨ 3134+i.val=3191 ∨ 3134+i.val=3251 ∨ 3134+i.val=3319 ∨ 3134+i.val=3323 ∨ 3134+i.val=3331 := by decide +kernel
  let i : Fin 256 := ⟨z-3134,by omega⟩
  have eq : 3134+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row3137_2 h
    · exact row3137_3 h
  · rcases hb with rfl|rfl
    · exact row3163_2 h
    · exact row3163_3 h
  · rcases hb with rfl|rfl
    · exact row3169_2 h
    · exact row3169_3 h
  · rcases hb with rfl|rfl
    · exact row3181_2 h
    · exact row3181_3 h
  · rcases hb with rfl|rfl
    · exact row3187_2 h
    · exact row3187_3 h
  · rcases hb with rfl|rfl
    · exact row3191_2 h
    · exact row3191_3 h
  · rcases hb with rfl|rfl
    · exact row3251_2 h
    · exact row3251_3 h
  · rcases hb with rfl|rfl
    · exact row3319_2 h
    · exact row3319_3 h
  · rcases hb with rfl|rfl
    · exact row3323_2 h
    · exact row3323_3 h
  · rcases hb with rfl|rfl
    · exact row3331_2 h
    · exact row3331_3 h

private theorem row3391_2 {n : ℕ} (h : Ledger n 3391 2) : False :=
  h.low (d:=17)

private theorem row3391_3 {n : ℕ} (h : Ledger n 3391 3) : False :=
  h.low (d:=577)

private theorem row3407_2 {n : ℕ} (h : Ledger n 3407 2) : False := by
  have h0 : 67368757653601∣n := (show 67368757653601∣shell 3407 2 by decide +kernel).trans h.root
  have h1 := h.next 67368757653601 33684378826801 p67368757653601 h0 (by decide +kernel) p33684378826801 (by decide) (by decide +kernel)
  have child := h.next 33684378826801 11 p33684378826801 h1 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row3407_3 {n : ℕ} (h : Ledger n 3407 3) : False :=
  h.low (d:=17)

private theorem row3491_2 {n : ℕ} (h : Ledger n 3491 2) : False := by
  have h0 : 1257953∣n := (show 1257953∣shell 3491 2 by decide +kernel).trans h.root
  exact h.used 1257953 3 5 p1257953 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3491_3 {n : ℕ} (h : Ledger n 3491 3) : False :=
  h.low (d:=17)

private theorem row3499_2 {n : ℕ} (h : Ledger n 3499 2) : False :=
  h.low (d:=41)

private theorem row3499_3 {n : ℕ} (h : Ledger n 3499 3) : False :=
  h.low (d:=17)

private theorem row3527_2 {n : ℕ} (h : Ledger n 3527 2) : False :=
  h.low (d:=17)

private theorem row3527_3 {n : ℕ} (h : Ledger n 3527 3) : False :=
  h.low (d:=577)

private theorem row3529_2 {n : ℕ} (h : Ledger n 3529 2) : False :=
  h.low (d:=41)

private theorem row3529_3 {n : ℕ} (h : Ledger n 3529 3) : False :=
  h.low (d:=17)

private theorem row3581_2 {n : ℕ} (h : Ledger n 3581 2) : False :=
  h.low (d:=41)

private theorem row3581_3 {n : ℕ} (h : Ledger n 3581 3) : False :=
  h.low (d:=17)

private theorem row3607_2 {n : ℕ} (h : Ledger n 3607 2) : False :=
  h.low (d:=241)

private theorem row3607_3 {n : ℕ} (h : Ledger n 3607 3) : False :=
  h.low (d:=17)

theorem span3390 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3390≤z) (hi : z<3646) : False := by
  have table : ∀i : Fin 256, Allowed (3390+i.val) →
      3390+i.val=3391 ∨ 3390+i.val=3407 ∨ 3390+i.val=3491 ∨ 3390+i.val=3499 ∨ 3390+i.val=3527 ∨ 3390+i.val=3529 ∨ 3390+i.val=3581 ∨ 3390+i.val=3607 := by decide +kernel
  let i : Fin 256 := ⟨z-3390,by omega⟩
  have eq : 3390+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row3391_2 h
    · exact row3391_3 h
  · rcases hb with rfl|rfl
    · exact row3407_2 h
    · exact row3407_3 h
  · rcases hb with rfl|rfl
    · exact row3491_2 h
    · exact row3491_3 h
  · rcases hb with rfl|rfl
    · exact row3499_2 h
    · exact row3499_3 h
  · rcases hb with rfl|rfl
    · exact row3527_2 h
    · exact row3527_3 h
  · rcases hb with rfl|rfl
    · exact row3529_2 h
    · exact row3529_3 h
  · rcases hb with rfl|rfl
    · exact row3581_2 h
    · exact row3581_3 h
  · rcases hb with rfl|rfl
    · exact row3607_2 h
    · exact row3607_3 h

private theorem row3671_2 {n : ℕ} (h : Ledger n 3671 2) : False := by
  have h0 : 90804535745041∣n := (show 90804535745041∣shell 3671 2 by decide +kernel).trans h.root
  exact h.used 90804535745041 7 223 p90804535745041 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row3671_3 {n : ℕ} (h : Ledger n 3671 3) : False := by
  have h0 : 34033∣n := (show 34033∣shell 3671 3 by decide +kernel).trans h.root
  exact h.used 34033 7 223 p34033 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row3697_2 {n : ℕ} (h : Ledger n 3697 2) : False :=
  h.low (d:=17)

private theorem row3697_3 {n : ℕ} (h : Ledger n 3697 3) : False := by
  have h0 : 226433∣n := (show 226433∣shell 3697 3 by decide +kernel).trans h.root
  exact h.used 226433 3 5 p226433 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3709_2 {n : ℕ} (h : Ledger n 3709 2) : False :=
  h.low (d:=137)

private theorem row3709_3 {n : ℕ} (h : Ledger n 3709 3) : False :=
  h.low (d:=17)

private theorem row3739_2 {n : ℕ} (h : Ledger n 3739 2) : False := by
  have h0 : 97721891587321∣n := (show 97721891587321∣shell 3739 2 by decide +kernel).trans h.root
  exact h.used 97721891587321 31 991 p97721891587321 h0 (by decide +kernel) p31 p991 (by decide) (by decide) (by decide +kernel)

private theorem row3739_3 {n : ℕ} (h : Ledger n 3739 3) : False := by
  have h0 : 26801633∣n := (show 26801633∣shell 3739 3 by decide +kernel).trans h.root
  exact h.used 26801633 3 5 p26801633 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3769_2 {n : ℕ} (h : Ledger n 3769 2) : False :=
  h.low (d:=41)

private theorem row3769_3 {n : ℕ} (h : Ledger n 3769 3) : False :=
  h.low (d:=17)

private theorem row3797_2 {n : ℕ} (h : Ledger n 3797 2) : False := by
  have h0 : 5081∣n := (show 5081∣shell 3797 2 by decide +kernel).trans h.root
  exact h.used 5081 3 5 p5081 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3797_3 {n : ℕ} (h : Ledger n 3797 3) : False :=
  h.low (d:=17)

private theorem row3833_2 {n : ℕ} (h : Ledger n 3833 2) : False :=
  h.low (d:=17)

private theorem row3833_3 {n : ℕ} (h : Ledger n 3833 3) : False :=
  h.low (d:=193)

private theorem row3863_2 {n : ℕ} (h : Ledger n 3863 2) : False :=
  h.low (d:=457)

private theorem row3863_3 {n : ℕ} (h : Ledger n 3863 3) : False :=
  h.low (d:=193)

private theorem row3877_2 {n : ℕ} (h : Ledger n 3877 2) : False :=
  h.low (d:=137)

private theorem row3877_3 {n : ℕ} (h : Ledger n 3877 3) : False :=
  h.low (d:=113)

theorem span3646 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3646≤z) (hi : z<3902) : False := by
  have table : ∀i : Fin 256, Allowed (3646+i.val) →
      3646+i.val=3671 ∨ 3646+i.val=3697 ∨ 3646+i.val=3709 ∨ 3646+i.val=3739 ∨ 3646+i.val=3769 ∨ 3646+i.val=3797 ∨ 3646+i.val=3833 ∨ 3646+i.val=3863 ∨ 3646+i.val=3877 := by decide +kernel
  let i : Fin 256 := ⟨z-3646,by omega⟩
  have eq : 3646+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row3671_2 h
    · exact row3671_3 h
  · rcases hb with rfl|rfl
    · exact row3697_2 h
    · exact row3697_3 h
  · rcases hb with rfl|rfl
    · exact row3709_2 h
    · exact row3709_3 h
  · rcases hb with rfl|rfl
    · exact row3739_2 h
    · exact row3739_3 h
  · rcases hb with rfl|rfl
    · exact row3769_2 h
    · exact row3769_3 h
  · rcases hb with rfl|rfl
    · exact row3797_2 h
    · exact row3797_3 h
  · rcases hb with rfl|rfl
    · exact row3833_2 h
    · exact row3833_3 h
  · rcases hb with rfl|rfl
    · exact row3863_2 h
    · exact row3863_3 h
  · rcases hb with rfl|rfl
    · exact row3877_2 h
    · exact row3877_3 h

private theorem row3911_2 {n : ℕ} (h : Ledger n 3911 2) : False :=
  h.low (d:=113)

private theorem row3911_3 {n : ℕ} (h : Ledger n 3911 3) : False := by
  have h0 : 11126021519009∣n := (show 11126021519009∣shell 3911 3 by decide +kernel).trans h.root
  exact h.used 11126021519009 3 5 p11126021519009 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3917_2 {n : ℕ} (h : Ledger n 3917 2) : False := by
  have h0 : 117702121433161∣n := (show 117702121433161∣shell 3917 2 by decide +kernel).trans h.root
  exact h.used 117702121433161 7 223 p117702121433161 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row3917_3 {n : ℕ} (h : Ledger n 3917 3) : False :=
  h.low (d:=17)

private theorem row3947_2 {n : ℕ} (h : Ledger n 3947 2) : False := by
  have h0 : 206177∣n := (show 206177∣shell 3947 2 by decide +kernel).trans h.root
  exact h.used 206177 3 5 p206177 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3947_3 {n : ℕ} (h : Ledger n 3947 3) : False :=
  h.low (d:=17)

private theorem row3967_2 {n : ℕ} (h : Ledger n 3967 2) : False := by
  have h0 : 123827985096961∣n := (show 123827985096961∣shell 3967 2 by decide +kernel).trans h.root
  have h1 := h.next 123827985096961 61913992548481 p123827985096961 h0 (by decide +kernel) p61913992548481 (by decide) (by decide +kernel)
  have h2 := h.next 61913992548481 5471 p61913992548481 h1 (by decide +kernel) p5471 (by decide) (by decide +kernel)
  exact h.used 5471 3 5 p5471 h2 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row3967_3 {n : ℕ} (h : Ledger n 3967 3) : False :=
  h.low (d:=17)

private theorem row4027_2 {n : ℕ} (h : Ledger n 4027 2) : False :=
  h.low (d:=17)

private theorem row4027_3 {n : ℕ} (h : Ledger n 4027 3) : False := by
  have h0 : 9281∣n := (show 9281∣shell 4027 3 by decide +kernel).trans h.root
  exact h.used 9281 3 5 p9281 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row4051_2 {n : ℕ} (h : Ledger n 4051 2) : False := by
  have h0 : 134653912590601∣n := (show 134653912590601∣shell 4051 2 by decide +kernel).trans h.root
  have h1 := h.next 134653912590601 67326956295301 p134653912590601 h0 (by decide +kernel) p67326956295301 (by decide) (by decide +kernel)
  have child := h.next 67326956295301 11 p67326956295301 h1 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row4051_3 {n : ℕ} (h : Ledger n 4051 3) : False :=
  h.low (d:=17)

private theorem row4091_2 {n : ℕ} (h : Ledger n 4091 2) : False :=
  h.low (d:=2753)

private theorem row4091_3 {n : ℕ} (h : Ledger n 4091 3) : False :=
  h.low (d:=17)

private theorem row4111_2 {n : ℕ} (h : Ledger n 4111 2) : False :=
  h.low (d:=2833)

private theorem row4111_3 {n : ℕ} (h : Ledger n 4111 3) : False :=
  h.low (d:=17)

theorem span3902 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3902≤z) (hi : z<4158) : False := by
  have table : ∀i : Fin 256, Allowed (3902+i.val) →
      3902+i.val=3911 ∨ 3902+i.val=3917 ∨ 3902+i.val=3947 ∨ 3902+i.val=3967 ∨ 3902+i.val=4027 ∨ 3902+i.val=4051 ∨ 3902+i.val=4091 ∨ 3902+i.val=4111 := by decide +kernel
  let i : Fin 256 := ⟨z-3902,by omega⟩
  have eq : 3902+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row3911_2 h
    · exact row3911_3 h
  · rcases hb with rfl|rfl
    · exact row3917_2 h
    · exact row3917_3 h
  · rcases hb with rfl|rfl
    · exact row3947_2 h
    · exact row3947_3 h
  · rcases hb with rfl|rfl
    · exact row3967_2 h
    · exact row3967_3 h
  · rcases hb with rfl|rfl
    · exact row4027_2 h
    · exact row4027_3 h
  · rcases hb with rfl|rfl
    · exact row4051_2 h
    · exact row4051_3 h
  · rcases hb with rfl|rfl
    · exact row4091_2 h
    · exact row4091_3 h
  · rcases hb with rfl|rfl
    · exact row4111_2 h
    · exact row4111_3 h

private theorem row4159_2 {n : ℕ} (h : Ledger n 4159 2) : False :=
  h.low (d:=2609)

private theorem row4159_3 {n : ℕ} (h : Ledger n 4159 3) : False :=
  h.low (d:=17)

private theorem row4177_2 {n : ℕ} (h : Ledger n 4177 2) : False := by
  have h0 : 152204644617121∣n := (show 152204644617121∣shell 4177 2 by decide +kernel).trans h.root
  have child := h.next 152204644617121 37 p152204644617121 h0 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row4177_3 {n : ℕ} (h : Ledger n 4177 3) : False :=
  h.low (d:=17)

private theorem row4211_2 {n : ℕ} (h : Ledger n 4211 2) : False :=
  h.low (d:=521)

private theorem row4211_3 {n : ℕ} (h : Ledger n 4211 3) : False :=
  h.low (d:=17)

private theorem row4231_2 {n : ℕ} (h : Ledger n 4231 2) : False :=
  h.low (d:=17)

private theorem row4231_3 {n : ℕ} (h : Ledger n 4231 3) : False :=
  h.low (d:=1697)

private theorem row4241_2 {n : ℕ} (h : Ledger n 4241 2) : False :=
  h.low (d:=17)

private theorem row4241_3 {n : ℕ} (h : Ledger n 4241 3) : False :=
  h.low (d:=97)

private theorem row4253_2 {n : ℕ} (h : Ledger n 4253 2) : False := by
  have h0 : 4513∣n := (show 4513∣shell 4253 2 by decide +kernel).trans h.root
  have child := h.next 4513 37 p4513 h0 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row4253_3 {n : ℕ} (h : Ledger n 4253 3) : False :=
  h.low (d:=17)

private theorem row4261_2 {n : ℕ} (h : Ledger n 4261 2) : False :=
  h.low (d:=41)

private theorem row4261_3 {n : ℕ} (h : Ledger n 4261 3) : False :=
  h.low (d:=17)

private theorem row4339_2 {n : ℕ} (h : Ledger n 4339 2) : False :=
  h.low (d:=3001)

private theorem row4339_3 {n : ℕ} (h : Ledger n 4339 3) : False :=
  h.low (d:=1409)

private theorem row4357_2 {n : ℕ} (h : Ledger n 4357 2) : False := by
  have h0 : 180185667967801∣n := (show 180185667967801∣shell 4357 2 by decide +kernel).trans h.root
  exact h.used 180185667967801 7 223 p180185667967801 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row4357_3 {n : ℕ} (h : Ledger n 4357 3) : False :=
  h.low (d:=17)

private theorem row4373_2 {n : ℕ} (h : Ledger n 4373 2) : False :=
  h.low (d:=41)

private theorem row4373_3 {n : ℕ} (h : Ledger n 4373 3) : False :=
  h.low (d:=97)

theorem span4158 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4158≤z) (hi : z<4414) : False := by
  have table : ∀i : Fin 256, Allowed (4158+i.val) →
      4158+i.val=4159 ∨ 4158+i.val=4177 ∨ 4158+i.val=4211 ∨ 4158+i.val=4231 ∨ 4158+i.val=4241 ∨ 4158+i.val=4253 ∨ 4158+i.val=4261 ∨ 4158+i.val=4339 ∨ 4158+i.val=4357 ∨ 4158+i.val=4373 := by decide +kernel
  let i : Fin 256 := ⟨z-4158,by omega⟩
  have eq : 4158+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row4159_2 h
    · exact row4159_3 h
  · rcases hb with rfl|rfl
    · exact row4177_2 h
    · exact row4177_3 h
  · rcases hb with rfl|rfl
    · exact row4211_2 h
    · exact row4211_3 h
  · rcases hb with rfl|rfl
    · exact row4231_2 h
    · exact row4231_3 h
  · rcases hb with rfl|rfl
    · exact row4241_2 h
    · exact row4241_3 h
  · rcases hb with rfl|rfl
    · exact row4253_2 h
    · exact row4253_3 h
  · rcases hb with rfl|rfl
    · exact row4261_2 h
    · exact row4261_3 h
  · rcases hb with rfl|rfl
    · exact row4339_2 h
    · exact row4339_3 h
  · rcases hb with rfl|rfl
    · exact row4357_2 h
    · exact row4357_3 h
  · rcases hb with rfl|rfl
    · exact row4373_2 h
    · exact row4373_3 h

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row4421_2 {n : ℕ} (h : Ledger n 4421 2) : False := by
  have h0 : 428161∣n := (show 428161∣shell 4421 2 by decide +kernel).trans h.root
  exact h.used 428161 7 223 p428161 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row4421_3 {n : ℕ} (h : Ledger n 4421 3) : False :=
  h.low (d:=337)

private theorem row4447_2 {n : ℕ} (h : Ledger n 4447 2) : False := by
  have h0 : 195541310802241∣n := (show 195541310802241∣shell 4447 2 by decide +kernel).trans h.root
  have h1 := h.next 195541310802241 2075257 p195541310802241 h0 (by decide +kernel) p2075257 (by decide) (by decide +kernel)
  have child := h.next 2075257 17 p2075257 h1 (by decide +kernel) p17 (by decide) (by decide +kernel)
  exact (by decide : 17∉smallPrimes) (h.small 17 p17 child (by decide))

private theorem row4447_3 {n : ℕ} (h : Ledger n 4447 3) : False :=
  h.low (d:=17)

private theorem row4457_2 {n : ℕ} (h : Ledger n 4457 2) : False := by
  have h0 : 197306112896401∣n := (show 197306112896401∣shell 4457 2 by decide +kernel).trans h.root
  have h1 := h.next 197306112896401 98653056448201 p197306112896401 h0 (by decide +kernel) p98653056448201 (by decide) (by decide +kernel)
  have h2 := h.next 98653056448201 49326528224101 p98653056448201 h1 (by decide +kernel) p49326528224101 (by decide) (by decide +kernel)
  have child := h.next 49326528224101 1697 p49326528224101 h2 (by decide +kernel) p1697 (by decide) (by decide +kernel)
  exact (by decide : 1697∉smallPrimes) (h.small 1697 p1697 child (by decide))

private theorem row4457_3 {n : ℕ} (h : Ledger n 4457 3) : False :=
  h.low (d:=17)

private theorem row4463_2 {n : ℕ} (h : Ledger n 4463 2) : False :=
  h.low (d:=17)

private theorem row4463_3 {n : ℕ} (h : Ledger n 4463 3) : False := by
  have h0 : 2007689329∣n := (show 2007689329∣shell 4463 3 by decide +kernel).trans h.root
  exact h.used 2007689329 5 19 p2007689329 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row4481_2 {n : ℕ} (h : Ledger n 4481 2) : False :=
  h.low (d:=1217)

private theorem row4481_3 {n : ℕ} (h : Ledger n 4481 3) : False :=
  h.low (d:=17)

private theorem row4493_2 {n : ℕ} (h : Ledger n 4493 2) : False :=
  h.low (d:=1601)

private theorem row4493_3 {n : ℕ} (h : Ledger n 4493 3) : False :=
  h.low (d:=17)

private theorem row4507_2 {n : ℕ} (h : Ledger n 4507 2) : False :=
  h.low (d:=17)

private theorem row4507_3 {n : ℕ} (h : Ledger n 4507 3) : False :=
  h.low (d:=2753)

private theorem row4567_2 {n : ℕ} (h : Ledger n 4567 2) : False := by
  have h0 : 217517423692561∣n := (show 217517423692561∣shell 4567 2 by decide +kernel).trans h.root
  exact h.used 217517423692561 7 223 p217517423692561 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row4567_3 {n : ℕ} (h : Ledger n 4567 3) : False :=
  h.low (d:=17)

private theorem row4591_2 {n : ℕ} (h : Ledger n 4591 2) : False :=
  h.low (d:=89)

private theorem row4591_3 {n : ℕ} (h : Ledger n 4591 3) : False :=
  h.low (d:=113)

private theorem row4621_2 {n : ℕ} (h : Ledger n 4621 2) : False :=
  h.low (d:=73)

private theorem row4621_3 {n : ℕ} (h : Ledger n 4621 3) : False :=
  h.low (d:=17)

private theorem row4639_2 {n : ℕ} (h : Ledger n 4639 2) : False :=
  h.low (d:=17)

private theorem row4639_3 {n : ℕ} (h : Ledger n 4639 3) : False := by
  have h0 : 370241∣n := (show 370241∣shell 4639 3 by decide +kernel).trans h.root
  exact h.used 370241 3 5 p370241 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

theorem span4414 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4414≤z) (hi : z<4670) : False := by
  have table : ∀i : Fin 256, Allowed (4414+i.val) →
      4414+i.val=4421 ∨ 4414+i.val=4447 ∨ 4414+i.val=4457 ∨ 4414+i.val=4463 ∨ 4414+i.val=4481 ∨ 4414+i.val=4493 ∨ 4414+i.val=4507 ∨ 4414+i.val=4567 ∨ 4414+i.val=4591 ∨ 4414+i.val=4621 ∨ 4414+i.val=4639 := by decide +kernel
  let i : Fin 256 := ⟨z-4414,by omega⟩
  have eq : 4414+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row4421_2 h
    · exact row4421_3 h
  · rcases hb with rfl|rfl
    · exact row4447_2 h
    · exact row4447_3 h
  · rcases hb with rfl|rfl
    · exact row4457_2 h
    · exact row4457_3 h
  · rcases hb with rfl|rfl
    · exact row4463_2 h
    · exact row4463_3 h
  · rcases hb with rfl|rfl
    · exact row4481_2 h
    · exact row4481_3 h
  · rcases hb with rfl|rfl
    · exact row4493_2 h
    · exact row4493_3 h
  · rcases hb with rfl|rfl
    · exact row4507_2 h
    · exact row4507_3 h
  · rcases hb with rfl|rfl
    · exact row4567_2 h
    · exact row4567_3 h
  · rcases hb with rfl|rfl
    · exact row4591_2 h
    · exact row4591_3 h
  · rcases hb with rfl|rfl
    · exact row4621_2 h
    · exact row4621_3 h
  · rcases hb with rfl|rfl
    · exact row4639_2 h
    · exact row4639_3 h

private theorem row4673_2 {n : ℕ} (h : Ledger n 4673 2) : False :=
  h.low (d:=17)

private theorem row4673_3 {n : ℕ} (h : Ledger n 4673 3) : False :=
  h.low (d:=113)

private theorem row4801_2 {n : ℕ} (h : Ledger n 4801 2) : False := by
  have h0 : 265642053129601∣n := (show 265642053129601∣shell 4801 2 by decide +kernel).trans h.root
  have child := h.next 265642053129601 349 p265642053129601 h0 (by decide +kernel) p349 (by decide) (by decide +kernel)
  exact (by decide : 349∉smallPrimes) (h.small 349 p349 child (by decide))

private theorem row4801_3 {n : ℕ} (h : Ledger n 4801 3) : False :=
  h.low (d:=17)

private theorem row4817_2 {n : ℕ} (h : Ledger n 4817 2) : False :=
  h.low (d:=97)

private theorem row4817_3 {n : ℕ} (h : Ledger n 4817 3) : False :=
  h.low (d:=17)

private theorem row4831_2 {n : ℕ} (h : Ledger n 4831 2) : False := by
  have h0 : 13337∣n := (show 13337∣shell 4831 2 by decide +kernel).trans h.root
  exact h.used 13337 3 5 p13337 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row4831_3 {n : ℕ} (h : Ledger n 4831 3) : False :=
  h.low (d:=17)

private theorem row4861_2 {n : ℕ} (h : Ledger n 4861 2) : False := by
  have h0 : 8737∣n := (show 8737∣shell 4861 2 by decide +kernel).trans h.root
  have child := h.next 8737 17 p8737 h0 (by decide +kernel) p17 (by decide) (by decide +kernel)
  exact (by decide : 17∉smallPrimes) (h.small 17 p17 child (by decide))

private theorem row4861_3 {n : ℕ} (h : Ledger n 4861 3) : False := by
  have h0 : 31709089∣n := (show 31709089∣shell 4861 3 by decide +kernel).trans h.root
  exact h.used 31709089 5 19 p31709089 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row4871_2 {n : ℕ} (h : Ledger n 4871 2) : False :=
  h.low (d:=17)

private theorem row4871_3 {n : ℕ} (h : Ledger n 4871 3) : False := by
  have h0 : 2055953∣n := (show 2055953∣shell 4871 3 by decide +kernel).trans h.root
  exact h.used 2055953 3 5 p2055953 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row4877_2 {n : ℕ} (h : Ledger n 4877 2) : False :=
  h.low (d:=17)

private theorem row4877_3 {n : ℕ} (h : Ledger n 4877 3) : False :=
  h.low (d:=97)

private theorem row4909_2 {n : ℕ} (h : Ledger n 4909 2) : False := by
  have h0 : 290363573577481∣n := (show 290363573577481∣shell 4909 2 by decide +kernel).trans h.root
  have child := h.next 290363573577481 211 p290363573577481 h0 (by decide +kernel) p211 (by decide) (by decide +kernel)
  exact (by decide : 211∉smallPrimes) (h.small 211 p211 child (by decide))

private theorem row4909_3 {n : ℕ} (h : Ledger n 4909 3) : False :=
  h.low (d:=337)

theorem span4670 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4670≤z) (hi : z<4926) : False := by
  have table : ∀i : Fin 256, Allowed (4670+i.val) →
      4670+i.val=4673 ∨ 4670+i.val=4801 ∨ 4670+i.val=4817 ∨ 4670+i.val=4831 ∨ 4670+i.val=4861 ∨ 4670+i.val=4871 ∨ 4670+i.val=4877 ∨ 4670+i.val=4909 := by decide +kernel
  let i : Fin 256 := ⟨z-4670,by omega⟩
  have eq : 4670+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row4673_2 h
    · exact row4673_3 h
  · rcases hb with rfl|rfl
    · exact row4801_2 h
    · exact row4801_3 h
  · rcases hb with rfl|rfl
    · exact row4817_2 h
    · exact row4817_3 h
  · rcases hb with rfl|rfl
    · exact row4831_2 h
    · exact row4831_3 h
  · rcases hb with rfl|rfl
    · exact row4861_2 h
    · exact row4861_3 h
  · rcases hb with rfl|rfl
    · exact row4871_2 h
    · exact row4871_3 h
  · rcases hb with rfl|rfl
    · exact row4877_2 h
    · exact row4877_3 h
  · rcases hb with rfl|rfl
    · exact row4909_2 h
    · exact row4909_3 h

private theorem row4951_2 {n : ℕ} (h : Ledger n 4951 2) : False := by
  have h0 : 147089∣n := (show 147089∣shell 4951 2 by decide +kernel).trans h.root
  exact h.used 147089 3 5 p147089 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row4951_3 {n : ℕ} (h : Ledger n 4951 3) : False := by
  have h0 : 180515049583689406175358304801∣n := (show 180515049583689406175358304801∣shell 4951 3 by decide +kernel).trans h.root
  exact h.used 180515049583689406175358304801 7 223 p180515049583689406175358304801 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row4967_2 {n : ℕ} (h : Ledger n 4967 2) : False :=
  h.low (d:=2953)

private theorem row4967_3 {n : ℕ} (h : Ledger n 4967 3) : False :=
  h.low (d:=17)

private theorem row4973_2 {n : ℕ} (h : Ledger n 4973 2) : False :=
  h.low (d:=17)

private theorem row4973_3 {n : ℕ} (h : Ledger n 4973 3) : False := by
  have h0 : 1213250151073∣n := (show 1213250151073∣shell 4973 3 by decide +kernel).trans h.root
  have child := h.next 1213250151073 13 p1213250151073 h0 (by decide +kernel) p13 (by decide) (by decide +kernel)
  exact (by decide : 13∉smallPrimes) (h.small 13 p13 child (by decide))

private theorem row4987_2 {n : ℕ} (h : Ledger n 4987 2) : False := by
  have h0 : 23041∣n := (show 23041∣shell 4987 2 by decide +kernel).trans h.root
  have child := h.next 23041 41 p23041 h0 (by decide +kernel) p41 (by decide) (by decide +kernel)
  exact (by decide : 41∉smallPrimes) (h.small 41 p41 child (by decide))

private theorem row4987_3 {n : ℕ} (h : Ledger n 4987 3) : False :=
  h.low (d:=17)

private theorem row5003_2 {n : ℕ} (h : Ledger n 5003 2) : False :=
  h.low (d:=313)

private theorem row5003_3 {n : ℕ} (h : Ledger n 5003 3) : False :=
  h.low (d:=17)

private theorem row5081_2 {n : ℕ} (h : Ledger n 5081 2) : False :=
  h.low (d:=17)

private theorem row5081_3 {n : ℕ} (h : Ledger n 5081 3) : False := by
  have h0 : 98737∣n := (show 98737∣shell 5081 3 by decide +kernel).trans h.root
  have h1 := h.next 98737 49369 p98737 h0 (by decide +kernel) p49369 (by decide) (by decide +kernel)
  exact h.used 49369 5 19 p49369 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row5087_2 {n : ℕ} (h : Ledger n 5087 2) : False :=
  h.low (d:=41)

private theorem row5087_3 {n : ℕ} (h : Ledger n 5087 3) : False := by
  have h0 : 54808417∣n := (show 54808417∣shell 5087 3 by decide +kernel).trans h.root
  exact h.used 54808417 7 223 p54808417 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row5153_2 {n : ℕ} (h : Ledger n 5153 2) : False :=
  h.low (d:=17)

private theorem row5153_3 {n : ℕ} (h : Ledger n 5153 3) : False :=
  h.low (d:=97)

private theorem row5167_2 {n : ℕ} (h : Ledger n 5167 2) : False :=
  h.low (d:=521)

private theorem row5167_3 {n : ℕ} (h : Ledger n 5167 3) : False := by
  have h0 : 238673∣n := (show 238673∣shell 5167 3 by decide +kernel).trans h.root
  exact h.used 238673 3 5 p238673 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5179_2 {n : ℕ} (h : Ledger n 5179 2) : False :=
  h.low (d:=353)

private theorem row5179_3 {n : ℕ} (h : Ledger n 5179 3) : False :=
  h.low (d:=17)

theorem span4926 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4926≤z) (hi : z<5182) : False := by
  have table : ∀i : Fin 256, Allowed (4926+i.val) →
      4926+i.val=4951 ∨ 4926+i.val=4967 ∨ 4926+i.val=4973 ∨ 4926+i.val=4987 ∨ 4926+i.val=5003 ∨ 4926+i.val=5081 ∨ 4926+i.val=5087 ∨ 4926+i.val=5153 ∨ 4926+i.val=5167 ∨ 4926+i.val=5179 := by decide +kernel
  let i : Fin 256 := ⟨z-4926,by omega⟩
  have eq : 4926+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row4951_2 h
    · exact row4951_3 h
  · rcases hb with rfl|rfl
    · exact row4967_2 h
    · exact row4967_3 h
  · rcases hb with rfl|rfl
    · exact row4973_2 h
    · exact row4973_3 h
  · rcases hb with rfl|rfl
    · exact row4987_2 h
    · exact row4987_3 h
  · rcases hb with rfl|rfl
    · exact row5003_2 h
    · exact row5003_3 h
  · rcases hb with rfl|rfl
    · exact row5081_2 h
    · exact row5081_3 h
  · rcases hb with rfl|rfl
    · exact row5087_2 h
    · exact row5087_3 h
  · rcases hb with rfl|rfl
    · exact row5153_2 h
    · exact row5153_3 h
  · rcases hb with rfl|rfl
    · exact row5167_2 h
    · exact row5167_3 h
  · rcases hb with rfl|rfl
    · exact row5179_2 h
    · exact row5179_3 h

private theorem row5227_2 {n : ℕ} (h : Ledger n 5227 2) : False :=
  h.low (d:=17)

private theorem row5227_3 {n : ℕ} (h : Ledger n 5227 3) : False := by
  have h0 : 31436129∣n := (show 31436129∣shell 5227 3 by decide +kernel).trans h.root
  exact h.used 31436129 3 5 p31436129 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5237_2 {n : ℕ} (h : Ledger n 5237 2) : False :=
  h.low (d:=1009)

private theorem row5237_3 {n : ℕ} (h : Ledger n 5237 3) : False := by
  have h0 : 35521∣n := (show 35521∣shell 5237 3 by decide +kernel).trans h.root
  have h1 := h.next 35521 17761 p35521 h0 (by decide +kernel) p17761 (by decide) (by decide +kernel)
  have child := h.next 17761 83 p17761 h1 (by decide +kernel) p83 (by decide) (by decide +kernel)
  exact (by decide : 83∉smallPrimes) (h.small 83 p83 child (by decide))

private theorem row5297_2 {n : ℕ} (h : Ledger n 5297 2) : False := by
  have h0 : 393631546143841∣n := (show 393631546143841∣shell 5297 2 by decide +kernel).trans h.root
  have h1 := h.next 393631546143841 21379 p393631546143841 h0 (by decide +kernel) p21379 (by decide) (by decide +kernel)
  exact h.used 21379 5 19 p21379 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row5297_3 {n : ℕ} (h : Ledger n 5297 3) : False :=
  h.low (d:=17)

private theorem row5303_2 {n : ℕ} (h : Ledger n 5303 2) : False :=
  h.low (d:=41)

private theorem row5303_3 {n : ℕ} (h : Ledger n 5303 3) : False := by
  have h0 : 14897∣n := (show 14897∣shell 5303 3 by decide +kernel).trans h.root
  exact h.used 14897 3 5 p14897 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5381_2 {n : ℕ} (h : Ledger n 5381 2) : False :=
  h.low (d:=17)

private theorem row5381_3 {n : ℕ} (h : Ledger n 5381 3) : False :=
  h.low (d:=1361)

private theorem row5419_2 {n : ℕ} (h : Ledger n 5419 2) : False := by
  have h0 : 64991321∣n := (show 64991321∣shell 5419 2 by decide +kernel).trans h.root
  exact h.used 64991321 3 5 p64991321 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5419_3 {n : ℕ} (h : Ledger n 5419 3) : False :=
  h.low (d:=593)

private theorem row5431_2 {n : ℕ} (h : Ledger n 5431 2) : False :=
  h.low (d:=17)

private theorem row5431_3 {n : ℕ} (h : Ledger n 5431 3) : False :=
  h.low (d:=193)

theorem span5182 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5182≤z) (hi : z<5438) : False := by
  have table : ∀i : Fin 256, Allowed (5182+i.val) →
      5182+i.val=5227 ∨ 5182+i.val=5237 ∨ 5182+i.val=5297 ∨ 5182+i.val=5303 ∨ 5182+i.val=5381 ∨ 5182+i.val=5419 ∨ 5182+i.val=5431 := by decide +kernel
  let i : Fin 256 := ⟨z-5182,by omega⟩
  have eq : 5182+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row5227_2 h
    · exact row5227_3 h
  · rcases hb with rfl|rfl
    · exact row5237_2 h
    · exact row5237_3 h
  · rcases hb with rfl|rfl
    · exact row5297_2 h
    · exact row5297_3 h
  · rcases hb with rfl|rfl
    · exact row5303_2 h
    · exact row5303_3 h
  · rcases hb with rfl|rfl
    · exact row5381_2 h
    · exact row5381_3 h
  · rcases hb with rfl|rfl
    · exact row5419_2 h
    · exact row5419_3 h
  · rcases hb with rfl|rfl
    · exact row5431_2 h
    · exact row5431_3 h

private theorem row5479_2 {n : ℕ} (h : Ledger n 5479 2) : False :=
  h.low (d:=97)

private theorem row5479_3 {n : ℕ} (h : Ledger n 5479 3) : False :=
  h.low (d:=17)

private theorem row5501_2 {n : ℕ} (h : Ledger n 5501 2) : False := by
  have h0 : 58073∣n := (show 58073∣shell 5501 2 by decide +kernel).trans h.root
  exact h.used 58073 3 5 p58073 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5501_3 {n : ℕ} (h : Ledger n 5501 3) : False :=
  h.low (d:=17)

private theorem row5507_2 {n : ℕ} (h : Ledger n 5507 2) : False := by
  have h0 : 60689∣n := (show 60689∣shell 5507 2 by decide +kernel).trans h.root
  exact h.used 60689 3 5 p60689 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5507_3 {n : ℕ} (h : Ledger n 5507 3) : False :=
  h.low (d:=1361)

private theorem row5531_2 {n : ℕ} (h : Ledger n 5531 2) : False :=
  h.low (d:=281)

private theorem row5531_3 {n : ℕ} (h : Ledger n 5531 3) : False :=
  h.low (d:=17)

private theorem row5557_2 {n : ℕ} (h : Ledger n 5557 2) : False :=
  h.low (d:=17)

private theorem row5557_3 {n : ℕ} (h : Ledger n 5557 3) : False := by
  have h0 : 323233∣n := (show 323233∣shell 5557 3 by decide +kernel).trans h.root
  have child := h.next 323233 29 p323233 h0 (by decide +kernel) p29 (by decide) (by decide +kernel)
  exact (by decide : 29∉smallPrimes) (h.small 29 p29 child (by decide))

private theorem row5573_2 {n : ℕ} (h : Ledger n 5573 2) : False :=
  h.low (d:=41)

private theorem row5573_3 {n : ℕ} (h : Ledger n 5573 3) : False :=
  h.low (d:=17)

private theorem row5581_2 {n : ℕ} (h : Ledger n 5581 2) : False :=
  h.low (d:=113)

private theorem row5581_3 {n : ℕ} (h : Ledger n 5581 3) : False :=
  h.low (d:=17)

private theorem row5659_2 {n : ℕ} (h : Ledger n 5659 2) : False :=
  h.low (d:=17)

private theorem row5659_3 {n : ℕ} (h : Ledger n 5659 3) : False := by
  have h0 : 120641∣n := (show 120641∣shell 5659 3 by decide +kernel).trans h.root
  exact h.used 120641 3 5 p120641 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

theorem span5438 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5438≤z) (hi : z<5694) : False := by
  have table : ∀i : Fin 256, Allowed (5438+i.val) →
      5438+i.val=5479 ∨ 5438+i.val=5501 ∨ 5438+i.val=5507 ∨ 5438+i.val=5531 ∨ 5438+i.val=5557 ∨ 5438+i.val=5573 ∨ 5438+i.val=5581 ∨ 5438+i.val=5659 := by decide +kernel
  let i : Fin 256 := ⟨z-5438,by omega⟩
  have eq : 5438+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row5479_2 h
    · exact row5479_3 h
  · rcases hb with rfl|rfl
    · exact row5501_2 h
    · exact row5501_3 h
  · rcases hb with rfl|rfl
    · exact row5507_2 h
    · exact row5507_3 h
  · rcases hb with rfl|rfl
    · exact row5531_2 h
    · exact row5531_3 h
  · rcases hb with rfl|rfl
    · exact row5557_2 h
    · exact row5557_3 h
  · rcases hb with rfl|rfl
    · exact row5573_2 h
    · exact row5573_3 h
  · rcases hb with rfl|rfl
    · exact row5581_2 h
    · exact row5581_3 h
  · rcases hb with rfl|rfl
    · exact row5659_2 h
    · exact row5659_3 h

private theorem row5741_2 {n : ℕ} (h : Ledger n 5741 2) : False := by
  have h0 : 18289∣n := (show 18289∣shell 5741 2 by decide +kernel).trans h.root
  exact h.used 18289 5 19 p18289 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row5741_3 {n : ℕ} (h : Ledger n 5741 3) : False :=
  h.low (d:=17)

private theorem row5749_2 {n : ℕ} (h : Ledger n 5749 2) : False := by
  have h0 : 546184333551001∣n := (show 546184333551001∣shell 5749 2 by decide +kernel).trans h.root
  have h1 := h.next 546184333551001 273092166775501 p546184333551001 h0 (by decide +kernel) p273092166775501 (by decide) (by decide +kernel)
  have h2 := h.next 273092166775501 3607 p273092166775501 h1 (by decide +kernel) p3607 (by decide) (by decide +kernel)
  have child := h.next 3607 11 p3607 h2 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row5749_3 {n : ℕ} (h : Ledger n 5749 3) : False :=
  h.low (d:=17)

private theorem row5783_2 {n : ℕ} (h : Ledger n 5783 2) : False := by
  have h0 : 25673∣n := (show 25673∣shell 5783 2 by decide +kernel).trans h.root
  exact h.used 25673 3 5 p25673 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5783_3 {n : ℕ} (h : Ledger n 5783 3) : False :=
  h.low (d:=17)

private theorem row5801_2 {n : ℕ} (h : Ledger n 5801 2) : False :=
  h.low (d:=3217)

private theorem row5801_3 {n : ℕ} (h : Ledger n 5801 3) : False := by
  have h0 : 641199135402615924239606983201∣n := (show 641199135402615924239606983201∣shell 5801 3 by decide +kernel).trans h.root
  exact h.used 641199135402615924239606983201 7 223 p641199135402615924239606983201 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row5807_2 {n : ℕ} (h : Ledger n 5807 2) : False :=
  h.low (d:=113)

private theorem row5807_3 {n : ℕ} (h : Ledger n 5807 3) : False :=
  h.low (d:=17)

private theorem row5813_2 {n : ℕ} (h : Ledger n 5813 2) : False :=
  h.low (d:=233)

private theorem row5813_3 {n : ℕ} (h : Ledger n 5813 3) : False :=
  h.low (d:=401)

private theorem row5839_2 {n : ℕ} (h : Ledger n 5839 2) : False :=
  h.low (d:=17)

private theorem row5839_3 {n : ℕ} (h : Ledger n 5839 3) : False := by
  have h0 : 17537857∣n := (show 17537857∣shell 5839 3 by decide +kernel).trans h.root
  have child := h.next 17537857 13 p17537857 h0 (by decide +kernel) p13 (by decide) (by decide +kernel)
  exact (by decide : 13∉smallPrimes) (h.small 13 p13 child (by decide))

private theorem row5843_2 {n : ℕ} (h : Ledger n 5843 2) : False := by
  have h0 : 26449∣n := (show 26449∣shell 5843 2 by decide +kernel).trans h.root
  exact h.used 26449 5 19 p26449 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row5843_3 {n : ℕ} (h : Ledger n 5843 3) : False :=
  h.low (d:=17)

private theorem row5851_2 {n : ℕ} (h : Ledger n 5851 2) : False := by
  have h0 : 268529∣n := (show 268529∣shell 5851 2 by decide +kernel).trans h.root
  exact h.used 268529 3 5 p268529 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row5851_3 {n : ℕ} (h : Ledger n 5851 3) : False :=
  h.low (d:=17)

theorem span5694 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5694≤z) (hi : z<5950) : False := by
  have table : ∀i : Fin 256, Allowed (5694+i.val) →
      5694+i.val=5741 ∨ 5694+i.val=5749 ∨ 5694+i.val=5783 ∨ 5694+i.val=5801 ∨ 5694+i.val=5807 ∨ 5694+i.val=5813 ∨ 5694+i.val=5839 ∨ 5694+i.val=5843 ∨ 5694+i.val=5851 := by decide +kernel
  let i : Fin 256 := ⟨z-5694,by omega⟩
  have eq : 5694+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row5741_2 h
    · exact row5741_3 h
  · rcases hb with rfl|rfl
    · exact row5749_2 h
    · exact row5749_3 h
  · rcases hb with rfl|rfl
    · exact row5783_2 h
    · exact row5783_3 h
  · rcases hb with rfl|rfl
    · exact row5801_2 h
    · exact row5801_3 h
  · rcases hb with rfl|rfl
    · exact row5807_2 h
    · exact row5807_3 h
  · rcases hb with rfl|rfl
    · exact row5813_2 h
    · exact row5813_3 h
  · rcases hb with rfl|rfl
    · exact row5839_2 h
    · exact row5839_3 h
  · rcases hb with rfl|rfl
    · exact row5843_2 h
    · exact row5843_3 h
  · rcases hb with rfl|rfl
    · exact row5851_2 h
    · exact row5851_3 h

private theorem row6011_2 {n : ℕ} (h : Ledger n 6011 2) : False := by
  have h0 : 652765083979321∣n := (show 652765083979321∣shell 6011 2 by decide +kernel).trans h.root
  have child := h.next 652765083979321 151 p652765083979321 h0 (by decide +kernel) p151 (by decide) (by decide +kernel)
  exact (by decide : 151∉smallPrimes) (h.small 151 p151 child (by decide))

private theorem row6011_3 {n : ℕ} (h : Ledger n 6011 3) : False :=
  h.low (d:=17)

private theorem row6037_2 {n : ℕ} (h : Ledger n 6037 2) : False :=
  h.low (d:=17)

private theorem row6037_3 {n : ℕ} (h : Ledger n 6037 3) : False :=
  h.low (d:=113)

private theorem row6079_2 {n : ℕ} (h : Ledger n 6079 2) : False := by
  have h0 : 682807963943041∣n := (show 682807963943041∣shell 6079 2 by decide +kernel).trans h.root
  exact h.used 682807963943041 7 223 p682807963943041 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row6079_3 {n : ℕ} (h : Ledger n 6079 3) : False :=
  h.low (d:=17)

private theorem row6121_2 {n : ℕ} (h : Ledger n 6121 2) : False :=
  h.low (d:=673)

private theorem row6121_3 {n : ℕ} (h : Ledger n 6121 3) : False :=
  h.low (d:=1249)

private theorem row6143_2 {n : ℕ} (h : Ledger n 6143 2) : False := by
  have h0 : 996601∣n := (show 996601∣shell 6143 2 by decide +kernel).trans h.root
  have h1 := h.next 996601 498301 p996601 h0 (by decide +kernel) p498301 (by decide) (by decide +kernel)
  exact h.used 498301 7 223 p498301 h1 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row6143_3 {n : ℕ} (h : Ledger n 6143 3) : False :=
  h.low (d:=17)

private theorem row6151_2 {n : ℕ} (h : Ledger n 6151 2) : False :=
  h.low (d:=337)

private theorem row6151_3 {n : ℕ} (h : Ledger n 6151 3) : False :=
  h.low (d:=17)

private theorem row6173_2 {n : ℕ} (h : Ledger n 6173 2) : False :=
  h.low (d:=17)

private theorem row6173_3 {n : ℕ} (h : Ledger n 6173 3) : False :=
  h.low (d:=113)

theorem span5950 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5950≤z) (hi : z<6206) : False := by
  have table : ∀i : Fin 256, Allowed (5950+i.val) →
      5950+i.val=6011 ∨ 5950+i.val=6037 ∨ 5950+i.val=6079 ∨ 5950+i.val=6121 ∨ 5950+i.val=6143 ∨ 5950+i.val=6151 ∨ 5950+i.val=6173 := by decide +kernel
  let i : Fin 256 := ⟨z-5950,by omega⟩
  have eq : 5950+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row6011_2 h
    · exact row6011_3 h
  · rcases hb with rfl|rfl
    · exact row6037_2 h
    · exact row6037_3 h
  · rcases hb with rfl|rfl
    · exact row6079_2 h
    · exact row6079_3 h
  · rcases hb with rfl|rfl
    · exact row6121_2 h
    · exact row6121_3 h
  · rcases hb with rfl|rfl
    · exact row6143_2 h
    · exact row6143_3 h
  · rcases hb with rfl|rfl
    · exact row6151_2 h
    · exact row6151_3 h
  · rcases hb with rfl|rfl
    · exact row6173_2 h
    · exact row6173_3 h

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row6211_2 {n : ℕ} (h : Ledger n 6211 2) : False := by
  have h0 : 744073986231721∣n := (show 744073986231721∣shell 6211 2 by decide +kernel).trans h.root
  have h1 := h.next 744073986231721 4663 p744073986231721 h0 (by decide +kernel) p4663 (by decide) (by decide +kernel)
  have child := h.next 4663 11 p4663 h1 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row6211_3 {n : ℕ} (h : Ledger n 6211 3) : False :=
  h.low (d:=17)

private theorem row6217_2 {n : ℕ} (h : Ledger n 6217 2) : False := by
  have h0 : 17877289∣n := (show 17877289∣shell 6217 2 by decide +kernel).trans h.root
  exact h.used 17877289 5 19 p17877289 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row6217_3 {n : ℕ} (h : Ledger n 6217 3) : False :=
  h.low (d:=17)

private theorem row6229_2 {n : ℕ} (h : Ledger n 6229 2) : False :=
  h.low (d:=41)

private theorem row6229_3 {n : ℕ} (h : Ledger n 6229 3) : False :=
  h.low (d:=17)

private theorem row6271_2 {n : ℕ} (h : Ledger n 6271 2) : False :=
  h.low (d:=17)

private theorem row6271_3 {n : ℕ} (h : Ledger n 6271 3) : False := by
  have h0 : 2735809∣n := (show 2735809∣shell 6271 3 by decide +kernel).trans h.root
  exact h.used 2735809 5 19 p2735809 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row6277_2 {n : ℕ} (h : Ledger n 6277 2) : False :=
  h.low (d:=2609)

private theorem row6277_3 {n : ℕ} (h : Ledger n 6277 3) : False :=
  h.low (d:=2417)

private theorem row6287_2 {n : ℕ} (h : Ledger n 6287 2) : False :=
  h.low (d:=41)

private theorem row6287_3 {n : ℕ} (h : Ledger n 6287 3) : False :=
  h.low (d:=17)

private theorem row6301_2 {n : ℕ} (h : Ledger n 6301 2) : False :=
  h.low (d:=977)

private theorem row6301_3 {n : ℕ} (h : Ledger n 6301 3) : False :=
  h.low (d:=17)

private theorem row6311_2 {n : ℕ} (h : Ledger n 6311 2) : False :=
  h.low (d:=41)

private theorem row6311_3 {n : ℕ} (h : Ledger n 6311 3) : False :=
  h.low (d:=1553)

private theorem row6353_2 {n : ℕ} (h : Ledger n 6353 2) : False :=
  h.low (d:=1489)

private theorem row6353_3 {n : ℕ} (h : Ledger n 6353 3) : False :=
  h.low (d:=17)

private theorem row6361_2 {n : ℕ} (h : Ledger n 6361 2) : False :=
  h.low (d:=73)

private theorem row6361_3 {n : ℕ} (h : Ledger n 6361 3) : False :=
  h.low (d:=17)

private theorem row6379_2 {n : ℕ} (h : Ledger n 6379 2) : False := by
  have h0 : 827904823636441∣n := (show 827904823636441∣shell 6379 2 by decide +kernel).trans h.root
  have h1 := h.next 827904823636441 413952411818221 p827904823636441 h0 (by decide +kernel) p413952411818221 (by decide) (by decide +kernel)
  have h2 := h.next 413952411818221 5741 p413952411818221 h1 (by decide +kernel) p5741 (by decide) (by decide +kernel)
  exact h.used 5741 3 5 p5741 h2 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row6379_3 {n : ℕ} (h : Ledger n 6379 3) : False := by
  have h0 : 393697∣n := (show 393697∣shell 6379 3 by decide +kernel).trans h.root
  have child := h.next 393697 101 p393697 h0 (by decide +kernel) p101 (by decide) (by decide +kernel)
  exact (by decide : 101∉smallPrimes) (h.small 101 p101 child (by decide))

private theorem row6421_2 {n : ℕ} (h : Ledger n 6421 2) : False :=
  h.low (d:=257)

private theorem row6421_3 {n : ℕ} (h : Ledger n 6421 3) : False :=
  h.low (d:=17)

private theorem row6427_2 {n : ℕ} (h : Ledger n 6427 2) : False :=
  h.low (d:=233)

private theorem row6427_3 {n : ℕ} (h : Ledger n 6427 3) : False :=
  h.low (d:=257)

theorem span6206 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6206≤z) (hi : z<6462) : False := by
  have table : ∀i : Fin 256, Allowed (6206+i.val) →
      6206+i.val=6211 ∨ 6206+i.val=6217 ∨ 6206+i.val=6229 ∨ 6206+i.val=6271 ∨ 6206+i.val=6277 ∨ 6206+i.val=6287 ∨ 6206+i.val=6301 ∨ 6206+i.val=6311 ∨ 6206+i.val=6353 ∨ 6206+i.val=6361 ∨ 6206+i.val=6379 ∨ 6206+i.val=6421 ∨ 6206+i.val=6427 := by decide +kernel
  let i : Fin 256 := ⟨z-6206,by omega⟩
  have eq : 6206+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row6211_2 h
    · exact row6211_3 h
  · rcases hb with rfl|rfl
    · exact row6217_2 h
    · exact row6217_3 h
  · rcases hb with rfl|rfl
    · exact row6229_2 h
    · exact row6229_3 h
  · rcases hb with rfl|rfl
    · exact row6271_2 h
    · exact row6271_3 h
  · rcases hb with rfl|rfl
    · exact row6277_2 h
    · exact row6277_3 h
  · rcases hb with rfl|rfl
    · exact row6287_2 h
    · exact row6287_3 h
  · rcases hb with rfl|rfl
    · exact row6301_2 h
    · exact row6301_3 h
  · rcases hb with rfl|rfl
    · exact row6311_2 h
    · exact row6311_3 h
  · rcases hb with rfl|rfl
    · exact row6353_2 h
    · exact row6353_3 h
  · rcases hb with rfl|rfl
    · exact row6361_2 h
    · exact row6361_3 h
  · rcases hb with rfl|rfl
    · exact row6379_2 h
    · exact row6379_3 h
  · rcases hb with rfl|rfl
    · exact row6421_2 h
    · exact row6421_3 h
  · rcases hb with rfl|rfl
    · exact row6427_2 h
    · exact row6427_3 h

private theorem row6521_2 {n : ℕ} (h : Ledger n 6521 2) : False :=
  h.low (d:=929)

private theorem row6521_3 {n : ℕ} (h : Ledger n 6521 3) : False :=
  h.low (d:=17)

private theorem row6547_2 {n : ℕ} (h : Ledger n 6547 2) : False :=
  h.low (d:=17)

private theorem row6547_3 {n : ℕ} (h : Ledger n 6547 3) : False := by
  have h0 : 88286578506289∣n := (show 88286578506289∣shell 6547 3 by decide +kernel).trans h.root
  exact h.used 88286578506289 5 19 p88286578506289 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row6551_2 {n : ℕ} (h : Ledger n 6551 2) : False :=
  h.low (d:=569)

private theorem row6551_3 {n : ℕ} (h : Ledger n 6551 3) : False :=
  h.low (d:=17)

private theorem row6563_2 {n : ℕ} (h : Ledger n 6563 2) : False :=
  h.low (d:=41)

private theorem row6563_3 {n : ℕ} (h : Ledger n 6563 3) : False :=
  h.low (d:=401)

private theorem row6691_2 {n : ℕ} (h : Ledger n 6691 2) : False :=
  h.low (d:=1361)

private theorem row6691_3 {n : ℕ} (h : Ledger n 6691 3) : False :=
  h.low (d:=17)

private theorem row6709_2 {n : ℕ} (h : Ledger n 6709 2) : False := by
  have h0 : 1012980702041881∣n := (show 1012980702041881∣shell 6709 2 by decide +kernel).trans h.root
  exact h.used 1012980702041881 7 223 p1012980702041881 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row6709_3 {n : ℕ} (h : Ledger n 6709 3) : False :=
  h.low (d:=17)

theorem span6462 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6462≤z) (hi : z<6718) : False := by
  have table : ∀i : Fin 256, Allowed (6462+i.val) →
      6462+i.val=6521 ∨ 6462+i.val=6547 ∨ 6462+i.val=6551 ∨ 6462+i.val=6563 ∨ 6462+i.val=6691 ∨ 6462+i.val=6709 := by decide +kernel
  let i : Fin 256 := ⟨z-6462,by omega⟩
  have eq : 6462+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row6521_2 h
    · exact row6521_3 h
  · rcases hb with rfl|rfl
    · exact row6547_2 h
    · exact row6547_3 h
  · rcases hb with rfl|rfl
    · exact row6551_2 h
    · exact row6551_3 h
  · rcases hb with rfl|rfl
    · exact row6563_2 h
    · exact row6563_3 h
  · rcases hb with rfl|rfl
    · exact row6691_2 h
    · exact row6691_3 h
  · rcases hb with rfl|rfl
    · exact row6709_2 h
    · exact row6709_3 h

private theorem row6737_2 {n : ℕ} (h : Ledger n 6737 2) : False := by
  have h0 : 270913∣n := (show 270913∣shell 6737 2 by decide +kernel).trans h.root
  exact h.used 270913 7 223 p270913 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row6737_3 {n : ℕ} (h : Ledger n 6737 3) : False :=
  h.low (d:=17)

private theorem row6761_2 {n : ℕ} (h : Ledger n 6761 2) : False :=
  h.low (d:=313)

private theorem row6761_3 {n : ℕ} (h : Ledger n 6761 3) : False :=
  h.low (d:=17)

private theorem row6803_2 {n : ℕ} (h : Ledger n 6803 2) : False :=
  h.low (d:=41)

private theorem row6803_3 {n : ℕ} (h : Ledger n 6803 3) : False :=
  h.low (d:=17)

private theorem row6841_2 {n : ℕ} (h : Ledger n 6841 2) : False :=
  h.low (d:=89)

private theorem row6841_3 {n : ℕ} (h : Ledger n 6841 3) : False :=
  h.low (d:=17)

private theorem row6857_2 {n : ℕ} (h : Ledger n 6857 2) : False :=
  h.low (d:=449)

private theorem row6857_3 {n : ℕ} (h : Ledger n 6857 3) : False :=
  h.low (d:=17)

private theorem row6961_2 {n : ℕ} (h : Ledger n 6961 2) : False :=
  h.low (d:=17)

private theorem row6961_3 {n : ℕ} (h : Ledger n 6961 3) : False := by
  have h0 : 14561∣n := (show 14561∣shell 6961 3 by decide +kernel).trans h.root
  exact h.used 14561 3 5 p14561 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row6967_2 {n : ℕ} (h : Ledger n 6967 2) : False :=
  h.low (d:=41)

private theorem row6967_3 {n : ℕ} (h : Ledger n 6967 3) : False :=
  h.low (d:=17)

private theorem row6971_2 {n : ℕ} (h : Ledger n 6971 2) : False := by
  have h0 : 199721∣n := (show 199721∣shell 6971 2 by decide +kernel).trans h.root
  exact h.used 199721 3 5 p199721 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row6971_3 {n : ℕ} (h : Ledger n 6971 3) : False :=
  h.low (d:=113)

theorem span6718 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6718≤z) (hi : z<6974) : False := by
  have table : ∀i : Fin 256, Allowed (6718+i.val) →
      6718+i.val=6737 ∨ 6718+i.val=6761 ∨ 6718+i.val=6803 ∨ 6718+i.val=6841 ∨ 6718+i.val=6857 ∨ 6718+i.val=6961 ∨ 6718+i.val=6967 ∨ 6718+i.val=6971 := by decide +kernel
  let i : Fin 256 := ⟨z-6718,by omega⟩
  have eq : 6718+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row6737_2 h
    · exact row6737_3 h
  · rcases hb with rfl|rfl
    · exact row6761_2 h
    · exact row6761_3 h
  · rcases hb with rfl|rfl
    · exact row6803_2 h
    · exact row6803_3 h
  · rcases hb with rfl|rfl
    · exact row6841_2 h
    · exact row6841_3 h
  · rcases hb with rfl|rfl
    · exact row6857_2 h
    · exact row6857_3 h
  · rcases hb with rfl|rfl
    · exact row6961_2 h
    · exact row6961_3 h
  · rcases hb with rfl|rfl
    · exact row6967_2 h
    · exact row6967_3 h
  · rcases hb with rfl|rfl
    · exact row6971_2 h
    · exact row6971_3 h

private theorem row7013_2 {n : ℕ} (h : Ledger n 7013 2) : False :=
  h.low (d:=17)

private theorem row7013_3 {n : ℕ} (h : Ledger n 7013 3) : False := by
  have h0 : 94231169∣n := (show 94231169∣shell 7013 3 by decide +kernel).trans h.root
  exact h.used 94231169 3 5 p94231169 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row7103_2 {n : ℕ} (h : Ledger n 7103 2) : False :=
  h.low (d:=73)

private theorem row7103_3 {n : ℕ} (h : Ledger n 7103 3) : False :=
  h.low (d:=17)

private theorem row7151_2 {n : ℕ} (h : Ledger n 7151 2) : False := by
  have h0 : 20216641∣n := (show 20216641∣shell 7151 2 by decide +kernel).trans h.root
  have child := h.next 20216641 83 p20216641 h0 (by decide +kernel) p83 (by decide) (by decide +kernel)
  exact (by decide : 83∉smallPrimes) (h.small 83 p83 child (by decide))

private theorem row7151_3 {n : ℕ} (h : Ledger n 7151 3) : False :=
  h.low (d:=17)

private theorem row7193_2 {n : ℕ} (h : Ledger n 7193 2) : False :=
  h.low (d:=17)

private theorem row7193_3 {n : ℕ} (h : Ledger n 7193 3) : False :=
  h.low (d:=433)

private theorem row7211_2 {n : ℕ} (h : Ledger n 7211 2) : False :=
  h.low (d:=97)

private theorem row7211_3 {n : ℕ} (h : Ledger n 7211 3) : False :=
  h.low (d:=17)

private theorem row7219_2 {n : ℕ} (h : Ledger n 7219 2) : False :=
  h.low (d:=41)

private theorem row7219_3 {n : ℕ} (h : Ledger n 7219 3) : False :=
  h.low (d:=17)

theorem span6974 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6974≤z) (hi : z<7230) : False := by
  have table : ∀i : Fin 256, Allowed (6974+i.val) →
      6974+i.val=7013 ∨ 6974+i.val=7103 ∨ 6974+i.val=7151 ∨ 6974+i.val=7193 ∨ 6974+i.val=7211 ∨ 6974+i.val=7219 := by decide +kernel
  let i : Fin 256 := ⟨z-6974,by omega⟩
  have eq : 6974+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row7013_2 h
    · exact row7013_3 h
  · rcases hb with rfl|rfl
    · exact row7103_2 h
    · exact row7103_3 h
  · rcases hb with rfl|rfl
    · exact row7151_2 h
    · exact row7151_3 h
  · rcases hb with rfl|rfl
    · exact row7193_2 h
    · exact row7193_3 h
  · rcases hb with rfl|rfl
    · exact row7211_2 h
    · exact row7211_3 h
  · rcases hb with rfl|rfl
    · exact row7219_2 h
    · exact row7219_3 h

private theorem row7283_2 {n : ℕ} (h : Ledger n 7283 2) : False := by
  have h0 : 172993∣n := (show 172993∣shell 7283 2 by decide +kernel).trans h.root
  have child := h.next 172993 67 p172993 h0 (by decide +kernel) p67 (by decide) (by decide +kernel)
  exact (by decide : 67∉smallPrimes) (h.small 67 p67 child (by decide))

private theorem row7283_3 {n : ℕ} (h : Ledger n 7283 3) : False :=
  h.low (d:=17)

private theorem row7297_2 {n : ℕ} (h : Ledger n 7297 2) : False :=
  h.low (d:=353)

private theorem row7297_3 {n : ℕ} (h : Ledger n 7297 3) : False :=
  h.low (d:=113)

private theorem row7369_2 {n : ℕ} (h : Ledger n 7369 2) : False :=
  h.low (d:=17)

private theorem row7369_3 {n : ℕ} (h : Ledger n 7369 3) : False := by
  have h0 : 4347488646554996077315997673121∣n := (show 4347488646554996077315997673121∣shell 7369 3 by decide +kernel).trans h.root
  exact h.used 4347488646554996077315997673121 7 223 p4347488646554996077315997673121 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row7411_2 {n : ℕ} (h : Ledger n 7411 2) : False := by
  have h0 : 1605761∣n := (show 1605761∣shell 7411 2 by decide +kernel).trans h.root
  exact h.used 1605761 3 5 p1605761 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row7411_3 {n : ℕ} (h : Ledger n 7411 3) : False :=
  h.low (d:=673)

private theorem row7451_2 {n : ℕ} (h : Ledger n 7451 2) : False := by
  have h0 : 4687686217∣n := (show 4687686217∣shell 7451 2 by decide +kernel).trans h.root
  have child := h.next 4687686217 157 p4687686217 h0 (by decide +kernel) p157 (by decide) (by decide +kernel)
  exact (by decide : 157∉smallPrimes) (h.small 157 p157 child (by decide))

private theorem row7451_3 {n : ℕ} (h : Ledger n 7451 3) : False :=
  h.low (d:=17)

theorem span7230 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7230≤z) (hi : z<7486) : False := by
  have table : ∀i : Fin 256, Allowed (7230+i.val) →
      7230+i.val=7283 ∨ 7230+i.val=7297 ∨ 7230+i.val=7369 ∨ 7230+i.val=7411 ∨ 7230+i.val=7451 := by decide +kernel
  let i : Fin 256 := ⟨z-7230,by omega⟩
  have eq : 7230+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row7283_2 h
    · exact row7283_3 h
  · rcases hb with rfl|rfl
    · exact row7297_2 h
    · exact row7297_3 h
  · rcases hb with rfl|rfl
    · exact row7369_2 h
    · exact row7369_3 h
  · rcases hb with rfl|rfl
    · exact row7411_2 h
    · exact row7411_3 h
  · rcases hb with rfl|rfl
    · exact row7451_2 h
    · exact row7451_3 h

private theorem row7487_2 {n : ℕ} (h : Ledger n 7487 2) : False := by
  have h0 : 51521∣n := (show 51521∣shell 7487 2 by decide +kernel).trans h.root
  exact h.used 51521 3 5 p51521 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row7487_3 {n : ℕ} (h : Ledger n 7487 3) : False :=
  h.low (d:=17)

private theorem row7507_2 {n : ℕ} (h : Ledger n 7507 2) : False :=
  h.low (d:=313)

private theorem row7507_3 {n : ℕ} (h : Ledger n 7507 3) : False :=
  h.low (d:=17)

private theorem row7523_2 {n : ℕ} (h : Ledger n 7523 2) : False :=
  h.low (d:=17)

private theorem row7523_3 {n : ℕ} (h : Ledger n 7523 3) : False :=
  h.low (d:=113)

private theorem row7537_2 {n : ℕ} (h : Ledger n 7537 2) : False := by
  have h0 : 4100177∣n := (show 4100177∣shell 7537 2 by decide +kernel).trans h.root
  exact h.used 4100177 3 5 p4100177 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row7537_3 {n : ℕ} (h : Ledger n 7537 3) : False :=
  h.low (d:=17)

private theorem row7547_2 {n : ℕ} (h : Ledger n 7547 2) : False :=
  h.low (d:=41)

private theorem row7547_3 {n : ℕ} (h : Ledger n 7547 3) : False :=
  h.low (d:=241)

private theorem row7561_2 {n : ℕ} (h : Ledger n 7561 2) : False :=
  h.low (d:=3313)

private theorem row7561_3 {n : ℕ} (h : Ledger n 7561 3) : False := by
  have h0 : 15137∣n := (show 15137∣shell 7561 3 by decide +kernel).trans h.root
  exact h.used 15137 3 5 p15137 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row7577_2 {n : ℕ} (h : Ledger n 7577 2) : False :=
  h.low (d:=89)

private theorem row7577_3 {n : ℕ} (h : Ledger n 7577 3) : False :=
  h.low (d:=17)

private theorem row7607_2 {n : ℕ} (h : Ledger n 7607 2) : False :=
  h.low (d:=17)

private theorem row7607_3 {n : ℕ} (h : Ledger n 7607 3) : False :=
  h.low (d:=3361)

private theorem row7621_2 {n : ℕ} (h : Ledger n 7621 2) : False := by
  have h0 : 62761∣n := (show 62761∣shell 7621 2 by decide +kernel).trans h.root
  exact h.used 62761 7 223 p62761 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row7621_3 {n : ℕ} (h : Ledger n 7621 3) : False :=
  h.low (d:=17)

private theorem row7639_2 {n : ℕ} (h : Ledger n 7639 2) : False := by
  have h0 : 653929∣n := (show 653929∣shell 7639 2 by decide +kernel).trans h.root
  exact h.used 653929 5 19 p653929 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row7639_3 {n : ℕ} (h : Ledger n 7639 3) : False :=
  h.low (d:=17)

private theorem row7681_2 {n : ℕ} (h : Ledger n 7681 2) : False :=
  h.low (d:=41)

private theorem row7681_3 {n : ℕ} (h : Ledger n 7681 3) : False :=
  h.low (d:=17)

private theorem row7687_2 {n : ℕ} (h : Ledger n 7687 2) : False :=
  h.low (d:=73)

private theorem row7687_3 {n : ℕ} (h : Ledger n 7687 3) : False :=
  h.low (d:=17)

private theorem row7691_2 {n : ℕ} (h : Ledger n 7691 2) : False :=
  h.low (d:=89)

private theorem row7691_3 {n : ℕ} (h : Ledger n 7691 3) : False :=
  h.low (d:=17)

theorem span7486 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7486≤z) (hi : z<7742) : False := by
  have table : ∀i : Fin 256, Allowed (7486+i.val) →
      7486+i.val=7487 ∨ 7486+i.val=7507 ∨ 7486+i.val=7523 ∨ 7486+i.val=7537 ∨ 7486+i.val=7547 ∨ 7486+i.val=7561 ∨ 7486+i.val=7577 ∨ 7486+i.val=7607 ∨ 7486+i.val=7621 ∨ 7486+i.val=7639 ∨ 7486+i.val=7681 ∨ 7486+i.val=7687 ∨ 7486+i.val=7691 := by decide +kernel
  let i : Fin 256 := ⟨z-7486,by omega⟩
  have eq : 7486+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row7487_2 h
    · exact row7487_3 h
  · rcases hb with rfl|rfl
    · exact row7507_2 h
    · exact row7507_3 h
  · rcases hb with rfl|rfl
    · exact row7523_2 h
    · exact row7523_3 h
  · rcases hb with rfl|rfl
    · exact row7537_2 h
    · exact row7537_3 h
  · rcases hb with rfl|rfl
    · exact row7547_2 h
    · exact row7547_3 h
  · rcases hb with rfl|rfl
    · exact row7561_2 h
    · exact row7561_3 h
  · rcases hb with rfl|rfl
    · exact row7577_2 h
    · exact row7577_3 h
  · rcases hb with rfl|rfl
    · exact row7607_2 h
    · exact row7607_3 h
  · rcases hb with rfl|rfl
    · exact row7621_2 h
    · exact row7621_3 h
  · rcases hb with rfl|rfl
    · exact row7639_2 h
    · exact row7639_3 h
  · rcases hb with rfl|rfl
    · exact row7681_2 h
    · exact row7681_3 h
  · rcases hb with rfl|rfl
    · exact row7687_2 h
    · exact row7687_3 h
  · rcases hb with rfl|rfl
    · exact row7691_2 h
    · exact row7691_3 h

private theorem row7817_2 {n : ℕ} (h : Ledger n 7817 2) : False :=
  h.low (d:=41)

private theorem row7817_3 {n : ℕ} (h : Ledger n 7817 3) : False :=
  h.low (d:=17)

private theorem row7867_2 {n : ℕ} (h : Ledger n 7867 2) : False := by
  have h0 : 1915166802258361∣n := (show 1915166802258361∣shell 7867 2 by decide +kernel).trans h.root
  have child := h.next 1915166802258361 157 p1915166802258361 h0 (by decide +kernel) p157 (by decide) (by decide +kernel)
  exact (by decide : 157∉smallPrimes) (h.small 157 p157 child (by decide))

private theorem row7867_3 {n : ℕ} (h : Ledger n 7867 3) : False :=
  h.low (d:=673)

private theorem row7883_2 {n : ℕ} (h : Ledger n 7883 2) : False := by
  have h0 : 269473∣n := (show 269473∣shell 7883 2 by decide +kernel).trans h.root
  have child := h.next 269473 67 p269473 h0 (by decide +kernel) p67 (by decide) (by decide +kernel)
  exact (by decide : 67∉smallPrimes) (h.small 67 p67 child (by decide))

private theorem row7883_3 {n : ℕ} (h : Ledger n 7883 3) : False :=
  h.low (d:=17)

private theorem row7907_2 {n : ℕ} (h : Ledger n 7907 2) : False :=
  h.low (d:=17)

private theorem row7907_3 {n : ℕ} (h : Ledger n 7907 3) : False :=
  h.low (d:=577)

private theorem row7951_2 {n : ℕ} (h : Ledger n 7951 2) : False :=
  h.low (d:=41)

private theorem row7951_3 {n : ℕ} (h : Ledger n 7951 3) : False :=
  h.low (d:=17)

theorem span7742 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7742≤z) (hi : z<7998) : False := by
  have table : ∀i : Fin 256, Allowed (7742+i.val) →
      7742+i.val=7817 ∨ 7742+i.val=7867 ∨ 7742+i.val=7883 ∨ 7742+i.val=7907 ∨ 7742+i.val=7951 := by decide +kernel
  let i : Fin 256 := ⟨z-7742,by omega⟩
  have eq : 7742+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row7817_2 h
    · exact row7817_3 h
  · rcases hb with rfl|rfl
    · exact row7867_2 h
    · exact row7867_3 h
  · rcases hb with rfl|rfl
    · exact row7883_2 h
    · exact row7883_3 h
  · rcases hb with rfl|rfl
    · exact row7907_2 h
    · exact row7907_3 h
  · rcases hb with rfl|rfl
    · exact row7951_2 h
    · exact row7951_3 h

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row8017_2 {n : ℕ} (h : Ledger n 8017 2) : False := by
  have h0 : 2065463566649761∣n := (show 2065463566649761∣shell 8017 2 by decide +kernel).trans h.root
  exact h.used 2065463566649761 31 991 p2065463566649761 h0 (by decide +kernel) p31 p991 (by decide) (by decide) (by decide +kernel)

private theorem row8017_3 {n : ℕ} (h : Ledger n 8017 3) : False :=
  h.low (d:=17)

private theorem row8081_2 {n : ℕ} (h : Ledger n 8081 2) : False :=
  h.low (d:=73)

private theorem row8081_3 {n : ℕ} (h : Ledger n 8081 3) : False :=
  h.low (d:=17)

private theorem row8093_2 {n : ℕ} (h : Ledger n 8093 2) : False :=
  h.low (d:=73)

private theorem row8093_3 {n : ℕ} (h : Ledger n 8093 3) : False :=
  h.low (d:=593)

private theorem row8111_2 {n : ℕ} (h : Ledger n 8111 2) : False :=
  h.low (d:=17)

private theorem row8111_3 {n : ℕ} (h : Ledger n 8111 3) : False := by
  have h0 : 70214609∣n := (show 70214609∣shell 8111 3 by decide +kernel).trans h.root
  exact h.used 70214609 3 5 p70214609 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row8117_2 {n : ℕ} (h : Ledger n 8117 2) : False :=
  h.low (d:=17)

private theorem row8117_3 {n : ℕ} (h : Ledger n 8117 3) : False :=
  h.low (d:=449)

private theorem row8123_2 {n : ℕ} (h : Ledger n 8123 2) : False := by
  have h0 : 2176886656315321∣n := (show 2176886656315321∣shell 8123 2 by decide +kernel).trans h.root
  exact h.used 2176886656315321 7 223 p2176886656315321 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row8123_3 {n : ℕ} (h : Ledger n 8123 3) : False :=
  h.low (d:=17)

private theorem row8147_2 {n : ℕ} (h : Ledger n 8147 2) : False := by
  have h0 : 11617∣n := (show 11617∣shell 8147 2 by decide +kernel).trans h.root
  have child := h.next 11617 37 p11617 h0 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row8147_3 {n : ℕ} (h : Ledger n 8147 3) : False :=
  h.low (d:=337)

private theorem row8167_2 {n : ℕ} (h : Ledger n 8167 2) : False :=
  h.low (d:=233)

private theorem row8167_3 {n : ℕ} (h : Ledger n 8167 3) : False :=
  h.low (d:=17)

private theorem row8191_2 {n : ℕ} (h : Ledger n 8191 2) : False := by
  have h0 : 2250700503367681∣n := (show 2250700503367681∣shell 8191 2 by decide +kernel).trans h.root
  have h1 := h.next 2250700503367681 59228960614939 p2250700503367681 h0 (by decide +kernel) p59228960614939 (by decide) (by decide +kernel)
  exact h.used 59228960614939 5 19 p59228960614939 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row8191_3 {n : ℕ} (h : Ledger n 8191 3) : False :=
  h.low (d:=17)

private theorem row8209_2 {n : ℕ} (h : Ledger n 8209 2) : False :=
  h.low (d:=17)

private theorem row8209_3 {n : ℕ} (h : Ledger n 8209 3) : False :=
  h.low (d:=113)

private theorem row8243_2 {n : ℕ} (h : Ledger n 8243 2) : False :=
  h.low (d:=17)

private theorem row8243_3 {n : ℕ} (h : Ledger n 8243 3) : False :=
  h.low (d:=2417)

theorem span7998 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7998≤z) (hi : z<8254) : False := by
  have table : ∀i : Fin 256, Allowed (7998+i.val) →
      7998+i.val=8017 ∨ 7998+i.val=8081 ∨ 7998+i.val=8093 ∨ 7998+i.val=8111 ∨ 7998+i.val=8117 ∨ 7998+i.val=8123 ∨ 7998+i.val=8147 ∨ 7998+i.val=8167 ∨ 7998+i.val=8191 ∨ 7998+i.val=8209 ∨ 7998+i.val=8243 := by decide +kernel
  let i : Fin 256 := ⟨z-7998,by omega⟩
  have eq : 7998+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row8017_2 h
    · exact row8017_3 h
  · rcases hb with rfl|rfl
    · exact row8081_2 h
    · exact row8081_3 h
  · rcases hb with rfl|rfl
    · exact row8093_2 h
    · exact row8093_3 h
  · rcases hb with rfl|rfl
    · exact row8111_2 h
    · exact row8111_3 h
  · rcases hb with rfl|rfl
    · exact row8117_2 h
    · exact row8117_3 h
  · rcases hb with rfl|rfl
    · exact row8123_2 h
    · exact row8123_3 h
  · rcases hb with rfl|rfl
    · exact row8147_2 h
    · exact row8147_3 h
  · rcases hb with rfl|rfl
    · exact row8167_2 h
    · exact row8167_3 h
  · rcases hb with rfl|rfl
    · exact row8191_2 h
    · exact row8191_3 h
  · rcases hb with rfl|rfl
    · exact row8209_2 h
    · exact row8209_3 h
  · rcases hb with rfl|rfl
    · exact row8243_2 h
    · exact row8243_3 h

private theorem row8273_2 {n : ℕ} (h : Ledger n 8273 2) : False := by
  have h0 : 2342189887957921∣n := (show 2342189887957921∣shell 8273 2 by decide +kernel).trans h.root
  have h1 := h.next 2342189887957921 4513 p2342189887957921 h0 (by decide +kernel) p4513 (by decide) (by decide +kernel)
  have child := h.next 4513 37 p4513 h1 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row8273_3 {n : ℕ} (h : Ledger n 8273 3) : False :=
  h.low (d:=17)

private theorem row8287_2 {n : ℕ} (h : Ledger n 8287 2) : False :=
  h.low (d:=17)

private theorem row8287_3 {n : ℕ} (h : Ledger n 8287 3) : False :=
  h.low (d:=2609)

private theorem row8317_2 {n : ℕ} (h : Ledger n 8317 2) : False :=
  h.low (d:=1409)

private theorem row8317_3 {n : ℕ} (h : Ledger n 8317 3) : False :=
  h.low (d:=641)

private theorem row8329_2 {n : ℕ} (h : Ledger n 8329 2) : False :=
  h.low (d:=89)

private theorem row8329_3 {n : ℕ} (h : Ledger n 8329 3) : False := by
  have h0 : 11580115765335601664901052325281∣n := (show 11580115765335601664901052325281∣shell 8329 3 by decide +kernel).trans h.root
  have h1 := h.next 11580115765335601664901052325281 22147 p11580115765335601664901052325281 h0 (by decide +kernel) p22147 (by decide) (by decide +kernel)
  exact h.used 22147 7 223 p22147 h1 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row8387_2 {n : ℕ} (h : Ledger n 8387 2) : False := by
  have h0 : 112097∣n := (show 112097∣shell 8387 2 by decide +kernel).trans h.root
  exact h.used 112097 3 5 p112097 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row8387_3 {n : ℕ} (h : Ledger n 8387 3) : False :=
  h.low (d:=17)

private theorem row8461_2 {n : ℕ} (h : Ledger n 8461 2) : False := by
  have h0 : 2562458169483721∣n := (show 2562458169483721∣shell 8461 2 by decide +kernel).trans h.root
  have child := h.next 2562458169483721 157 p2562458169483721 h0 (by decide +kernel) p157 (by decide) (by decide +kernel)
  exact (by decide : 157∉smallPrimes) (h.small 157 p157 child (by decide))

private theorem row8461_3 {n : ℕ} (h : Ledger n 8461 3) : False :=
  h.low (d:=17)

theorem span8254 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8254≤z) (hi : z<8510) : False := by
  have table : ∀i : Fin 256, Allowed (8254+i.val) →
      8254+i.val=8273 ∨ 8254+i.val=8287 ∨ 8254+i.val=8317 ∨ 8254+i.val=8329 ∨ 8254+i.val=8387 ∨ 8254+i.val=8461 := by decide +kernel
  let i : Fin 256 := ⟨z-8254,by omega⟩
  have eq : 8254+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row8273_2 h
    · exact row8273_3 h
  · rcases hb with rfl|rfl
    · exact row8287_2 h
    · exact row8287_3 h
  · rcases hb with rfl|rfl
    · exact row8317_2 h
    · exact row8317_3 h
  · rcases hb with rfl|rfl
    · exact row8329_2 h
    · exact row8329_3 h
  · rcases hb with rfl|rfl
    · exact row8387_2 h
    · exact row8387_3 h
  · rcases hb with rfl|rfl
    · exact row8461_2 h
    · exact row8461_3 h

private theorem row8521_2 {n : ℕ} (h : Ledger n 8521 2) : False := by
  have h0 : 623041∣n := (show 623041∣shell 8521 2 by decide +kernel).trans h.root
  exact h.used 623041 7 223 p623041 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row8521_3 {n : ℕ} (h : Ledger n 8521 3) : False :=
  h.low (d:=353)

private theorem row8527_2 {n : ℕ} (h : Ledger n 8527 2) : False := by
  have h0 : 57306761∣n := (show 57306761∣shell 8527 2 by decide +kernel).trans h.root
  exact h.used 57306761 3 5 p57306761 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row8527_3 {n : ℕ} (h : Ledger n 8527 3) : False :=
  h.low (d:=17)

private theorem row8537_2 {n : ℕ} (h : Ledger n 8537 2) : False :=
  h.low (d:=1489)

private theorem row8537_3 {n : ℕ} (h : Ledger n 8537 3) : False :=
  h.low (d:=17)

private theorem row8539_2 {n : ℕ} (h : Ledger n 8539 2) : False := by
  have h0 : 2658263686329721∣n := (show 2658263686329721∣shell 8539 2 by decide +kernel).trans h.root
  have h1 := h.next 2658263686329721 1870951 p2658263686329721 h0 (by decide +kernel) p1870951 (by decide) (by decide +kernel)
  have child := h.next 1870951 17 p1870951 h1 (by decide +kernel) p17 (by decide) (by decide +kernel)
  exact (by decide : 17∉smallPrimes) (h.small 17 p17 child (by decide))

private theorem row8539_3 {n : ℕ} (h : Ledger n 8539 3) : False :=
  h.low (d:=17)

private theorem row8543_2 {n : ℕ} (h : Ledger n 8543 2) : False :=
  h.low (d:=17)

private theorem row8543_3 {n : ℕ} (h : Ledger n 8543 3) : False :=
  h.low (d:=1361)

private theorem row8629_2 {n : ℕ} (h : Ledger n 8629 2) : False := by
  have h0 : 2772119068924441∣n := (show 2772119068924441∣shell 8629 2 by decide +kernel).trans h.root
  have h1 := h.next 2772119068924441 219829 p2772119068924441 h0 (by decide +kernel) p219829 (by decide) (by decide +kernel)
  exact h.used 219829 5 19 p219829 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row8629_3 {n : ℕ} (h : Ledger n 8629 3) : False :=
  h.low (d:=17)

private theorem row8647_2 {n : ℕ} (h : Ledger n 8647 2) : False := by
  have h0 : 2795321985115441∣n := (show 2795321985115441∣shell 8647 2 by decide +kernel).trans h.root
  exact h.sq 2795321985115441 79 p2795321985115441 h0 (by decide +kernel) p79 (by decide) (by decide) (by decide +kernel)

private theorem row8647_3 {n : ℕ} (h : Ledger n 8647 3) : False :=
  h.low (d:=17)

private theorem row8663_2 {n : ℕ} (h : Ledger n 8663 2) : False :=
  h.low (d:=4817)

private theorem row8663_3 {n : ℕ} (h : Ledger n 8663 3) : False :=
  h.low (d:=17)

private theorem row8689_2 {n : ℕ} (h : Ledger n 8689 2) : False :=
  h.low (d:=17)

private theorem row8689_3 {n : ℕ} (h : Ledger n 8689 3) : False :=
  h.low (d:=401)

private theorem row8741_2 {n : ℕ} (h : Ledger n 8741 2) : False := by
  have h0 : 639361∣n := (show 639361∣shell 8741 2 by decide +kernel).trans h.root
  have h1 := h.next 639361 319681 p639361 h0 (by decide +kernel) p319681 (by decide) (by decide +kernel)
  exact h.sq 319681 11 p319681 h1 (by decide +kernel) p11 (by decide) (by decide) (by decide +kernel)

private theorem row8741_3 {n : ℕ} (h : Ledger n 8741 3) : False :=
  h.low (d:=17)

theorem span8510 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8510≤z) (hi : z<8766) : False := by
  have table : ∀i : Fin 256, Allowed (8510+i.val) →
      8510+i.val=8521 ∨ 8510+i.val=8527 ∨ 8510+i.val=8537 ∨ 8510+i.val=8539 ∨ 8510+i.val=8543 ∨ 8510+i.val=8629 ∨ 8510+i.val=8647 ∨ 8510+i.val=8663 ∨ 8510+i.val=8689 ∨ 8510+i.val=8741 := by decide +kernel
  let i : Fin 256 := ⟨z-8510,by omega⟩
  have eq : 8510+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row8521_2 h
    · exact row8521_3 h
  · rcases hb with rfl|rfl
    · exact row8527_2 h
    · exact row8527_3 h
  · rcases hb with rfl|rfl
    · exact row8537_2 h
    · exact row8537_3 h
  · rcases hb with rfl|rfl
    · exact row8539_2 h
    · exact row8539_3 h
  · rcases hb with rfl|rfl
    · exact row8543_2 h
    · exact row8543_3 h
  · rcases hb with rfl|rfl
    · exact row8629_2 h
    · exact row8629_3 h
  · rcases hb with rfl|rfl
    · exact row8647_2 h
    · exact row8647_3 h
  · rcases hb with rfl|rfl
    · exact row8663_2 h
    · exact row8663_3 h
  · rcases hb with rfl|rfl
    · exact row8689_2 h
    · exact row8689_3 h
  · rcases hb with rfl|rfl
    · exact row8741_2 h
    · exact row8741_3 h

private theorem row8807_2 {n : ℕ} (h : Ledger n 8807 2) : False :=
  h.low (d:=577)

private theorem row8807_3 {n : ℕ} (h : Ledger n 8807 3) : False := by
  have h0 : 2472209∣n := (show 2472209∣shell 8807 3 by decide +kernel).trans h.root
  exact h.used 2472209 3 5 p2472209 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row8831_2 {n : ℕ} (h : Ledger n 8831 2) : False :=
  h.low (d:=17)

private theorem row8831_3 {n : ℕ} (h : Ledger n 8831 3) : False := by
  have h0 : 784978609∣n := (show 784978609∣shell 8831 3 by decide +kernel).trans h.root
  exact h.used 784978609 5 19 p784978609 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row8933_2 {n : ℕ} (h : Ledger n 8933 2) : False :=
  h.low (d:=17)

private theorem row8933_3 {n : ℕ} (h : Ledger n 8933 3) : False := by
  have h0 : 429448568047777∣n := (show 429448568047777∣shell 8933 3 by decide +kernel).trans h.root
  have h1 := h.next 429448568047777 214724284023889 p429448568047777 h0 (by decide +kernel) p214724284023889 (by decide) (by decide +kernel)
  exact h.used 214724284023889 5 19 p214724284023889 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row8941_2 {n : ℕ} (h : Ledger n 8941 2) : False :=
  h.low (d:=41)

private theorem row8941_3 {n : ℕ} (h : Ledger n 8941 3) : False := by
  have h0 : 20420142261830913650922659318161∣n := (show 20420142261830913650922659318161∣shell 8941 3 by decide +kernel).trans h.root
  exact h.used 20420142261830913650922659318161 7 223 p20420142261830913650922659318161 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row8951_2 {n : ℕ} (h : Ledger n 8951 2) : False :=
  h.low (d:=17)

private theorem row8951_3 {n : ℕ} (h : Ledger n 8951 3) : False :=
  h.low (d:=97)

private theorem row8963_2 {n : ℕ} (h : Ledger n 8963 2) : False := by
  have h0 : 10932881∣n := (show 10932881∣shell 8963 2 by decide +kernel).trans h.root
  exact h.used 10932881 3 5 p10932881 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row8963_3 {n : ℕ} (h : Ledger n 8963 3) : False :=
  h.low (d:=257)

private theorem row9007_2 {n : ℕ} (h : Ledger n 9007 2) : False :=
  h.low (d:=5273)

private theorem row9007_3 {n : ℕ} (h : Ledger n 9007 3) : False :=
  h.low (d:=17)

theorem span8766 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8766≤z) (hi : z<9022) : False := by
  have table : ∀i : Fin 256, Allowed (8766+i.val) →
      8766+i.val=8807 ∨ 8766+i.val=8831 ∨ 8766+i.val=8933 ∨ 8766+i.val=8941 ∨ 8766+i.val=8951 ∨ 8766+i.val=8963 ∨ 8766+i.val=9007 := by decide +kernel
  let i : Fin 256 := ⟨z-8766,by omega⟩
  have eq : 8766+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row8807_2 h
    · exact row8807_3 h
  · rcases hb with rfl|rfl
    · exact row8831_2 h
    · exact row8831_3 h
  · rcases hb with rfl|rfl
    · exact row8933_2 h
    · exact row8933_3 h
  · rcases hb with rfl|rfl
    · exact row8941_2 h
    · exact row8941_3 h
  · rcases hb with rfl|rfl
    · exact row8951_2 h
    · exact row8951_3 h
  · rcases hb with rfl|rfl
    · exact row8963_2 h
    · exact row8963_3 h
  · rcases hb with rfl|rfl
    · exact row9007_2 h
    · exact row9007_3 h

private theorem row9049_2 {n : ℕ} (h : Ledger n 9049 2) : False := by
  have h0 : 30313∣n := (show 30313∣shell 9049 2 by decide +kernel).trans h.root
  have child := h.next 30313 23 p30313 h0 (by decide +kernel) p23 (by decide) (by decide +kernel)
  exact (by decide : 23∉smallPrimes) (h.small 23 p23 child (by decide))

private theorem row9049_3 {n : ℕ} (h : Ledger n 9049 3) : False :=
  h.low (d:=17)

private theorem row9067_2 {n : ℕ} (h : Ledger n 9067 2) : False := by
  have h0 : 3379282250809561∣n := (show 3379282250809561∣shell 9067 2 by decide +kernel).trans h.root
  have h1 := h.next 3379282250809561 22369 p3379282250809561 h0 (by decide +kernel) p22369 (by decide) (by decide +kernel)
  exact h.used 22369 5 19 p22369 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row9067_3 {n : ℕ} (h : Ledger n 9067 3) : False :=
  h.low (d:=17)

private theorem row9091_2 {n : ℕ} (h : Ledger n 9091 2) : False := by
  have h0 : 961633∣n := (show 961633∣shell 9091 2 by decide +kernel).trans h.root
  have child := h.next 961633 283 p961633 h0 (by decide +kernel) p283 (by decide) (by decide +kernel)
  exact (by decide : 283∉smallPrimes) (h.small 283 p283 child (by decide))

private theorem row9091_3 {n : ℕ} (h : Ledger n 9091 3) : False :=
  h.low (d:=97)

private theorem row9109_2 {n : ℕ} (h : Ledger n 9109 2) : False :=
  h.low (d:=113)

private theorem row9109_3 {n : ℕ} (h : Ledger n 9109 3) : False :=
  h.low (d:=17)

private theorem row9127_2 {n : ℕ} (h : Ledger n 9127 2) : False :=
  h.low (d:=17)

private theorem row9127_3 {n : ℕ} (h : Ledger n 9127 3) : False := by
  have h0 : 1022822609∣n := (show 1022822609∣shell 9127 3 by decide +kernel).trans h.root
  exact h.used 1022822609 3 5 p1022822609 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9151_2 {n : ℕ} (h : Ledger n 9151 2) : False :=
  h.low (d:=97)

private theorem row9151_3 {n : ℕ} (h : Ledger n 9151 3) : False :=
  h.low (d:=17)

private theorem row9157_2 {n : ℕ} (h : Ledger n 9157 2) : False :=
  h.low (d:=41)

private theorem row9157_3 {n : ℕ} (h : Ledger n 9157 3) : False :=
  h.low (d:=17)

private theorem row9161_2 {n : ℕ} (h : Ledger n 9161 2) : False :=
  h.low (d:=17)

private theorem row9161_3 {n : ℕ} (h : Ledger n 9161 3) : False :=
  h.low (d:=577)

private theorem row9173_2 {n : ℕ} (h : Ledger n 9173 2) : False := by
  have h0 : 3540100393778521∣n := (show 3540100393778521∣shell 9173 2 by decide +kernel).trans h.root
  exact h.used 3540100393778521 7 223 p3540100393778521 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row9173_3 {n : ℕ} (h : Ledger n 9173 3) : False :=
  h.low (d:=17)

private theorem row9199_2 {n : ℕ} (h : Ledger n 9199 2) : False :=
  h.low (d:=17)

private theorem row9199_3 {n : ℕ} (h : Ledger n 9199 3) : False := by
  have h0 : 10897905123110174382401∣n := (show 10897905123110174382401∣shell 9199 3 by decide +kernel).trans h.root
  exact h.used 10897905123110174382401 3 5 p10897905123110174382401 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9241_2 {n : ℕ} (h : Ledger n 9241 2) : False :=
  h.low (d:=433)

private theorem row9241_3 {n : ℕ} (h : Ledger n 9241 3) : False :=
  h.low (d:=17)

private theorem row9277_2 {n : ℕ} (h : Ledger n 9277 2) : False := by
  have h0 : 3213377∣n := (show 3213377∣shell 9277 2 by decide +kernel).trans h.root
  exact h.used 3213377 3 5 p3213377 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9277_3 {n : ℕ} (h : Ledger n 9277 3) : False :=
  h.low (d:=17)

theorem span9022 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9022≤z) (hi : z<9278) : False := by
  have table : ∀i : Fin 256, Allowed (9022+i.val) →
      9022+i.val=9049 ∨ 9022+i.val=9067 ∨ 9022+i.val=9091 ∨ 9022+i.val=9109 ∨ 9022+i.val=9127 ∨ 9022+i.val=9151 ∨ 9022+i.val=9157 ∨ 9022+i.val=9161 ∨ 9022+i.val=9173 ∨ 9022+i.val=9199 ∨ 9022+i.val=9241 ∨ 9022+i.val=9277 := by decide +kernel
  let i : Fin 256 := ⟨z-9022,by omega⟩
  have eq : 9022+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row9049_2 h
    · exact row9049_3 h
  · rcases hb with rfl|rfl
    · exact row9067_2 h
    · exact row9067_3 h
  · rcases hb with rfl|rfl
    · exact row9091_2 h
    · exact row9091_3 h
  · rcases hb with rfl|rfl
    · exact row9109_2 h
    · exact row9109_3 h
  · rcases hb with rfl|rfl
    · exact row9127_2 h
    · exact row9127_3 h
  · rcases hb with rfl|rfl
    · exact row9151_2 h
    · exact row9151_3 h
  · rcases hb with rfl|rfl
    · exact row9157_2 h
    · exact row9157_3 h
  · rcases hb with rfl|rfl
    · exact row9161_2 h
    · exact row9161_3 h
  · rcases hb with rfl|rfl
    · exact row9173_2 h
    · exact row9173_3 h
  · rcases hb with rfl|rfl
    · exact row9199_2 h
    · exact row9199_3 h
  · rcases hb with rfl|rfl
    · exact row9241_2 h
    · exact row9241_3 h
  · rcases hb with rfl|rfl
    · exact row9277_2 h
    · exact row9277_3 h

private theorem row9281_2 {n : ℕ} (h : Ledger n 9281 2) : False :=
  h.low (d:=73)

private theorem row9281_3 {n : ℕ} (h : Ledger n 9281 3) : False := by
  have h0 : 91153∣n := (show 91153∣shell 9281 3 by decide +kernel).trans h.root
  exact h.used 91153 7 223 p91153 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row9293_2 {n : ℕ} (h : Ledger n 9293 2) : False :=
  h.low (d:=41)

private theorem row9293_3 {n : ℕ} (h : Ledger n 9293 3) : False :=
  h.low (d:=17)

private theorem row9311_2 {n : ℕ} (h : Ledger n 9311 2) : False := by
  have h0 : 3757987324633921∣n := (show 3757987324633921∣shell 9311 2 by decide +kernel).trans h.root
  have child := h.next 3757987324633921 37 p3757987324633921 h0 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row9311_3 {n : ℕ} (h : Ledger n 9311 3) : False :=
  h.low (d:=17)

private theorem row9319_2 {n : ℕ} (h : Ledger n 9319 2) : False := by
  have h0 : 9985057∣n := (show 9985057∣shell 9319 2 by decide +kernel).trans h.root
  have child := h.next 9985057 41 p9985057 h0 (by decide +kernel) p41 (by decide) (by decide +kernel)
  exact (by decide : 41∉smallPrimes) (h.small 41 p41 child (by decide))

private theorem row9319_3 {n : ℕ} (h : Ledger n 9319 3) : False :=
  h.low (d:=17)

private theorem row9341_2 {n : ℕ} (h : Ledger n 9341 2) : False :=
  h.low (d:=17)

private theorem row9341_3 {n : ℕ} (h : Ledger n 9341 3) : False := by
  have h0 : 1095569∣n := (show 1095569∣shell 9341 3 by decide +kernel).trans h.root
  exact h.used 1095569 3 5 p1095569 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9371_2 {n : ℕ} (h : Ledger n 9371 2) : False :=
  h.low (d:=2897)

private theorem row9371_3 {n : ℕ} (h : Ledger n 9371 3) : False := by
  have h0 : 23211889∣n := (show 23211889∣shell 9371 3 by decide +kernel).trans h.root
  exact h.used 23211889 5 19 p23211889 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row9377_2 {n : ℕ} (h : Ledger n 9377 2) : False :=
  h.low (d:=2609)

private theorem row9377_3 {n : ℕ} (h : Ledger n 9377 3) : False :=
  h.low (d:=17)

private theorem row9397_2 {n : ℕ} (h : Ledger n 9397 2) : False :=
  h.low (d:=113)

private theorem row9397_3 {n : ℕ} (h : Ledger n 9397 3) : False :=
  h.low (d:=97)

private theorem row9437_2 {n : ℕ} (h : Ledger n 9437 2) : False :=
  h.low (d:=17)

private theorem row9437_3 {n : ℕ} (h : Ledger n 9437 3) : False := by
  have h0 : 13009∣n := (show 13009∣shell 9437 3 by decide +kernel).trans h.root
  exact h.used 13009 5 19 p13009 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row9491_2 {n : ℕ} (h : Ledger n 9491 2) : False := by
  have h0 : 4057120416902281∣n := (show 4057120416902281∣shell 9491 2 by decide +kernel).trans h.root
  have h1 := h.next 4057120416902281 4736653 p4057120416902281 h0 (by decide +kernel) p4736653 (by decide) (by decide +kernel)
  have child := h.next 4736653 13 p4736653 h1 (by decide +kernel) p13 (by decide) (by decide +kernel)
  exact (by decide : 13∉smallPrimes) (h.small 13 p13 child (by decide))

private theorem row9491_3 {n : ℕ} (h : Ledger n 9491 3) : False :=
  h.low (d:=17)

private theorem row9497_2 {n : ℕ} (h : Ledger n 9497 2) : False :=
  h.low (d:=1217)

private theorem row9497_3 {n : ℕ} (h : Ledger n 9497 3) : False :=
  h.low (d:=17)

private theorem row9521_2 {n : ℕ} (h : Ledger n 9521 2) : False :=
  h.low (d:=449)

private theorem row9521_3 {n : ℕ} (h : Ledger n 9521 3) : False :=
  h.low (d:=193)

theorem span9278 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9278≤z) (hi : z<9534) : False := by
  have table : ∀i : Fin 256, Allowed (9278+i.val) →
      9278+i.val=9281 ∨ 9278+i.val=9293 ∨ 9278+i.val=9311 ∨ 9278+i.val=9319 ∨ 9278+i.val=9341 ∨ 9278+i.val=9371 ∨ 9278+i.val=9377 ∨ 9278+i.val=9397 ∨ 9278+i.val=9437 ∨ 9278+i.val=9491 ∨ 9278+i.val=9497 ∨ 9278+i.val=9521 := by decide +kernel
  let i : Fin 256 := ⟨z-9278,by omega⟩
  have eq : 9278+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row9281_2 h
    · exact row9281_3 h
  · rcases hb with rfl|rfl
    · exact row9293_2 h
    · exact row9293_3 h
  · rcases hb with rfl|rfl
    · exact row9311_2 h
    · exact row9311_3 h
  · rcases hb with rfl|rfl
    · exact row9319_2 h
    · exact row9319_3 h
  · rcases hb with rfl|rfl
    · exact row9341_2 h
    · exact row9341_3 h
  · rcases hb with rfl|rfl
    · exact row9371_2 h
    · exact row9371_3 h
  · rcases hb with rfl|rfl
    · exact row9377_2 h
    · exact row9377_3 h
  · rcases hb with rfl|rfl
    · exact row9397_2 h
    · exact row9397_3 h
  · rcases hb with rfl|rfl
    · exact row9437_2 h
    · exact row9437_3 h
  · rcases hb with rfl|rfl
    · exact row9491_2 h
    · exact row9491_3 h
  · rcases hb with rfl|rfl
    · exact row9497_2 h
    · exact row9497_3 h
  · rcases hb with rfl|rfl
    · exact row9521_2 h
    · exact row9521_3 h

private theorem row9619_2 {n : ℕ} (h : Ledger n 9619 2) : False := by
  have h0 : 1256009∣n := (show 1256009∣shell 9619 2 by decide +kernel).trans h.root
  exact h.used 1256009 3 5 p1256009 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9619_3 {n : ℕ} (h : Ledger n 9619 3) : False :=
  h.low (d:=17)

private theorem row9677_2 {n : ℕ} (h : Ledger n 9677 2) : False := by
  have h0 : 4384630176930121∣n := (show 4384630176930121∣shell 9677 2 by decide +kernel).trans h.root
  exact h.used 4384630176930121 7 223 p4384630176930121 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row9677_3 {n : ℕ} (h : Ledger n 9677 3) : False :=
  h.low (d:=193)

private theorem row9721_2 {n : ℕ} (h : Ledger n 9721 2) : False := by
  have h0 : 4464920976830641∣n := (show 4464920976830641∣shell 9721 2 by decide +kernel).trans h.root
  have child := h.next 4464920976830641 397 p4464920976830641 h0 (by decide +kernel) p397 (by decide) (by decide +kernel)
  exact (by decide : 397∉smallPrimes) (h.small 397 p397 child (by decide))

private theorem row9721_3 {n : ℕ} (h : Ledger n 9721 3) : False :=
  h.low (d:=17)

private theorem row9739_2 {n : ℕ} (h : Ledger n 9739 2) : False :=
  h.low (d:=17)

private theorem row9739_3 {n : ℕ} (h : Ledger n 9739 3) : False := by
  have h0 : 138401∣n := (show 138401∣shell 9739 3 by decide +kernel).trans h.root
  exact h.used 138401 3 5 p138401 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9743_2 {n : ℕ} (h : Ledger n 9743 2) : False :=
  h.low (d:=17)

private theorem row9743_3 {n : ℕ} (h : Ledger n 9743 3) : False :=
  h.low (d:=337)

theorem span9534 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9534≤z) (hi : z<9790) : False := by
  have table : ∀i : Fin 256, Allowed (9534+i.val) →
      9534+i.val=9619 ∨ 9534+i.val=9677 ∨ 9534+i.val=9721 ∨ 9534+i.val=9739 ∨ 9534+i.val=9743 := by decide +kernel
  let i : Fin 256 := ⟨z-9534,by omega⟩
  have eq : 9534+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row9619_2 h
    · exact row9619_3 h
  · rcases hb with rfl|rfl
    · exact row9677_2 h
    · exact row9677_3 h
  · rcases hb with rfl|rfl
    · exact row9721_2 h
    · exact row9721_3 h
  · rcases hb with rfl|rfl
    · exact row9739_2 h
    · exact row9739_3 h
  · rcases hb with rfl|rfl
    · exact row9743_2 h
    · exact row9743_3 h

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row9791_2 {n : ℕ} (h : Ledger n 9791 2) : False :=
  h.low (d:=1409)

private theorem row9791_3 {n : ℕ} (h : Ledger n 9791 3) : False :=
  h.low (d:=113)

private theorem row9859_2 {n : ℕ} (h : Ledger n 9859 2) : False := by
  have h0 : 11382353∣n := (show 11382353∣shell 9859 2 by decide +kernel).trans h.root
  exact h.used 11382353 3 5 p11382353 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9859_3 {n : ℕ} (h : Ledger n 9859 3) : False := by
  have h0 : 148807921∣n := (show 148807921∣shell 9859 3 by decide +kernel).trans h.root
  have child := h.next 148807921 47 p148807921 h0 (by decide +kernel) p47 (by decide) (by decide +kernel)
  exact (by decide : 47∉smallPrimes) (h.small 47 p47 child (by decide))

private theorem row9901_2 {n : ℕ} (h : Ledger n 9901 2) : False := by
  have h0 : 1607513∣n := (show 1607513∣shell 9901 2 by decide +kernel).trans h.root
  exact h.used 1607513 3 5 p1607513 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9901_3 {n : ℕ} (h : Ledger n 9901 3) : False :=
  h.low (d:=17)

private theorem row9907_2 {n : ℕ} (h : Ledger n 9907 2) : False := by
  have h0 : 2788529∣n := (show 2788529∣shell 9907 2 by decide +kernel).trans h.root
  exact h.used 2788529 3 5 p2788529 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row9907_3 {n : ℕ} (h : Ledger n 9907 3) : False :=
  h.low (d:=193)

private theorem row9931_2 {n : ℕ} (h : Ledger n 9931 2) : False :=
  h.low (d:=89)

private theorem row9931_3 {n : ℕ} (h : Ledger n 9931 3) : False :=
  h.low (d:=17)

theorem span9790 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9790≤z) (hi : z<10046) : False := by
  have table : ∀i : Fin 256, Allowed (9790+i.val) →
      9790+i.val=9791 ∨ 9790+i.val=9859 ∨ 9790+i.val=9901 ∨ 9790+i.val=9907 ∨ 9790+i.val=9931 := by decide +kernel
  let i : Fin 256 := ⟨z-9790,by omega⟩
  have eq : 9790+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row9791_2 h
    · exact row9791_3 h
  · rcases hb with rfl|rfl
    · exact row9859_2 h
    · exact row9859_3 h
  · rcases hb with rfl|rfl
    · exact row9901_2 h
    · exact row9901_3 h
  · rcases hb with rfl|rfl
    · exact row9907_2 h
    · exact row9907_3 h
  · rcases hb with rfl|rfl
    · exact row9931_2 h
    · exact row9931_3 h

private theorem row10133_2 {n : ℕ} (h : Ledger n 10133 2) : False := by
  have h0 : 72313∣n := (show 72313∣shell 10133 2 by decide +kernel).trans h.root
  have child := h.next 72313 11 p72313 h0 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row10133_3 {n : ℕ} (h : Ledger n 10133 3) : False :=
  h.low (d:=769)

private theorem row10177_2 {n : ℕ} (h : Ledger n 10177 2) : False := by
  have h0 : 5363510095413121∣n := (show 5363510095413121∣shell 10177 2 by decide +kernel).trans h.root
  have h1 := h.next 5363510095413121 248851 p5363510095413121 h0 (by decide +kernel) p248851 (by decide) (by decide +kernel)
  have h2 := h.next 248851 62213 p248851 h1 (by decide +kernel) p62213 (by decide) (by decide +kernel)
  exact h.used 62213 3 5 p62213 h2 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row10177_3 {n : ℕ} (h : Ledger n 10177 3) : False :=
  h.low (d:=17)

private theorem row10193_2 {n : ℕ} (h : Ledger n 10193 2) : False :=
  h.low (d:=3049)

private theorem row10193_3 {n : ℕ} (h : Ledger n 10193 3) : False :=
  h.low (d:=17)

private theorem row10253_2 {n : ℕ} (h : Ledger n 10253 2) : False :=
  h.low (d:=17)

private theorem row10253_3 {n : ℕ} (h : Ledger n 10253 3) : False :=
  h.low (d:=1409)

private theorem row10267_2 {n : ℕ} (h : Ledger n 10267 2) : False :=
  h.low (d:=1049)

private theorem row10267_3 {n : ℕ} (h : Ledger n 10267 3) : False := by
  have h0 : 61733158903974217707034582596721∣n := (show 61733158903974217707034582596721∣shell 10267 3 by decide +kernel).trans h.root
  exact h.used 61733158903974217707034582596721 7 223 p61733158903974217707034582596721 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row10301_2 {n : ℕ} (h : Ledger n 10301 2) : False :=
  h.low (d:=113)

private theorem row10301_3 {n : ℕ} (h : Ledger n 10301 3) : False :=
  h.low (d:=337)

theorem span10046 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10046≤z) (hi : z<10302) : False := by
  have table : ∀i : Fin 256, Allowed (10046+i.val) →
      10046+i.val=10133 ∨ 10046+i.val=10177 ∨ 10046+i.val=10193 ∨ 10046+i.val=10253 ∨ 10046+i.val=10267 ∨ 10046+i.val=10301 := by decide +kernel
  let i : Fin 256 := ⟨z-10046,by omega⟩
  have eq : 10046+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row10133_2 h
    · exact row10133_3 h
  · rcases hb with rfl|rfl
    · exact row10177_2 h
    · exact row10177_3 h
  · rcases hb with rfl|rfl
    · exact row10193_2 h
    · exact row10193_3 h
  · rcases hb with rfl|rfl
    · exact row10253_2 h
    · exact row10253_3 h
  · rcases hb with rfl|rfl
    · exact row10267_2 h
    · exact row10267_3 h
  · rcases hb with rfl|rfl
    · exact row10301_2 h
    · exact row10301_3 h

private theorem row10321_2 {n : ℕ} (h : Ledger n 10321 2) : False :=
  h.low (d:=17)

private theorem row10321_3 {n : ℕ} (h : Ledger n 10321 3) : False :=
  h.low (d:=577)

private theorem row10429_2 {n : ℕ} (h : Ledger n 10429 2) : False :=
  h.low (d:=17)

private theorem row10429_3 {n : ℕ} (h : Ledger n 10429 3) : False := by
  have h0 : 62737742813617∣n := (show 62737742813617∣shell 10429 3 by decide +kernel).trans h.root
  exact h.used 62737742813617 31 991 p62737742813617 h0 (by decide +kernel) p31 p991 (by decide) (by decide) (by decide +kernel)

private theorem row10463_2 {n : ℕ} (h : Ledger n 10463 2) : False :=
  h.low (d:=17)

private theorem row10463_3 {n : ℕ} (h : Ledger n 10463 3) : False := by
  have h0 : 71815767619073453890297691640961∣n := (show 71815767619073453890297691640961∣shell 10463 3 by decide +kernel).trans h.root
  exact h.used 71815767619073453890297691640961 7 223 p71815767619073453890297691640961 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row10487_2 {n : ℕ} (h : Ledger n 10487 2) : False :=
  h.low (d:=17)

private theorem row10487_3 {n : ℕ} (h : Ledger n 10487 3) : False :=
  h.low (d:=337)

private theorem row10501_2 {n : ℕ} (h : Ledger n 10501 2) : False := by
  have h0 : 11369∣n := (show 11369∣shell 10501 2 by decide +kernel).trans h.root
  exact h.used 11369 3 5 p11369 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row10501_3 {n : ℕ} (h : Ledger n 10501 3) : False :=
  h.low (d:=17)

private theorem row10531_2 {n : ℕ} (h : Ledger n 10531 2) : False :=
  h.low (d:=17)

private theorem row10531_3 {n : ℕ} (h : Ledger n 10531 3) : False :=
  h.low (d:=4177)

theorem span10302 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10302≤z) (hi : z<10558) : False := by
  have table : ∀i : Fin 256, Allowed (10302+i.val) →
      10302+i.val=10321 ∨ 10302+i.val=10429 ∨ 10302+i.val=10463 ∨ 10302+i.val=10487 ∨ 10302+i.val=10501 ∨ 10302+i.val=10531 := by decide +kernel
  let i : Fin 256 := ⟨z-10302,by omega⟩
  have eq : 10302+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row10321_2 h
    · exact row10321_3 h
  · rcases hb with rfl|rfl
    · exact row10429_2 h
    · exact row10429_3 h
  · rcases hb with rfl|rfl
    · exact row10463_2 h
    · exact row10463_3 h
  · rcases hb with rfl|rfl
    · exact row10487_2 h
    · exact row10487_3 h
  · rcases hb with rfl|rfl
    · exact row10501_2 h
    · exact row10501_3 h
  · rcases hb with rfl|rfl
    · exact row10531_2 h
    · exact row10531_3 h

private theorem row10597_2 {n : ℕ} (h : Ledger n 10597 2) : False := by
  have h0 : 52289∣n := (show 52289∣shell 10597 2 by decide +kernel).trans h.root
  exact h.used 52289 3 5 p52289 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row10597_3 {n : ℕ} (h : Ledger n 10597 3) : False :=
  h.low (d:=17)

private theorem row10601_2 {n : ℕ} (h : Ledger n 10601 2) : False :=
  h.low (d:=257)

private theorem row10601_3 {n : ℕ} (h : Ledger n 10601 3) : False :=
  h.low (d:=17)

private theorem row10613_2 {n : ℕ} (h : Ledger n 10613 2) : False := by
  have h0 : 6343408229110681∣n := (show 6343408229110681∣shell 10613 2 by decide +kernel).trans h.root
  have child := h.next 6343408229110681 67 p6343408229110681 h0 (by decide +kernel) p67 (by decide) (by decide +kernel)
  exact (by decide : 67∉smallPrimes) (h.small 67 p67 child (by decide))

private theorem row10613_3 {n : ℕ} (h : Ledger n 10613 3) : False :=
  h.low (d:=17)

private theorem row10639_2 {n : ℕ} (h : Ledger n 10639 2) : False :=
  h.low (d:=953)

private theorem row10639_3 {n : ℕ} (h : Ledger n 10639 3) : False :=
  h.low (d:=17)

private theorem row10657_2 {n : ℕ} (h : Ledger n 10657 2) : False :=
  h.low (d:=17)

private theorem row10657_3 {n : ℕ} (h : Ledger n 10657 3) : False :=
  h.low (d:=113)

private theorem row10667_2 {n : ℕ} (h : Ledger n 10667 2) : False :=
  h.low (d:=17)

private theorem row10667_3 {n : ℕ} (h : Ledger n 10667 3) : False :=
  h.low (d:=977)

private theorem row10789_2 {n : ℕ} (h : Ledger n 10789 2) : False :=
  h.low (d:=761)

private theorem row10789_3 {n : ℕ} (h : Ledger n 10789 3) : False :=
  h.low (d:=17)

theorem span10558 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10558≤z) (hi : z<10814) : False := by
  have table : ∀i : Fin 256, Allowed (10558+i.val) →
      10558+i.val=10597 ∨ 10558+i.val=10601 ∨ 10558+i.val=10613 ∨ 10558+i.val=10639 ∨ 10558+i.val=10657 ∨ 10558+i.val=10667 ∨ 10558+i.val=10789 := by decide +kernel
  let i : Fin 256 := ⟨z-10558,by omega⟩
  have eq : 10558+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row10597_2 h
    · exact row10597_3 h
  · rcases hb with rfl|rfl
    · exact row10601_2 h
    · exact row10601_3 h
  · rcases hb with rfl|rfl
    · exact row10613_2 h
    · exact row10613_3 h
  · rcases hb with rfl|rfl
    · exact row10639_2 h
    · exact row10639_3 h
  · rcases hb with rfl|rfl
    · exact row10657_2 h
    · exact row10657_3 h
  · rcases hb with rfl|rfl
    · exact row10667_2 h
    · exact row10667_3 h
  · rcases hb with rfl|rfl
    · exact row10789_2 h
    · exact row10789_3 h

private theorem row10831_2 {n : ℕ} (h : Ledger n 10831 2) : False :=
  h.low (d:=17)

private theorem row10831_3 {n : ℕ} (h : Ledger n 10831 3) : False := by
  have h0 : 106129∣n := (show 106129∣shell 10831 3 by decide +kernel).trans h.root
  exact h.used 106129 5 19 p106129 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row10837_2 {n : ℕ} (h : Ledger n 10837 2) : False :=
  h.low (d:=17)

private theorem row10837_3 {n : ℕ} (h : Ledger n 10837 3) : False :=
  h.low (d:=97)

private theorem row10853_2 {n : ℕ} (h : Ledger n 10853 2) : False :=
  h.low (d:=241)

private theorem row10853_3 {n : ℕ} (h : Ledger n 10853 3) : False :=
  h.low (d:=17)

private theorem row10909_2 {n : ℕ} (h : Ledger n 10909 2) : False :=
  h.low (d:=41)

private theorem row10909_3 {n : ℕ} (h : Ledger n 10909 3) : False :=
  h.low (d:=17)

private theorem row10973_2 {n : ℕ} (h : Ledger n 10973 2) : False :=
  h.low (d:=17)

private theorem row10973_3 {n : ℕ} (h : Ledger n 10973 3) : False :=
  h.low (d:=97)

private theorem row11047_2 {n : ℕ} (h : Ledger n 11047 2) : False :=
  h.low (d:=257)

private theorem row11047_3 {n : ℕ} (h : Ledger n 11047 3) : False :=
  h.low (d:=17)

theorem span10814 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10814≤z) (hi : z<11070) : False := by
  have table : ∀i : Fin 256, Allowed (10814+i.val) →
      10814+i.val=10831 ∨ 10814+i.val=10837 ∨ 10814+i.val=10853 ∨ 10814+i.val=10909 ∨ 10814+i.val=10973 ∨ 10814+i.val=11047 := by decide +kernel
  let i : Fin 256 := ⟨z-10814,by omega⟩
  have eq : 10814+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row10831_2 h
    · exact row10831_3 h
  · rcases hb with rfl|rfl
    · exact row10837_2 h
    · exact row10837_3 h
  · rcases hb with rfl|rfl
    · exact row10853_2 h
    · exact row10853_3 h
  · rcases hb with rfl|rfl
    · exact row10909_2 h
    · exact row10909_3 h
  · rcases hb with rfl|rfl
    · exact row10973_2 h
    · exact row10973_3 h
  · rcases hb with rfl|rfl
    · exact row11047_2 h
    · exact row11047_3 h

private theorem row11093_2 {n : ℕ} (h : Ledger n 11093 2) : False :=
  h.low (d:=17)

private theorem row11093_3 {n : ℕ} (h : Ledger n 11093 3) : False :=
  h.low (d:=2417)

private theorem row11171_2 {n : ℕ} (h : Ledger n 11171 2) : False :=
  h.low (d:=17)

private theorem row11171_3 {n : ℕ} (h : Ledger n 11171 3) : False := by
  have h0 : 3766417∣n := (show 3766417∣shell 11171 3 by decide +kernel).trans h.root
  have child := h.next 3766417 17 p3766417 h0 (by decide +kernel) p17 (by decide) (by decide +kernel)
  exact (by decide : 17∉smallPrimes) (h.small 17 p17 child (by decide))

private theorem row11213_2 {n : ℕ} (h : Ledger n 11213 2) : False :=
  h.low (d:=4721)

private theorem row11213_3 {n : ℕ} (h : Ledger n 11213 3) : False :=
  h.low (d:=17)

private theorem row11243_2 {n : ℕ} (h : Ledger n 11243 2) : False :=
  h.low (d:=7481)

private theorem row11243_3 {n : ℕ} (h : Ledger n 11243 3) : False :=
  h.low (d:=17)

private theorem row11251_2 {n : ℕ} (h : Ledger n 11251 2) : False :=
  h.low (d:=89)

private theorem row11251_3 {n : ℕ} (h : Ledger n 11251 3) : False :=
  h.low (d:=17)

private theorem row11287_2 {n : ℕ} (h : Ledger n 11287 2) : False := by
  have h0 : 8114917417192081∣n := (show 8114917417192081∣shell 11287 2 by decide +kernel).trans h.root
  exact h.used 8114917417192081 7 223 p8114917417192081 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row11287_3 {n : ℕ} (h : Ledger n 11287 3) : False := by
  have h0 : 46528529∣n := (show 46528529∣shell 11287 3 by decide +kernel).trans h.root
  exact h.used 46528529 3 5 p46528529 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row11311_2 {n : ℕ} (h : Ledger n 11311 2) : False :=
  h.low (d:=937)

private theorem row11311_3 {n : ℕ} (h : Ledger n 11311 3) : False :=
  h.low (d:=17)

theorem span11070 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11070≤z) (hi : z<11326) : False := by
  have table : ∀i : Fin 256, Allowed (11070+i.val) →
      11070+i.val=11093 ∨ 11070+i.val=11171 ∨ 11070+i.val=11213 ∨ 11070+i.val=11243 ∨ 11070+i.val=11251 ∨ 11070+i.val=11287 ∨ 11070+i.val=11311 := by decide +kernel
  let i : Fin 256 := ⟨z-11070,by omega⟩
  have eq : 11070+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row11093_2 h
    · exact row11093_3 h
  · rcases hb with rfl|rfl
    · exact row11171_2 h
    · exact row11171_3 h
  · rcases hb with rfl|rfl
    · exact row11213_2 h
    · exact row11213_3 h
  · rcases hb with rfl|rfl
    · exact row11243_2 h
    · exact row11243_3 h
  · rcases hb with rfl|rfl
    · exact row11251_2 h
    · exact row11251_3 h
  · rcases hb with rfl|rfl
    · exact row11287_2 h
    · exact row11287_3 h
  · rcases hb with rfl|rfl
    · exact row11311_2 h
    · exact row11311_3 h

private theorem row11351_2 {n : ℕ} (h : Ledger n 11351 2) : False := by
  have h0 : 8300542910365201∣n := (show 8300542910365201∣shell 11351 2 by decide +kernel).trans h.root
  exact h.used 8300542910365201 7 223 p8300542910365201 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row11351_3 {n : ℕ} (h : Ledger n 11351 3) : False :=
  h.low (d:=17)

private theorem row11423_2 {n : ℕ} (h : Ledger n 11423 2) : False := by
  have h0 : 56524249∣n := (show 56524249∣shell 11423 2 by decide +kernel).trans h.root
  exact h.used 56524249 5 19 p56524249 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row11423_3 {n : ℕ} (h : Ledger n 11423 3) : False :=
  h.low (d:=1777)

private theorem row11497_2 {n : ℕ} (h : Ledger n 11497 2) : False :=
  h.low (d:=977)

private theorem row11497_3 {n : ℕ} (h : Ledger n 11497 3) : False :=
  h.low (d:=17)

private theorem row11527_2 {n : ℕ} (h : Ledger n 11527 2) : False :=
  h.low (d:=3617)

private theorem row11527_3 {n : ℕ} (h : Ledger n 11527 3) : False :=
  h.low (d:=1777)

theorem span11326 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11326≤z) (hi : z<11582) : False := by
  have table : ∀i : Fin 256, Allowed (11326+i.val) →
      11326+i.val=11351 ∨ 11326+i.val=11423 ∨ 11326+i.val=11497 ∨ 11326+i.val=11527 := by decide +kernel
  let i : Fin 256 := ⟨z-11326,by omega⟩
  have eq : 11326+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row11351_2 h
    · exact row11351_3 h
  · rcases hb with rfl|rfl
    · exact row11423_2 h
    · exact row11423_3 h
  · rcases hb with rfl|rfl
    · exact row11497_2 h
    · exact row11497_3 h
  · rcases hb with rfl|rfl
    · exact row11527_2 h
    · exact row11527_3 h

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

private theorem row11587_2 {n : ℕ} (h : Ledger n 11587 2) : False :=
  h.low (d:=1697)

private theorem row11587_3 {n : ℕ} (h : Ledger n 11587 3) : False :=
  h.low (d:=17)

private theorem row11681_2 {n : ℕ} (h : Ledger n 11681 2) : False :=
  h.low (d:=17)

private theorem row11681_3 {n : ℕ} (h : Ledger n 11681 3) : False :=
  h.low (d:=113)

private theorem row11717_2 {n : ℕ} (h : Ledger n 11717 2) : False := by
  have h0 : 9424009690635961∣n := (show 9424009690635961∣shell 11717 2 by decide +kernel).trans h.root
  have child := h.next 9424009690635961 397 p9424009690635961 h0 (by decide +kernel) p397 (by decide) (by decide +kernel)
  exact (by decide : 397∉smallPrimes) (h.small 397 p397 child (by decide))

private theorem row11717_3 {n : ℕ} (h : Ledger n 11717 3) : False :=
  h.low (d:=113)

private theorem row11779_2 {n : ℕ} (h : Ledger n 11779 2) : False :=
  h.low (d:=17)

private theorem row11779_3 {n : ℕ} (h : Ledger n 11779 3) : False := by
  have h0 : 18433∣n := (show 18433∣shell 11779 3 by decide +kernel).trans h.root
  have child := h.next 18433 13 p18433 h0 (by decide +kernel) p13 (by decide) (by decide +kernel)
  exact (by decide : 13∉smallPrimes) (h.small 13 p13 child (by decide))

private theorem row11813_2 {n : ℕ} (h : Ledger n 11813 2) : False :=
  h.low (d:=17)

private theorem row11813_3 {n : ℕ} (h : Ledger n 11813 3) : False := by
  have h0 : 83459329∣n := (show 83459329∣shell 11813 3 by decide +kernel).trans h.root
  exact h.used 83459329 5 19 p83459329 h0 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

theorem span11582 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11582≤z) (hi : z<11838) : False := by
  have table : ∀i : Fin 256, Allowed (11582+i.val) →
      11582+i.val=11587 ∨ 11582+i.val=11681 ∨ 11582+i.val=11717 ∨ 11582+i.val=11779 ∨ 11582+i.val=11813 := by decide +kernel
  let i : Fin 256 := ⟨z-11582,by omega⟩
  have eq : 11582+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row11587_2 h
    · exact row11587_3 h
  · rcases hb with rfl|rfl
    · exact row11681_2 h
    · exact row11681_3 h
  · rcases hb with rfl|rfl
    · exact row11717_2 h
    · exact row11717_3 h
  · rcases hb with rfl|rfl
    · exact row11779_2 h
    · exact row11779_3 h
  · rcases hb with rfl|rfl
    · exact row11813_2 h
    · exact row11813_3 h

private theorem row11839_2 {n : ℕ} (h : Ledger n 11839 2) : False :=
  h.low (d:=241)

private theorem row11839_3 {n : ℕ} (h : Ledger n 11839 3) : False :=
  h.low (d:=17)

private theorem row11887_2 {n : ℕ} (h : Ledger n 11887 2) : False :=
  h.low (d:=41)

private theorem row11887_3 {n : ℕ} (h : Ledger n 11887 3) : False :=
  h.low (d:=6257)

private theorem row11959_2 {n : ℕ} (h : Ledger n 11959 2) : False :=
  h.low (d:=17)

private theorem row11959_3 {n : ℕ} (h : Ledger n 11959 3) : False := by
  have h0 : 4846730329313∣n := (show 4846730329313∣shell 11959 3 by decide +kernel).trans h.root
  exact h.used 4846730329313 3 5 p4846730329313 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row11987_2 {n : ℕ} (h : Ledger n 11987 2) : False :=
  h.low (d:=17)

private theorem row11987_3 {n : ℕ} (h : Ledger n 11987 3) : False := by
  have h0 : 98406593∣n := (show 98406593∣shell 11987 3 by decide +kernel).trans h.root
  exact h.used 98406593 3 5 p98406593 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row12041_2 {n : ℕ} (h : Ledger n 12041 2) : False :=
  h.low (d:=761)

private theorem row12041_3 {n : ℕ} (h : Ledger n 12041 3) : False :=
  h.low (d:=17)

private theorem row12049_2 {n : ℕ} (h : Ledger n 12049 2) : False := by
  have h0 : 98897∣n := (show 98897∣shell 12049 2 by decide +kernel).trans h.root
  exact h.used 98897 3 5 p98897 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row12049_3 {n : ℕ} (h : Ledger n 12049 3) : False :=
  h.low (d:=113)

theorem span11838 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11838≤z) (hi : z<12094) : False := by
  have table : ∀i : Fin 256, Allowed (11838+i.val) →
      11838+i.val=11839 ∨ 11838+i.val=11887 ∨ 11838+i.val=11959 ∨ 11838+i.val=11987 ∨ 11838+i.val=12041 ∨ 11838+i.val=12049 := by decide +kernel
  let i : Fin 256 := ⟨z-11838,by omega⟩
  have eq : 11838+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row11839_2 h
    · exact row11839_3 h
  · rcases hb with rfl|rfl
    · exact row11887_2 h
    · exact row11887_3 h
  · rcases hb with rfl|rfl
    · exact row11959_2 h
    · exact row11959_3 h
  · rcases hb with rfl|rfl
    · exact row11987_2 h
    · exact row11987_3 h
  · rcases hb with rfl|rfl
    · exact row12041_2 h
    · exact row12041_3 h
  · rcases hb with rfl|rfl
    · exact row12049_2 h
    · exact row12049_3 h

private theorem row12143_2 {n : ℕ} (h : Ledger n 12143 2) : False :=
  h.low (d:=257)

private theorem row12143_3 {n : ℕ} (h : Ledger n 12143 3) : False :=
  h.low (d:=17)

private theorem row12197_2 {n : ℕ} (h : Ledger n 12197 2) : False :=
  h.low (d:=17)

private theorem row12197_3 {n : ℕ} (h : Ledger n 12197 3) : False := by
  have h0 : 3436481∣n := (show 3436481∣shell 12197 3 by decide +kernel).trans h.root
  exact h.used 3436481 3 5 p3436481 h0 (by decide +kernel) p3 p5 (by decide) (by decide) (by decide +kernel)

private theorem row12211_2 {n : ℕ} (h : Ledger n 12211 2) : False := by
  have h0 : 18693601∣n := (show 18693601∣shell 12211 2 by decide +kernel).trans h.root
  have child := h.next 18693601 587 p18693601 h0 (by decide +kernel) p587 (by decide) (by decide +kernel)
  exact (by decide : 587∉smallPrimes) (h.small 587 p587 child (by decide))

private theorem row12211_3 {n : ℕ} (h : Ledger n 12211 3) : False :=
  h.low (d:=17)

private theorem row12227_2 {n : ℕ} (h : Ledger n 12227 2) : False :=
  h.low (d:=4441)

private theorem row12227_3 {n : ℕ} (h : Ledger n 12227 3) : False := by
  have h0 : 134161∣n := (show 134161∣shell 12227 3 by decide +kernel).trans h.root
  exact h.used 134161 7 223 p134161 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row12241_2 {n : ℕ} (h : Ledger n 12241 2) : False :=
  h.low (d:=569)

private theorem row12241_3 {n : ℕ} (h : Ledger n 12241 3) : False := by
  have h0 : 1204746855553∣n := (show 1204746855553∣shell 12241 3 by decide +kernel).trans h.root
  have child := h.next 1204746855553 11 p1204746855553 h0 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row12251_2 {n : ℕ} (h : Ledger n 12251 2) : False := by
  have h0 : 11263053934587001∣n := (show 11263053934587001∣shell 12251 2 by decide +kernel).trans h.root
  have child := h.next 11263053934587001 37 p11263053934587001 h0 (by decide +kernel) p37 (by decide) (by decide +kernel)
  exact (by decide : 37∉smallPrimes) (h.small 37 p37 child (by decide))

private theorem row12251_3 {n : ℕ} (h : Ledger n 12251 3) : False :=
  h.low (d:=17)

private theorem row12281_2 {n : ℕ} (h : Ledger n 12281 2) : False := by
  have h0 : 26641∣n := (show 26641∣shell 12281 2 by decide +kernel).trans h.root
  exact h.used 26641 7 223 p26641 h0 (by decide +kernel) p7 p223 (by decide) (by decide) (by decide +kernel)

private theorem row12281_3 {n : ℕ} (h : Ledger n 12281 3) : False :=
  h.low (d:=17)

theorem span12094 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12094≤z) (hi : z<12350) : False := by
  have table : ∀i : Fin 256, Allowed (12094+i.val) →
      12094+i.val=12143 ∨ 12094+i.val=12197 ∨ 12094+i.val=12211 ∨ 12094+i.val=12227 ∨ 12094+i.val=12241 ∨ 12094+i.val=12251 ∨ 12094+i.val=12281 := by decide +kernel
  let i : Fin 256 := ⟨z-12094,by omega⟩
  have eq : 12094+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row12143_2 h
    · exact row12143_3 h
  · rcases hb with rfl|rfl
    · exact row12197_2 h
    · exact row12197_3 h
  · rcases hb with rfl|rfl
    · exact row12211_2 h
    · exact row12211_3 h
  · rcases hb with rfl|rfl
    · exact row12227_2 h
    · exact row12227_3 h
  · rcases hb with rfl|rfl
    · exact row12241_2 h
    · exact row12241_3 h
  · rcases hb with rfl|rfl
    · exact row12251_2 h
    · exact row12251_3 h
  · rcases hb with rfl|rfl
    · exact row12281_2 h
    · exact row12281_3 h

private theorem row12391_2 {n : ℕ} (h : Ledger n 12391 2) : False :=
  h.low (d:=17)

private theorem row12391_3 {n : ℕ} (h : Ledger n 12391 3) : False :=
  h.low (d:=353)

private theorem row12401_2 {n : ℕ} (h : Ledger n 12401 2) : False :=
  h.low (d:=17)

private theorem row12401_3 {n : ℕ} (h : Ledger n 12401 3) : False :=
  h.low (d:=401)

private theorem row12421_2 {n : ℕ} (h : Ledger n 12421 2) : False := by
  have h0 : 19761697∣n := (show 19761697∣shell 12421 2 by decide +kernel).trans h.root
  have child := h.next 19761697 11 p19761697 h0 (by decide +kernel) p11 (by decide) (by decide +kernel)
  exact (by decide : 11∉smallPrimes) (h.small 11 p11 child (by decide))

private theorem row12421_3 {n : ℕ} (h : Ledger n 12421 3) : False :=
  h.low (d:=17)

private theorem row12437_2 {n : ℕ} (h : Ledger n 12437 2) : False :=
  h.low (d:=41)

private theorem row12437_3 {n : ℕ} (h : Ledger n 12437 3) : False :=
  h.low (d:=17)

private theorem row12473_2 {n : ℕ} (h : Ledger n 12473 2) : False :=
  h.low (d:=73)

private theorem row12473_3 {n : ℕ} (h : Ledger n 12473 3) : False :=
  h.low (d:=17)

private theorem row12517_2 {n : ℕ} (h : Ledger n 12517 2) : False :=
  h.low (d:=1609)

private theorem row12517_3 {n : ℕ} (h : Ledger n 12517 3) : False :=
  h.low (d:=17)

private theorem row12577_2 {n : ℕ} (h : Ledger n 12577 2) : False :=
  h.low (d:=97)

private theorem row12577_3 {n : ℕ} (h : Ledger n 12577 3) : False :=
  h.low (d:=17)

theorem span12350 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12350≤z) (hi : z<12606) : False := by
  have table : ∀i : Fin 256, Allowed (12350+i.val) →
      12350+i.val=12391 ∨ 12350+i.val=12401 ∨ 12350+i.val=12421 ∨ 12350+i.val=12437 ∨ 12350+i.val=12473 ∨ 12350+i.val=12517 ∨ 12350+i.val=12577 := by decide +kernel
  let i : Fin 256 := ⟨z-12350,by omega⟩
  have eq : 12350+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact row12391_2 h
    · exact row12391_3 h
  · rcases hb with rfl|rfl
    · exact row12401_2 h
    · exact row12401_3 h
  · rcases hb with rfl|rfl
    · exact row12421_2 h
    · exact row12421_3 h
  · rcases hb with rfl|rfl
    · exact row12437_2 h
    · exact row12437_3 h
  · rcases hb with rfl|rfl
    · exact row12473_2 h
    · exact row12473_3 h
  · rcases hb with rfl|rfl
    · exact row12517_2 h
    · exact row12517_3 h
  · rcases hb with rfl|rfl
    · exact row12577_2 h
    · exact row12577_3 h

private theorem row12619_2 {n : ℕ} (h : Ledger n 12619 2) : False :=
  h.low (d:=73)

private theorem row12619_3 {n : ℕ} (h : Ledger n 12619 3) : False :=
  h.low (d:=17)

private theorem row12647_2 {n : ℕ} (h : Ledger n 12647 2) : False := by
  have h0 : 1030297∣n := (show 1030297∣shell 12647 2 by decide +kernel).trans h.root
  have h1 := h.next 1030297 515149 p1030297 h0 (by decide +kernel) p515149 (by decide) (by decide +kernel)
  exact h.used 515149 5 19 p515149 h1 (by decide +kernel) p5 p19 (by decide) (by decide) (by decide +kernel)

private theorem row12647_3 {n : ℕ} (h : Ledger n 12647 3) : False :=
  h.low (d:=241)

theorem span12606 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12606≤z) (hi : z<12663) : False := by
  have table : ∀i : Fin 57, Allowed (12606+i.val) →
      12606+i.val=12619 ∨ 12606+i.val=12647 := by decide +kernel
  let i : Fin 57 := ⟨z-12606,by omega⟩
  have eq : 12606+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl
  · rcases hb with rfl|rfl
    · exact row12619_2 h
    · exact row12619_3 h
  · rcases hb with rfl|rfl
    · exact row12647_2 h
    · exact row12647_3 h

end OMA.HigherPair

/-! Complete rank-two component exclusions for the two lowest higher phases. -/
namespace OMA.HigherPair

theorem completion {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2622≤z) (hi : z≤12662) : False := by
  by_cases cut0 : z<7742
  · by_cases cut1 : z<5182
    · by_cases cut2 : z<3902
      · by_cases cut3 : z<3134
        · by_cases cut4 : z<2878
          · exact span2622 h hb keep (by omega) (by omega)
          · exact span2878 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<3390
          · exact span3134 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<3646
            · exact span3390 h hb keep (by omega) (by omega)
            · exact span3646 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<4414
        · by_cases cut4 : z<4158
          · exact span3902 h hb keep (by omega) (by omega)
          · exact span4158 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<4670
          · exact span4414 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<4926
            · exact span4670 h hb keep (by omega) (by omega)
            · exact span4926 h hb keep (by omega) (by omega)
    · by_cases cut2 : z<6462
      · by_cases cut3 : z<5694
        · by_cases cut4 : z<5438
          · exact span5182 h hb keep (by omega) (by omega)
          · exact span5438 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<5950
          · exact span5694 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<6206
            · exact span5950 h hb keep (by omega) (by omega)
            · exact span6206 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<6974
        · by_cases cut4 : z<6718
          · exact span6462 h hb keep (by omega) (by omega)
          · exact span6718 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<7230
          · exact span6974 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<7486
            · exact span7230 h hb keep (by omega) (by omega)
            · exact span7486 h hb keep (by omega) (by omega)
  · by_cases cut1 : z<10302
    · by_cases cut2 : z<9022
      · by_cases cut3 : z<8254
        · by_cases cut4 : z<7998
          · exact span7742 h hb keep (by omega) (by omega)
          · exact span7998 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<8510
          · exact span8254 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<8766
            · exact span8510 h hb keep (by omega) (by omega)
            · exact span8766 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<9534
        · by_cases cut4 : z<9278
          · exact span9022 h hb keep (by omega) (by omega)
          · exact span9278 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<9790
          · exact span9534 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<10046
            · exact span9790 h hb keep (by omega) (by omega)
            · exact span10046 h hb keep (by omega) (by omega)
    · by_cases cut2 : z<11582
      · by_cases cut3 : z<10814
        · by_cases cut4 : z<10558
          · exact span10302 h hb keep (by omega) (by omega)
          · exact span10558 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<11070
          · exact span10814 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<11326
            · exact span11070 h hb keep (by omega) (by omega)
            · exact span11326 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<12094
        · by_cases cut4 : z<11838
          · exact span11582 h hb keep (by omega) (by omega)
          · exact span11838 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<12350
          · exact span12094 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<12606
            · exact span12350 h hb keep (by omega) (by omega)
            · exact span12606 h hb keep (by omega) (by omega)

end OMA.HigherPair

/-! The large Fermat prime is the only repeated prime dividing the dyadic source. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17 (class_root)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (block_dvd binary_phase)

private theorem unique_candidate {z q : ℕ} (zp : z.Prime) (qp : q.Prime)
    (lo : 2622≤z) (hi : z≤12662) (phase : 256∣z-1) (first : First z q) : z=7681 := by
  let W := Nat.factorial 317
  have tab : ∀i : Fin 50, let k:=256*i.val+1
      2622≤k → k≤12662 → k.Coprime W →
      ((2*k-1).Coprime W ∨ (4*k-1).Coprime W ∨ (k<3200 ∧ (8*k-1).Coprime W)) →
      k=7681 := by decide +kernel
  have qbig : 317<q := by
    rcases first with h|h|⟨_,h⟩ <;> clear * - h lo <;> omega
  have sq := qp.coprime_factorial_of_lt qbig
  have one : ((2*z-1).Coprime W ∨ (4*z-1).Coprime W ∨ (z<3200 ∧ (8*z-1).Coprime W)) := by
    rcases first with h|h|⟨lt,h⟩
    · exact Or.inl ((show 2*z-1=q by omega) ▸ sq)
    · exact Or.inr (Or.inl ((show 4*z-1=q by omega) ▸ sq))
    · exact Or.inr (Or.inr ⟨lt,(show 8*z-1=q by omega) ▸ sq⟩)
  obtain ⟨j,hj⟩:=phase
  have jhi : j<50 := by clear * - hj hi lo; omega
  have eq : 256*j+1=z := by clear * - hj lo; omega
  have use := tab ⟨j,jhi⟩
  change 2622≤256*j+1 → 256*j+1≤12662 → _ at use
  rw [eq] at use
  exact use lo hi (zp.coprime_factorial_of_lt (by omega)) one

theorem unique_binary {n z : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mz : z∈S) (lo : 2622≤z)
    (h128 : 128∣padicValNat 2 n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (out : Outcome n z S) :
    ∃r∈S, 974849≤r ∧ r%3=2 ∧ r∣2^(padicValNat 2 n)+1 ∧
      (∀p∈S,p∣2^(padicValNat 2 n)+1 ↔ p=r) := by
  obtain ⟨r,mr,pair,hi,r3,seed,bound,q,mq,_,first,_⟩ := out
  have zp := ((hs z).mp mz).1
  have notseed : ¬z∣2^(padicValNat 2 n)+1 := by
    intro hits
    have phase := binary_phase zp ((by decide : 2<2622).trans_le lo) h128 hits
    obtain rfl := unique_candidate zp (Nat.prime_of_mem_primeFactors mq) lo bound phase first
    have lift : 23569921∣2^(padicValNat 2 n)+1 := by
      apply class_root ((by decide : 64∣128).trans h128) hits
        (o:=60) (t:=30) (by decide +kernel) _ (by decide) (by decide) (by decide +kernel)
      have t : ∀i : Fin 60,7681∣(2^64)^i.val+1 → i.val=30 := by decide +kernel
      exact fun j hj => t ⟨j,hj⟩
    have pos : 0<padicValNat 2 n := by
      by_contra! no
      have e := Nat.eq_zero_of_le_zero no
      rw [e] at hits
      exact (by decide : ¬7681∣2^0+1) hits
    have two := Nat.prime_two.mem_primeFactors (dvd_of_one_le_padicValNat pos) good.2.ne'
    have pp : Nat.Prime 23569921 := by norm_num1
    have pd := block_dvd good two pp (by decide) (by
      simpa only [Nat.factorization_def n Nat.prime_two] using lift)
    have nr : (23569921:ℕ)≠r := fun e => (by decide : ¬23569921%3=2) (e ▸ r3)
    have notS : 23569921∉S := by rw [pair]; simp [nr]
    have no : ¬2≤n.factorization 23569921 := fun e => notS ((hs _).mpr
      ⟨pp,by decide,(pp.pow_dvd_iff_le_factorization good.2.ne').mpr e⟩)
    have posP := pp.factorization_pos_of_dvd good.2.ne' pd
    have e1 : n.factorization 23569921=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge no)) posP
    have forbidden := block_dvd good (pp.mem_primeFactors pd good.2.ne') (by decide : Nat.Prime 17)
      (by decide) (by rw [e1,pow_one]; decide)
    exact (by decide : 17∉([2,3,5,7,19,31,223,991,1783]:List ℕ)) (small 17 (by decide) forbidden (by decide))
  refine ⟨r,mr,hi,r3,seed,?_⟩
  intro p mp
  constructor
  · intro h
    rw [pair] at mp
    rcases mem_insert.mp mp with e|e
    · exact (notseed (e ▸ h)).elim
    · exact mem_singleton.mp e
  · rintro rfl
    exact seed

end OMA.HigherPair

/-! Under the original H3 data, exactly two repeated odd primes exclude phases 2 and 3. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (binary_phase)

theorem rank_two_higher : ∀ z b : ℕ,
  ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → Outcome n z S ∧ (∃r∈S, 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧ (∀p∈S,p∣2^a+1 ↔ p=r)) ∧ 4≤b := by
  intro z b n S
  dsimp only
  intro zp lo hi good sieve mz minz _ geo adm mass div allN small known _ lower _ u _ _ _ _ md _ vals card
  obtain out := registered_pair good sieve mz lo hi minz card geo adm mass div allN small known
  refine ⟨out,unique_binary good sieve mz lo div small out,?_⟩
  by_contra! upper
  have hb : b=2 ∨ b=3 := by clear * - lower upper; omega
  obtain ⟨r,mr,pair,rlo,r3,root,bound,q,mq,one,first,_⟩ := out
  have rp := ((sieve r).mp mr).1
  have phase := binary_phase rp ((by decide : 2<974849).trans_le rlo) div root
  have context := ledger good sieve pair lo rlo r3 phase small known md (fun p hp => (vals p hp).1)
  have ok := allowed_of_first zp (Nat.prime_of_mem_primeFactors mq) lo first
  exact completion context hb ok lo bound

end OMA.HigherPair

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z b n S
  dsimp only
  intro zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card
  obtain ⟨out,⟨r,mr,_,_,_,unique⟩,phase⟩ := OMA.HigherPair.rank_two_higher z b n S zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card
  obtain ⟨s,ms,pair,large,s3,seed,bound,q,mq,one,first,one3,two3⟩ := out
  have same : s=r := (unique s ms).mp seed
  subst s
  exact ⟨phase,bound,⟨r,mr,pair,large,s3,seed,unique⟩,⟨q,mq,one,first,one3,two3⟩⟩
