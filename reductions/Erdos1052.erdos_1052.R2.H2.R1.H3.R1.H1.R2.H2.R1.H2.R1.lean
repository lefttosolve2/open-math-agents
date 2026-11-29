import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1
import Mathlib

/-! The common prime of the denominator and the binary seed must satisfy both the order condition and every shifted-prime collision witness. The collision lemma is from the parent. The order proof follows the merged dyadic prime supply reduction. A Lucas certificate verifies the larger prime divisor of the sixth Fermat number. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private theorem lucas_checked (p g f : ℕ) (fs : List (ℕ × ℕ))
    (hp : 1 < p) (lt : p < 16^f) (fac : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (pp : ∀ w ∈ fs, w.1.Prime)
    (checked : let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
               value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1) : p.Prime := by
  let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
  change value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1 at checked
  have power (e : ℕ) (he : e < 16^f) : ((g : ZMod p)^e = 1) ↔ value e = 1 := by
    rw [show value e = g ^ e % p from powMod_eq p f g e he]
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hp] using
      ZMod.natCast_eq_natCast_iff' (g^e) 1 p
  apply certify_prime p (g : ZMod p) fs fac
  · intro w hw
    exact ⟨pp w hw,fun bad => checked.2 w hw ((power _
      ((Nat.div_le_self _ _).trans_lt ((Nat.sub_le p 1).trans_lt lt))).mp bad)⟩
  · exact (power _ ((Nat.sub_le p 1).trans_lt lt)).mpr checked.1


set_option maxRecDepth 8192 in
private theorem fermat_six_factor : Nat.Prime 67280421310721 := by
  refine lucas_checked 67280421310721 3 12 [(2,8),(5,1),(47,1),(373,1),(2998279,1)]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem orderOf_two_mod_odd_prime_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (ha1 : 1 ≤ a) :
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow_2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hdvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hndvd_a : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg_ne (hpow_a.symm.trans h1)
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2k_dvd : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod p)).factorization 2 < a.factorization 2 + 1 :=
      Nat.lt_of_not_le fun hge =>
        hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr hge)
    have hfac_le : ∀ q : ℕ, (orderOf (2 : ZMod p)).factorization q ≤ a.factorization q := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        omega
      · have hle_2a_q : (orderOf (2 : ZMod p)).factorization q ≤ (2 * a).factorization q :=
          (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a q
        rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
          Nat.prime_two.factorization] at hle_2a_q
        simp only [Finsupp.single_apply, Ne.symm hq2, ↓reduceIte, zero_add] at hle_2a_q
        exact hle_2a_q
    exact hndvd_a ((Nat.factorization_le_iff_dvd ho0 ha0).mp hfac_le)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  exact h2k_dvd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)

private theorem certificate {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (rows : List (ℕ × List ℕ)) (R : List ℕ)
    (hm : m ∣ a ∧ Odd (a/m)) (mpos : m ≠ 0)
    (primes : ∀ x ∈ (rows.flatMap fun w => w.1 :: w.2), x.Prime)
    (valid : ∀ row ∈ rows, row.1 ≠ 2 ∧
      (∀ p ∈ row.2.toFinset, p ≠ 2 ∧
        (p ∣ 2^m+1 ∨ ∃ z ∈ row.2.toFinset, p < z ∧ p ∣ 1+z)) ∧
      row.1^2 ∣ (2^m+1)*(∏ z ∈ row.2.toFinset,(1+z)))
    (cover : ∀ x ∈ (rows.flatMap fun w => w.1 :: w.2),
      2^(m.factorization 2+1) ∣ x-1 → (∀ w ∈ rows, x ∈ w.1 :: w.2) → x ∈ R)
    (ne : rows ≠ []) : r ∈ R := by
  have hb : 2^m+1 ∣ 2^a+1 := by
    calc
      2^m+1 ∣ (2^m)^(a/m)+1 := by simpa only [one_pow] using hm.2.nat_add_dvd_pow_add_pow (2^m) 1
      _ = 2^a+1 := by rw [← pow_mul,Nat.mul_div_cancel' hm.1]
  have subsets (w) (hw : w ∈ rows) : r ∈ w.1 :: w.2 := by
    obtain ⟨q2,gen,hit⟩ := valid w hw
    have one (x) (hx : x ∈ w.1 :: w.2) := primes x (List.mem_flatMap.mpr ⟨w,hw,hx⟩)
    have g (x) (hx : x ∈ w.2.toFinset) := And.intro
      (one x (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))) (gen x hx)
    simpa using OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1.blocked ht bal oneprime hb g (one _ List.mem_cons_self) q2 hit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil rows ne
  have le := (Nat.factorization_le_iff_dvd mpos ha).mpr hm.1 2
  exact cover r (List.mem_flatMap.mpr ⟨w,hw,subsets w hw⟩)
    ((pow_dvd_pow 2 (Nat.succ_le_succ le)).trans order) subsets

def H1 : Prop :=
  ∀ (a h d r : ℕ) (T : Finset ℕ), a ≠ 0 → r.Prime → r ≠ 2 → r ∣ 2^a+1 →
    (∀ z ∈ T, z.Prime ∧ z ≠ 2) →
    (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z) →
    (∀ p : ℕ, p.Prime → p ∣ d → p = r) →
    (∀ m ∈ ([25, 32, 34, 44, 48, 51, 56, 62, 63, 64, 76, 111, 112, 117, 118, 143, 146, 155, 164, 171, 177, 185, 190, 194, 196, 200, 201, 207, 209, 221, 231, 232, 236, 242, 243, 244, 246, 248, 253, 261, 267, 272, 273, 282, 284, 295, 299, 309, 319, 326, 329, 332, 340, 342, 344, 345, 363, 365, 377, 381, 386, 393, 395, 399, 402, 403, 410, 413, 418, 424, 426, 430, 445, 447, 452, 470, 473, 483, 486, 496, 500, 505, 511, 520, 522, 527, 530, 536, 537, 538, 543, 545, 556, 580, 586, 606, 609, 614, 628, 638, 639, 645, 649, 652, 654, 655, 657, 670, 671, 688, 700, 710, 724, 741, 745, 749, 760, 766, 767, 774, 785, 789, 790, 795, 803, 807, 818, 834, 849, 866, 873, 879, 890, 893, 902, 903, 904, 909, 917, 942, 946, 949, 954, 965, 974, 979, 993, 1006, 1010, 1017] : List ℕ), ¬ (m ∣ a ∧ Odd (a/m))) ∧
    (4 ∣ a ∧ Odd (a/4) → r = 17) ∧ (8 ∣ a ∧ Odd (a/8) → r = 257) ∧
    (16 ∣ a ∧ Odd (a/16) → r = 65537)

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
      let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
      max 5 k ≤ a ∧ ¬u.Coprime d ∧ (∀ p, p.Prime → p^2 ∣ u → p ∣ d) ∧
      (∀ m ∈ ({12,14,24,26,30,35,46,50,55,65,66,74,75,83,95,99,102,110,122,123,135,144} : Finset ℕ), ¬ (m ∣ a ∧ Odd (a/m))) ∧
      M.Nonempty ∧ Ω u + (∑ p ∈ T, (f p-1)) = Ω d + M.card ∧
      M.card*(M.card+1) + 2*T.card ≤ 2*(a+1-k) ∧
      (∑ p ∈ T, (1+p).factorization 2) = a+1-k ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z) ∧
    (∀ m ∈ ([25, 32, 34, 44, 48, 51, 56, 62, 63, 64, 76, 111, 112, 117, 118, 143, 146, 155, 164, 171, 177, 185, 190, 194, 196, 200, 201, 207, 209, 221, 231, 232, 236, 242, 243, 244, 246, 248, 253, 261, 267, 272, 273, 282, 284, 295, 299, 309, 319, 326, 329, 332, 340, 342, 344, 345, 363, 365, 377, 381, 386, 393, 395, 399, 402, 403, 410, 413, 418, 424, 426, 430, 445, 447, 452, 470, 473, 483, 486, 496, 500, 505, 511, 520, 522, 527, 530, 536, 537, 538, 543, 545, 556, 580, 586, 606, 609, 614, 628, 638, 639, 645, 649, 652, 654, 655, 657, 670, 671, 688, 700, 710, 724, 741, 745, 749, 760, 766, 767, 774, 785, 789, 790, 795, 803, 807, 818, 834, 849, 866, 873, 879, 890, 893, 902, 903, 904, 909, 917, 942, 946, 949, 954, 965, 974, 979, 993, 1006, 1010, 1017] : List ℕ), ¬ (m ∣ a ∧ Odd (a/m))) ∧
    (4 ∣ a ∧ Odd (a/4) → 17 ∣ d) ∧ (8 ∣ a ∧ Odd (a/8) → 257 ∣ d) ∧
    (16 ∣ a ∧ Odd (a/16) → 65537 ∣ d)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1.H2 := by
  classical
  intro tab residual d k hd hgt hlt h2d card hres
  apply (residual d k hd hgt hlt h2d card hres).subset
  intro a hmem
  let u := 2^a+1
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let T := step^[a] (P u)
  let f := fun p : ℕ => Ω (ordCompl[2] (1+p))
  let M := T.filter (fun p => ordCompl[2] (1+p) = 1)
  obtain ⟨hmin,hcop,hsq,hold,non,cnt,ineq,dyad,bal⟩ := hmem
  change u*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T,p) at bal
  have hprime (x p : ℕ) (hp : p ∈ P x) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨h,h2,_⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h,h2⟩
  have supports (t p : ℕ) (hp : p ∈ step^[t] (P u)) : p.Prime ∧ p ≠ 2 := by
    induction t with
    | zero => exact hprime u p hp
    | succ t ih =>
      rw [Function.iterate_succ_apply'] at hp
      rcases Finset.mem_union.mp hp with h | h
      · exact ih h
      · obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
        exact hprime _ _ hz
  have ht (p : ℕ) (hp : p ∈ T) := supports a p hp
  have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans hmin; omega
  obtain ⟨r,rp,ru,rd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have r2 : r ≠ 2 := fun eq => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (eq ▸ rd))
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp card
  have same (p : ℕ) (pp : p.Prime) (pd : p ∣ d) : p = q := by
    simpa [hq] using (Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩ : p ∈ d.primeFactors)
  have unique (p : ℕ) (pp : p.Prime) (pd : p ∣ d) : p = r := (same p pp pd).trans (same r rp rd).symm
  obtain ⟨f,small,mid,high⟩ := tab a (a+1-k) d r T ha0 rp r2 ru ht bal unique
  exact ⟨hmin,hcop,hsq,hold,non,cnt,ineq,dyad,bal,f,
    fun m => (small m) ▸ rd,fun m => (mid m) ▸ rd,fun m => (high m) ▸ rd⟩

private theorem table_excludes {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (table : List (ℕ × List (ℕ × List ℕ)))
    (checked : ∀ entry ∈ table,
      let m := entry.1
      let rows := entry.2
      m ≠ 0 ∧ rows ≠ [] ∧
      (∀ x ∈ (rows.flatMap fun w => w.1 :: w.2),
        (if x = 67280421310721 then 2 else x).Prime) ∧
      (∀ row ∈ rows, row.1 ≠ 2 ∧
        (∀ p ∈ row.2.toFinset, p ≠ 2 ∧
          (p ∣ 2^m+1 ∨ ∃ z ∈ row.2.toFinset, p < z ∧ p ∣ 1+z)) ∧
        row.1^2 ∣ (2^m+1)*(∏ z ∈ row.2.toFinset,(1+z))) ∧
      (∀ x ∈ (rows.flatMap fun w => w.1 :: w.2), 2^(m.factorization 2+1) ∣ x-1 →
        (∀ w ∈ rows, x ∈ w.1 :: w.2) → x ∈ ([] : List ℕ)))
    (m : ℕ) (hm : m ∈ table.map Prod.fst) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  obtain ⟨⟨j,rows⟩,he,hkey⟩ := List.mem_map.mp hm
  change j = m at hkey
  subst m
  obtain ⟨positive,nonempty,small,valid,cover⟩ := checked (j,rows) he
  have primes (x : ℕ) (hx : x ∈ rows.flatMap fun w => w.1 :: w.2) : x.Prime := by
    by_cases hbig : x = 67280421310721
    · subst x; exact fermat_six_factor
    · simpa only [if_neg hbig] using small x hx
  exact List.not_mem_nil (certificate ht bal oneprime order ha j rows [] mult positive primes valid cover nonempty)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_0 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([25, 32, 34, 44, 48, 51, 56, 62, 63, 64] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (25, [(3, [11]), (13, [1013, 4051]), (3, [251])]),
    (32, [(3, [641, 335021, 3350209, 6700417]), (3, [5, 335021, 3350209, 6700417]), (3, [107, 641])]),
    (34, [(3, [953]), (3, [23, 137])]),
    (44, [(3, [59, 353]), (3, [17])]),
    (48, [(7, [97, 193]), (3, [65537])]),
    (51, [(3, []), (11, [307, 1429, 2857])]),
    (56, [(3, [257, 5153]), (3, [5, 859, 5153]), (3, [11, 43, 257])]),
    (62, [(3, [5, 8681]), (7, [181, 349, 1447, 2791, 5581, 8681]), (5, [349, 2791, 5581])]),
    (63, [(3, []), (5, [19, 5419])]),
    (64, [(5, [13709, 137089, 274177]), (3, [67280421310721])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_1 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([76, 111, 112, 117, 118, 143, 146, 155, 164, 171] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (76, [(3, [29, 1217]), (3, [17])]),
    (111, [(3, []), (7, [3331])]),
    (112, [(5, [449, 2689]), (5, [269, 2689]), (5, [449])]),
    (117, [(3, []), (19, [683, 2731])]),
    (118, [(3, [197, 1181]), (3, [5, 1181]), (3, [11, 23, 3541])]),
    (143, [(3, [683]), (683, [2731]), (3, [2003])]),
    (146, [(7, [293]), (5, [9929])]),
    (155, [(3, [11]), (5, [349, 2791, 5581, 11161])]),
    (164, [(3, [13121]), (3, [17])]),
    (171, [(3, []), (19, [])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_2 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([177, 185, 190, 194, 196, 200, 201, 207, 209, 221] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (177, [(3, []), (5, [13099])]),
    (185, [(3, [11]), (7, [13, 1481, 1777]), (3, [1481])]),
    (190, [(5, []), (229, [457])]),
    (194, [(5, [389]), (3, [647, 3881])]),
    (196, [(3, [59, 353, 3529, 7057]), (3, [17])]),
    (200, [(3, [1601]), (3, [11, 43, 257])]),
    (201, [(3, []), (5, [9649])]),
    (207, [(3, []), (5, [19, 139])]),
    (209, [(3, [419]), (5, [19, 419, 683]), (3, [683])]),
    (221, [(3, [443]), (19, [37, 443, 683, 2731]), (3, [683, 2731])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_3 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([231, 232, 236, 242, 243, 244, 246, 248, 253, 261] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (231, [(3, []), (17, [67, 271, 5419])]),
    (232, [(3, [257, 929]), (5, [929, 5569]), (3, [557, 5569])]),
    (236, [(3, [1889]), (3, [17])]),
    (242, [(5, [199, 397]), (3, [113, 3389]), (5, [3389])]),
    (243, [(3, []), (5, [19, 1459])]),
    (244, [(3, [17, 977]), (3, [41, 163, 977]), (3, [17])]),
    (246, [(7, [13, 2953]), (3, [10169])]),
    (248, [(3, [11, 43, 257]), (5, [19, 8929])]),
    (253, [(3, [683]), (5, [4049]), (3, [4049])]),
    (261, [(3, []), (5, [19, 59])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_4 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([267, 272, 273, 282, 284, 295, 299, 309, 319, 326] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (267, [(3, []), (5, [179, 3739])]),
    (272, [(3, [65537]), (3, [227, 907, 5441])]),
    (273, [(3, []), (5, [19, 683, 2731, 5419])]),
    (282, [(5, [1129]), (3, [3761])]),
    (284, [(3, [17, 2273]), (5, [19, 379, 2273]), (3, [17])]),
    (295, [(3, [11]), (11, [109, 2833]), (3, [5, 109, 2833])]),
    (299, [(3, [2393]), (19, [683, 2393, 2731]), (3, [683, 2731])]),
    (309, [(3, []), (619, [1237, 2473])]),
    (319, [(3, [59]), (5, [19, 59, 683]), (3, [683])]),
    (326, [(5, [109, 653]), (3, [11, 109, 653]), (3, [5, 653]), (3, [17, 67, 9781])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_5 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([329, 332, 340, 342, 344, 345, 363, 365, 377, 381] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (329, [(3, [659]), (11, [43, 659]), (3, [11, 43])]),
    (332, [(3, [17]), (3, [5, 11, 43, 139, 11953])]),
    (340, [(17, []), (3, [227, 1361])]),
    (342, [(5, [109]), (229, [457]), (5, [19, 37])]),
    (344, [(3, [11, 43, 257]), (5, [59, 4129])]),
    (345, [(3, []), (7, [83, 139, 331])]),
    (363, [(3, []), (5, [109, 2179])]),
    (365, [(3, [11]), (11, [439, 877, 1753]), (3, [5, 439, 877, 1753])]),
    (377, [(3, [59]), (5, [19, 59, 683, 2731]), (3, [683, 2731])]),
    (381, [(3, []), (5, [3049])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_6 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([386, 393, 395, 399, 402, 403, 410, 413, 418, 424] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (386, [(5, [3089]), (3, [773, 3089]), (3, [773])]),
    (393, [(3, []), (5, [1049])]),
    (395, [(3, [11]), (11, [461, 5531]), (3, [5531])]),
    (399, [(3, []), (11, [43, 571])]),
    (402, [(5, [269]), (7, [13, 1609, 3217]), (5, [1609, 3217])]),
    (403, [(3, [6449]), (5, [6449]), (3, [683, 2731])]),
    (410, [(5, []), (41, [])]),
    (413, [(3, [11, 43]), (11, [43, 109, 2833]), (3, [827])]),
    (418, [(5, [229]), (229, [457]), (5, [199, 397])]),
    (424, [(3, [257, 1697]), (3, [71, 283, 1697]), (3, [11, 43, 257])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_7 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([426, 430, 445, 447, 452, 470, 473, 483, 486, 496] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (426, [(5, [569]), (7, [13, 853])]),
    (430, [(5, []), (3, [41, 173])]),
    (445, [(3, [11]), (11, [1187, 7121]), (3, [179])]),
    (447, [(3, []), (5, [199, 1193])]),
    (452, [(3, [137, 9041]), (3, [17, 9041]), (3, [17])]),
    (470, [(5, []), (3, [3761])]),
    (473, [(3, [683]), (5, [19, 79, 683, 947]), (3, [947])]),
    (483, [(3, []), (5, [139, 5419])]),
    (486, [(5, [109]), (13, [4861]), (5, [19, 37])]),
    (496, [(3, [65537]), (3, [5, 23, 229, 5953])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_8 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([500, 505, 511, 520, 522, 527, 530, 536, 537, 538] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (500, [(17, [67, 401]), (3, [401, 4001]), (3, [29, 4001])]),
    (505, [(3, [11]), (5, [449, 8081]), (3, [8081])]),
    (511, [(3, [11, 43]), (11, [43, 439, 877, 1753]), (3, [5, 439, 877, 1753]), (3, [11, 439, 877, 1753])]),
    (520, [(3, [347, 2081]), (3, [11, 43, 257])]),
    (522, [(5, [109]), (7, [13, 349]), (5, [19, 37])]),
    (527, [(3, [4217]), (19, [37, 4217]), (3, [113, 3163])]),
    (530, [(5, []), (3, [1061])]),
    (536, [(3, [257, 4289]), (3, [11, 4289]), (3, [11, 43, 257])]),
    (537, [(3, []), (7, [97, 3491, 13963])]),
    (538, [(5, [3229]), (3, [5381, 8609]), (5, [359, 2153])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_9 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([543, 545, 556, 580, 586, 606, 609, 614, 628, 638] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (543, [(3, []), (5, [19, 151, 1811, 3259])]),
    (545, [(3, [11]), (7, [13, 1091]), (3, [1091])]),
    (556, [(3, [71, 6673]), (3, [17])]),
    (580, [(59, [6961]), (17, [9281])]),
    (586, [(3, [5861, 12893]), (7, [307, 12893]), (3, [977, 5861])]),
    (606, [(3, [809]), (5, [19, 607, 1213])]),
    (609, [(3, []), (5, [59, 5419])]),
    (614, [(5, [1229]), (3, [41, 1229]), (5, [7369])]),
    (628, [(5, [29, 3769, 7537]), (3, [17])]),
    (638, [(5, [199, 397]), (3, [1277])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_10 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([639, 645, 649, 652, 654, 655, 657, 670, 671, 688] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (639, [(3, []), (5, [19, 1279, 2557, 5113])]),
    (645, [(3, []), (11, [1033])]),
    (649, [(3, [683]), (5, [19, 109, 683, 2833]), (3, [11, 109, 2833])]),
    (652, [(5, [29, 2609]), (3, [47, 10433])]),
    (654, [(2617, [5233]), (3, [5669])]),
    (655, [(3, [11]), (5, [1049]), (3, [1049])]),
    (657, [(3, []), (5, [19, 439, 877, 1753])]),
    (670, [(5, []), (3, [269])]),
    (671, [(3, [683]), (19, [683, 4027]), (3, [53, 4027])]),
    (688, [(3, [65537]), (3, [2753])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_11 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([700, 710, 724, 741, 745, 749, 760, 766, 767, 774] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (700, [(17, [67, 401]), (3, [467, 2801])]),
    (710, [(5, []), (3, [41, 569])]),
    (724, [(3, [2897]), (3, [17])]),
    (741, [(3, []), (7, [13, 571, 1483])]),
    (745, [(3, [11]), (5, [199, 1193]), (3, [1193])]),
    (749, [(3, [11, 43]), (5, [1499]), (3, [1499])]),
    (760, [(3, [3041]), (3, [11, 43, 257])]),
    (766, [(11, [4597]), (5, [13789])]),
    (767, [(3, [683, 2731]), (5, [179, 10739]), (3, [10739])]),
    (774, [(5, [109]), (3, [29, 173]), (5, [19, 37])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_12 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([785, 789, 790, 795, 803, 807, 818, 834, 849, 866] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (785, [(3, [11]), (11, [131, 1571]), (3, [1571])]),
    (789, [(3, []), (5, [79, 1579])]),
    (790, [(5, []), (3, [53, 317])]),
    (795, [(3, []), (7, [83, 331, 1511, 6043])]),
    (803, [(3, [683]), (5, [19, 439, 683, 877, 1753]), (3, [11243])]),
    (807, [(3, []), (5, [11299])]),
    (818, [(3, [1637]), (5, [4909])]),
    (834, [(3, [557]), (5, [1669])]),
    (849, [(3, []), (5, [1699])]),
    (866, [(17, [1733]), (3, [5, 1733]), (3, [23, 113, 5197])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_13 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([873, 879, 890, 893, 902, 903, 904, 909, 917, 942] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (873, [(3, []), (19, [1747])]),
    (879, [(3, []), (7, [587])]),
    (890, [(5, []), (3, [107, 1069])]),
    (893, [(3, [71, 283]), (5, [149, 1787]), (3, [1787])]),
    (902, [(5, [199, 397]), (3, [10169])]),
    (903, [(3, []), (43, [])]),
    (904, [(3, [3617]), (3, [11, 43, 257])]),
    (909, [(3, []), (19, [379, 2273, 9091])]),
    (917, [(3, [11, 43]), (5, [1049]), (3, [1049])]),
    (942, [(5, [3769]), (13, [3769]), (11, [43, 257, 5653])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sieve_group_14 {a h d r : ℕ} {T : Finset ℕ}
    (ht : ∀ z ∈ T, z.Prime ∧ z ≠ 2)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T,z))
    (oneprime : ∀ p : ℕ, p.Prime → p ∣ d → p = r)
    (order : 2^(a.factorization 2+1) ∣ r-1) (ha : a ≠ 0)
    (m : ℕ) (hm : m ∈ ([946, 949, 954, 965, 974, 979, 993, 1006, 1010, 1017] : List ℕ)) (mult : m ∣ a ∧ Odd (a/m)) : False := by
  let table : List (ℕ × List (ℕ × List ℕ)) := [
    (946, [(5, [29, 173]), (3, [173, 9461]), (5, [199, 397])]),
    (949, [(3, [683, 2731]), (5, [19, 439, 683, 877, 1753, 2731]), (3, [11, 439, 877, 1753])]),
    (954, [(5, [109]), (7, [727, 10177]), (5, [19, 37])]),
    (965, [(3, [11]), (23, [137, 547, 1931, 6563]), (3, [1931])]),
    (974, [(5, [1949]), (3, [7793])]),
    (979, [(3, [179]), (5, [19, 179, 683]), (3, [683])]),
    (993, [(3, []), (7, [13, 883, 1987, 5297])]),
    (1006, [(3, [10061]), (5, [3019, 6037])]),
    (1010, [(5, []), (3, [809])]),
    (1017, [(3, []), (19, [227])])]
  exact table_excludes ht bal oneprime order ha table (by dsimp only [table]; decide +kernel) m hm mult

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem exponent_exclusions : H1 := by
  intro a h d r T ha rp r2 rd ht bal oneprime
  have order := orderOf_two_mod_odd_prime_dvd rp r2 rd (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro m hm mult
    change m ∈ ([25, 32, 34, 44, 48, 51, 56, 62, 63, 64] ++ [76, 111, 112, 117, 118, 143, 146, 155, 164, 171] ++ [177, 185, 190, 194, 196, 200, 201, 207, 209, 221] ++ [231, 232, 236, 242, 243, 244, 246, 248, 253, 261] ++ [267, 272, 273, 282, 284, 295, 299, 309, 319, 326] ++ [329, 332, 340, 342, 344, 345, 363, 365, 377, 381] ++ [386, 393, 395, 399, 402, 403, 410, 413, 418, 424] ++ [426, 430, 445, 447, 452, 470, 473, 483, 486, 496] ++ [500, 505, 511, 520, 522, 527, 530, 536, 537, 538] ++ [543, 545, 556, 580, 586, 606, 609, 614, 628, 638] ++ [639, 645, 649, 652, 654, 655, 657, 670, 671, 688] ++ [700, 710, 724, 741, 745, 749, 760, 766, 767, 774] ++ [785, 789, 790, 795, 803, 807, 818, 834, 849, 866] ++ [873, 879, 890, 893, 902, 903, 904, 909, 917, 942] ++ [946, 949, 954, 965, 974, 979, 993, 1006, 1010, 1017] : List ℕ) at hm
    simp only [List.mem_append] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · exact sieve_group_0 ht bal oneprime order ha m hm mult
    · exact sieve_group_1 ht bal oneprime order ha m hm mult
    · exact sieve_group_2 ht bal oneprime order ha m hm mult
    · exact sieve_group_3 ht bal oneprime order ha m hm mult
    · exact sieve_group_4 ht bal oneprime order ha m hm mult
    · exact sieve_group_5 ht bal oneprime order ha m hm mult
    · exact sieve_group_6 ht bal oneprime order ha m hm mult
    · exact sieve_group_7 ht bal oneprime order ha m hm mult
    · exact sieve_group_8 ht bal oneprime order ha m hm mult
    · exact sieve_group_9 ht bal oneprime order ha m hm mult
    · exact sieve_group_10 ht bal oneprime order ha m hm mult
    · exact sieve_group_11 ht bal oneprime order ha m hm mult
    · exact sieve_group_12 ht bal oneprime order ha m hm mult
    · exact sieve_group_13 ht bal oneprime order ha m hm mult
    · exact sieve_group_14 ht bal oneprime order ha m hm mult
  · intro mult
    simpa only [List.mem_singleton] using certificate ht bal oneprime order ha 4 [(3, [17])] [17] mult (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · intro mult
    simpa only [List.mem_singleton] using certificate ht bal oneprime order ha 8 [(3, [11, 43, 257])] [257] mult (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · intro mult
    simpa only [List.mem_singleton] using certificate ht bal oneprime order ha 16 [(3, [65537])] [65537] mult (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1
