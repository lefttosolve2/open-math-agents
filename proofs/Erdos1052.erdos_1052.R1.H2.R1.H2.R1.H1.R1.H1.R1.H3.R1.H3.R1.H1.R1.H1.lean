import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1:
-- only the shared header and the slice proving case 1 are copied; the step is that case.

/-! Completes the odd-exponent minimum case of PR #41991. The proof excludes every possible minimum using the unitary product and ordinary-prime successor inequalities. The finite descent and collision lemma of @Pixelstorm44 are used in the lower-prime part. -/

/-
# The three remaining least odd repeated primes in the thick 991 branch

H1 reduces the six bases of PR #41991 to 7927, 8191 and 16381. At the three
remaining bases H2, H3 and H4 ask for uniform bounds on the binary exponent.
Their maximum gives one bound for every one of the six original bases.
The structural H1 is separately proved from the physical component equations.
-/

namespace OMA.OddMinimumCompletion

def H1 : Prop :=
  ∀ z n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    z ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → Odd (n.factorization z) →
    z ∈ ({7927,8191,16381} : Finset ℕ)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 7927+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 7927+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 7927 ∈ S → (∀ p ∈ S, 7927 ≤ p) → Odd (n.factorization 7927) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 8191+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 8191+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 8191 ∈ S → (∀ p ∈ S, 8191 ≤ p) → Odd (n.factorization 8191) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 16381+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 16381+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 16381 ∈ S → (∀ p ∈ S, 16381 ≤ p) → Odd (n.factorization 16381) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro locate h₂ h₃ h₄
  obtain ⟨A,t₂⟩ := h₂
  obtain ⟨B,t₃⟩ := h₃
  obtain ⟨C,t₄⟩ := h₄
  intro z
  refine ⟨max A (max B C), ?_⟩
  intro n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  have loc := locate z n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  simp only [Finset.mem_insert,Finset.mem_singleton] at loc
  rcases loc with rfl|rfl|rfl
  · exact (t₂ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans (le_max_left ..)
  · exact (t₃ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (t₄ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans ((le_max_right ..).trans (le_max_right ..))

end OMA.OddMinimumCompletion


/- Structural H1 of the least odd repeated prime reduction. The source uses the Graham predecessor bounds and smooth leaf sums from the registered C7/C11/C16 reductions. The lower-prime descent and collision argument are due to @Pixelstorm44, PR #41991. -/


namespace OMA.Minimum37657
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem from_reciprocals {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 37657≤z) (bound : (∏z∈N,((z:ℚ)/(z-1)))≤1+1/4700)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/3500 := by
  have low {u : ℕ} (hu : u∈U) : 37657≤u := by
    obtain ⟨nz,one,fac⟩ := smooth u hu
    exact (pr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have each := sum_le_sum (s:=U) (fun u hu => xw_le (c:=37657) (by decide) (low hu))
  rw [←Finset.mul_sum] at each
  have one : 1∉U := fun h => (smooth 1 h).2.1 rfl
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 U) (fun u hu => by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨one_ne_zero,fun r rp h => False.elim ((rp.not_dvd_one) h)⟩
    · exact ⟨(smooth u hu).1,(smooth u hu).2.2⟩)
  rw [sum_insert one] at recips
  have sum : (∑u∈U,1/(u:ℚ)) ≤ (1/4700:ℚ) := by
    norm_num only [Nat.cast_one,div_one] at recips
    linarith
  apply each.trans
  exact (mul_le_mul_of_nonneg_left sum (by norm_num)).trans (by norm_num)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem weighted_mass {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 37657≤z)
    (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/3500 := by
  apply from_reciprocals pr _ U smooth
  by_cases card : N.card≤8
  ·
    have product : (∏z∈N,((z:ℚ)/(z-1))) ≤ (37657/37656:ℚ)^8 := by
      calc _ ≤ ∏ _z∈N,(37657/37656:ℚ) := by
             apply prod_le_prod
             · intro z hz; have h : (37657:ℚ)≤z := by exact_mod_cast (pr z hz).2
               exact div_nonneg (by linarith) (by linarith)
             · intro z hz; have h : (37657:ℚ)≤z := by exact_mod_cast (pr z hz).2
               rw [div_le_iff₀ (by linarith)]; linarith
           _ = _ := prod_const _
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) card
    exact product.trans (by norm_num)

  · have total : (∏z∈N,(1+12/(z:ℚ)))≤2101/2097 := by
      refine (prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)).trans adm
      have g : (N.card:ℚ)+3≤z := by exact_mod_cast geom z hz
      have cnt : (9:ℚ)≤N.card := by exact_mod_cast (by omega : 9≤N.card)
      have zp : (0:ℚ)<z := by exact_mod_cast (pr z hz).1.pos
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr cnt) zp.le]
    have prod := prod_one_add_mul_le N (fun z => 12/(z:ℚ)) (1/11) (by norm_num) (by norm_num) (fun z _ => by positivity)
    have pre : (∏z∈N,((z:ℚ)/(z-1))) ≤ ∏z∈N,(1+(1/11)*(12/(z:ℚ))) := by
      apply prod_le_prod
      · intro z hz
        have h : (37657:ℚ)≤z := by exact_mod_cast (pr z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · intro z hz
        have h : (37657:ℚ)≤z := by exact_mod_cast (pr z hz).2
        rw [div_le_iff₀ (by linarith)]
        field_simp
        linarith
    linarith

end OMA.Minimum37657

namespace OMA.Minimum37657
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem excluded_model {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 37657≤z) (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (free19 : ∀p∈P,¬19∣p+1) (free991 : ∀p∈P,¬991∣p+1) : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19)) else
      if p = 5 then 6 / 5 * (20 / 19) else
      if p = 19 then 20 / 19 else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991) else
      if p = 991 then 992 / 991 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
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
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (1/3500) (by norm_num) (weighted_mass large geom adm) E hm T3 β hB ?_ ?_ ?_ ?_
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
      exact (free19 p hp hd).elim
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
      exact (free991 p hp hd).elim
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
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
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


end OMA.Minimum37657

namespace OMA.Minimum37657
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem impossible_minimum {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (geom : ∀z∈S,S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hm : 20≤padicValNat 2 n) (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (zm : 37657∈S) (lo : ∀z∈S,37657≤z) (odd : Odd (n.factorization 37657)) :
    False := by
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  have sp (z : ℕ) (hz : z∈S) := ((hS z).mp hz).1
  have large (z : ℕ) (hz : z∈S) := And.intro (sp z hz) (lo z hz)
  have ad (z : ℕ) (hz : z∈S) : z.Prime ∧ 128≤z ∧ S.card+3≤z :=
    ⟨sp z hz,(by decide : 128≤37657).trans (lo z hz),geom z hz⟩
  have low (z : ℕ) (hz : z∈S) : 2100≤z := (by decide : 2100≤37657).trans (lo z hz)
  obtain ⟨K,K',P,pr,pK,_,ratio,E,mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q<2100) : q∉S := fun h => (not_le_of_gt hq) (low q h)
  have inside {p : ℕ} (pp : p.Prime) (pd : p∣n) (lt : p<2100) (p2 : p≠2) : p∈P :=
    (mem p).mpr ⟨pp,p2,pd,ns p lt⟩
  have uniq := (facts pr pK E).2.2.1
  have h127 : 127∉P := by
    intro mem127
    have all := small 127 (pr 127 mem127).1 ((mem 127).mp mem127).2.2.1 (by decide)
    clear * - all
    omega
  have zpow : 37657^2∣n := ((hS 37657).mp zm).2.2
  have zmem : 37657∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨sp 37657 zm, (dvd_pow_self 37657 (by decide : 2≠0)).trans zpow,hn.2.ne'⟩
  have root : 37657+1 ∣ 37657^n.factorization 37657+1 := by
    simpa using odd.nat_add_dvd_pow_add_pow 37657 1
  have consumed (q : ℕ) (qp : q.Prime) (q2 : q≠2) (lt : q<2100) (hit : q∣37657+1) (p : ℕ) (hp : p∈P) :
      ¬q∣p+1 := by
    intro edge
    obtain ⟨pp,p2,pd,out⟩ := (mem p).mp hp
    have pn : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩
    have ps : ¬p^2∣n := fun h => out ((hS p).mpr ⟨pp,p2,h⟩)
    have hp0 := pp.factorization_pos_of_dvd hn.2.ne' pd
    have hp1 := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp ps
    have qs : ¬q^2∣n := fun h => ns q lt ((hS q).mpr ⟨qp,q2,h⟩)
    exact collision hn zmem pn (fun eq => out (eq ▸ zm)) (by clear * - hp0 hp1; omega) qp q2 qs edge (hit.trans root)
  apply excluded_model pr large geom adm pK upper E hm
  · intro p hp hd
    exact uniq 3 (by decide) (by decide) (ns 3 (by decide)) p hp 5 (inside (by norm_num) h5 (by decide) (by decide)) hd (by decide)
  · intro p hp hd
    exact uniq 5 (by decide) (by decide) (ns 5 (by decide)) p hp 19 (inside (by norm_num) h19 (by decide) (by decide)) hd (by decide)
  · intro p hp hd
    exact uniq 7 (by decide) (by decide) (ns 7 (by decide)) p hp 223 (inside (by norm_num) h223 (by decide) (by decide)) hd (by decide)
  · intro p hp hd
    exact uniq 31 (by decide) (by decide) (ns 31 (by decide)) p hp 991 (inside (by norm_num) h991 (by decide) (by decide)) hd (by decide)
  · intro p hp hd
    exact uniq 223 (by decide) (by decide) (ns 223 (by decide)) p hp 1783 (inside (by norm_num) h1783 (by decide) (by decide)) hd (by decide)
  · exact h127
  · exact consumed 19 (by decide) (by decide) (by decide) (by decide)
  · exact consumed 991 (by decide) (by decide) (by decide) (by decide)

end OMA.Minimum37657

namespace OMA.Minimum131071
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem from_reciprocals {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 131071≤z) (bound : (∏z∈N,((z:ℚ)/(z-1)))≤1+1/8700)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/6500 := by
  have low {u : ℕ} (hu : u∈U) : 131071≤u := by
    obtain ⟨nz,one,fac⟩ := smooth u hu
    exact (pr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have each := sum_le_sum (s:=U) (fun u hu => xw_le (c:=131071) (by decide) (low hu))
  rw [←Finset.mul_sum] at each
  have one : 1∉U := fun h => (smooth 1 h).2.1 rfl
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 U) (fun u hu => by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨one_ne_zero,fun r rp h => False.elim ((rp.not_dvd_one) h)⟩
    · exact ⟨(smooth u hu).1,(smooth u hu).2.2⟩)
  rw [sum_insert one] at recips
  have sum : (∑u∈U,1/(u:ℚ)) ≤ (1/8700:ℚ) := by
    norm_num only [Nat.cast_one,div_one] at recips
    linarith
  apply each.trans
  exact (mul_le_mul_of_nonneg_left sum (by norm_num)).trans (by norm_num)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem weighted_mass {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 131071≤z)
    (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/6500 := by
  apply from_reciprocals pr _ U smooth
  by_cases card : N.card≤15
  ·
    have product : (∏z∈N,((z:ℚ)/(z-1))) ≤ (131071/131070:ℚ)^15 := by
      calc _ ≤ ∏ _z∈N,(131071/131070:ℚ) := by
             apply prod_le_prod
             · intro z hz; have h : (131071:ℚ)≤z := by exact_mod_cast (pr z hz).2
               exact div_nonneg (by linarith) (by linarith)
             · intro z hz; have h : (131071:ℚ)≤z := by exact_mod_cast (pr z hz).2
               rw [div_le_iff₀ (by linarith)]; linarith
           _ = _ := prod_const _
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) card
    exact product.trans (by norm_num)

  · have total : (∏z∈N,(1+19/(z:ℚ)))≤2101/2097 := by
      refine (prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)).trans adm
      have g : (N.card:ℚ)+3≤z := by exact_mod_cast geom z hz
      have cnt : (16:ℚ)≤N.card := by exact_mod_cast (by omega : 16≤N.card)
      have zp : (0:ℚ)<z := by exact_mod_cast (pr z hz).1.pos
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr cnt) zp.le]
    have prod := prod_one_add_mul_le N (fun z => 19/(z:ℚ)) (1/18) (by norm_num) (by norm_num) (fun z _ => by positivity)
    have pre : (∏z∈N,((z:ℚ)/(z-1))) ≤ ∏z∈N,(1+(1/18)*(19/(z:ℚ))) := by
      apply prod_le_prod
      · intro z hz
        have h : (131071:ℚ)≤z := by exact_mod_cast (pr z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · intro z hz
        have h : (131071:ℚ)≤z := by exact_mod_cast (pr z hz).2
        rw [div_le_iff₀ (by linarith)]
        field_simp
        linarith
    linarith

end OMA.Minimum131071

namespace OMA.HighOddMinimum
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem model_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 131071≤z) (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (donor19 : ∀p∈P,19∣p+1 → 131071≤p)
    (donor991 : ∀p∈P,991∣p+1 → p=7927)
     : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (131072 / 131070))) else
      if p = 5 then 6 / 5 * (20 / 19 * (131072 / 131070)) else
      if p = 19 then 20 / 19 * (131072 / 131070) else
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
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (131072 / 131070))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (131072 / 131070)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (131072 / 131070) := by rw [hβ]; norm_num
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
  refine masterU hP hN hK hKr hNb (1/6500) (by norm_num) (OMA.Minimum131071.weighted_mass large geom adm) E hm T3 β hB ?_ ?_ ?_ ?_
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
      exact step_ge (t := 131071) (by norm_num) hge (hB p hp).2 (by norm_num)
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
      obtain rfl : p=7927 := donor991 p hp hd
      rw [b991,b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) (fun inN => by have := (large 7927 inN).2; omega) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then le_trans (by decide) (large r hrN).2 else hmin r hr hr2 hrN hrd)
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem model_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 131071≤z) (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (donor19 : ∀p∈P,19∣p+1 → 37657≤p)
    (donor991 : ∀p∈P,991∣p+1 → 37657≤p)
     : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) else
      if p = 5 then 6 / 5 * (20 / 19 * (37658 / 37656)) else
      if p = 19 then 20 / 19 * (37658 / 37656) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (37658 / 37656)) else
      if p = 991 then 992 / 991 * (37658 / 37656) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (37658 / 37656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (37658 / 37656) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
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
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (1/6500) (by norm_num) (OMA.Minimum131071.weighted_mass large geom adm) E hm T3 β hB ?_ ?_ ?_ ?_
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
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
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
      have hge := donor991 p hp hd
      rw [b991]
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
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
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

end OMA.HighOddMinimum

namespace OMA.HighOddMinimum
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem local_sieve {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (zmem : z ∈ n.primeFactors) (zlo : 1899 ≤ z)
    (hbig : ∀ t ∈ S, 2622 ≤ t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z^n.factorization z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z^n.factorization z+1 := by
  have nz := hn.2.ne'
  have small {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 2622) : ¬ q^2 ∣ n :=
    fun hd => Nat.not_le_of_gt hlt (hbig q ((hS q).mpr ⟨hq,h2,hd⟩))
  have clashes {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899) (hpdiv : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2622) (hsuc : q ∣ p+1) :
      ¬ q ∣ z^n.factorization z+1 := by
    have he := hp.factorization_pos_of_dvd nz hpdiv
    have hne := small hp hp2 (hlt.trans (by decide : 1899 < 2622))
    rw [hp.pow_dvd_iff_le_factorization nz] at hne
    exact collision hn zmem (Nat.mem_primeFactors.mpr ⟨hp,hpdiv,nz⟩)
      (by exact ne_of_gt (hlt.trans_le zlo)) (by clear * - he hne; omega) hq hq2 (small hq hq2 hqlt) hsuc
  have component : z^n.factorization z+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (z^n.factorization z) 1]
    exact Finset.dvd_prod_of_mem _ zmem
  intro q hq hq2 hlt hd
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn := hcop.dvd_of_dvd_mul_left (hd.trans component)
  refine ⟨?_, fun h => small hq hq2 (hlt.trans (by decide : 1899<2622)) ((hcop.pow_left 2).dvd_of_dvd_mul_left (h.trans component))⟩
  rcases hs q hq hqn hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · exact (clashes (by norm_num) (by decide) (by decide) h5 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h19 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h223 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · exact (clashes (by norm_num) (by decide) (by decide) h991 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h1783 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem odd_parts : ∀ t ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ).powerset,
    (∏ q ∈ t, q) ≤ 250100 → (∏ q ∈ t, q) ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem next_primes : ∀ v ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ), ∀ j ∈ Finset.range 18,
    let p := 2^j*v-1
    1899 ≤ p → p < 250100 → p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) ∨ ∃ d ∈ ({2,3,5,7,11,13,17,19,23,71,83,167,181,317} : Finset ℕ), 1 < d ∧ d < p ∧ d ∣ p := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem closed_step {p : ℕ} (hp : p.Prime) (hlo : 1899 ≤ p) (hhi : p < 250100)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) ∧ ¬ q^2 ∣ p+1) :
    p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  obtain ⟨j,v,hv,hj⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^j*v at hj
  have vdiv : v ∣ p+1 := by rw [hj]; exact dvd_mul_left .. 
  have sub : v.primeFactors ⊆ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).1
  have sq : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp qsq
    have qd := (dvd_mul_right q q).trans qsq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).2 (by simpa [pow_two] using qsq.trans vdiv))
  have prod_eq := Nat.prod_primeFactors_of_squarefree sq
  have hvl : v ≤ 250100 := (Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans hhi
  have vin := odd_parts _ (Finset.mem_powerset.mpr sub)
  rw [prod_eq] at vin
  have jlt : j < 18 := by
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hdiv : 2^j ∣ p+1 := by rw [hj]; exact dvd_mul_right .. 
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) hdiv
    norm_num at htwo
    clear * - hbound htwo hhi
    omega
  have e : 2^j*v-1 = p := by clear * - hj; omega
  have hh := next_primes v (vin hvl) j (Finset.mem_range.mpr jlt)
  dsimp only at hh
  rw [e] at hh
  rcases hh hlo hhi with hout | ⟨d,_,h1,h2,hd⟩
  · exact hout
  · rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (Nat.ne_of_gt h1 h).elim
    · exact (Nat.ne_of_lt h2 h).elim
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem descent {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ t ∈ S, 2622 ≤ t) (hmin : ∀ t ∈ S, z ≤ t) (hzb : z < 250100)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ p : ℕ, p.Prime → p ∣ n → 1899 ≤ p → p ≤ z → Odd (n.factorization p) →
      p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  have nz := hn.2.ne'
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlo hpz he
    have pm := Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩
    have ls := local_sieve hn hS pm hlo hbig hs h5 h19 h223 h991 h1783
    have suc : p+1 ∣ p^n.factorization p+1 := by simpa using he.nat_add_dvd_pow_add_pow p 1
    have comp : p^n.factorization p+1 ∣ 2*n := by
      rw [← prod_eq_two_mul hn,Nat.add_comm (p^n.factorization p) 1]
      exact Finset.dvd_prod_of_mem _ pm
    apply closed_step hp hlo (hpz.trans_lt hzb)
    intro q hq h2 hd
    have cop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
    have hqn := cop.dvd_of_dvd_mul_left ((hd.trans suc).trans comp)
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 1899) hlo)))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have qlt : q < p := by clear * - qle po qo qne; omega
    have sq : ¬ q^2 ∣ n := fun h => (Nat.not_le_of_gt (qlt.trans_le hpz))
      (hmin q ((hS q).mpr ⟨hq,h2,h⟩))
    refine ⟨?_,fun hh => sq ((cop.pow_left 2).dvd_of_dvd_mul_left ((hh.trans suc).trans comp))⟩
    by_cases small : q < 1899
    · rcases (ls q hq h2 small (hd.trans suc)).1 with rfl | rfl | rfl <;> decide
    · have qe := hq.factorization_pos_of_dvd nz hqn
      rw [hq.pow_dvd_iff_le_factorization nz] at sq
      have one : n.factorization q = 1 := by clear * - qe sq; omega
      have mem := ih q qlt hq hqn (Nat.le_of_not_gt small) (qlt.le.trans hpz) (one ▸ odd_one)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem impossible_high_minimum {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (geom : ∀z∈S,S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hm : 20≤padicValNat 2 n) (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (lo : ∀p∈S,131071≤p) :
    False := by
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  have sp (z : ℕ) (hz : z∈S) := ((hS z).mp hz).1
  have large (z : ℕ) (hz : z∈S) := And.intro (sp z hz) (lo z hz)
  have ad (z : ℕ) (hz : z∈S) : z.Prime ∧ 128≤z ∧ S.card+3≤z :=
    ⟨sp z hz,(by decide : 128≤131071).trans (large z hz).2,geom z hz⟩
  have low (z : ℕ) (hz : z∈S) : 2100≤z := (by decide : 2100≤131071).trans (large z hz).2
  obtain ⟨K,K',P,pr,pK,_,ratio,E,mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q<2100) : q∉S := fun h => (not_le_of_gt hq) (low q h)
  have inside {p : ℕ} (pp : p.Prime) (pd : p∣n) (lt : p<2100) (p2 : p≠2) : p∈P :=
    (mem p).mpr ⟨pp,p2,pd,ns p lt⟩
  have uniq := (facts pr pK E).2.2.1
  have h127 : 127∉P := by
    intro mem127
    have all := small 127 (pr 127 mem127).1 ((mem 127).mp mem127).2.2.1 (by decide)
    clear * - all
    omega
  have simple (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pp,p2,pd,out⟩ := (mem p).mp hp
    have first := pp.factorization_pos_of_dvd hn.2.ne' pd
    have second : ¬p^2∣n := fun h => out ((hS p).mpr ⟨pp,p2,h⟩)
    rw [pp.pow_dvd_iff_le_factorization hn.2.ne'] at second
    clear * - first second
    omega
  have down := descent (z:=131071) hn hS (fun x h => (by decide : 2622≤131071).trans (lo x h)) lo
    (by decide) small h5 h19 h223 h991 h1783
  let candidates : Finset ℕ := {2,3,5,7,19,31,223,991,1783,7927,8191,16381,37657}
  have roster (p : ℕ) (hp : p∈P) (below : p<131071) : p∈candidates := by
    obtain ⟨pp,_,pd,_⟩ := (mem p).mp hp
    by_cases lt : p<1899
    · have opts := small p pp pd lt
      rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · have opts := down p pp pd (Nat.le_of_not_gt lt) below.le (simple p hp ▸ odd_one)
      simp only [mem_insert,mem_singleton] at opts
      rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | decide | (exfalso; clear * - below; omega)
  have part19 : ∀p∈candidates,19∣p+1 → p=37657 := by decide +kernel
  have part991 : ∀p∈candidates,991∣p+1 → p=7927 ∨ p=37657 := by decide +kernel
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q≠2) (t2 : t≠2)
      (ql : q<2100) (tl : t<2100) (tn : t∣n) (edge : q∣t+1) :
      ∀p∈P,q∣p+1 → p=t := fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  by_cases inc : 7927∈P
  · have all991 : ∀p∈P,991∣p+1 → p=7927 := fun p hp h =>
      uniq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp 7927 inc h (by decide)
    apply model_in pr large geom adm pK upper E hm t3 t5 t7 t31 t223 h127 _ all991
    intro p hp hd
    by_contra! low
    have eq := part19 p (roster p hp low) hd
    have other := all991 p hp (eq ▸ (by decide : 991∣37657+1))
    exact (by decide : (37657:ℕ)≠7927) (eq.symm.trans other)
  · apply model_out pr large geom adm pK upper E hm t3 t5 t7 t31 t223 h127
    · intro p hp hit
      by_contra! lt
      have eq := part19 p (roster p hp (lt.trans (by decide))) hit
      exact (Nat.ne_of_lt lt) eq
    · intro p hp hit
      by_contra! lt
      have opts := part991 p (roster p hp (lt.trans (by decide))) hit
      rcases opts with rfl|rfl
      · exact inc hp
      · exact (Nat.lt_irrefl _ lt)

end OMA.HighOddMinimum

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem OMA.OddMinimumCompletion.case1 : OMA.OddMinimumCompletion.H1 := by
  intro z n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  have geometry (x : ℕ) (xm : x∈S) := (geo x xm).2
  have a20 : 20≤padicValNat 2 n := (by decide : 20≤48).trans ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at cand ⊢
  rcases cand with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact (OMA.Minimum37657.impossible_minimum hn reps geometry adm a20 d5 d19 d223 d991 d1783 small mem low odd).elim
  · exact (OMA.HighOddMinimum.impossible_high_minimum hn reps geometry adm a20 d5 d19 d223 d991 d1783 small low).elim
  · exact (OMA.HighOddMinimum.impossible_high_minimum hn reps geometry adm a20 d5 d19 d223 d991 d1783 small
      (fun p hp => (by decide : 131071≤228223).trans (low p hp))).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.OddMinimumCompletion.case1
