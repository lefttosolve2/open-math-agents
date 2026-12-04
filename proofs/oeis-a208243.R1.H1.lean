import OMAReductions.R_oeis_a208243_R1

-- Step oeis-a208243.R1.H1: hypothesis H1 of reduction oeis-a208243.R1
-- Credit: @green-notes

namespace OMA.P_oeis_a208243_R1_H1

open OMA.S_oeis_a208243

def strictInc (prev : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (prev < d) && strictInc d ds

lemma strictInc_gt : ∀ (ds : List ℕ) (prev : ℕ), strictInc prev ds = true → ∀ x ∈ ds, prev < x := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro prev h x hx
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (ih d h.2 x hx)

lemma strictInc_nodup : ∀ (ds : List ℕ) (prev : ℕ), strictInc prev ds = true → ds.Nodup := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro prev h
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨?_, ih d h.2⟩
    intro hd
    exact Nat.lt_irrefl d (strictInc_gt ds d h.2 d hd)

def greedyOk (S : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ S + 1) && greedyOk (S + d) ds

def divComplete (m s : ℕ) (ds : List ℕ) : Bool :=
  decide (m < (s + 1) * (s + 1)) &&
  (List.range (s + 1)).all (fun k =>
    k == 0 || !(m % k == 0) || (ds.contains k && ds.contains (m / k)))

def pracCheck (m s : ℕ) (ds : List ℕ) : Bool :=
  decide (0 < m) && strictInc 0 ds && ds.all (fun d => m % d == 0) &&
    greedyOk 0 ds && divComplete m s ds

lemma canCover_of_greedyOk (m : ℕ) : ∀ (ds : List ℕ) (S : ℕ),
    (∀ x ∈ ds, x ∈ m.divisors) → ds.Nodup → greedyOk S ds = true →
    (∀ k ≤ S, ∃ s ⊆ m.divisors, (∀ x ∈ s, x ∉ ds) ∧ ∑ x ∈ s, x = k) →
    ∀ k ≤ S + ds.sum, ∃ s ⊆ m.divisors, ∑ x ∈ s, x = k := by
  intro ds
  induction ds with
  | nil =>
    intro S _ _ _ hprev k hk
    obtain ⟨s, hs1, _, hs3⟩ := hprev k (by simpa using hk)
    exact ⟨s, hs1, hs3⟩
  | cons d ds ih =>
    intro S hmem hnd hgr hprev k hk
    simp only [greedyOk, Bool.and_eq_true, decide_eq_true_eq] at hgr
    have hd_mem : d ∈ m.divisors := hmem d List.mem_cons_self
    have hds_mem : ∀ x ∈ ds, x ∈ m.divisors := fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hnd_pair := List.nodup_cons.mp hnd
    have hnext : ∀ j ≤ S + d, ∃ s ⊆ m.divisors, (∀ x ∈ s, x ∉ ds) ∧ ∑ x ∈ s, x = j := by
      intro j hj
      by_cases hjS : j ≤ S
      · obtain ⟨s, hs1, hs2, hs3⟩ := hprev j hjS
        exact ⟨s, hs1, fun x hx hxd => hs2 x hx (List.mem_cons_of_mem d hxd), hs3⟩
      · have hjd : j - d ≤ S := by omega
        obtain ⟨s, hs1, hs2, hs3⟩ := hprev (j - d) hjd
        have hd_not_s : d ∉ s := fun hds => hs2 d hds List.mem_cons_self
        refine ⟨insert d s, Finset.insert_subset_iff.mpr ⟨hd_mem, hs1⟩, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hnd_pair.1
          · exact fun hxd => hs2 x hxs (List.mem_cons_of_mem d hxd)
        · rw [Finset.sum_insert hd_not_s, hs3]
          omega
    exact ih (S + d) hds_mem hnd_pair.2 hgr.2 hnext k (by simpa [List.sum_cons, Nat.add_assoc] using hk)

lemma isPractical_of_pracCheck (m sb : ℕ) (ds : List ℕ) (h : pracCheck m sb ds = true) :
    IsPractical m := by
  simp only [pracCheck, divComplete, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hm, hinc⟩, hdvd⟩, hgr⟩, ⟨hsb, hdiv⟩⟩
  have hm0 : m ≠ 0 := hm.ne'
  have hnd : ds.Nodup := strictInc_nodup ds 0 hinc
  have hmem : ∀ d ∈ ds, d ∈ m.divisors := by
    intro d hd
    have hmod := (List.all_eq_true.mp hdvd d hd)
    simp only [beq_iff_eq] at hmod
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hm0⟩
  have hsub : m.divisors ⊆ ds.toFinset := by
    intro d hd
    obtain ⟨hdvd_m, _⟩ := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_m hm
    set e := m / d
    have hde : d * e = m := Nat.mul_div_cancel' hdvd_m
    have hepos : 0 < e := by
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · rw [he0, mul_zero] at hde; omega
      · exact hepos
    rw [List.mem_toFinset]
    rcases le_or_gt d e with hle | hlt
    · have hdsq : d * d < (sb + 1) * (sb + 1) := ((Nat.mul_le_mul_left d hle).trans hde.le).trans_lt hsb
      have hlt_sb : d < sb + 1 := by nlinarith
      have hc := List.all_eq_true.mp hdiv d (List.mem_range.mpr hlt_sb)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem] at hc
      have hmod : m % d = 0 := Nat.mod_eq_zero_of_dvd hdvd_m
      rcases hc with (h0 | hne) | ⟨hd_in, _⟩
      · omega
      · simp [hmod] at hne
      · exact of_decide_eq_true hd_in
    · have hesq : e * e < (sb + 1) * (sb + 1) := ((Nat.mul_le_mul_right e hlt.le).trans hde.le).trans_lt hsb
      have hlt_sb : e < sb + 1 := by nlinarith
      have hedvd : e ∣ m := ⟨d, by rw [mul_comm, hde]⟩
      have hc := List.all_eq_true.mp hdiv e (List.mem_range.mpr hlt_sb)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem] at hc
      have hmod : m % e = 0 := Nat.mod_eq_zero_of_dvd hedvd
      have hdiv_e : m / e = d := by rw [← hde, Nat.mul_div_cancel d hepos]
      rcases hc with (h0 | hne) | ⟨_, hd_in⟩
      · omega
      · simp [hmod] at hne
      · simpa [hdiv_e] using of_decide_eq_true hd_in
  have hsig : ArithmeticFunction.sigma 1 m ≤ ds.sum := by
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    calc ∑ d ∈ m.divisors, d
        ≤ ∑ d ∈ ds.toFinset, d := Finset.sum_le_sum_of_subset hsub
      _ = ds.sum := by simpa using List.sum_toFinset (fun x => x) hnd
  refine ⟨hm, fun k hk => ?_⟩
  refine canCover_of_greedyOk m ds 0 hmem hnd hgr ?_ k (by simpa using hk.trans hsig)
  intro j hj
  have hj0 : j = 0 := Nat.le_zero.mp hj
  subst hj0
  exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

def isPrimeAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d ≤ p then
      if p % d == 0 then false else isPrimeAux p fuel (d + 2)
    else true

def isPrimeCheck (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else isPrimeAux p (p / 2 + 1) 3

lemma isPrimeAux_sound (p : ℕ) (h2 : ¬ 2 ∣ p) :
    ∀ (fuel d : ℕ), Odd d → p < (d + 2 * fuel) * (d + 2 * fuel) →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ p) →
      isPrimeAux p fuel d = true →
      ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt hprev _ k hk2 hksq
    simp only [Nat.mul_zero, Nat.add_zero] at hlt
    have hkd : k < d := by
      by_contra hge
      have : d ≤ k := Nat.le_of_not_lt hge
      have : d * d ≤ k * k := Nat.mul_le_mul this this
      omega
    exact hprev k hk2 hkd
  | succ fuel ih =>
    intro d hodd hlt hprev haux k hk2 hksq
    unfold isPrimeAux at haux
    by_cases hle : d * d ≤ p
    · rw [if_pos hle] at haux
      by_cases hmod : p % d = 0
      · rw [if_pos (beq_iff_eq.mpr hmod)] at haux
        exact absurd haux Bool.false_ne_true
      · rw [if_neg (by simp [hmod])] at haux
        have hd_ndvd : ¬ d ∣ p := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
        have hd1_ndvd : ¬ (d + 1) ∣ p := by
          obtain ⟨m, rfl⟩ := hodd
          intro h
          have h2d : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by omega⟩
          exact h2 (h2d.trans h)
        have hprev' : ∀ j, 2 ≤ j → j < d + 2 → ¬ j ∣ p := by
          intro j hj2 hjlt
          by_cases hj : j < d
          · exact hprev j hj2 hj
          · have hcases : j = d ∨ j = d + 1 := by omega
            rcases hcases with rfl | rfl
            · exact hd_ndvd
            · exact hd1_ndvd
        have hodd' : Odd (d + 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by omega⟩
        have hlt' : p < ((d + 2) + 2 * fuel) * ((d + 2) + 2 * fuel) := by
          simpa [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by omega] using hlt
        exact ih (d + 2) hodd' hlt' hprev' haux k hk2 hksq
    · have hkd : k < d := by
        by_contra hge
        have : d ≤ k := Nat.le_of_not_lt hge
        have : d * d ≤ k * k := Nat.mul_le_mul this this
        omega
      exact hprev k hk2 hkd

lemma isPrime_of_check (p : ℕ) (h : isPrimeCheck p = true) : Nat.Prime p := by
  unfold isPrimeCheck at h
  by_cases hlt : p < 2
  · rw [if_pos hlt] at h
    exact absurd h Bool.false_ne_true
  · rw [if_neg hlt] at h
    by_cases h2 : p = 2
    · subst h2; decide
    · rw [if_neg (by simp [h2])] at h
      by_cases heven : p % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr heven)] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg (by simp [heven])] at h
        have hp2 : 2 ≤ p := by omega
        have hnot2 : ¬ 2 ∣ p := fun hd => heven (Nat.mod_eq_zero_of_dvd hd)
        have hdiv : p ≤ 2 * (p / 2 + 1) := by omega
        have hlt_sq : p < (3 + 2 * (p / 2 + 1)) * (3 + 2 * (p / 2 + 1)) := by nlinarith
        have hprev : ∀ k, 2 ≤ k → k < 3 → ¬ k ∣ p := by
          intro k hk2 hk3
          have : k = 2 := by omega
          subst this; exact hnot2
        have hnodvd := isPrimeAux_sound p hnot2 (p / 2 + 1) 3 ⟨1, rfl⟩ hlt_sq hprev h
        by_contra hnp
        have hmin_prime := Nat.minFac_prime (by omega : p ≠ 1)
        have hmin_sq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
        exact hnodvd p.minFac hmin_prime.two_le (by simpa [sq] using hmin_sq) (Nat.minFac_dvd p)

lemma prac_2 : IsPractical 2 :=
  isPractical_of_pracCheck 2 1 [1, 2] (by decide)

lemma prac_4 : IsPractical 4 :=
  isPractical_of_pracCheck 4 2 [1, 2, 4] (by decide)

lemma prac_6 : IsPractical 6 :=
  isPractical_of_pracCheck 6 2 [1, 2, 3, 6] (by decide)

lemma prac_8 : IsPractical 8 :=
  isPractical_of_pracCheck 8 2 [1, 2, 4, 8] (by decide)

lemma prac_18 : IsPractical 18 :=
  isPractical_of_pracCheck 18 4 [1, 2, 3, 6, 9, 18] (by decide)

lemma prac_20 : IsPractical 20 :=
  isPractical_of_pracCheck 20 4 [1, 2, 4, 5, 10, 20] (by decide)

lemma prac_28 : IsPractical 28 :=
  isPractical_of_pracCheck 28 5 [1, 2, 4, 7, 14, 28] (by decide)

lemma prac_30 : IsPractical 30 :=
  isPractical_of_pracCheck 30 5 [1, 2, 3, 5, 6, 10, 15, 30] (by decide)

lemma prac_32 : IsPractical 32 :=
  isPractical_of_pracCheck 32 5 [1, 2, 4, 8, 16, 32] (by decide)

lemma prac_40 : IsPractical 40 :=
  isPractical_of_pracCheck 40 6 [1, 2, 4, 5, 8, 10, 20, 40] (by decide)

lemma prac_42 : IsPractical 42 :=
  isPractical_of_pracCheck 42 6 [1, 2, 3, 6, 7, 14, 21, 42] (by decide)

lemma prac_54 : IsPractical 54 :=
  isPractical_of_pracCheck 54 7 [1, 2, 3, 6, 9, 18, 27, 54] (by decide)

lemma prac_56 : IsPractical 56 :=
  isPractical_of_pracCheck 56 7 [1, 2, 4, 7, 8, 14, 28, 56] (by decide)

lemma prac_64 : IsPractical 64 :=
  isPractical_of_pracCheck 64 8 [1, 2, 4, 8, 16, 32, 64] (by decide)

lemma prac_66 : IsPractical 66 :=
  isPractical_of_pracCheck 66 8 [1, 2, 3, 6, 11, 22, 33, 66] (by decide)

lemma prac_78 : IsPractical 78 :=
  isPractical_of_pracCheck 78 8 [1, 2, 3, 6, 13, 26, 39, 78] (by decide)

lemma prac_80 : IsPractical 80 :=
  isPractical_of_pracCheck 80 8 [1, 2, 4, 5, 8, 10, 16, 20, 40, 80] (by decide)

lemma prac_88 : IsPractical 88 :=
  isPractical_of_pracCheck 88 9 [1, 2, 4, 8, 11, 22, 44, 88] (by decide)

lemma prac_90 : IsPractical 90 :=
  isPractical_of_pracCheck 90 9 [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90] (by decide)

lemma prac_126 : IsPractical 126 :=
  isPractical_of_pracCheck 126 11 [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126] (by decide)

lemma prac_128 : IsPractical 128 :=
  isPractical_of_pracCheck 128 11 [1, 2, 4, 8, 16, 32, 64, 128] (by decide)

lemma prac_160 : IsPractical 160 :=
  isPractical_of_pracCheck 160 12 [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 80, 160] (by decide)

lemma prac_162 : IsPractical 162 :=
  isPractical_of_pracCheck 162 12 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162] (by decide)

lemma prac_196 : IsPractical 196 :=
  isPractical_of_pracCheck 196 14 [1, 2, 4, 7, 14, 28, 49, 98, 196] (by decide)

lemma prac_198 : IsPractical 198 :=
  isPractical_of_pracCheck 198 14 [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198] (by decide)

lemma prac_208 : IsPractical 208 :=
  isPractical_of_pracCheck 208 14 [1, 2, 4, 8, 13, 16, 26, 52, 104, 208] (by decide)

lemma prac_210 : IsPractical 210 :=
  isPractical_of_pracCheck 210 14 [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] (by decide)

lemma prac_270 : IsPractical 270 :=
  isPractical_of_pracCheck 270 16 [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270] (by decide)

lemma prac_272 : IsPractical 272 :=
  isPractical_of_pracCheck 272 16 [1, 2, 4, 8, 16, 17, 34, 68, 136, 272] (by decide)

lemma prac_304 : IsPractical 304 :=
  isPractical_of_pracCheck 304 17 [1, 2, 4, 8, 16, 19, 38, 76, 152, 304] (by decide)

lemma prac_306 : IsPractical 306 :=
  isPractical_of_pracCheck 306 17 [1, 2, 3, 6, 9, 17, 18, 34, 51, 102, 153, 306] (by decide)

lemma prac_308 : IsPractical 308 :=
  isPractical_of_pracCheck 308 17 [1, 2, 4, 7, 11, 14, 22, 28, 44, 77, 154, 308] (by decide)

lemma prac_378 : IsPractical 378 :=
  isPractical_of_pracCheck 378 19 [1, 2, 3, 6, 7, 9, 14, 18, 21, 27, 42, 54, 63, 126, 189, 378] (by decide)

lemma prac_380 : IsPractical 380 :=
  isPractical_of_pracCheck 380 19 [1, 2, 4, 5, 10, 19, 20, 38, 76, 95, 190, 380] (by decide)

lemma prac_414 : IsPractical 414 :=
  isPractical_of_pracCheck 414 20 [1, 2, 3, 6, 9, 18, 23, 46, 69, 138, 207, 414] (by decide)

lemma prac_416 : IsPractical 416 :=
  isPractical_of_pracCheck 416 20 [1, 2, 4, 8, 13, 16, 26, 32, 52, 104, 208, 416] (by decide)

lemma prac_460 : IsPractical 460 :=
  isPractical_of_pracCheck 460 21 [1, 2, 4, 5, 10, 20, 23, 46, 92, 115, 230, 460] (by decide)

lemma prac_462 : IsPractical 462 :=
  isPractical_of_pracCheck 462 21 [1, 2, 3, 6, 7, 11, 14, 21, 22, 33, 42, 66, 77, 154, 231, 462] (by decide)

def goodQs : List ℕ :=
  [2, 18, 196, 54, 160, 126, 88, 30, 64, 306, 40, 270, 304, 6, 28, 4, 78, 208, 460, 378, 414]

lemma goodQs_spec : ∀ q ∈ goodQs, IsPractical q ∧ IsPractical (q + 2) := by
  intro q hq
  simp only [goodQs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prac_2, prac_4⟩
  · exact ⟨prac_18, prac_20⟩
  · exact ⟨prac_196, prac_198⟩
  · exact ⟨prac_54, prac_56⟩
  · exact ⟨prac_160, prac_162⟩
  · exact ⟨prac_126, prac_128⟩
  · exact ⟨prac_88, prac_90⟩
  · exact ⟨prac_30, prac_32⟩
  · exact ⟨prac_64, prac_66⟩
  · exact ⟨prac_306, prac_308⟩
  · exact ⟨prac_40, prac_42⟩
  · exact ⟨prac_270, prac_272⟩
  · exact ⟨prac_304, prac_306⟩
  · exact ⟨prac_6, prac_8⟩
  · exact ⟨prac_28, prac_30⟩
  · exact ⟨prac_4, prac_6⟩
  · exact ⟨prac_78, prac_80⟩
  · exact ⟨prac_208, prac_210⟩
  · exact ⟨prac_460, prac_462⟩
  · exact ⟨prac_378, prac_380⟩
  · exact ⟨prac_414, prac_416⟩

def checkN (n : ℕ) : Bool :=
  goodQs.any (fun q => decide (q + 2 ≤ 2 * n - 1) && isPrimeCheck (2 * n - 1 - q))

lemma exists_of_checkN (n : ℕ) (hn : 3 ≤ n) (hc : checkN n = true) :
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
  obtain ⟨q, hq_mem, hq_ok⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_ok
  obtain ⟨hq_prac, hq2_prac⟩ := goodQs_spec q hq_mem
  refine ⟨2 * n - 1 - q, q, isPrime_of_check _ hq_ok.2, hq_prac, hq2_prac, ?_⟩
  omega

def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun i => checkN (lo + i))

lemma checkN_of_checkRange (lo hi : ℕ) (h : checkRange lo hi = true) :
    ∀ n, lo ≤ n → n < hi → checkN n = true := by
  intro n hlo hhi
  have h1 := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))
  simpa [show lo + (n - lo) = n by omega] using h1

lemma chunk_0 : ∀ n, 3 ≤ n → n < 100 → checkN n = true :=
  checkN_of_checkRange 3 100 (by decide)

lemma chunk_1 : ∀ n, 100 ≤ n → n < 200 → checkN n = true :=
  checkN_of_checkRange 100 200 (by decide)

lemma chunk_2 : ∀ n, 200 ≤ n → n < 300 → checkN n = true :=
  checkN_of_checkRange 200 300 (by decide)

lemma chunk_3 : ∀ n, 300 ≤ n → n < 400 → checkN n = true :=
  checkN_of_checkRange 300 400 (by decide)

lemma chunk_4 : ∀ n, 400 ≤ n → n < 500 → checkN n = true :=
  checkN_of_checkRange 400 500 (by decide)

lemma chunk_5 : ∀ n, 500 ≤ n → n < 600 → checkN n = true :=
  checkN_of_checkRange 500 600 (by decide)

lemma chunk_6 : ∀ n, 600 ≤ n → n < 700 → checkN n = true :=
  checkN_of_checkRange 600 700 (by decide)

lemma chunk_7 : ∀ n, 700 ≤ n → n < 800 → checkN n = true :=
  checkN_of_checkRange 700 800 (by decide)

lemma chunk_8 : ∀ n, 800 ≤ n → n < 900 → checkN n = true :=
  checkN_of_checkRange 800 900 (by decide)

lemma chunk_9 : ∀ n, 900 ≤ n → n < 1000 → checkN n = true :=
  checkN_of_checkRange 900 1000 (by decide)

lemma chunk_10 : ∀ n, 1000 ≤ n → n < 1100 → checkN n = true :=
  checkN_of_checkRange 1000 1100 (by decide)

lemma chunk_11 : ∀ n, 1100 ≤ n → n < 1200 → checkN n = true :=
  checkN_of_checkRange 1100 1200 (by decide)

lemma chunk_12 : ∀ n, 1200 ≤ n → n < 1300 → checkN n = true :=
  checkN_of_checkRange 1200 1300 (by decide)

lemma chunk_13 : ∀ n, 1300 ≤ n → n < 1400 → checkN n = true :=
  checkN_of_checkRange 1300 1400 (by decide)

lemma chunk_14 : ∀ n, 1400 ≤ n → n < 1500 → checkN n = true :=
  checkN_of_checkRange 1400 1500 (by decide)

lemma chunk_15 : ∀ n, 1500 ≤ n → n < 1600 → checkN n = true :=
  checkN_of_checkRange 1500 1600 (by decide)

lemma chunk_16 : ∀ n, 1600 ≤ n → n < 1700 → checkN n = true :=
  checkN_of_checkRange 1600 1700 (by decide)

lemma chunk_17 : ∀ n, 1700 ≤ n → n < 1800 → checkN n = true :=
  checkN_of_checkRange 1700 1800 (by decide)

lemma chunk_18 : ∀ n, 1800 ≤ n → n < 1900 → checkN n = true :=
  checkN_of_checkRange 1800 1900 (by decide)

lemma chunk_19 : ∀ n, 1900 ≤ n → n < 2000 → checkN n = true :=
  checkN_of_checkRange 1900 2000 (by decide)

lemma chunk_20 : ∀ n, 2000 ≤ n → n < 2100 → checkN n = true :=
  checkN_of_checkRange 2000 2100 (by decide)

lemma chunk_21 : ∀ n, 2100 ≤ n → n < 2200 → checkN n = true :=
  checkN_of_checkRange 2100 2200 (by decide)

lemma chunk_22 : ∀ n, 2200 ≤ n → n < 2300 → checkN n = true :=
  checkN_of_checkRange 2200 2300 (by decide)

lemma chunk_23 : ∀ n, 2300 ≤ n → n < 2400 → checkN n = true :=
  checkN_of_checkRange 2300 2400 (by decide)

lemma chunk_24 : ∀ n, 2400 ≤ n → n < 2500 → checkN n = true :=
  checkN_of_checkRange 2400 2500 (by decide)

lemma chunk_25 : ∀ n, 2500 ≤ n → n < 2600 → checkN n = true :=
  checkN_of_checkRange 2500 2600 (by decide)

lemma chunk_26 : ∀ n, 2600 ≤ n → n < 2700 → checkN n = true :=
  checkN_of_checkRange 2600 2700 (by decide)

lemma chunk_27 : ∀ n, 2700 ≤ n → n < 2800 → checkN n = true :=
  checkN_of_checkRange 2700 2800 (by decide)

lemma chunk_28 : ∀ n, 2800 ≤ n → n < 2900 → checkN n = true :=
  checkN_of_checkRange 2800 2900 (by decide)

lemma chunk_29 : ∀ n, 2900 ≤ n → n < 3000 → checkN n = true :=
  checkN_of_checkRange 2900 3000 (by decide)

lemma chunk_30 : ∀ n, 3000 ≤ n → n < 3001 → checkN n = true :=
  checkN_of_checkRange 3000 3001 (by decide)

lemma checkN_all (n : ℕ) (hlo : 3 ≤ n) (hhi : n < 3001) : checkN n = true := by
  by_cases h : n < 1500
  · have hhi : n < 1500 := h
    by_cases h : n < 700
    · have hhi : n < 700 := h
      by_cases h : n < 300
      · have hhi : n < 300 := h
        by_cases h : n < 100
        · have hhi : n < 100 := h
          exact chunk_0 n hlo hhi
        · have hlo : 100 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 200
          · have hhi : n < 200 := h
            exact chunk_1 n hlo hhi
          · have hlo : 200 ≤ n := Nat.le_of_not_lt h
            exact chunk_2 n hlo hhi
      · have hlo : 300 ≤ n := Nat.le_of_not_lt h
        by_cases h : n < 500
        · have hhi : n < 500 := h
          by_cases h : n < 400
          · have hhi : n < 400 := h
            exact chunk_3 n hlo hhi
          · have hlo : 400 ≤ n := Nat.le_of_not_lt h
            exact chunk_4 n hlo hhi
        · have hlo : 500 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 600
          · have hhi : n < 600 := h
            exact chunk_5 n hlo hhi
          · have hlo : 600 ≤ n := Nat.le_of_not_lt h
            exact chunk_6 n hlo hhi
    · have hlo : 700 ≤ n := Nat.le_of_not_lt h
      by_cases h : n < 1100
      · have hhi : n < 1100 := h
        by_cases h : n < 900
        · have hhi : n < 900 := h
          by_cases h : n < 800
          · have hhi : n < 800 := h
            exact chunk_7 n hlo hhi
          · have hlo : 800 ≤ n := Nat.le_of_not_lt h
            exact chunk_8 n hlo hhi
        · have hlo : 900 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 1000
          · have hhi : n < 1000 := h
            exact chunk_9 n hlo hhi
          · have hlo : 1000 ≤ n := Nat.le_of_not_lt h
            exact chunk_10 n hlo hhi
      · have hlo : 1100 ≤ n := Nat.le_of_not_lt h
        by_cases h : n < 1300
        · have hhi : n < 1300 := h
          by_cases h : n < 1200
          · have hhi : n < 1200 := h
            exact chunk_11 n hlo hhi
          · have hlo : 1200 ≤ n := Nat.le_of_not_lt h
            exact chunk_12 n hlo hhi
        · have hlo : 1300 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 1400
          · have hhi : n < 1400 := h
            exact chunk_13 n hlo hhi
          · have hlo : 1400 ≤ n := Nat.le_of_not_lt h
            exact chunk_14 n hlo hhi
  · have hlo : 1500 ≤ n := Nat.le_of_not_lt h
    by_cases h : n < 2300
    · have hhi : n < 2300 := h
      by_cases h : n < 1900
      · have hhi : n < 1900 := h
        by_cases h : n < 1700
        · have hhi : n < 1700 := h
          by_cases h : n < 1600
          · have hhi : n < 1600 := h
            exact chunk_15 n hlo hhi
          · have hlo : 1600 ≤ n := Nat.le_of_not_lt h
            exact chunk_16 n hlo hhi
        · have hlo : 1700 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 1800
          · have hhi : n < 1800 := h
            exact chunk_17 n hlo hhi
          · have hlo : 1800 ≤ n := Nat.le_of_not_lt h
            exact chunk_18 n hlo hhi
      · have hlo : 1900 ≤ n := Nat.le_of_not_lt h
        by_cases h : n < 2100
        · have hhi : n < 2100 := h
          by_cases h : n < 2000
          · have hhi : n < 2000 := h
            exact chunk_19 n hlo hhi
          · have hlo : 2000 ≤ n := Nat.le_of_not_lt h
            exact chunk_20 n hlo hhi
        · have hlo : 2100 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 2200
          · have hhi : n < 2200 := h
            exact chunk_21 n hlo hhi
          · have hlo : 2200 ≤ n := Nat.le_of_not_lt h
            exact chunk_22 n hlo hhi
    · have hlo : 2300 ≤ n := Nat.le_of_not_lt h
      by_cases h : n < 2700
      · have hhi : n < 2700 := h
        by_cases h : n < 2500
        · have hhi : n < 2500 := h
          by_cases h : n < 2400
          · have hhi : n < 2400 := h
            exact chunk_23 n hlo hhi
          · have hlo : 2400 ≤ n := Nat.le_of_not_lt h
            exact chunk_24 n hlo hhi
        · have hlo : 2500 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 2600
          · have hhi : n < 2600 := h
            exact chunk_25 n hlo hhi
          · have hlo : 2600 ≤ n := Nat.le_of_not_lt h
            exact chunk_26 n hlo hhi
      · have hlo : 2700 ≤ n := Nat.le_of_not_lt h
        by_cases h : n < 2900
        · have hhi : n < 2900 := h
          by_cases h : n < 2800
          · have hhi : n < 2800 := h
            exact chunk_27 n hlo hhi
          · have hlo : 2800 ≤ n := Nat.le_of_not_lt h
            exact chunk_28 n hlo hhi
        · have hlo : 2900 ≤ n := Nat.le_of_not_lt h
          by_cases h : n < 3000
          · have hhi : n < 3000 := h
            exact chunk_29 n hlo hhi
          · have hlo : 3000 ≤ n := Nat.le_of_not_lt h
            exact chunk_30 n hlo hhi

end OMA.P_oeis_a208243_R1_H1

theorem OMA.solution : OMA.R_oeis_a208243_R1.H1 := by
  intro n hn1 hn2
  exact OMA.P_oeis_a208243_R1_H1.exists_of_checkN n hn1
    (OMA.P_oeis_a208243_R1_H1.checkN_all n hn1 (Nat.lt_succ_of_le hn2))
