import Research.SophieGermainPrimeShifts

/-!
# First prime shifts on two Sophie Germain progressions

Every positive prefix through 46 yields a composite shift on the six-factor
progression. Every prefix through 63 does so on the seven-factor progression.
Dirichlet's theorem gives arbitrarily large starts where the next shift is prime.
-/

namespace A066818

/-- The first 64 partial sums of the Sophie Germain primes, indexed from zero. -/
def first64Offsets : List ℕ := [
  2, 5, 10, 21, 44, 73, 114, 167, 250, 339,
  452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423,
  2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621,
  8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263,
  17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435,
  30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927,
  48930, 50969, 53032, 55101]

private def first64Primes : List ℕ := [
  2, 3, 5, 11, 23, 29, 41, 53, 83, 89,
  113, 131, 173, 179, 191, 233, 239, 251, 281, 293,
  359, 419, 431, 443, 491, 509, 593, 641, 653, 659,
  683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031,
  1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499,
  1511, 1559, 1583, 1601, 1733, 1811, 1889, 1901, 1931, 1973,
  2003, 2039, 2063, 2069]

set_option maxRecDepth 8192 in
private theorem prime_table (i : Fin 64) : sg i.val = first64Primes.getD i.val 0 := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  let ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  let quick (x : ℕ) := decide (1 < x) && ds.all (fun d => decide (d=x ∨ ¬ d ∣ x))
  have small : ∀ d : Fin 65, d.val.Prime → d.val ∈ ds := by decide +kernel
  have nontrivial : ∀ d ∈ ds, 1 < d := by decide +kernel
  have ok (x : ℕ) (hx : x ≤ 4139) : quick x = true ↔ x.Prime := by
    simp only [quick, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hx1,ha⟩
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      have hl : x.minFac < 65 := by nlinarith only [hs,hx]
      have hp := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ha x.minFac (small ⟨_,hl⟩ hp) with he | nd
      · exact hn (he ▸ hp)
      · exact nd (Nat.minFac_dvd x)
    · intro hp
      refine ⟨hp.one_lt,fun d hd => ?_⟩
      by_cases dvd : d ∣ x
      · exact Or.inl ((hp.eq_one_or_self_of_dvd d dvd).resolve_left (by have := nontrivial d hd; omega))
      · exact Or.inr dvd
  have rows : (List.range 2070).all (fun j =>
      (quick j && quick (2*j+1)) == first64Primes.contains j) := by decide +kernel
  have mem (j : ℕ) (hj : j < 2070) : P j ↔ j ∈ first64Primes := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp rows j (List.mem_range.mpr hj))
    change j.Prime ∧ (2*j+1).Prime ↔ _
    rw [← ok j (by omega), ← ok _ (by omega), ← Bool.and_eq_true, eq, List.contains_iff_mem]
  let q := first64Primes.getD i.val 0
  have tab : ∀ j : Fin 64, let x := first64Primes.getD j.val 0
      x < 2070 ∧ x ∈ first64Primes ∧ (first64Primes.toFinset.filter (· < x)).card = j.val := by decide +kernel
  obtain ⟨hq,hp,hct⟩ := tab i
  have count : Nat.count P q = (first64Primes.toFinset.filter (· < q)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun ⟨hl,h⟩ => ⟨(mem p (hl.trans hq)).mp h,hl⟩,
      fun ⟨h,hl⟩ => ⟨hl,(mem p (hl.trans hq)).mpr h⟩⟩
  change Nat.nth P i.val = q
  rw [← show Nat.count P q = i.val from count.trans hct]
  exact Nat.nth_count ((mem q hq).mpr hp)

/-- Evaluate `partialSum` at each positive index through 64. -/
theorem partialSum_first64 (i : Fin 64) : partialSum (i.val+1) = first64Offsets.getD i.val 0 := by
  have tab : ∀ j : Fin 64, (∑ k ∈ Finset.range (j.val+1), first64Primes.getD k 0) =
      first64Offsets.getD j.val 0 := by decide +kernel
  refine Eq.trans (Finset.sum_congr rfl ?_) (tab i)
  intro j hj
  exact prime_table ⟨j, by have := Finset.mem_range.mp hj; have := i.isLt; omega⟩

/-- All earlier positive prefixes are composite at every start in this residue class.
The designated index is the first prime shift at arbitrarily large starts in this class. -/
def FirstPrimeOnProgression (a d K : ℕ) : Prop :=
  (∀ n : ℕ, n ≡ a [MOD d] → ∀ j, 0 < j → j < K → ¬ (n + partialSum j).Prime) ∧
  ∀ B : ℕ, ∃ n > B, n ≡ a [MOD d] ∧ FirstWitness n K

/-- Replay a supplied factorization and gcd tests. The prime list may contain multiplicities. -/
theorem firstPrimeOnProgression_of_factors {d a K : ℕ} (F : List ℕ) (hF : F.prod = d)
    (hpr : ∀ p ∈ F, p.Prime) (ha : a < d) (hsmall : ∀ p ∈ F, p < a) (hK : 0 < K)
    (bad : ∀ j, 0 < j → j < K → ¬ (a + partialSum j).Coprime d)
    (good : (a + partialSum K).Coprime d) :
    d.primeFactors = F.toFinset ∧ FirstPrimeOnProgression a d K := by
  have support : d.primeFactors = F.toFinset := by
    ext p
    change p ∈ d.primeFactorsList.toFinset ↔ _
    simp only [List.mem_toFinset]
    exact (Nat.primeFactorsList_unique hF hpr).mem_iff.symm
  have hd : 0 < d := by omega
  have blocked (n : ℕ) (hr : n ≡ a [MOD d]) (j : ℕ) (hj : 0 < j)
      (hjK : j < K) : ¬ (n + partialSum j).Prime := by
    intro hp
    have hmod : n % d = a := (show n % d = a % d from hr).trans (Nat.mod_eq_of_lt ha)
    have hle : a ≤ n := hmod ▸ Nat.mod_le n d
    have notCoprime : ¬ (n + partialSum j).Coprime d := fun hc =>
      bad j hj hjK ((hr.add_right (partialSum j)).gcd_eq.symm.trans hc)
    have dvd : n + partialSum j ∣ d := by simpa [hp.coprime_iff_not_dvd] using notCoprime
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,dvd,hd.ne'⟩
    rw [support, List.mem_toFinset] at hmem
    have hlt := hsmall _ hmem
    omega
  refine ⟨support, blocked, ?_⟩
  intro B
  let s := partialSum K
  obtain ⟨p,hp,prime,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (max B d+s) hd.ne' good
  have small : s ≤ p := by omega
  have e : p-s+s = p := Nat.sub_add_cancel small
  have hmod : p-s ≡ a [MOD d] := by
    change p ≡ a+s [MOD d] at hr
    rw [← e] at hr
    exact hr.add_right_cancel' s
  exact ⟨p-s, by omega, hmod, hK, by simpa only [← show s = partialSum K from rfl, e] using prime,
    blocked _ hmod⟩

private theorem table_case {d a K : ℕ} (F : List ℕ) (ha : a < d) (hsmall : ∀ p ∈ F, p < a) (hK : 0 < K) (hle : K ≤ 64)
    (hF : F.prod = d) (hpr : ∀ p ∈ F, p.Prime)
    (bad : ∀ i : Fin 64, i.val+1 < K → ¬ (a+first64Offsets.getD i.val 0).Coprime d)
    (good : (a+first64Offsets.getD (K-1) 0).Coprime d) :
    d.primeFactors = F.toFinset ∧ FirstPrimeOnProgression a d K := by
  apply firstPrimeOnProgression_of_factors F hF hpr ha hsmall hK
  · intro j hj hs
    let i : Fin 64 := ⟨j-1,by omega⟩
    have eq : i.val+1 = j := Nat.sub_add_cancel hj
    have h := partialSum_first64 i
    rw [eq] at h
    rw [h]
    exact bad i (by omega)
  · have h := partialSum_first64 (⟨K-1,by omega⟩ : Fin 64)
    change partialSum (K-1+1) = _ at h
    rw [Nat.sub_add_cancel hK] at h
    simpa only [h] using good

set_option maxRecDepth 8192 in
/-- The six-factor progression blocks the first 46 prefixes and attains index 47. -/
theorem six_factor_first_prime :
    (2117010 : ℕ).primeFactors.card = 6 ∧ FirstPrimeOnProgression 571583 2117010 47 := by
  obtain ⟨h,barrier⟩ := table_case (d := 2117010) (a := 571583) (K := 47) [2, 3, 5, 7, 17, 593]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

set_option maxRecDepth 8192 in
/-- The seven-factor progression blocks the first 63 prefixes and attains index 64. -/
theorem seven_factor_first_prime :
    (4094790 : ℕ).primeFactors.card = 7 ∧ FirstPrimeOnProgression 425222 4094790 64 := by
  obtain ⟨h,barrier⟩ := table_case (d := 4094790) (a := 425222) (K := 64) [2, 3, 5, 7, 17, 31, 37]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  exact ⟨by rw [h]; decide, barrier⟩

end A066818
