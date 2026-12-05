import OMAReductions.R_OeisA234694_conjecture_1_R2
import Mathlib

namespace OeisA234694R2H1
private def maskB : ℕ := 2339155617964
private def primB : ℕ := 304250263527210

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 41 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 42).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 42).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 41) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 1848) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 41
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 41 := by
        by_contra hgt
        have hnext : 43 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (42 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 42) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 42 + (n.minFac - 42) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 42 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def pWords : Array ℕ := #[853105142616676577199062382644021089296988650154627827307934002626236174593038667814708349757625871590427184347471562204364967058463991902026110534929984194392264517441312863335041786117350775485695452578263989268476204055106799919390628741814031978554636539199208777933141351765737982256834943549731700738, 1972291278944767177398046303270609914658507403692101236197493065901384164571142621783723447621833470437178656110123700762705866033857202750513177240348578420690603289787497374604134180726075198408882471851686667509682532190144617153005027523675643226796442899792563472523526183525788030995057351403564237113, 3190229406481777224990678238710750796752004318956543349836613282019383116153601699620042911612830326125162450722889495859783609074797770180260706961899853302764544817335034306705875612594477069404883106502935887627041892228955239935631701769170398469789085366045168714162509373482183588309464177192380203735, 4441084948129538637110541478155314721977040069663811948490762116635180328590086163161667514418353521695388694373240168647354832027186868665774774667401267329716608169912421414718939743231094939920915987984694753005312794201102129632463646837975932857545996558225609138864457354184446736401551705033372664979, 46937980073174334426653646437900985678891932038837164459451831419602517]
private def pVal (i : ℕ) : ℕ := (pWords[i / 64]! >>> (16 * (i % 64))) % 65536

private def noPrimeIn : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => (!isPrime_small lo) && noPrimeIn (lo + 1) len

private lemma noPrimeIn_spec : ∀ len lo, lo + len ≤ 1849 → noPrimeIn lo len = true →
    ∀ x, lo ≤ x → x < lo + len → ¬ x.Prime
  | 0, _, _, _, _, h1, h2 => by omega
  | len + 1, lo, hle, h, x, h1, h2 => by
    simp only [noPrimeIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hlo, hrest⟩
    by_cases hx : x = lo
    · subst hx
      intro hp
      have := (isPrime_small_iff x (by omega)).mpr hp
      rw [hlo] at this; exact Bool.noConfusion this
    · exact noPrimeIn_spec len (lo + 1) (by omega) hrest x (by omega) (by omega)

private def checkGap (i : ℕ) : Bool :=
  let a := pVal i
  let b := pVal (i + 1)
  (a < b) && (b ≤ 1848) && isPrime_small b && noPrimeIn (a + 1) (b - a - 1)

private lemma checkGaps0 : (List.range 270).all (fun k => checkGap (0 + k)) = true := by decide +kernel

private lemma checkGap_all (i : ℕ) (hi : i < 270) : checkGap i = true := by
  have := List.all_eq_true.mp checkGaps0 (i - 0) (List.mem_range.mpr (by omega))
  rwa [show 0 + (i - 0) = i by omega] at this

private lemma count_eq_of_noPrime : ∀ len lo, (∀ x, lo ≤ x → x < lo + len → ¬ x.Prime) →
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo
  | 0, _, _ => by simp
  | len + 1, lo, hno => by
    rw [show lo + (len + 1) = (lo + len) + 1 by omega, Nat.count_succ,
      if_neg (hno (lo + len) (by omega) (by omega)), add_zero]
    exact count_eq_of_noPrime len lo (fun x hx1 hx2 => hno x hx1 (by omega))

private lemma pVal_eq_nth (i : ℕ) (hi : i < 271) : Nat.nth Nat.Prime i = pVal i := by
  induction i with
  | zero =>
    have hp0 : pVal 0 = 2 := by decide +kernel
    rw [hp0, Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    have hg := checkGap_all i (by omega)
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨hab, hb_lt⟩, hbp⟩, hno⟩
    have hb_prime : (pVal (i + 1)).Prime := (isPrime_small_iff _ hb_lt).mp hbp
    have hno' := noPrimeIn_spec (pVal (i + 1) - pVal i - 1) (pVal i + 1) (by omega) hno
    have hcnt_eq := count_eq_of_noPrime (pVal (i + 1) - pVal i - 1) (pVal i + 1) hno'
    rw [show pVal i + 1 + (pVal (i + 1) - pVal i - 1) = pVal (i + 1) by omega] at hcnt_eq
    have ha_prime : (pVal i).Prime := by
      rw [← ih (by omega)]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hcnt_a : Nat.count Nat.Prime (pVal i) = i := by
      rw [← ih (by omega)]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    have hcnt_b : Nat.count Nat.Prime (pVal (i + 1)) = i + 1 := by
      rw [hcnt_eq, Nat.count_succ, if_pos ha_prime, hcnt_a]
    have := Nat.nth_count hb_prime
    rwa [hcnt_b] at this


private def kArr : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 2, 6, 10, 2, 4, 8, 6, 2, 12, 10, 12, 4, 8, 20, 4, 18, 2, 6, 2, 6, 10, 6, 8, 2, 24, 2, 14, 24, 8, 22, 28, 2, 20, 6, 12, 2, 8, 26, 6, 8, 20, 14, 2, 24, 18, 36, 12, 2, 18]

private lemma okAll : (List.range 61).all (fun n =>
    if n ≤ 9 then true
    else
      let k := kArr[n]!
      let p := k + pVal (n - k - 1)
      decide (1 ≤ k) && decide (k < n) && decide (1 ≤ p) && decide (p ≤ 271) &&
      isPrime_small p && decide (p ≤ pVal (p - 1)) && isPrime_small (pVal (p - 1) - p + 1)) = true := by
  decide +kernel

end OeisA234694R2H1

theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R2.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp OeisA234694R2H1.okAll n (List.mem_range.mpr (by omega))
  have hcond : ¬ (n ≤ 9) := by omega
  simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hk1, hkn⟩, hp1⟩, hple⟩, hpp⟩, hpp_ge⟩, hpp2⟩
  set k := OeisA234694R2H1.kArr[n]!
  set p := k + OeisA234694R2H1.pVal (n - k - 1)
  have hpeq : k + Nat.nth Nat.Prime (n - k - 1) = p := by
    rw [OeisA234694R2H1.pVal_eq_nth (n - k - 1) (by omega)]
  have hprime_p : p.Prime := (OeisA234694R2H1.isPrime_small_iff p (by omega)).mp hpp
  have hprime_pp : (Nat.nth Nat.Prime (p - 1) - p + 1).Prime := by
    rw [OeisA234694R2H1.pVal_eq_nth (p - 1) (by omega)]
    exact (OeisA234694R2H1.isPrime_small_iff _ (by
      have : OeisA234694R2H1.pVal (p - 1) ≤ 1848 := by
        have := List.all_eq_true.mp (by decide +kernel : (List.range 271).all (fun j => decide (OeisA234694R2H1.pVal j ≤ 1848)) = true) (p - 1) (List.mem_range.mpr (by omega))
        exact of_decide_eq_true this
      omega)).mp hpp2
  unfold OeisA234694.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkn⟩, ?_⟩
  dsimp only
  rw [hpeq, if_pos ⟨hprime_p, hprime_pp⟩]
  omega
