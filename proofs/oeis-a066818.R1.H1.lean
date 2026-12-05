import OMAReductions.R_oeis_a066818_R1
import Mathlib

namespace OeisA066818R1H1
private def maskB : ℕ := 3843410424057111818797077489405159733260592325839169708
private def primB : ℕ := 5397346292805549782720214077673687806275517530364350655459511599582614290

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 181 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 182).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 182).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 181) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 36480) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 181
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
      have hmle : n.minFac ≤ 181 := by
        by_contra hgt
        have hnext : 191 ≤ n.minFac := by
          have hgap : (List.range 9).all (fun k => !decide (182 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 182) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 182 + (n.minFac - 182) = n.minFac by omega] at hk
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
        have hql : q < 182 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def isSgFast (p : ℕ) : Bool :=
  isPrime_small p && isPrime_small (2 * p + 1)

private lemma isSgFast_iff (p : ℕ) (hp : 2 * p + 1 ≤ 36480) :
    isSgFast p = true ↔ (p.Prime ∧ (2 * p + 1).Prime) := by
  simp only [isSgFast, Bool.and_eq_true, isPrime_small_iff p (by omega), isPrime_small_iff (2 * p + 1) hp]

private def sgArr : Array ℕ := #[2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]
private def psArr : Array ℕ := #[0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

private lemma sgArr_ok : (List.range 51).all (fun i =>
    let p := sgArr[i]!
    decide (2 * p + 1 ≤ 36480) && isSgFast p &&
    decide (((List.range p).filter isSgFast).length = i)) = true := by decide +kernel

private lemma psArr_zero : psArr[0]! = 0 := by decide +kernel

private lemma psArr_step : (List.range 51).all (fun i =>
    decide (psArr[i + 1]! = psArr[i]! + sgArr[i]!)) = true := by decide +kernel

private lemma count_sg_eq (m : ℕ) (hm : 2 * m ≤ 36480) :
    Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) m = ((List.range m).filter isSgFast).length := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h : k.Prime ∧ (2 * k + 1).Prime
    · have hs : isSgFast k = true := (isSgFast_iff k (by omega)).mpr h
      simp [h, hs]
    · have hf : isSgFast k = false := by
        cases h0 : isSgFast k
        · rfl
        · exact absurd ((isSgFast_iff k (by omega)).mp h0) h
      simp [h, hf]

private lemma sgArr_eq (i : ℕ) (hi : i < 51) : sgArr[i]! = OMA.S_oeis_a066818.sg i := by
  have h := List.all_eq_true.mp sgArr_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hple, hsg⟩, hcnt⟩
  have hP : (sgArr[i]!).Prime ∧ (2 * sgArr[i]! + 1).Prime := (isSgFast_iff _ hple).mp hsg
  have hc : Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgArr[i]!) = i := by
    rw [count_sg_eq _ (by omega), hcnt]
  have := Nat.nth_count (p := fun p => p.Prime ∧ (2 * p + 1).Prime) hP
  rw [hc] at this
  exact this.symm

private lemma psArr_eq (k : ℕ) (hk : k ≤ 51) :
    psArr[k]! = ∑ i ∈ Finset.range k, OMA.S_oeis_a066818.sg i := by
  induction k with
  | zero => simp [psArr_zero]
  | succ j ih =>
    have hst := List.all_eq_true.mp psArr_step j (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at hst
    rw [hst, ih (by omega), Finset.sum_range_succ, sgArr_eq j (by omega)]

private def okOne (n k : ℕ) : Bool :=
  if n == 0 || 2000 < n then true
  else
    decide (0 < k) && decide (k ≤ 51) &&
    decide (n + psArr[k]! ≤ 36480) && isPrime_small (n + psArr[k]!)

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 64) && checkWord (base + 1) (w >>> 6) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 64, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 6) h.2 i (by omega) (by omega)

private def checkWords : ℕ → List ℕ → Bool
  | _, [] => true
  | base, w :: ws => checkWord base w 64 && checkWords (base + 64) ws

private lemma checkWords_spec : ∀ base ws, checkWords base ws = true →
    ∀ i, base ≤ i → i < base + 64 * ws.length → ∃ v, okOne i v = true
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, w :: ws, h, i, h1, h2 => by
    simp only [checkWords, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.mul_add, mul_one] at h2
    by_cases hi : i < base + 64
    · exact checkWord_spec 64 base w h.1 i h1 hi
    · exact checkWords_spec (base + 64) ws h.2 i (by omega) (by omega)

private def cw0 : List ℕ := [1866678048809373145731232201589597827907870227960887770549305323299016282477414622177535415778062440854839745585216, 1866372883929235126182698249050535379176059914006998560137177317645339772061662808653193614569753352296259133382726, 654289983585617805758376401408876631460156133976207045767677882792918085924879342779316924241473123423406439809092, 693069706958658254571729244316666735804620357643125414258074350792616683490348628633773907674903378632662422135234, 4503048619869529853623202910031931590819458821299791173852874864059299364671644156072787129792438710460441036595908, 21702046037497738171294439342423558961655349893779162038608208799328969807733397897823363152832250777094937432596680, 656093738791777039231496266830540037148396025144401538867982334203775790116991853313022050247888940252845427712450, 1929515656501304885589038411419008211286202838356626156331224654612502117754571152948833975944167209332297404539334, 674130693758416409763928874192209385332474065780729371631551101503863288522619316703621316276777262201806688903374, 635351635481501074199171404502825307194141196525612245017215230671868130923614556485013707219357133143806723768520, 5677249451520806338640221552281948213482153303922291035986450848666556673566471681810090374163743079082568962547780, 654891213982485215762749762337616617831576798530892596583118284762140194635131547444824709840679808586617861718978, 6849670095885744617446930591479860291821568301848325471302250440368905319781864079011019049548764337333611597693378, 4368087782202328560857719549140220580086778830305714510375869705168248558948762062882162271306691106858900529619268, 10524336257723044147352794872848599497553437961858126026326177872846546151405062053666538572364825255838772243480776, 1943630395076527464199774101846735866318114165652185682458096088728364394141245837443771722834366714357283704545478]
private def cw1 : List ℕ := [1866382204707610578185696948948885021722269595989622811083182468503194828269673255784242984895020245800848241992006, 654290423955269897073338161709223798715203850922989521864553963789470155169835344166984839138700750949730645991490, 693069046502448848719317273482993982453370541078057989586772672259203214622280900242339291005440960784727397925064, 1866368040059611342469949445708177384584901293556379762852705365642047342116433840956372572835332796249700192494276, 8178950116179921229452083631971649964960879444174983271485745746923154645777650866331876963199058638707930288111684, 656093738935680775686340972544556281234589283012522570456495210823965855961143695091449118243098459333715067945416, 1904846708557218097376871423064245291237708634486820600034748579597664555673979653423447208947346894408644261863748, 3136460312598031369847740494413008406754063094033484529201639800324755356226235774436312762890788792765254895206596, 654590525937195763625040556246062342125027357264551179016829052427385303172243121778274635205749525829328829162054, 4328998197812205789396047687511781425389799430491510415335737967938897152430552482437453075527603746520187391451844, 6812976537671210190462724127213241302490683158377452665286826133200122138462286792480278533998120622769696460341314, 1886814463234819761646748046977690232312085778510276127070293991506599188763526981131185567833472608922214951330370, 13046182342284270018064201082030814875984975260448703089477856698459890955312521834801376248565987879970285976576458, 6952456627353064210876428382715467791453890667567798346794512108885280161570451953055486950222150736096732360491202, 1869079286816614811430604127959351326908579751126077517049209263798001931681701477085212599466029045994132500938950, 800986212240936971254912286800]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 1024 cw1 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 2048) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 1024
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · exact checkWords_spec 1024 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)

end OeisA066818R1H1

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := OeisA066818R1H1.exists_ok n (by omega)
  unfold OeisA066818R1H1.okOne at hk
  have hcond : (n == 0 || 2000 < n) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  rw [hcond] at hk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨⟨⟨hkpos, hkle⟩, hsle⟩, hpr⟩
  refine ⟨k, hkpos, ?_⟩
  rw [← OeisA066818R1H1.psArr_eq k hkle]
  exact (OeisA066818R1H1.isPrime_small_iff _ hsle).mp hpr
