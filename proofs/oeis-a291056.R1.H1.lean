import OMAReductions.R_oeis_a291056_R1

-- Step oeis-a291056.R1.H1: hypothesis H1 of reduction oeis-a291056.R1. Credit: @vadimloginov
-- H1 := ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A077618 k = n
-- For a squarefree k with Ω k = r, let k' be the previous squarefree number with Ω k' = r (or 0). Then the
-- preimages of k under A076734 are exactly the m in (k', k] with Ω m = r. For each n we give such k, k', r and
-- the Lean kernel checks it: Ω and squarefreeness by trial division up to the cube root (the last cofactor is
-- 1, a prime, or a product of two primes, told apart with one gcd against 1732!), over the whole interval.

namespace OMA.A291056Scan

open OMA.S_oeis_a291056

/-- `1732!`. -/
def F : ℕ := 96668188721395836012226785668860646004586738289727578398957411814667463057415728220341871829539410293221411295676395789260670733625906195666387530668079162247297908591628901486147750259829831312172105310313452374215454348708158183020541356925199731629590670258310238306753637926129955682074318256789848095015963940150730991128805055750370487519666435728875784357793147497717961356316082447426731234031815235339064907961262874480564609814575663001176433315010129852704747033446771409979923471958013541962489677201512868329671249539322440066723618943492536776853674209428495158150122963341719674493068656528309372543289933403276726762756290392720155525359845501713253984296049122684915057159337578827894422199220178576553172411515485669755645262733320792348005674478752400249024638130317995678620814020129278412734156651147983139111759065912095600128005095628403835655435490948058681560337481780014083711852975951473640392267296831728941439179771019034761811655331126382915376634700154772388002119680626413843524473062988899192583640657454917525352844600122600532011936512061370969476068782829575073999377219609256324260696270003440256749564734656548407550310171384581792397521688305906122782199463927308794058254597922554010552414200281972039469918247318379892962365860445913273237540561072200286679417182331812271723453328095899453048469190155412919570886187563984908462927018059544380952289800262351533653261856318911819567385977413970722879960313478367301238449229456426191181298742565743591287426942615589710308916299173808318465262667465726286468200452986011294315508381121634571673608459776899394378756302370798560472681653576483737901386869516430647101690308522607952797880096505670270948091795773479358880913179424243717812383191588505961533390717525252075629154996687178197819677327932285261187444024321230339549277249662810197045437868761047311726429022139940409550303196354029213845124517496201435868894622999573289448833452546420200691463021097315377119171601372042133027090680363878097821065153045384672197005157262829008817075354101791005493786950793784302599883158147014474188655762907967644706506440508903481522582780566727605916256772186248490448569739445895158343639254857800215889205225148821688627469371222826602913274375891109211037504034796653369933877676269232287408085464115401833683800365113068975240004169472000805350093755409717361661027316153719363160489396034384105729619931399022189956582680271909375305893811508269765650539386071072007793629470112268703252508093484680518245751011964192394106628166594433297936024967943938303915378014747941106674658790306277614807642561826521967343144332730020083200771239299463986581818070164597899046671161526679727844221808755583451531391279266398698649810377369355330278926137669016529126708922728408198819616013330351091004885160376551376961048319160969940013482262753698777030985621497600177197434013966996078050312480772057903250590894748777235083041748058149328000053471608843673936149414030833694458906630062172319784724123109409647511541197299265081973867905135048984680738744390046044492035524028963239479795449097115772254997852545866386973929607102834787378409849867740468289900737088908009108696804162977979312565355689107708470064310670585452429456908566245583065591862363839296331906162032354698361531465744014483133689816679098282579137098547725471678631342270477217055480654786235237961903739626079699801210760750115149649825340136292000767659747743350469942079887290027119424425212014187430056259825671598741070994892537597793906526198424728405516125069148211851597861758476514392275513124827259394034144045439167450907012975384756413526860469905615815474243578340151595981352202429033442382903415611169926316944503574676661987841576062635992075655122566198774633359452459245117955889569539411810415762437142878171893981854003006723280881778398034811027651787717210730623832537092928912216829696131630854823308493590203127344595891696483012822576377918938820630762111996912491265113260910454127743515151147423132592569082875142571936999613841708637259852757502528470315236394538577946227627853993055398135723628435026915751510073453159595334882492673738054717977607531200881608065626669561240575757370105660181658985391500296925242519720497944113251996982530500642226968562814927476537331903681126769107017114930348267895610756173703623837229160879451008563721064261638284177643011908736756020100867087584704174135630242420713680981865684784906240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem F_eq : Nat.factorial 1732 = F := by decide +kernel

/-- Number of prime factors with multiplicity. -/
abbrev Om (n : ℕ) : ℕ := (Nat.primeFactorsList n).length

theorem Om_eq (n : ℕ) : Om n = ArithmeticFunction.cardFactors n := ArithmeticFunction.cardFactors_apply.symm

/-- Binary search for an integer square root candidate (no correctness needed). -/
def sqB : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | f + 1, c, lo, hi =>
    bif Nat.ble hi (lo + 1) then lo else
    bif Nat.ble (((lo + hi) / 2) * ((lo + hi) / 2)) c then sqB f c ((lo + hi) / 2) hi else sqB f c lo ((lo + hi) / 2)

/-- `om f d c`: `(Ω c, squarefree c)` assuming every prime factor of `c` is at least `d`. -/
def om : ℕ → ℕ → ℕ → Option (ℕ × Bool)
  | 0, _, _ => none
  | f + 1, d, c =>
    bif Nat.beq c 1 then some (0, true) else
    bif Nat.blt c (d * d) then some (1, true) else
    bif Nat.ble 1733 c && Nat.blt c (d * d * d) then
      (bif Nat.beq (Nat.gcd c F) 1 then some (1, true) else
        bif Nat.beq (sqB 12 c 0 2048 * sqB 12 c 0 2048) c then some (2, false) else
        bif Nat.blt (sqB 12 c 0 2048 * sqB 12 c 0 2048) c && Nat.blt c ((sqB 12 c 0 2048 + 1) * (sqB 12 c 0 2048 + 1))
          then some (2, true) else none)
    else
    bif Nat.beq (c % d) 0 then
      (match om f d (c / d) with
       | some (w, b) => some (w + 1, b && !(Nat.beq (c / d % d) 0))
       | none => none)
    else om f (d + 1) c

theorem prime_of_lt {d c : ℕ} (hc : 2 ≤ c) (hd : ∀ p, p.Prime → p ∣ c → d ≤ p) (h : c < d * d) : c.Prime := by
  by_contra hp
  have hm := Nat.minFac_prime (show c ≠ 1 by omega)
  have h1 := hd _ hm (Nat.minFac_dvd c)
  have h2 := Nat.minFac_sq_le_self (by omega) hp
  rw [pow_two] at h2
  have := Nat.mul_le_mul h1 h1
  omega

theorem beq_f {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr (fun h' => h (by rw [Nat.blt_eq] at h'; exact h'))

theorem semi {d c : ℕ} (hc : 0 < c) (hp : ∀ p, p.Prime → p ∣ c → d ≤ p) (h1 : c ≠ 1) (hnp : ¬ c.Prime)
    (h3 : c < d * d * d) : ArithmeticFunction.cardFactors c = 2 ∧ (c.minFac * c.minFac ≠ c → Squarefree c) := by
  have hpp : c.minFac.Prime := Nat.minFac_prime h1
  have hpd : d ≤ c.minFac := hp _ hpp (Nat.minFac_dvd c)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c
  generalize c.minFac = p at hpp hpd hq
  subst hq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hc
  have hq1 : q ≠ 1 := by rintro rfl; rw [mul_one] at hnp; exact hnp hpp
  have hqd : q < d * d := by
    by_contra hh
    have : d * (d * d) ≤ p * q := Nat.mul_le_mul hpd (by omega)
    have : d * d * d = d * (d * d) := by ring
    omega
  have hqp : q.Prime := prime_of_lt (by omega)
    (fun r hr hrq => hp r hr (Dvd.dvd.mul_left hrq p)) hqd
  refine ⟨?_, ?_⟩
  · rw [ArithmeticFunction.cardFactors_mul hpp.ne_zero hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hpp, ArithmeticFunction.cardFactors_apply_prime hqp]
  · intro hne
    rw [Nat.squarefree_mul_iff, Nat.coprime_primes hpp hqp]
    refine ⟨?_, hpp.prime.squarefree, hqp.prime.squarefree⟩
    rintro rfl
    exact hne rfl

theorem not_sqf_of_sq {c s : ℕ} (h1 : c ≠ 1) (h : s * s = c) : ¬ Squarefree c := by
  intro hs
  have := hs s ⟨1, by rw [mul_one, h]⟩
  rw [Nat.isUnit_iff] at this
  subst this
  omega

theorem om_sound : ∀ f d c w b, om f d c = some (w, b) → 2 ≤ d → 0 < c → (∀ p, p.Prime → p ∣ c → d ≤ p) →
    c ≤ 3003288 → ArithmeticFunction.cardFactors c = w ∧ (Squarefree c ↔ b = true) := by
  intro f
  induction f with
  | zero => intro d c w b h; simp [om] at h
  | succ f ih =>
    intro d c w b h hd hc hp hcb
    simp only [om] at h
    by_cases h1 : c = 1
    · have e : Nat.beq c 1 = true := by rw [Nat.beq_eq]; exact h1
      rw [e, cond_true] at h
      subst h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    rw [beq_f h1, cond_false] at h
    by_cases h2 : c < d * d
    · have e : Nat.blt c (d * d) = true := by rw [Nat.blt_eq]; exact h2
      rw [e, cond_true] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpr := prime_of_lt (by omega) hp h2
      exact ⟨ArithmeticFunction.cardFactors_apply_prime hpr, by simp [hpr.prime.squarefree]⟩
    rw [blt_f h2, cond_false] at h
    by_cases h3 : 1733 ≤ c ∧ c < d * d * d
    · have e : (Nat.ble 1733 c && Nat.blt c (d * d * d)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h3
      rw [e, cond_true] at h
      by_cases h4 : Nat.gcd c F = 1
      · have e' : Nat.beq (Nat.gcd c F) 1 = true := by rw [Nat.beq_eq]; exact h4
        rw [e', cond_true] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← F_eq] at h4
        have hmin := (Nat.coprime_factorial_iff h1).mp h4
        have hpr : c.Prime := by
          by_contra hq
          have hsq := Nat.minFac_sq_le_self hc hq
          rw [pow_two] at hsq
          have := Nat.mul_le_mul hmin hmin
          omega
        exact ⟨ArithmeticFunction.cardFactors_apply_prime hpr, by simp [hpr.prime.squarefree]⟩
      rw [beq_f h4, cond_false] at h
      have hnp : ¬ c.Prime := by
        intro hpr
        apply h4
        rw [← F_eq]
        exact (Nat.coprime_factorial_iff h1).mpr (by rw [hpr.minFac_eq]; omega)
      obtain ⟨hW, hS⟩ := semi hc hp h1 hnp h3.2
      generalize sqB 12 c 0 2048 = s at h
      by_cases h5 : s * s = c
      · have e5 : Nat.beq (s * s) c = true := by rw [Nat.beq_eq]; exact h5
        rw [e5, cond_true] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hW, by simp only [Bool.false_eq_true, iff_false]; exact not_sqf_of_sq h1 h5⟩
      rw [beq_f h5, cond_false] at h
      by_cases h6 : s * s < c ∧ c < (s + 1) * (s + 1)
      · have e6 : (Nat.blt (s * s) c && Nat.blt c ((s + 1) * (s + 1))) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq]; exact h6
        rw [e6, cond_true] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hW, ?_⟩
        simp only [iff_true]
        apply hS
        intro e
        rw [← e] at h6
        have a1 : s < c.minFac := Nat.mul_self_lt_mul_self_iff.mp h6.1
        have a2 : c.minFac < s + 1 := Nat.mul_self_lt_mul_self_iff.mp h6.2
        omega
      · have e6 : (Nat.blt (s * s) c && Nat.blt c ((s + 1) * (s + 1))) = false :=
          Bool.eq_false_iff.mpr (fun h' => h6 (by simpa [Bool.and_eq_true, Nat.blt_eq] using h'))
        rw [e6, cond_false] at h
        simp at h
    have e3 : (Nat.ble 1733 c && Nat.blt c (d * d * d)) = false :=
      Bool.eq_false_iff.mpr (fun h' => h3 (by simpa [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using h'))
    rw [e3, cond_false] at h
    by_cases h4 : c % d = 0
    · have e4 : Nat.beq (c % d) 0 = true := by rw [Nat.beq_eq]; exact h4
      rw [e4, cond_true] at h
      have hdd : d ∣ c := Nat.dvd_of_mod_eq_zero h4
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨hd, le_antisymm (Nat.minFac_le (by omega)) ?_⟩
        exact hp _ (Nat.minFac_prime (by omega)) (dvd_trans (Nat.minFac_dvd d) hdd)
      obtain ⟨e, he⟩ := hdd
      subst he
      have hed : d * e / d = e := Nat.mul_div_cancel_left e (by omega)
      rw [hed] at h
      have he0 : e ≠ 0 := by rintro rfl; simp at hc
      cases hr : om f d e with
      | none => rw [hr] at h; simp at h
      | some v =>
        obtain ⟨w', b'⟩ := v
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hle : e ≤ d * e := Nat.le_mul_of_pos_left e (by omega)
        obtain ⟨i1, i2⟩ := ih d e w' b' hr hd (by omega)
          (fun r hr hre => hp r hr (Dvd.dvd.mul_left hre d)) (by omega)
        refine ⟨?_, ?_⟩
        · rw [ArithmeticFunction.cardFactors_mul hdp.ne_zero he0, ArithmeticFunction.cardFactors_apply_prime hdp, i1]
          omega
        · rw [Nat.squarefree_mul_iff, hdp.coprime_iff_not_dvd, i2, Nat.dvd_iff_mod_eq_zero]
          have hsd := hdp.prime.squarefree
          by_cases hm : e % d = 0
          · have : Nat.beq (e % d) 0 = true := by rw [Nat.beq_eq]; exact hm
            cases b' <;> simp [hm, hsd]
          · cases b' <;> simp [hm, hsd, beq_f hm]
    · rw [beq_f h4, cond_false] at h
      refine ih (d + 1) c w b h (by omega) hc ?_ hcb
      intro r hr hrc
      have := hp r hr hrc
      rcases Nat.eq_or_lt_of_le this with e | e
      · subst e; exact absurd (Nat.mod_eq_zero_of_dvd hrc) h4
      · omega

theorem om_top {x w : ℕ} {b : Bool} (h : om 300 2 x = some (w, b)) (hx : 0 < x) (hx2 : x ≤ 3003288) :
    Om x = w ∧ (Squarefree x ↔ b = true) := by
  rw [Om_eq]
  exact om_sound 300 2 x w b h le_rfl hx (fun p hp _ => hp.two_le) hx2

/-- Scan `[x, x + L)`: count `m` with `Ω m = r`, failing if one of them is squarefree. -/
def scan : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, a => some a
  | L + 1, x, r, a =>
    match om 300 2 x with
    | none => none
    | some (w, b) => bif Nat.beq w r then (bif b then none else scan L (x + 1) r (a + 1)) else scan L (x + 1) r a

theorem scan_sound : ∀ L x r a c, scan L x r a = some c → 0 < x → x + L ≤ 3003289 →
    (∀ m, x ≤ m → m < x + L → ¬ (Squarefree m ∧ Om m = r)) ∧
    a + ∑ m ∈ Finset.Ico x (x + L), (if Om m = r then 1 else 0) = c := by
  intro L
  induction L with
  | zero =>
    intro x r a c h _ _
    simp only [scan, Option.some.injEq] at h
    subst h
    refine ⟨fun m h1 h2 => absurd h2 (by omega), by simp⟩
  | succ L ih =>
    intro x r a c h hx hb
    simp only [scan] at h
    cases ho : om 300 2 x with
    | none => rw [ho] at h; simp at h
    | some v =>
      obtain ⟨w, b⟩ := v
      rw [ho] at h
      simp only at h
      obtain ⟨o1, o2⟩ := om_top ho hx (by omega)
      have hsplit : ∑ m ∈ Finset.Ico x (x + (L + 1)), (if Om m = r then 1 else 0) =
          (if Om x = r then 1 else 0) + ∑ m ∈ Finset.Ico (x + 1) (x + 1 + L), (if Om m = r then 1 else 0) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show x + 1 + L = x + (L + 1) by omega]
      rw [hsplit]
      by_cases hw : w = r
      · have e : Nat.beq w r = true := by rw [Nat.beq_eq]; exact hw
        rw [e, cond_true] at h
        cases b with
        | true => simp at h
        | false =>
          rw [cond_false] at h
          obtain ⟨i1, i2⟩ := ih (x + 1) r (a + 1) c h (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · intro m h1 h2
            rcases Nat.eq_or_lt_of_le h1 with e | e
            · subst e; intro hh; have := o2.mp hh.1; simp at this
            · exact i1 m (by omega) (by omega)
          · rw [if_pos (o1.trans hw)]; omega
      · rw [beq_f hw, cond_false] at h
        obtain ⟨i1, i2⟩ := ih (x + 1) r a c h (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · intro m h1 h2
          rcases Nat.eq_or_lt_of_le h1 with e | e
          · subst e; intro hh; exact hw (o1.symm.trans hh.2)
          · exact i1 m (by omega) (by omega)
        · rw [if_neg (fun hh => hw (o1.symm.trans hh))]; omega

/-- The preimage set of `k` under A076734 is the set of `m` in `(k', k]` with `Ω m = r`. -/
theorem key (k k' r : ℕ) (hkk : k' < k) (hks : Squarefree k) (hkr : Om k = r)
    (hk' : k' = 0 ∨ (Squarefree k' ∧ Om k' = r))
    (hgap : ∀ s, k' < s → s < k → ¬ (Squarefree s ∧ Om s = r)) :
    {m : ℕ | 0 < m ∧ A076734 m = k} = ↑((Finset.Ico (k' + 1) (k + 1)).filter (fun m => Om m = r)) := by
  ext m
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hm0, hA⟩
    unfold A076734 at hA
    set S := {s : ℕ | m ≤ s ∧ Squarefree s ∧ (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}
      with hS
    have hne : S.Nonempty := by
      by_contra hh
      rw [Set.not_nonempty_iff_eq_empty] at hh
      rw [hh, Nat.sInf_empty] at hA
      omega
    have hmem := Nat.sInf_mem hne
    rw [hA] at hmem
    obtain ⟨hmk, -, hom⟩ := hmem
    have hmr : Om m = r := by rw [← hkr]; exact hom.symm
    refine ⟨⟨?_, by omega⟩, hmr⟩
    rcases hk' with h0 | ⟨hs', ho'⟩
    · omega
    · by_contra hh
      have : k' ∈ S := ⟨by omega, hs', ho'.trans hmr.symm⟩
      have := Nat.sInf_le this
      omega
  · rintro ⟨⟨h1, h2⟩, hmr⟩
    refine ⟨by omega, ?_⟩
    unfold A076734
    set S := {s : ℕ | m ≤ s ∧ Squarefree s ∧ (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}
      with hS
    have hkS : k ∈ S := ⟨by omega, hks, hkr.trans hmr.symm⟩
    have hle := Nat.sInf_le hkS
    have hmem := Nat.sInf_mem ⟨k, hkS⟩
    obtain ⟨hms, hss, hos⟩ := hmem
    by_contra hne
    exact hgap _ (by omega) (by omega) ⟨hss, hos.trans hmr⟩

/-- Everything the kernel checks for one witness. -/
def WOk (k k' r n : ℕ) : Prop :=
  om 300 2 k = some (r, true) ∧ (k' = 0 ∨ om 300 2 k' = some (r, true)) ∧ k' < k ∧ k ≤ 3003288 ∧
    scan (k - k' - 1) (k' + 1) r 0 = some (n - 1) ∧ 1 ≤ n

instance (k k' r n : ℕ) : Decidable (WOk k k' r n) := by unfold WOk; infer_instance

theorem wit {k k' r n : ℕ} (h : WOk k k' r n) : 1 ≤ k ∧ A077618 k = n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by omega, ?_⟩
  obtain ⟨a1, a2⟩ := om_top h1 (by omega) h4
  have hk' : k' = 0 ∨ (Squarefree k' ∧ Om k' = r) := by
    rcases h2 with e | e
    · exact Or.inl e
    · rcases Nat.eq_zero_or_pos k' with e0 | e0
      · exact Or.inl e0
      obtain ⟨b1, b2⟩ := om_top e e0 (by omega)
      exact Or.inr ⟨b2.mpr rfl, b1⟩
  obtain ⟨s1, s2⟩ := scan_sound _ _ r 0 _ h5 (by omega) (by omega)
  have e : k' + 1 + (k - k' - 1) = k := by omega
  rw [e] at s1 s2
  unfold A077618
  rw [key k k' r h3 (a2.mpr rfl) a1 hk' (fun s hs1 hs2 => s1 s (by omega) hs2), Set.ncard_coe_finset,
    Finset.card_filter, Finset.sum_Ico_succ_top (by omega), if_pos a1]
  rw [zero_add] at s2
  rw [s2]
  omega


def c1 : WOk 1 0 0 1 := by decide +kernel
def c2 : WOk 6965 6963 3 2 := by decide +kernel
def c3 : WOk 14046 14043 3 3 := by decide +kernel
def c4 : WOk 606 602 3 4 := by decide +kernel
def c5 : WOk 58929 58922 3 5 := by decide +kernel
def c6 : WOk 54590 54582 4 6 := by decide +kernel
def c7 : WOk 208677 208662 4 7 := by decide +kernel
def c8 : WOk 644457 644442 4 8 := by decide +kernel
def c9 : WOk 40089 40066 4 9 := by decide +kernel
def c10 : WOk 204334 204315 4 10 := by decide +kernel
def c11 : WOk 7602 7566 4 11 := by decide +kernel
def c12 : WOk 207879 207830 4 12 := by decide +kernel
def c13 : WOk 1168986 1168937 5 13 := by decide +kernel
def c14 : WOk 167178 167118 5 14 := by decide +kernel
def c15 : WOk 858 798 4 15 := by decide +kernel
def c16 : WOk 798070 798006 5 16 := by decide +kernel
def c17 : WOk 358302 358215 5 17 := by decide +kernel
def c18 : WOk 121485 121394 5 18 := by decide +kernel
def c19 : WOk 5106 5010 4 19 := by decide +kernel
def c20 : WOk 709670 709566 5 20 := by decide +kernel
def c21 : WOk 22407 22310 4 21 := by decide +kernel
def c22 : WOk 385662 385530 5 22 := by decide +kernel
def c23 : WOk 3666 3542 4 23 := by decide +kernel
def c24 : WOk 144078 143934 5 24 := by decide +kernel
def c25 : WOk 449274 449130 5 25 := by decide +kernel
def c26 : WOk 163770 163618 5 26 := by decide +kernel
def c27 : WOk 73038 72870 5 27 := by decide +kernel
def c28 : WOk 88179 87990 5 28 := by decide +kernel
def c29 : WOk 629958 629790 5 29 := by decide +kernel
def c30 : WOk 111826 111606 5 30 := by decide +kernel
def c31 : WOk 47586 47355 5 31 := by decide +kernel
def c32 : WOk 128982 128730 5 32 := by decide +kernel
def c33 : WOk 122570 122322 5 33 := by decide +kernel
def c34 : WOk 9282 9030 5 34 := by decide +kernel
def c35 : WOk 22890 22610 5 35 := by decide +kernel
def c36 : WOk 20670 20370 5 36 := by decide +kernel
def c37 : WOk 25194 24882 5 37 := by decide +kernel
def c38 : WOk 15330 15015 5 38 := by decide +kernel
def c39 : WOk 36890 36582 5 39 := by decide +kernel
def c40 : WOk 140970 140658 5 40 := by decide +kernel
def c41 : WOk 600270 599830 6 41 := by decide +kernel
def c42 : WOk 1019590 1019130 6 42 := by decide +kernel
def c43 : WOk 86430 86086 5 43 := by decide +kernel
def c44 : WOk 79230 78870 5 44 := by decide +kernel
def c45 : WOk 6006 5610 5 45 := by decide +kernel
def c46 : WOk 529023 528666 5 46 := by decide +kernel
def c47 : WOk 1474590 1474070 6 47 := by decide +kernel
def c48 : WOk 2730 2310 5 48 := by decide +kernel
def c49 : WOk 359898 359310 6 49 := by decide +kernel
def c50 : WOk 607530 606970 6 50 := by decide +kernel
def c51 : WOk 4830 4290 5 51 := by decide +kernel
def c52 : WOk 1584570 1584030 6 52 := by decide +kernel
def c53 : WOk 1358610 1358070 6 53 := by decide +kernel
def c54 : WOk 1081290 1080690 6 54 := by decide +kernel
def c55 : WOk 1719354 1718790 6 55 := by decide +kernel
def c56 : WOk 949494 948822 6 56 := by decide +kernel
def c57 : WOk 459690 459030 6 57 := by decide +kernel
def c58 : WOk 505362 504735 6 58 := by decide +kernel
def c59 : WOk 96690 96222 5 59 := by decide +kernel
def c60 : WOk 11130 10626 5 60 := by decide +kernel
def c61 : WOk 848470 847770 6 61 := by decide +kernel
def c62 : WOk 1829982 1829310 6 62 := by decide +kernel
def c63 : WOk 583338 582582 6 63 := by decide +kernel
def c64 : WOk 18330 17710 5 64 := by decide +kernel
def c65 : WOk 1157442 1156610 6 65 := by decide +kernel
def c66 : WOk 713310 712470 6 66 := by decide +kernel
def c67 : WOk 323610 322770 6 67 := by decide +kernel
def c68 : WOk 1118910 1118130 6 68 := by decide +kernel
def c69 : WOk 743070 742170 6 69 := by decide +kernel
def c70 : WOk 286230 285285 6 70 := by decide +kernel
def c71 : WOk 3570 2730 5 71 := by decide +kernel
def c72 : WOk 5610 4830 5 72 := by decide +kernel
def c73 : WOk 278070 277134 6 73 := by decide +kernel
def c74 : WOk 374946 374010 6 74 := by decide +kernel
def c75 : WOk 840378 839454 6 75 := by decide +kernel
def c76 : WOk 790230 789222 6 76 := by decide +kernel
def c77 : WOk 7410 6630 5 77 := by decide +kernel
def c78 : WOk 818958 818090 6 78 := by decide +kernel
def c79 : WOk 8610 7854 5 79 := by decide +kernel
def c80 : WOk 257070 255990 6 80 := by decide +kernel
def c81 : WOk 807690 806610 6 81 := by decide +kernel
def c82 : WOk 1260210 1259258 6 82 := by decide +kernel
def c83 : WOk 952770 951762 6 83 := by decide +kernel
def c84 : WOk 449790 448630 6 84 := by decide +kernel
def c85 : WOk 873642 872610 6 85 := by decide +kernel
def c86 : WOk 225330 224070 6 86 := by decide +kernel
def c87 : WOk 708510 707370 6 87 := by decide +kernel
def c88 : WOk 1026410 1025430 6 88 := by decide +kernel
def c89 : WOk 711942 710790 6 89 := by decide +kernel
def c90 : WOk 264810 263670 6 90 := by decide +kernel
def c91 : WOk 188790 187530 6 91 := by decide +kernel
def c92 : WOk 632730 631470 6 92 := by decide +kernel
def c93 : WOk 669630 668382 6 93 := by decide +kernel
def c94 : WOk 335478 334110 6 94 := by decide +kernel
def c95 : WOk 258258 257070 6 95 := by decide +kernel
def c96 : WOk 187530 186186 6 96 := by decide +kernel
def c97 : WOk 154770 153510 6 97 := by decide +kernel
def c98 : WOk 214890 213486 6 98 := by decide +kernel
def c99 : WOk 305970 304590 6 99 := by decide +kernel
def c100 : WOk 422994 421590 6 100 := by decide +kernel

/-- The witnesses `(k, k', r, n)`. -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 0, 1), (6965, 6963, 3, 2), (14046, 14043, 3, 3), (606, 602, 3, 4), (58929, 58922, 3, 5), (54590, 54582, 4, 6), (208677, 208662, 4, 7), (644457, 644442, 4, 8), (40089, 40066, 4, 9), (204334, 204315, 4, 10), (7602, 7566, 4, 11), (207879, 207830, 4, 12), (1168986, 1168937, 5, 13), (167178, 167118, 5, 14), (858, 798, 4, 15), (798070, 798006, 5, 16), (358302, 358215, 5, 17), (121485, 121394, 5, 18), (5106, 5010, 4, 19), (709670, 709566, 5, 20), (22407, 22310, 4, 21), (385662, 385530, 5, 22), (3666, 3542, 4, 23), (144078, 143934, 5, 24), (449274, 449130, 5, 25), (163770, 163618, 5, 26), (73038, 72870, 5, 27), (88179, 87990, 5, 28), (629958, 629790, 5, 29), (111826, 111606, 5, 30), (47586, 47355, 5, 31), (128982, 128730, 5, 32), (122570, 122322, 5, 33), (9282, 9030, 5, 34), (22890, 22610, 5, 35), (20670, 20370, 5, 36), (25194, 24882, 5, 37), (15330, 15015, 5, 38), (36890, 36582, 5, 39), (140970, 140658, 5, 40), (600270, 599830, 6, 41), (1019590, 1019130, 6, 42), (86430, 86086, 5, 43), (79230, 78870, 5, 44), (6006, 5610, 5, 45), (529023, 528666, 5, 46), (1474590, 1474070, 6, 47), (2730, 2310, 5, 48), (359898, 359310, 6, 49), (607530, 606970, 6, 50), (4830, 4290, 5, 51), (1584570, 1584030, 6, 52), (1358610, 1358070, 6, 53), (1081290, 1080690, 6, 54), (1719354, 1718790, 6, 55), (949494, 948822, 6, 56), (459690, 459030, 6, 57), (505362, 504735, 6, 58), (96690, 96222, 5, 59), (11130, 10626, 5, 60), (848470, 847770, 6, 61), (1829982, 1829310, 6, 62), (583338, 582582, 6, 63), (18330, 17710, 5, 64), (1157442, 1156610, 6, 65), (713310, 712470, 6, 66), (323610, 322770, 6, 67), (1118910, 1118130, 6, 68), (743070, 742170, 6, 69), (286230, 285285, 6, 70), (3570, 2730, 5, 71), (5610, 4830, 5, 72), (278070, 277134, 6, 73), (374946, 374010, 6, 74), (840378, 839454, 6, 75), (790230, 789222, 6, 76), (7410, 6630, 5, 77), (818958, 818090, 6, 78), (8610, 7854, 5, 79), (257070, 255990, 6, 80), (807690, 806610, 6, 81), (1260210, 1259258, 6, 82), (952770, 951762, 6, 83), (449790, 448630, 6, 84), (873642, 872610, 6, 85), (225330, 224070, 6, 86), (708510, 707370, 6, 87), (1026410, 1025430, 6, 88), (711942, 710790, 6, 89), (264810, 263670, 6, 90), (188790, 187530, 6, 91), (632730, 631470, 6, 92), (669630, 668382, 6, 93), (335478, 334110, 6, 94), (258258, 257070, 6, 95), (187530, 186186, 6, 96), (154770, 153510, 6, 97), (214890, 213486, 6, 98), (305970, 304590, 6, 99), (422994, 421590, 6, 100)]

theorem W_ok : W.Forall (fun e => WOk e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  simp only [W, List.forall_cons, List.Forall]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100⟩

theorem W_cov : ∀ n, n ≤ 100 → 1 ≤ n → ∃ e ∈ W, e.2.2.2 = n := by decide +kernel

end OMA.A291056Scan

theorem OMA.solution : OMA.R_oeis_a291056_R1.H1 := by
  intro n h1 h2
  obtain ⟨e, he, rfl⟩ := OMA.A291056Scan.W_cov n h1 h2
  have h := List.forall_iff_forall_mem.mp OMA.A291056Scan.W_ok e he
  exact ⟨e.1, (OMA.A291056Scan.wit h).1, (OMA.A291056Scan.wit h).2⟩
