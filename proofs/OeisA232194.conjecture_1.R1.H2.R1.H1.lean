import OMAReductions.R_OeisA232194_conjecture_1_R1_H2_R1
import Mathlib

namespace OeisA232194R1H2R1H1
private def maskS1 : ℕ := 585619824295159980
private def primS1 : ℕ := 1922760350154212639070

private def isPrimeS1 (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskS1 n else (Nat.gcd n primS1 == 1)

private lemma isPrimeS1_le : (List.range 60).all (fun n => isPrimeS1 n == decide n.Prime) = true := by
  decide +kernel

private lemma primS1_eq : primS1 = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primS1_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primS1 := by
  rw [primS1_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrimeS1_iff (n : ℕ) (hn : n ≤ 3720) : isPrimeS1 n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrimeS1_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrimeS1, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primS1 := primS1_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primS1 := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primS1_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def maskB : ℕ := 17833094291170076534140756706216852495681478748425217651329484235112450204894100683861409335443215398592112117812626686746455971798879247489818186296940988170123900394685588438022489570081450943595713196872159117710480584591126523204197803331003105952534895196345216063267687535863912002137030296616266587719973945003746160806345105035387639724191897734592697139706592182942162374249588205862162511524673213987000276987927537483076714589006371121408172
private def primB : ℕ := 100011775713705647342085876224360975961797385167350897112376838062839491706403647724797055114806863470526629265119013875729405872094348125336381177862315327337756031471587052331292418383036726372482033490351693487501409230172344128596112472095563271632363268545398961225854310999688208619313591547489806687667965084046501989049434026219938309572724551027466561881176834038780124568086124532342939117388224911695272555071630768591659766497862348377588582570253697963217670223561610427535259257647559986077636129283752115320063847932948216884266137873300503611682909412640192452523004992140524801473407384694287272469624328179700053211530

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 1499 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma maskB_ok : (List.range 1500).all (fun n => Nat.testBit maskB n == isPrimeS1 n) = true := by
  decide +kernel

private lemma primB_ok : (List.range 1500).all (fun p => !isPrimeS1 p || decide (primB % p = 0)) = true := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 1499) : p ∣ primB := by
  have h := List.all_eq_true.mp primB_ok p (List.mem_range.mpr (by omega))
  have hps : isPrimeS1 p = true := (isPrimeS1_iff p (by omega)).mpr hp
  simp only [hps, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma isPrime_small_prime (n : ℕ) (hn : n ≤ 2283120) (h : isPrime_small n = true) : n.Prime := by
  by_cases hle : n ≤ 1499
  · simp only [isPrime_small, hle, ↓reduceIte] at h
    have hm := List.all_eq_true.mp maskB_ok n (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hm
    rw [h] at hm
    exact (isPrimeS1_iff n (by omega)).mp hm.symm
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq] at h
    by_contra hnp
    set m := n.minFac
    have hm : m.Prime := Nat.minFac_prime (by omega)
    have hmdvd : m ∣ n := Nat.minFac_dvd n
    have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : m < 1511 := by nlinarith
    have hmle : m ≤ 1499 := by
      have hne1500 : m ≠ 1500 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1501 : m ≠ 1501 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1502 : m ≠ 1502 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1503 : m ≠ 1503 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1504 : m ≠ 1504 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1505 : m ≠ 1505 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1506 : m ≠ 1506 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1507 : m ≠ 1507 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1508 : m ≠ 1508 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1509 : m ≠ 1509 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1510 : m ≠ 1510 := fun h => absurd (h ▸ hm) (by norm_num)
      omega
    have hmprim : m ∣ primB := primB_dvd_of_prime m hm hmle
    have hd1 : m ∣ 1 := by rw [← h]; exact Nat.dvd_gcd hmdvd hmprim
    exact hm.not_dvd_one hd1


private def okOne (d x : ℕ) : Bool :=
  if 1380 ≤ d then true
  else
    let n := 121 + d
    let y := n - x
    decide (1 ≤ x) && decide (x < n) &&
    decide (n * x + y ≤ 2283120) && decide (n * y - x ≤ 2283120) &&
    isPrime_small (n * x + y) && isPrime_small (n * y - x)

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 256) && checkWord (base + 1) (w >>> 8) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 256, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 8) h.2 i (by omega) (by omega)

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

private def cw0 : List ℕ := [158152904581167653517609870153475827686786332715753764345304221184170109632346409049162140536872635597035947351315976088953401110176542785167995409536257, 262693611084232482849026150651481270267392233360605589084055997507498455895618011973059708151113928658752781763520785994277496714436209000234442935043857, 578981794193378639766156616204324877559841393903472527863923724655248733849606778090505185524179390139441201304931856102053101904987512831563048264278300, 2671941056103994114768193508857648425756476926750157682162187970307987477290913490836267572083591314073802308167883528656657740632891029739003785154659593, 1525824397277687978750214416079179571888484497113469538788327326218598614596491249945679642426941229666794967215989254648322543228083007854733712739601670, 263734140092211090095332006864081411905796614765551090610135563104772084276431931081835660377272139820101634517449918433428640784280294867053803811047170, 1417406169876738734781347134131554291742301548784374488271117769615548986782614068581445997458999457439516443277150532211222888033521750521300966703171841, 473210348493617878739935336973431410407982615054117262030385066545671371156176142061599468900214013901598885923870502037551763337656323850633821708292355, 995546344362794406717679247050945013087480040919579595533254084365875279196523456107437399477798217887480090847360185168920367319839337678592926500004101, 158173682938711760792609596071342405902266817113763089585680797089102439724116509800762380649600217755355475770016344452938192672649242154929590399217433, 1206454757563334076630214770398049792511668639297067789190078133308658824604622580602618582965384416331207599181689598161589301893709126846562309796725022, 5082160385076250909615846171966940197658365534088857565386402035427461419959155022075294857412582425014420623223357767945587844298407071907016509731451656, 471589626494541659818265600444208110087165209727932497894354471652622949791867261809964604175727327156536854654977719680656629593741127341733475420612870, 5185256134560433198086069118216090994297178879041693822089535325493170786924984530894627018311774986561475584854802886092971361378010016521350825587903249, 3824388723447141262014298798487033054382530382784618887404747260505343467470864932422191048797768938170733575643614970934331879071021070564552719747728654, 56920727208056070661008914611139773955809782335743622287247517178696404432833748682345143323740968702496305816564001204630494520733311219615899360741639]
private def cw1 : List ℕ := [2777087549937560754013441012926918965305092181426359532925167799802867711891036273261314242684811052987894318000871644866103962563153048899239750822725397, 56673050655011523099611234632767463049062951769713236477404365500377210016035924770389416981994986191524644423240963512301611440642338578849115497106749, 998386564264548072446191707913104214484558250505123860834673971048554013509063577335123034923924617059031760358286740453428744418108433339550390202505988, 890582053919942100827926929771812084169131371323404424390440439693275647132291397510845277611583681808201322673842869275239910361556990174577343443770629, 265364461420918415461548598823773784945060735099642879499593800352972443710332375088030081805476294028000791196517430516624340976758851682667647584791828, 21529104930445609330613351847141329390760401617078746874395435230495418828066638147331]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 1024 cw1 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 1408) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 1024
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · exact checkWords_spec 1024 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)

end OeisA232194R1H2R1H1

theorem OMA.solution : OMA.R_OeisA232194_conjecture_1_R1_H2_R1.H1 := by
  intro n h1 h2
  obtain ⟨x, hx⟩ := OeisA232194R1H2R1H1.exists_ok (n - 121) (by omega)
  unfold OeisA232194R1H2R1H1.okOne at hx
  have hcond : ¬ (1380 ≤ n - 121) := by omega
  simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨hx1, hxn⟩, hs1⟩, hs2⟩, hp1⟩, hp2⟩
  have hn : 121 + (n - 121) = n := by omega
  simp only [hn] at hxn hs1 hs2 hp1 hp2
  unfold OeisA232194.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Ico.mpr ⟨hx1, hxn⟩, ?_⟩
  dsimp only
  rw [if_pos ⟨OeisA232194R1H2R1H1.isPrime_small_prime _ hs1 hp1,
              OeisA232194R1H2R1H1.isPrime_small_prime _ hs2 hp2⟩]
  omega
