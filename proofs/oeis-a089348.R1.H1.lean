import OMAReductions.R_oeis_a089348_R1
import Mathlib

namespace OeisA089348R1H1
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


private def maskB : ℕ := 814019404090299360521723576932514900122839629271501330220797719691921311378058252327988983631531253292068694907589221466870519271309595504450453318385739770464487715191728914404079457073015729588213785945231507086636710338760614810888364
private def primB : ℕ := 587711349675320102989400444802724115225082390560315736634930041277275195793926797047357491327110462658195324486047607003645301092965092456412595768353430843365413065818682917883304285583082671336687009563216918389800112386407484406460630913698814543629186115898642231481641279546576957597435648091657212688633258316137955056230

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 787 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma maskB_ok : (List.range 788).all (fun n => Nat.testBit maskB n == isPrimeS1 n) = true := by
  decide +kernel

private lemma primB_ok : (List.range 788).all (fun p => !isPrimeS1 p || decide (primB % p = 0)) = true := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 787) : p ∣ primB := by
  have h := List.all_eq_true.mp primB_ok p (List.mem_range.mpr (by omega))
  have hps : isPrimeS1 p = true := (isPrimeS1_iff p (by omega)).mpr hp
  simp only [hps, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma isPrime_small_prime (n : ℕ) (hn : n ≤ 635208) (h : isPrime_small n = true) : n.Prime := by
  by_cases hle : n ≤ 787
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
    have hmlt : m < 797 := by nlinarith
    have hmle : m ≤ 787 := by
      have hne788 : m ≠ 788 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne789 : m ≠ 789 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne790 : m ≠ 790 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne791 : m ≠ 791 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne792 : m ≠ 792 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne793 : m ≠ 793 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne794 : m ≠ 794 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne795 : m ≠ 795 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne796 : m ≠ 796 := fun h => absurd (h ▸ hm) (by norm_num)
      omega
    have hmprim : m ∣ primB := primB_dvd_of_prime m hm hmle
    have hd1 : m ∣ 1 := by rw [← h]; exact Nat.dvd_gcd hmdvd hmprim
    exact hm.not_dvd_one hd1


private def okOne (n k : ℕ) : Bool :=
  if n ≤ 2 || 3000 < n then true
  else
    let p := 10 * k * n + 1
    decide (0 < k) && decide (k < n) && decide (p ≤ 635208) && isPrime_small p

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 32) && checkWord (base + 1) (w >>> 5) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 32, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 5) h.2 i (by omega) (by omega)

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

private def cw0 : List ℕ := [73205095236404801422773018180339930288536566284637743731752848486719084303695412313271571611648, 271771222607187878030344316205362213957609928311777663147544225730498179709814965163337300673601, 135849995038648845729176636325914954703573071093356416413464807697687922926750898363613777560614, 70988812278397695226131601302358757273892949545504178742486669854386651434097757737894575900708, 69039356781123950379927523787940871052488543231889076842443188921998781111541084148301336448291, 202475523674261605531258534936326395506386324672245632576347734203512254474295615096430920926275, 139824315895553718832966840981416032827158539162999582831094988468616304716756921954936974021666, 202467254125143629752364835096919802333170792962602010262966548432975207067108569833329416866145, 336047854005597455986730161480559183892199306951272741433038742115702636252547631400101448063075, 140345872811300532011743351417237425553800164162984898865723204586938053363077489215884818943108, 406953021848012462614663319853668040955198113369216374182895837854306796863211387940906163569732, 225742738025476721683807973965090748433322524719688782349084058105892293656284500527861927617666, 79334727828178935523554518686595974488037819200146023261530240598003536057602535941690481543201, 69192198698330979626350062746474861230406249129261091099961916957679151103803925950658581307462, 141977401303024620625624241656961277431833369824411696058159612236127000617772256106374702897186, 337993477749537076878264444948794520140522337130756426974478406091295191290613520254332231000289]
private def cw1 : List ℕ := [202483487810509945330685663870168866759633512830966072812840175196437406619681505943824544860452, 139826291273224631018033667748527892644717413443060782931183498311354230641052957677380383613989, 205015832865970024309477746734351886350761759784185926255644916502278776303693185456126233184354, 68972268249794452106469338412965976625478478377503581647084432146486859179600991744624900017793, 135654757935949438431526739481285462224055899287969574279276098954804858515029053332274285806658, 73077016593627378737251186889038468395904840854640810671216492464209150574854313805419069442081, 204622631281683478537319082594189206188838290950530289612951543961278311608457314101474349910081, 206584424544590377442459398532512255728763781249026750766441536929607426423670963836859200898086, 77250905428526065192143915452423120560329419492873595181347713283980448475838419462543130004673, 77381017115649229759146177931741908118662027033975216242414950651866241283323222146690162200737, 346400076564195914027408847513720277850662250966234090128847745861005985207588692733080514200611, 70988877696255053076034014214261304874857662082127374583558789844630689864721021731092355585062, 269216845201757753496129779422898000796345390502925932323953170147376815240010449634817425510497, 202730278496758810473932962486016144544083146643197174187247779533415433864123376259759933039715, 690704033014573237390125883011576361414022542812179405340344190257300379282282644485336228468771, 473832969121751865142374654450424313657088040759733929818064932776407070204696111176755934495905]
private def cw2 : List ℕ := [135721789092735272058275674650952210761180093944643564425334831251809164783517635049107873765474, 71382198812645333798144783580436883039557903605616779904440826668870980784828069394928441133153, 68978245890276355307959992739414185941605075354374262392746204944981644479865518137407586799684, 135656673930178535435925703270423699327590459594794657478446790984255466403738225436551539788902, 73209256901598163539376643715554024360942957418531665349125960212470232903073049479162123818081, 206704308847092413019935486338028947817862183652627341135482615761011452671264775014945692720204, 540521580553742963603959059954893720070539395649217037080081059522429892275412383251574194415691, 217329524371153465411608353625196366635189937980039294910308168541006201184789058764791609429026, 211273418336447930257354090547282201355847880670235421671685437525141858171790261962765984040033, 202795272924785266417937573748556979035867520731337251108486163485233536259608778181422664975395, 137868767376662798525182079900325541775364362707050711552423731831684412347291372012121707645985, 73211148833385530999684674389985879043494262680268735652142071474406945750013263881926551307331, 206584042413842976345235726670235339361806109146373111960763224770064554702597378995123320620323, 273324727061322795717327599978494149660667469420535694408118794366045874112822025129703378094498, 5957253465076657541602153958889888595123733245367729951620896440941956308245029161027]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 1024 cw1 = true := by decide +kernel
private lemma cwl2 : checkWords 2048 cw2 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 3008) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 1024
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · by_cases h1 : n < 2048
    · exact checkWords_spec 1024 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)
    · exact checkWords_spec 2048 cw2 cwl2 n (by omega) (by simp only [cw2, List.length_cons, List.length_nil]; omega)

end OeisA089348R1H1

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := OeisA089348R1H1.exists_ok n (by omega)
  unfold OeisA089348R1H1.okOne at hk
  have hcond : (n ≤ 2 || 3000 < n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond] at hk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨⟨⟨hkpos, hkn⟩, hple⟩, hpr⟩
  have hprime : (10 * k * n + 1).Prime := OeisA089348R1H1.isPrime_small_prime _ hple hpr
  have ha_le : OMA.S_oeis_a089348.a n ≤ 10 * k * n + 1 := Nat.sInf_le ⟨hprime, k, hkpos, rfl⟩
  have hlt : 10 * k * n + 1 < 10 * n ^ 2 + 1 := by nlinarith
  omega
