import OMAReductions.R_oeis_a396570_R1
import Mathlib

namespace OeisA396570R1H1
private def maskB : ℕ := 2511648656858007873708
private def primB : ℕ := 557940830126698960967415390

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 71 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 72).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 72).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 71) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 5328) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 71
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
      have hmle : n.minFac ≤ 71 := by
        by_contra hgt
        have hnext : 73 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (72 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 72) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 72 + (n.minFac - 72) = n.minFac by omega] at hk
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
        have hql : q < 72 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def isUtpFast (p : ℕ) : Bool :=
  isPrime_small p && isPrime_small (p - 2)

private lemma isUtpFast_iff (p : ℕ) (hp : p ≤ 5000) :
    isUtpFast p = true ↔ OMA.S_oeis_a396570.IsUpperTwinPrime p := by
  simp only [isUtpFast, Bool.and_eq_true, OMA.S_oeis_a396570.IsUpperTwinPrime,
    isPrime_small_iff p (by omega), isPrime_small_iff (p - 2) (by omega)]

private def isExc (n : ℕ) : Bool :=
  n == 2 || n == 8 || n == 14 || n == 98 || n == 398 || n == 404 || n == 518 || n == 698 || n == 788 || n == 908 || n == 1118 || n == 1148 || n == 1268 || n == 1358 || n == 3248 || n == 4208

private def okOne (k v : ℕ) : Bool :=
  let n := 6 * k + 2
  if 834 ≤ k || isExc n then true
  else
    decide (2 * v < n) && isUtpFast v && isUtpFast (n - v)

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 4096) && checkWord (base + 1) (w >>> 12) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 4096, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 12) h.2 i (by omega) (by omega)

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

private def cw0 : List ℕ := [11755660062696356456678474739063597549951677440299207384037112557767858025891823614293616160843326368088525945439380590929302597808857531576475825842677474372417852812858821681731041117936246545040340160435653932740989555516112896, 39053237096279510587556567626574896890751447930316765438239836813386811456206979442115801886412619624015110286496253271608316965815468083621478719562864392305865029401794640821829162234083606140359185647940736211868272810006851657, 10087536606535281677438606942566208507232779915459930909002022205467706910031534318638908324094061191757657176317267244051763039131066657458459553569290732743484957465591583302034594380163989020784167343533706804208069015474285, 16302387511229046453745291380812932014264363472978677181781415007291448949019508334891864766677983269886802767284204191045717937826282479827925537737790100348356787354826312837347623647353071064508964458642161070185023933161435197, 16301277063690063134595494273623706798414838972416326366297449441379996175776640307571208496974897652533207989402603330879796832509670990587266368624727205388480548590059044501910558674029827576655119483671979835330883895764963437, 11763988418742262009429544607756713192234775995639883311493411377890205879143147999737688083276249200511717809983429974890761075759969390233047662732194971385603924937087462539268834217180307250148454273724320038138988280785973291, 216429451545131468305453813612161022249916616177793064147902455418584025556320032345646326339005830607417463370100538263395334798742505162991493317553610868587422916941074532005003083879075931507561914936432293752546072974258778305, 314223794525721485212081264656690056006090279959375685318233515684532183379507652060719633590099383396467257506171086828235546302637917822337826464929893083942769773253003556310230640068066187192818077813414305380666501017691516959, 23127754664969661558200413448408297593073166832286411766484867769294770137228510910588897869747728832456981561962935288117384254430024886177232626757343017384724642527415107793239362781725522204097161884612443055824253073477783625, 4928076760275011437191470738487850111149583263992419974682281144658621871655095510432960051948027737903702889299073517726982410304434040744683244729782056124376467909234651397696038153894709109706543390016051301628689081962893511, 23138856677155578084466039847907406312091514585407670451943850284396174229486697882585635833633701133774218183365431373919456791707255818286814543392596564085561001655554085889128209808744887233710872794489320909216137229990400019, 68681639850377286938852673697962983848655683777424516285836129912993605280456169877742279230483039968890271134000591878211687161351401867690778116580783400692814136027326210741416948023319034010253447571093658614234777213045100551, 7202825154089295636582177624083609367999585807906146895333603990507813649892887790704027743803267174096244759497783093097375135836538633869633404748577105131341287005289951780510052424209262128619503551652477010658755198138978365, 127037]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 896) : ∃ v, okOne n v = true := by
  exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)


private def uMask : ℕ := 9632787213399341522881731610765251018391118150567688647212900743820364981495258444972721567306808158260943590639304613398896672980014933809072157344519963254751172516808608721696129326875623514341434410797323710814145582306601321802671066955868064213048908371901985083791980425668019874926077680618051925064718525240422134256991562103310233088565691780089308868109465298681568321098328828337946682913945072005615672564553181334243106847149467062841866040071824933210314700381832448975571628053471371465376971068858396652767571288580693306100375059411761597633733558375331803894571772753333586127040607714468746412323456366993597044535614622981023599636938453717890743155306733941874681007951775952521017814426240775502783303833257839979761810558875419417050103537878669881073092452794318677877080030571096223748214303653651966080684685576553641709298563034715436306409196061762930857153510605818625940590840791189903952857409181424660440483860534735574041488701525937794244625087492951160966580029006686041645002774386588004388362333069334756002664541638514555362498662591334911706969114323333813987839777914371114373895240075318154692586278760090701831905067377658108355906755936061019940348976970301319402199215720473435173317211814973756350564671648

private lemma uMask_ok : (List.range 4209).all (fun p =>
    decide (Nat.testBit uMask p = isUtpFast p)) = true := by decide +kernel

private def excList : List ℕ := [2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208]

private lemma exc_no_sum : excList.all (fun n =>
    (List.range (n + 1)).all (fun a =>
      !(decide (a ≠ n - a) && Nat.testBit uMask a && Nat.testBit uMask (n - a)))) = true := by
  decide +kernel

private lemma not_sum_of_exc (n : ℕ) (hmem : n ∈ excList) :
    ¬ ∃ a b : ℕ, OMA.S_oeis_a396570.IsUpperTwinPrime a ∧ OMA.S_oeis_a396570.IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  rintro ⟨a, b, ha, hb, hne, heq⟩
  have hnle : n ≤ 4208 := by
    have := List.all_eq_true.mp (by decide +kernel : excList.all (fun m => decide (m ≤ 4208)) = true) n hmem
    exact of_decide_eq_true this
  have h1 := List.all_eq_true.mp exc_no_sum n hmem
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr (by omega))
  have hma : Nat.testBit uMask a = isUtpFast a :=
    of_decide_eq_true (List.all_eq_true.mp uMask_ok a (List.mem_range.mpr (by omega)))
  have hmb : Nat.testBit uMask (n - a) = isUtpFast (n - a) :=
    of_decide_eq_true (List.all_eq_true.mp uMask_ok (n - a) (List.mem_range.mpr (by omega)))
  have hua : isUtpFast a = true := (isUtpFast_iff a (by omega)).mpr ha
  have hub : isUtpFast (n - a) = true := by
    rw [show n - a = b by omega]; exact (isUtpFast_iff b (by omega)).mpr hb
  have hne' : a ≠ n - a := by omega
  simp [hne', hma, hmb, hua, hub] at h2

end OeisA396570R1H1

theorem OMA.solution : OMA.R_oeis_a396570_R1.H1 := by
  intro n hle hmod
  constructor
  · intro hns
    by_cases he : OeisA396570R1H1.isExc n = true
    · simp only [OeisA396570R1H1.isExc, Bool.or_eq_true, beq_iff_eq, or_assoc] at he
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he
    · exfalso; apply hns
      set k := n / 6
      have hnk : 6 * k + 2 = n := by omega
      obtain ⟨v, hv⟩ := OeisA396570R1H1.exists_ok k (by omega)
      unfold OeisA396570R1H1.okOne at hv
      dsimp only at hv
      rw [hnk] at hv
      have hef : OeisA396570R1H1.isExc n = false := Bool.eq_false_iff.mpr he
      have hk8 : decide (834 ≤ k) = false := decide_eq_false (by omega)
      simp only [hef, hk8, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨h2v, hva⟩, hvb⟩
      exact ⟨v, n - v,
        (OeisA396570R1H1.isUtpFast_iff v (by omega)).mp hva,
        (OeisA396570R1H1.isUtpFast_iff (n - v) (by omega)).mp hvb, by omega, by omega⟩
  · intro hmem
    have hl : n ∈ OeisA396570R1H1.excList := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      simp only [OeisA396570R1H1.excList, List.mem_cons, List.not_mem_nil, or_false]; exact hmem
    exact OeisA396570R1H1.not_sum_of_exc n hl
