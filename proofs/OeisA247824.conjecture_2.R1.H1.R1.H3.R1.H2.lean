import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1
import Mathlib
/-!
# The lower band of prime-rank queries

The packed table contains the odd primes below 30000. A second, much
smaller sieve certifies that no possible least prime factor is skipped.
Each segment intersects the complements of periodic masks, one mask per
table entry. Its bits give the prime indicator on an interval of odds.

We count bits in residue classes modulo 24 by reducing the resulting
integers modulo 2^24 - 1. Prefix counts answer all the rank queries
inside the segment using the same sieve. Each checked segment supplies
the initial rank for the next one. A second sieve produces the query
primes, from which we branch only on nonempty masks. Prefix counts use
a binary tree down to 512-bit leaves.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H4.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/255018
-- Periodic mask and modular popcount lemmas by @tushargupta-hy,
-- via @Chengrui2022. We use a packed divisor table and evaluate a
-- batch of rank queries per segment.

namespace OMA.LowerBand
open Finset

private structure Holds (p : Prop) : Type where
  ok : p

private def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
private theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
private theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
private def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
private theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
private theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
private def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (periodic g W) r)) r
private theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    testBit_periodic hg]
  simp
  rw [add_comm r i]
private theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
private def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
private theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb]; omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
private theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩

private def pp : Nat := 0x7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b000700050003
private def pAt (j : Nat) : Nat := Nat.land (Nat.shiftRight pp (Nat.mul 16 j)) 65535

private def valid : Nat → Nat → Bool
  | 0, j => cond (Nat.blt j 3244)
      (Nat.ble 3 (pAt j) && Nat.blt (pAt j) 30000 && Nat.beq (Nat.mod (pAt j) 2) 1) true
  | d+1, j => valid d j && valid d (j + 2^d)

private theorem valid_sound (d : Nat) : ∀ j k, valid d j = true →
    j ≤ k → k < j+2^d → k < 3244 →
    3 ≤ pAt k ∧ pAt k < 30000 ∧ pAt k % 2 = 1 := by
  induction d with
  | zero =>
    intro j k h h1 h2 hk
    have e : k = j := by simp at h2; omega
    subst j
    rw [valid, Nat.blt_eq.mpr hk, cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨Nat.ble_eq.mp h.1.1, Nat.blt_eq.mp h.1.2, Nat.beq_eq.mp h.2⟩
  | succ d ih =>
    intro j k h h1 h2 hk
    rw [valid, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    by_cases h3 : k < j + 2 ^ d
    · exact ih j k h.1 h1 h3 hk
    · exact ih (j+2^d) k h.2 (by omega) (by omega) hk

set_option maxHeartbeats 0 in
private def valid_check : Holds (valid 12 0 = true) := ⟨by decide +kernel⟩

private theorem pAt_valid (k : ℕ) (hk : k < 3244) :
    3 ≤ pAt k ∧ pAt k < 30000 ∧ pAt k % 2 = 1 :=
  valid_sound 12 0 k valid_check.ok (by omega) (by omega) hk

private def table : Nat → Nat → Nat
  | 0, j => cond (Nat.blt j 3244) (Nat.shiftLeft 1 (pAt j)) 0
  | d+1, j => Nat.lor (table d j) (table d (j + 2^d))

private theorem table_sound (d : Nat) : ∀ j p, (table d j).testBit p = true →
    ∃ k, k < j+2^d ∧ k < 3244 ∧ pAt k = p := by
  induction d with
  | zero =>
    intro j p h
    rw [table] at h
    cases hj : Nat.blt j 3244 with
    | false => simp [hj] at h
    | true =>
      have e : Nat.shiftLeft 1 (pAt j) = 2 ^ pAt j := by
        show 1 <<< pAt j = _
        rw [Nat.shiftLeft_eq, one_mul]
      rw [hj, cond_true, e, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨j, by simp, Nat.blt_eq.mp hj, h⟩
  | succ d ih =>
    intro j p h
    rw [table] at h
    change (table d j ||| table d (j+2^d)).testBit p = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with hl | hr
    · obtain ⟨k,hk,hk',e⟩ := ih j _ hl
      exact ⟨k,by omega,hk',e⟩
    · obtain ⟨k,hk,hk',e⟩ := ih (j+2^d) _ hr
      exact ⟨k,by omega,hk',e⟩

private def composite : Nat → Nat
  | 0 => 7
  | d+1 => Nat.lor (composite d) (Nat.shiftLeft
      (periodic (d+2) (Nat.log2 (30000 / (d+2)) + 1)) (2*(d+2)))

private theorem composite_sound (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ d, (composite d).testBit p = false := by
  intro d
  induction d with
  | zero =>
    change ((2^3-1 : ℕ)).testBit p = false
    rw [Nat.testBit_two_pow_sub_one]
    simp [show ¬ p < 3 by omega]
  | succ d ih =>
    rw [composite]
    change (composite d ||| (periodic (d+2) (Nat.log2 (30000 / (d+2)) + 1) <<< (2*(d+2)))).testBit p = false
    rw [Nat.testBit_or, ih, Bool.false_or, Nat.testBit_shiftLeft, testBit_periodic (by omega)]
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h, -, hd⟩
    have he : d+2 ∣ p := by
      have := dvd_add (Nat.dvd_of_mod_eq_zero hd) (show d+2 ∣ 2*(d+2) from dvd_mul_left _ _)
      rwa [Nat.sub_add_cancel h] at this
    rcases hp.eq_one_or_self_of_dvd _ he with h' | h' <;> omega

private def bound (d : Nat) : Nat :=
  if d = 9 then 3650 else if d = 10 then 8100 else if d = 11 then 17500 else 30000

private def Cover (d : Nat) : Prop :=
  ((table d 0 ||| composite 211) &&& (2^bound d-1)) = 2^bound d-1

private instance (d : Nat) : Decidable (Cover d) := by unfold Cover; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def coverage : Holds (Cover 9 ∧ Cover 10 ∧ Cover 11 ∧ Cover 12) :=
  ⟨by decide +kernel⟩

private theorem pAt_prime (d : ℕ) (hd : 9 ≤ d) (hd' : d ≤ 12)
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hb : p < bound d) :
    ∃ k, k < 2^d ∧ k < 3244 ∧ pAt k = p := by
  obtain ⟨h1,h2,h3,h4⟩ := coverage.ok
  have hcov : Cover d := by
    rcases (show d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 by omega) with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  unfold Cover at hcov
  have h := congrArg (fun n : Nat => n.testBit p) hcov
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hb, Bool.and_true, composite_sound p hp hp3, Bool.or_false] at h
  simpa only [zero_add] using table_sound d 0 p h

private def comp (A S p : Nat) : Nat :=
  let h := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
  Nat.shiftRight (periodic p h) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p)

private theorem comp_spec {A S p i : ℕ} (hp : p % 2 = 1) (hi : i < S) :
    (comp A S p).testBit i = false ↔ ¬p ∣ 2 * (A+i) + 1 := by
  have hp1 : 0 < p := by omega
  let h := Nat.log2 ((S+p)/p) + 1
  have hlen : S + p ≤ p * 2^h :=
    (Nat.lt_mul_div_succ (S+p) hp1).le.trans (Nat.mul_le_mul_left _ Nat.lt_log2_self)
  have hr : (A + (p+1)/2) % p < p := Nat.mod_lt _ hp1
  change (periodic p h >>> ((A+(p+1)/2)%p)).testBit i = false ↔ _
  rw [Nat.testBit_shiftRight, testBit_periodic hp1, decide_eq_false_iff_not,
    dvd_odd_iff hp, Nat.dvd_iff_mod_eq_zero, add_comm i]
  have : (A + (p + 1) / 2) % p + i < p * 2^h := by omega
  simp [this]

private def mask (A S : Nat) : Nat → Nat → Nat
  | 0, j => cond (Nat.blt j 3244) (comp A S (pAt j)) 0
  | d+1, j =>
    cond (Nat.blt j 3244)
      (Nat.lor (mask A S d j) (mask A S d (Nat.add j (Nat.shiftLeft 1 d)))) 0

private theorem mask_spec {A S i : ℕ} (hi : i < S) (d : Nat) : ∀ j,
    ((mask A S d j).testBit i = false ↔
     ∀ k, j ≤ k → k < j+2^d → k < 3244 → ¬pAt k ∣ 2*(A+i)+1) := by
  induction d with
  | zero =>
    intro j
    by_cases h : j < 3244
    · rw [mask, Nat.blt_eq.mpr h, cond_true, comp_spec (pAt_valid j h).2.2 hi]
      simp only [pow_zero]
      constructor
      · intro hn k l r _
        have : k = j := by omega
        rwa [this]
      · exact fun hn => hn j le_rfl (by omega) h
    · have hj : Nat.blt j 3244 = false := Bool.eq_false_iff.mpr (fun hh => h (Nat.blt_eq.mp hh))
      rw [mask, hj, cond_false, Nat.zero_testBit]
      exact iff_of_true rfl (by intros; omega)
  | succ d ih =>
    intro j
    rw [mask]
    cases h : Nat.blt j 3244 with
    | false =>
      have hj' : ¬ j < 3244 := fun hj0 => by rw [Nat.blt_eq.mpr hj0] at h; contradiction
      rw [cond_false, Nat.zero_testBit]
      exact iff_of_true rfl (by intros; omega)
    | true =>
      have hj' := Nat.blt_eq.mp h
      have hm : Nat.shiftLeft 1 d = 2^d := by
        show 1 <<< d = _
        rw [Nat.shiftLeft_eq, one_mul]
      rw [cond_true, hm]
      change (mask A S d j ||| mask A S d (j+2^d)).testBit i = false ↔ _
      rw [Nat.testBit_or, Bool.or_eq_false_iff, ih, ih, pow_succ]
      · constructor
        · intro hh k l r hk
          by_cases hk' : k < j + 2^d
          · exact hh.1 k l hk' hk
          · exact hh.2 k (by omega) (by omega) hk
        · exact fun hh => ⟨fun k l r hk => hh k l (by omega) hk, fun k l r hk => hh k (by omega) (by omega) hk⟩


private def tab (A S d : Nat) : Nat :=
  Nat.xor (Nat.land (mask A S d 0) (Nat.sub (Nat.shiftLeft 1 S) 1)) (Nat.sub (Nat.shiftLeft 1 S) 1)

private theorem tab_spec {A S d i : ℕ} (hd : 9 ≤ d) (hd' : d ≤ 12) (hA : 30000 ≤ 2*A) (hB : 2*(A+S) < (bound d)^2) (hi : i < S) :
    (tab A S d).testBit i = true ↔ Nat.Prime (2*(A+i)+1) := by
  have e : Nat.shiftLeft 1 S = 2^S := by
    show 1 <<< S = _
    rw [Nat.shiftLeft_eq, one_mul]
  have t : tab A S d = (mask A S d 0 &&& (2^S - 1)) ^^^ (2^S - 1) := by
    unfold tab
    rw [e]
    rfl
  rw [t, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true]
  have b : ∀ x : Bool, (x ^^ true) = true ↔ x = false := by decide
  rw [b, mask_spec hi]
  constructor
  · intro hf
    by_contra hn
    let p := Nat.minFac (2*(A+i)+1)
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdiv : p ∣ 2*(A+i)+1 := Nat.minFac_dvd _
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      by_contra hc
      have h2 : p = 2 := by omega
      rw [h2] at hdiv
      omega
    have hpB : p < bound d := by
      have h1 : p^2 ≤ 2*(A+i)+1 := Nat.minFac_sq_le_self (by omega) hn
      by_contra! hc
      have : (bound d)^2 ≤ p^2 := Nat.pow_le_pow_left hc _
      omega
    obtain ⟨j, hjb, hj, he⟩ := pAt_prime d hd hd' p hp hp3 hpB
    rw [← he] at hdiv
    exact hf j (by omega) (by omega) hj hdiv
  · intro hp k _ _ hk
    obtain ⟨h1,h2,_⟩ := pAt_valid k hk
    exact (Nat.prime_def_lt'.mp hp).2 _ (by omega) (by omega)

private theorem count_seg {A S d x : ℕ} (hd : 9 ≤ d) (hd' : d ≤ 12) (hA : 30000 ≤ 2*A) (hB : 2*(A+S) < (bound d)^2)
    (hx : x ≤ S) :
    Nat.primeCounting' (2*(A+x)) = Nat.primeCounting' (2*A) + cntBits (tab A S d) x := by
  unfold cntBits
  rw [mul_add, Nat.primeCounting',
    Nat.count_add, Nat.count_eq_card_filter_range (fun k => Nat.Prime (2*A+k))]
  refine congrArg (Nat.count Nat.Prime (2*A) + ·) ?_
  symm
  apply card_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    have := (tab_spec hd hd' hA hB (hi.1.trans_le hx)).mp hi.2
    exact ⟨by omega, by rwa [show 2*A+(2*i+1) = 2*(A+i)+1 by omega]⟩
  · intro i _ j _ h; omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    have hj2 : j%2 = 1 := by
      rcases hj.2.eq_two_or_odd with h | h <;> omega
    refine ⟨j/2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, (tab_spec hd hd' hA hB (by omega)).mpr ?_⟩
    rw [show 2*(A+j/2)+1 = 2*A+j by omega]
    exact hj.2

private theorem count_half {x : ℕ} (hx : 2 < x) :
    Nat.primeCounting x = Nat.primeCounting' (2*((x+1)/2)) := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  rcases show 2*((x+1)/2) = x+1 ∨ 2*((x+1)/2) = x by omega with h | h
  · rw [h]
  · have hn : ¬ x.Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h' | h' <;> omega
    rw [h, Nat.primeCounting', Nat.count_succ, if_neg hn, add_zero]


private def low (s x : Nat) : Nat := Nat.land s (Nat.sub (Nat.shiftLeft 1 x) 1)
private def pop (t d : Nat) : Nat :=
  Nat.mod (classSum t 24 (Nat.add d 5) 24) 16777215
private def fast (s x : Nat) : Nat :=
  Nat.mod (classSum (low s x) 10 6 10) 1023
private def pref : Nat → Nat → Nat → Nat
  | 0,s,x => fast s x
  | d+1,s,x =>
    let k := Nat.shiftLeft 512 d
    let l := low s k
    cond (Nat.blt x k) (pref d l x)
      (Nat.add (pop l d) (pref d (Nat.shiftRight s k) (Nat.sub x k)))

private theorem low_bit (s x i : ℕ) :
    (low s x).testBit i = (s.testBit i && decide (i<x)) := by
  have e : Nat.shiftLeft 1 x = 2^x := by
    show 1 <<< x = _
    rw [Nat.shiftLeft_eq, one_mul]
  have h : low s x = s &&& (2^x - 1) := by unfold low; rw [e]; rfl
  rw [h, Nat.testBit_and, Nat.testBit_two_pow_sub_one]

private theorem low_count (s x t : ℕ) :
    cntBits (low s x) t = cntBits s (min x t) := by
  unfold cntBits
  refine congrArg Finset.card ?_
  ext i
  simp only [mem_filter, mem_range, low_bit, Bool.and_eq_true, decide_eq_true_eq, lt_min_iff]
  tauto

private theorem pop_gen (s x g W M : ℕ) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M])
    (hx : x ≤ g * 2^W) (hx' : x < M) :
    classSum (low s x) g W g % M = cntBits s x := by
  have h := classSum_count (s := low s x) (W:=W) hg hm
  rw [low_count, min_eq_left hx] at h
  have hlt : cntBits s x < M := by
    have hl := card_filter_le (range x) (fun i => s.testBit i = true)
    rw [card_range] at hl
    exact lt_of_le_of_lt hl hx'
  exact Eq.trans h (Nat.mod_eq_of_lt hlt)

private theorem shiftCount (s a b : ℕ) :
    cntBits s (a+b) = cntBits s a + cntBits (Nat.shiftRight s a) b := by
  unfold cntBits
  simp only [← Nat.count_eq_card_filter_range, Nat.count_add]
  simp only [show Nat.shiftRight s a = s >>> a by rfl, Nat.testBit_shiftRight]

private theorem size_eq (d : Nat) : Nat.shiftLeft 512 d = 512 * 2^d := Nat.shiftLeft_eq _ _

private theorem pop_spec (s d : ℕ) (hd : d ≤ 11) :
    pop (low s (512*2^d)) d = cntBits s (512*2^d) := by
  have hu := Nat.pow_le_pow_right (show 0<2 by decide) hd
  exact pop_gen s _ 24 (d+5) 16777215 (by decide) (by decide +kernel)
    (by rw [pow_add]; omega) (by omega)

private theorem pref_spec (d : ℕ) : ∀ s x, d ≤ 11 → x ≤ 512*2^d →
    pref d s x = cntBits s x := by
  induction d with
  | zero =>
    intro s x _ hx
    rw [pref]
    exact pop_gen s x 10 6 1023 (by decide) (by decide +kernel) (by omega) (by omega)
  | succ d ih =>
    intro s x hd hx
    rw [pow_succ] at hx
    rw [pref, size_eq]
    by_cases ht : x < 512*2^d
    · rw [Nat.blt_eq.mpr ht, cond_true, ih _ _ (by omega) ht.le, low_count, min_eq_right ht.le]
    · have he : Nat.blt x (512*2^d) = false :=
        Bool.eq_false_iff.mpr (fun h => ht (Nat.blt_eq.mp h))
      rw [he, cond_false, pop_spec _ _ (by omega)]
      change _ + pref d (Nat.shiftRight s (512*2^d)) (x-(512*2^d)) = _
      rw [ih _ _ (by omega) (by omega), ← shiftCount, Nat.add_sub_of_le (by omega)]


private def half (p : Nat) : Nat :=
  Nat.div (Nat.add (Nat.div 81744924555066 p) 1) 2

private def term (A Q d c i : Nat) : Nat :=
  Nat.add c (pref d Q (Nat.sub (half (Nat.add (Nat.mul 2 i) 1)) A))

private def eval (A Q d c : Nat) : Nat → Nat → Nat → Nat
  | 0,C,m => cond (Nat.testBit m 0) (term A Q d c C) 0
  | n+1,C,m =>
    cond (Nat.beq m 0) 0
      (let k := Nat.shiftLeft 1 n
       Nat.add (eval A Q d c n C (low m k)) (eval A Q d c n (Nat.add C k) (Nat.shiftRight m k)))

private theorem eval_spec (A Q d c n : ℕ) : ∀ C m,
    eval A Q d c n C m =
      ∑ i ∈ range (2^n), if m.testBit i then term A Q d c (C+i) else 0 := by
  induction n with
  | zero =>
    intro C m
    simp only [eval, pow_zero, sum_range_one, add_zero]
    cases m.testBit 0 <;> simp
  | succ n ih =>
    intro C m
    have e : Nat.shiftLeft 1 n = 2^n := by
      show 1 <<< n = _
      rw [Nat.shiftLeft_eq, one_mul]
    by_cases hm : m = 0
    · subst m
      simp [eval]
    have ne : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => hm (Nat.beq_eq.mp h))
    rw [eval, ne, cond_false, e, pow_succ, mul_two, sum_range_add]
    change eval _ _ _ _ n C _ + eval _ _ _ _ n (C + 2^n) _ = _
    rw [ih, ih]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [low_bit, decide_eq_true (mem_range.mp hi), Bool.and_true]
    · apply sum_congr rfl
      intro i _
      rw [show Nat.shiftRight m (2^n) = m >>> (2^n) by rfl, Nat.testBit_shiftRight, add_assoc]

private def primeSum (C D : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Ico C D, if (2*k+1).Prime then f k else 0

private theorem eval_primes (A Q d c C D : ℕ) (hc : 21700 ≤ C) (hcd : C ≤ D)
    (hd : D ≤ 4520645) (hw : D-C ≤ 32768) :
    eval A Q d c 15 C (tab C (D-C) 9) = primeSum C D (term A Q d c) := by
  have ht : ∀ i, i < D-C →
      ((tab C (D-C) 9).testBit i = true ↔ Nat.Prime (2*(C+i)+1)) := by
    intro i hi
    apply tab_spec (by decide) (by decide) (by omega) _ hi
    rw [show bound 9 = 3650 by rfl]
    omega
  have empty : ∀ i, D-C ≤ i → (tab C (D-C) 9).testBit i = false := by
    intro i hi
    have e : Nat.shiftLeft 1 (D-C) = 2^(D-C) := by
      show 1 <<< (D-C) = _
      rw [Nat.shiftLeft_eq, one_mul]
    have eq : tab C (D-C) 9 =
        (mask C (D-C) 9 0 &&& (2^(D-C) - 1)) ^^^ (2^(D-C) - 1) := by
      unfold tab; rw [e]; rfl
    rw [eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [Nat.not_lt_of_ge hi]
  rw [eval_spec]
  have s : range (D-C) ⊆ range (2^15) := range_mono hw
  rw [← sum_subset s]
  · unfold primeSum
    rw [← Nat.add_sub_of_le hcd, sum_Ico_eq_sum_range]
    rw [Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro i hi
    simp only [ht _ (mem_range.mp hi)]
  · intro i _ h
    rw [empty i (by simpa [Nat.not_lt] using h)]
    simp


private def score (u i : ℕ) : ℕ :=
  Nat.primeCounting' (2*min 425721856 (half (2*i+1))) - u

private def Segment (A B C D c z v : ℕ) : Prop :=
  C ≤ D ∧ ∀ u, Nat.primeCounting' (2*A) = u+c →
    Nat.primeCounting' (2*B) = u+z ∧ primeSum C D (score u) = v

private def Cert (A B C D d q c z v : ℕ) : Prop :=
  21700 ≤ C ∧ C ≤ D ∧ D ≤ 4520645 ∧ D-C ≤ 32768 ∧
  4194304 ≤ A ∧ B ≤ 425721856 ∧ 9 ≤ q ∧ q ≤ 12 ∧ 2*B < (bound q)^2 ∧
  d ≤ 11 ∧ B = A + 512*2^d ∧
  (C = D ∨ (A ≤ half (2*D-1) ∧ half (2*C+1) ≤ B)) ∧
  c + pop (low (tab A (512*2^d) q) (512*2^d)) d = z ∧
  eval A (tab A (512*2^d) q) d c 15 C (tab C (D-C) 9) = v

private instance (A B C D d q c z v : ℕ) : Decidable (Cert A B C D d q c z v) := by
  unfold Cert
  infer_instance

private theorem half_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : half b ≤ half a := by
  change (81744924555066 / b + 1)/2 ≤ (81744924555066 / a + 1)/2
  have : 81744924555066 / b ≤ 81744924555066 / a := Nat.div_le_div_left h ha
  omega

private theorem checked {A B C D d q c z v : ℕ} (hc : Cert A B C D d q c z v) :
    Segment A B C D c z v := by
  obtain ⟨hC,hCD,hD,hW,hA,hB,hq,hq',hB',hd,he,hlo,hz,hv⟩ := hc
  refine ⟨hCD,?_⟩
  intro u hu
  let S := 512*2^d
  have hs : A + S = B := he.symm
  have count : ∀ x, x ≤ S → Nat.primeCounting' (2*(A+x)) =
      u + (c + cntBits (tab A S q) x) := by
    intro x hx
    rw [count_seg hq hq' (by omega) (by omega) hx, hu, add_assoc]
  rw [pop_spec _ _ hd] at hz
  refine ⟨?_,?_⟩
  · have h := count S le_rfl
    rw [hs] at h
    rw [← hz]
    exact h
  · rw [← hv, eval_primes _ _ _ _ _ _ hC hCD hD hW]
    unfold primeSum
    apply sum_congr rfl
    intro i hi
    have h1 := (mem_Ico.mp hi).1
    have h2 := (mem_Ico.mp hi).2
    obtain ⟨hl,hr⟩ := hlo.resolve_left (by omega)
    have hb := (half_mono (show 0 < 2*C+1 by omega) (show 2*C+1 ≤ 2*i+1 by omega)).trans hr
    have ha := hl.trans (half_mono (show 0 < 2*i+1 by omega) (show 2*i+1 ≤ 2*D-1 by omega))
    have h : score u i = term A (tab A S q) d c i := by
      unfold score
      have he' := count (half (2*i+1)-A) (by omega)
      rw [Nat.add_sub_of_le ha] at he'
      rw [min_eq_right (hb.trans hB), he', Nat.add_sub_cancel_left]
      change _ = c + pref d (tab A S q) (half (2*i+1)-A)
      rw [pref_spec _ _ _ hd (by unfold S at *; omega)]
    rw [h]

private theorem merge {A B E C D F c z t v w : ℕ}
    (l : Segment A B D F c z v) (r : Segment B E C D z t w) :
    Segment A E C F c t (v+w) := by
  refine ⟨r.1.trans l.1, ?_⟩
  intro u h
  obtain ⟨h1,h2⟩ := l.2 u h
  obtain ⟨h3,h4⟩ := r.2 u h1
  refine ⟨h3, ?_⟩
  unfold primeSum at *
  rw [← h2, ← h4, add_comm _ (∑ i ∈ Ico C D, _)]
  exact (Finset.sum_Ico_consecutive _ r.1 l.1).symm


private def EndCert (C D z v : ℕ) : Prop :=
  21700 ≤ C ∧ C ≤ D ∧ D ≤ 4520645 ∧ D-C ≤ 32768 ∧
  425721856 ≤ half (2*D-1) ∧ pop (low (tab C (D-C) 9) (D-C)) 6 * z = v

private instance (C D z v : ℕ) : Decidable (EndCert C D z v) := by
  unfold EndCert
  infer_instance

private theorem endpoint {C D z v : ℕ} (hc : EndCert C D z v) :
    Segment 425721856 425721856 C D z z v := by
  obtain ⟨hC,hCD,hD,hw,hh,hv⟩ := hc
  refine ⟨hCD,?_⟩
  intro u hu
  refine ⟨hu,?_⟩
  have e : pop (low (tab C (D-C) 9) (D-C)) 6 = cntBits (tab C (D-C) 9) (D-C) :=
    pop_gen _ _ 24 11 16777215 (by decide) (by decide +kernel) (by omega) (by omega)
  rw [e] at hv
  rw [← hv, primeSum, sum_Ico_eq_sum_range]
  unfold cntBits
  rw [card_filter, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have ht := tab_spec (A:=C) (S:=D-C) (d:=9) (i:=i) (by decide) (by decide)
    (by omega) (by rw [show bound 9 = 3650 by rfl]; omega) hi'
  have htop := hh.trans (half_mono (show 0 < 2*(C+i)+1 by omega)
    (show 2*(C+i)+1 ≤ 2*D-1 by omega))
  have hs : score u (C+i) = z := by
    unfold score
    rw [min_eq_left htop, hu, Nat.add_sub_cancel_left]
  simp only [ht,hs,ite_mul,one_mul,zero_mul]

private theorem finish {A n z v : ℕ} (e : 2*A = n)
    (h : Segment A 425721856 21700 4520645 0 z v) :
    primeSum 21700 4520645 (score (Nat.primeCounting' n)) = v :=
  (h.2 (Nat.primeCounting' n) ((congrArg Nat.primeCounting' e).trans (Nat.add_zero _).symm)).2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win0 : Holds (
    Cert 4194304 4456448 4520645 4520645 9 9 0 32853 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win1 : Holds (
    Cert 4456448 4521984 4519306 4520645 7 9 32853 41007 6915486) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win2 : Holds (
    Cert 4521984 4554752 4486793 4519306 6 9 41007 45105 173603947 ∧
    Cert 4554752 4587520 4454745 4486793 6 9 45105 49171 189109143 ∧
    Cert 4587520 4620288 4423151 4454745 6 9 49171 53301 201420324) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win3 : Holds (
    Cert 4620288 4653056 4392002 4423151 6 9 53301 57396 213261243 ∧
    Cert 4653056 4685824 4361289 4392002 6 9 57396 61493 229657860 ∧
    Cert 4685824 4718592 4331002 4361289 6 9 61493 65523 240920815) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win4 : Holds (
    Cert 4718592 4751360 4301133 4331002 6 9 65523 69591 254710194 ∧
    Cert 4751360 4784128 4271673 4301133 6 9 69591 73657 265745538 ∧
    Cert 4784128 4816896 4242614 4271673 6 9 73657 77776 278374984) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win5 : Holds (
    Cert 4816896 4849664 4213948 4242614 6 9 77776 81842 285839652 ∧
    Cert 4849664 4882432 4185666 4213948 6 9 81842 85919 297237261 ∧
    Cert 4882432 4915200 4157762 4185666 6 9 85919 90007 306338826) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win6 : Holds (
    Cert 4915200 4947968 4130227 4157762 6 9 90007 94034 318668936 ∧
    Cert 4947968 4980736 4103054 4130227 6 9 94034 98063 328703911 ∧
    Cert 4980736 5013504 4076237 4103054 6 9 98063 102106 339050613) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win7 : Holds (
    Cert 5013504 5046272 4049768 4076237 6 9 102106 106189 346515701 ∧
    Cert 5046272 5079040 4023641 4049768 6 9 106189 110262 351560499 ∧
    Cert 5079040 5111808 3997848 4023641 6 9 110262 114263 362113844) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win8 : Holds (
    Cert 5111808 5144576 3972384 3997848 6 9 114263 118350 372072483 ∧
    Cert 5144576 5177344 3947242 3972384 6 9 118350 122384 380087644 ∧
    Cert 5177344 5210112 3922417 3947242 6 9 122384 126483 391824076) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win9 : Holds (
    Cert 5210112 5242880 3897902 3922417 6 9 126483 130553 401843217 ∧
    Cert 5242880 5275648 3873691 3897902 6 9 130553 134619 401109705 ∧
    Cert 5275648 5308416 3849780 3873691 6 9 134619 138663 407088952) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win10 : Holds (
    Cert 5308416 5341184 3826161 3849780 6 9 138663 142756 421359290 ∧
    Cert 5341184 5373952 3802831 3826161 6 9 142756 146813 426407256 ∧
    Cert 5373952 5406720 3779784 3802831 6 9 146813 150835 433104097) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win11 : Holds (
    Cert 5406720 5439488 3757014 3779784 6 9 150835 154872 441233241 ∧
    Cert 5439488 5472256 3734517 3757014 6 9 154872 158941 444043581 ∧
    Cert 5472256 5505024 3712287 3734517 6 9 158941 162965 450584541) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win12 : Holds (
    Cert 5505024 5537792 3690321 3712287 6 9 162965 167023 453000284 ∧
    Cert 5537792 5570560 3668613 3690321 6 9 167023 171040 464811339 ∧
    Cert 5570560 5603328 3647160 3668613 6 9 171040 175121 467664183) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win13 : Holds (
    Cert 5603328 5636096 3625955 3647160 6 9 175121 179124 478566682 ∧
    Cert 5636096 5668864 3604996 3625955 6 9 179124 183160 481633014 ∧
    Cert 5668864 5701632 3584277 3604996 6 9 183160 187170 483429774) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win14 : Holds (
    Cert 5701632 5734400 3563796 3584277 6 9 187170 191212 487086110 ∧
    Cert 5734400 5767168 3543547 3563796 6 9 191212 195238 497009816 ∧
    Cert 5767168 5799936 3523527 3543547 6 9 195238 199285 497310816) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win15 : Holds (
    Cert 5799936 5832704 3503732 3523527 6 9 199285 203351 513950786 ∧
    Cert 5832704 5865472 3484158 3503732 6 9 203351 207354 508021541 ∧
    Cert 5865472 5898240 3464802 3484158 6 9 207354 211386 522391427) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win16 : Holds (
    Cert 5898240 5931008 3445659 3464802 6 9 211386 215400 514927988 ∧
    Cert 5931008 5963776 3426727 3445659 6 9 215400 219455 534674771 ∧
    Cert 5963776 5996544 3408002 3426727 6 9 219455 223480 526877528) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win17 : Holds (
    Cert 5996544 6029312 3389480 3408002 6 9 223480 227489 528911821 ∧
    Cert 6029312 6062080 3371158 3389480 6 9 227489 231489 537477623 ∧
    Cert 6062080 6094848 3353034 3371158 6 9 231489 235495 543631198) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win18 : Holds (
    Cert 6094848 6127616 3335103 3353034 6 9 235495 239508 540301172 ∧
    Cert 6127616 6160384 3317363 3335103 6 9 239508 243575 540053166 ∧
    Cert 6160384 6193152 3299811 3317363 6 9 243575 247599 549373515) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win19 : Holds (
    Cert 6193152 6225920 3282444 3299811 6 9 247599 251617 556387172 ∧
    Cert 6225920 6258688 3265258 3282444 6 9 251617 255605 556156800 ∧
    Cert 6258688 6291456 3248251 3265258 6 9 255605 259586 562356303) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win20 : Holds (
    Cert 6291456 6324224 3231421 3248251 6 9 259586 263622 556696989 ∧
    Cert 6324224 6356992 3214764 3231421 6 9 263622 267623 561454155 ∧
    Cert 6356992 6389760 3198278 3214764 6 9 267623 271692 570073328) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win21 : Holds (
    Cert 6389760 6455296 3165809 3198278 7 9 271692 279665 1118700845 ∧
    Cert 6455296 6520832 3133991 3165809 7 9 279665 287625 1173066974 ∧
    Cert 6520832 6586368 3102807 3133991 7 9 287625 295546 1155618525) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win22 : Holds (
    Cert 6586368 6651904 3072238 3102807 7 9 295546 303555 1175414456) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win23 : Holds (
    Cert 6651904 6717440 3042265 3072238 7 10 303555 311540 1180375638 ∧
    Cert 6717440 6782976 3012871 3042265 7 10 311540 319456 1174495489 ∧
    Cert 6782976 6848512 2984040 3012871 7 10 319456 327500 1197990018) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win24 : Holds (
    Cert 6848512 6914048 2955755 2984040 7 10 327500 335475 1210007828 ∧
    Cert 6914048 6979584 2928001 2955755 7 10 335475 343471 1216591562 ∧
    Cert 6979584 7045120 2900764 2928001 7 10 343471 351393 1218679650) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win25 : Holds (
    Cert 7045120 7110656 2874029 2900764 7 10 351393 359323 1205778360 ∧
    Cert 7110656 7176192 2847782 2874029 7 10 359323 367331 1232468557 ∧
    Cert 7176192 7241728 2822010 2847782 7 10 367331 375323 1226459550) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win26 : Holds (
    Cert 7241728 7307264 2796701 2822010 7 10 375323 383242 1224313008 ∧
    Cert 7307264 7372800 2771841 2796701 7 10 383242 391169 1234308027 ∧
    Cert 7372800 7438336 2747420 2771841 7 10 391169 399138 1231708198) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win27 : Holds (
    Cert 7438336 7503872 2723425 2747420 7 10 399138 407010 1248720882 ∧
    Cert 7503872 7569408 2699845 2723425 7 10 407010 414934 1242330289 ∧
    Cert 7569408 7634944 2676671 2699845 7 10 414934 422863 1257044870) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win28 : Holds (
    Cert 7634944 7700480 2653891 2676671 7 10 422863 430726 1247957472 ∧
    Cert 7700480 7766016 2631495 2653891 7 10 430726 438668 1261361807 ∧
    Cert 7766016 7831552 2609474 2631495 7 10 438668 446614 1269053467) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win29 : Holds (
    Cert 7831552 7897088 2587819 2609474 7 10 446614 454506 1259228225 ∧
    Cert 7897088 7962624 2566520 2587819 7 10 454506 462458 1261258197 ∧
    Cert 7962624 8028160 2545568 2566520 7 10 462458 470310 1261057002) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win30 : Holds (
    Cert 8028160 8093696 2524957 2545568 7 10 470310 478178 1274825622 ∧
    Cert 8093696 8159232 2504676 2524957 7 10 478178 486120 1256563173 ∧
    Cert 8159232 8224768 2484718 2504676 7 10 486120 493991 1264768176) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win31 : Holds (
    Cert 8224768 8290304 2465076 2484718 7 10 493991 501817 1285518812 ∧
    Cert 8290304 8355840 2445742 2465076 7 10 501817 509739 1274151285 ∧
    Cert 8355840 8421376 2426709 2445742 7 10 509739 517665 1283112335) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win32 : Holds (
    Cert 8421376 8486912 2407970 2426709 7 10 517665 525575 1277874378 ∧
    Cert 8486912 8552448 2389518 2407970 7 10 525575 533475 1263970941 ∧
    Cert 8552448 8617984 2371347 2389518 7 10 533475 541273 1253083492) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win33 : Holds (
    Cert 8617984 8683520 2353450 2371347 7 10 541273 549171 1277405456 ∧
    Cert 8683520 8749056 2335821 2353450 7 10 549171 557108 1284443408 ∧
    Cert 8749056 8814592 2318455 2335821 7 10 557108 564979 1256711076) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win34 : Holds (
    Cert 8814592 8880128 2301344 2318455 7 10 564979 572769 1272618002 ∧
    Cert 8880128 8945664 2284485 2301344 7 10 572769 580612 1256009111 ∧
    Cert 8945664 9011200 2267870 2284485 7 10 580612 588524 1280107152) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win35 : Holds (
    Cert 9011200 9142272 2235356 2267870 8 10 588524 604181 2518307705 ∧
    Cert 9142272 9273344 2203761 2235356 8 10 604181 619774 2569095030 ∧
    Cert 9273344 9404416 2173046 2203761 8 10 619774 635463 2504774342) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win36 : Holds (
    Cert 9404416 9535488 2143176 2173046 8 10 635463 651086 2500302461 ∧
    Cert 9535488 9666560 2114116 2143176 8 10 651086 666725 2487244811 ∧
    Cert 9666560 9797632 2085834 2114116 8 10 666725 682264 2511240020) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win37 : Holds (
    Cert 9797632 9928704 2058298 2085834 8 10 682264 697948 2475665679 ∧
    Cert 9928704 10059776 2031480 2058298 8 10 697948 713570 2493332211 ∧
    Cert 10059776 10190848 2005351 2031480 8 10 713570 729115 2500764966) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win38 : Holds (
    Cert 10190848 10321920 1979887 2005351 8 10 729115 744638 2441731033 ∧
    Cert 10321920 10452992 1955060 1979887 8 10 744638 760227 2461963752 ∧
    Cert 10452992 10584064 1930849 1955060 8 10 760227 775730 2454267769) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win39 : Holds (
    Cert 10584064 10715136 1907230 1930849 8 10 775730 791274 2456405905 ∧
    Cert 10715136 10846208 1884182 1907230 8 10 791274 806822 2424951462 ∧
    Cert 10846208 10977280 1861684 1884182 8 10 806822 822425 2417984246) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win40 : Holds (
    Cert 10977280 11108352 1839718 1861684 8 10 822425 837822 2408880640 ∧
    Cert 11108352 11239424 1818263 1839718 8 10 837822 853232 2399919170 ∧
    Cert 11239424 11370496 1797303 1818263 8 10 853232 868797 2450546677) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win41 : Holds (
    Cert 11370496 11501568 1776821 1797303 8 10 868797 884257 2371011232 ∧
    Cert 11501568 11632640 1756801 1776821 8 10 884257 899702 2315426048 ∧
    Cert 11632640 11763712 1737226 1756801 8 10 899702 915158 2314529053) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win42 : Holds (
    Cert 11763712 11894784 1718083 1737226 8 10 915158 930580 2342415790 ∧
    Cert 11894784 12025856 1699358 1718083 8 10 930580 946014 2348488359 ∧
    Cert 12025856 12156928 1681036 1699358 8 10 946014 961490 2353771011) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win43 : Holds (
    Cert 12156928 12288000 1663105 1681036 8 10 961490 976901 2264065981 ∧
    Cert 12288000 12419072 1645552 1663105 8 10 976901 992287 2292906135 ∧
    Cert 12419072 12550144 1628366 1645552 8 10 992287 1007670 2305890029) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win44 : Holds (
    Cert 12550144 12681216 1611536 1628366 8 10 1007670 1022940 2278367828) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win45 : Holds (
    Cert 12681216 12943360 1578897 1611536 9 10 1022940 1053727 4568800974 ∧
    Cert 12943360 13205504 1547554 1578897 9 10 1053727 1084418 4491476031 ∧
    Cert 13205504 13467648 1517431 1547554 9 10 1084418 1115108 4438882552) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win46 : Holds (
    Cert 13467648 13729792 1488459 1517431 9 10 1115108 1145717 4390465056 ∧
    Cert 13729792 13991936 1460572 1488459 9 10 1145717 1176347 4317435445 ∧
    Cert 13991936 14254080 1433711 1460572 9 10 1176347 1206941 4266488368) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win47 : Holds (
    Cert 14254080 14516224 1407820 1433711 9 10 1206941 1237407 4284757393 ∧
    Cert 14516224 14778368 1382848 1407820 9 10 1237407 1267850 4246831996 ∧
    Cert 14778368 15040512 1358746 1382848 9 10 1267850 1298444 4132368564) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win48 : Holds (
    Cert 15040512 15302656 1335470 1358746 9 10 1298444 1328911 4166624007 ∧
    Cert 15302656 15564800 1312977 1335470 9 10 1328911 1359281 4092961220 ∧
    Cert 15564800 15826944 1291230 1312977 9 10 1359281 1389585 4021281410) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win49 : Holds (
    Cert 15826944 16089088 1270192 1291230 9 10 1389585 1419953 4046458491 ∧
    Cert 16089088 16351232 1249828 1270192 9 10 1419953 1450315 3970939130 ∧
    Cert 16351232 16613376 1230107 1249828 9 10 1450315 1480564 3897759046) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win50 : Holds (
    Cert 16613376 16875520 1210999 1230107 9 10 1480564 1510868 3877917505 ∧
    Cert 16875520 17137664 1192475 1210999 9 10 1510868 1540954 3860459126 ∧
    Cert 17137664 17399808 1174509 1192475 9 10 1540954 1571049 3808876072) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win51 : Holds (
    Cert 17399808 17661952 1157077 1174509 9 10 1571049 1601236 3709678119 ∧
    Cert 17661952 17924096 1140154 1157077 9 10 1601236 1631401 3702613639) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win52 : Holds (
    Cert 17924096 18448384 1107752 1140154 10 10 1631401 1691534 7403382721 ∧
    Cert 18448384 18972672 1077140 1107752 10 10 1691534 1751686 7199494590 ∧
    Cert 18972672 19496960 1048175 1077140 10 10 1751686 1811905 7106717199) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win53 : Holds (
    Cert 19496960 20021248 1020727 1048175 10 10 1811905 1871906 6910276830 ∧
    Cert 20021248 20545536 994680 1020727 10 10 1871906 1931786 6882526421 ∧
    Cert 20545536 21069824 969929 994680 10 10 1931786 1991407 6643363885) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win54 : Holds (
    Cert 21069824 21594112 946380 969929 10 10 1991407 2051101 6588266761 ∧
    Cert 21594112 22118400 923947 946380 10 10 2051101 2110622 6533238783 ∧
    Cert 22118400 22642688 902553 923947 10 10 2110622 2170258 6375975621) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win55 : Holds (
    Cert 22642688 23166976 882128 902553 10 10 2170258 2229765 6258651863 ∧
    Cert 23166976 23691264 862606 882128 10 10 2229765 2289136 6093557428 ∧
    Cert 23691264 24215552 843930 862606 10 10 2289136 2348279 5991199608) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win56 : Holds (
    Cert 24215552 24739840 826045 843930 10 10 2348279 2407522 5977573431 ∧
    Cert 24739840 25264128 808903 826045 10 10 2407522 2466747 5844426479) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win57 : Holds (
    Cert 25264128 26312704 776668 808903 11 10 2466747 2584799 11325175965 ∧
    Cert 26312704 27361280 746903 776668 11 10 2584799 2702499 10984710202 ∧
    Cert 27361280 28409856 719336 746903 11 10 2702499 2820230 10795915685) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win58 : Holds (
    Cert 28409856 29458432 693731 719336 11 10 2820230 2937538 10412801363 ∧
    Cert 29458432 30507008 669886 693731 11 10 2937538 3054655 10111867512 ∧
    Cert 30507008 31555584 647626 669886 11 10 3054655 3171327 9797678905) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win59 : Holds (
    Cert 31555584 32604160 626798 647626 11 10 3171327 3287926 9627692664) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win60 : Holds (
    Cert 32604160 33652736 607268 626798 11 11 3287926 3404565 9200804692 ∧
    Cert 33652736 34701312 588918 607268 11 11 3404565 3520812 9113970284 ∧
    Cert 34701312 35749888 571645 588918 11 11 3520812 3636911 8898718064) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win61 : Holds (
    Cert 35749888 36798464 555356 571645 11 11 3636911 3752847 8634064446 ∧
    Cert 36798464 37847040 539969 555356 11 11 3752847 3868478 8519062271 ∧
    Cert 37847040 38895616 525412 539969 11 11 3868478 3983878 8156710452) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win62 : Holds (
    Cert 38895616 39944192 511620 525412 11 11 3983878 4099145 7973048180 ∧
    Cert 39944192 40992768 498533 511620 11 11 4099145 4214446 8022104276 ∧
    Cert 40992768 42041344 486098 498533 11 11 4214446 4329428 7530266005) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win63 : Holds (
    Cert 42041344 43089920 474269 486098 11 11 4329428 4444140 7521505190 ∧
    Cert 43089920 44138496 463002 474269 11 11 4444140 4558918 7282666517 ∧
    Cert 44138496 45187072 452258 463002 11 11 4558918 4673367 7371624346) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win64 : Holds (
    Cert 45187072 46235648 442002 452258 11 11 4673367 4787732 6963748428 ∧
    Cert 46235648 47284224 432200 442002 11 11 4787732 4901926 7000425204 ∧
    Cert 47284224 48332800 422823 432200 11 11 4901926 5016197 6807864191) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win65 : Holds (
    Cert 48332800 49381376 413845 422823 11 11 5016197 5130201 6610114381 ∧
    Cert 49381376 50429952 405240 413845 11 11 5130201 5243842 6607113030 ∧
    Cert 50429952 51478528 396986 405240 11 11 5243842 5357798 6456249937) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win66 : Holds (
    Cert 51478528 52527104 389061 396986 11 11 5357798 5471469 6372559212 ∧
    Cert 52527104 53575680 381446 389061 11 11 5471469 5584866 6274956198 ∧
    Cert 53575680 54624256 374124 381446 11 11 5584866 5698478 6138083906) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win67 : Holds (
    Cert 54624256 55672832 367077 374124 11 11 5698478 5811671 5848042794 ∧
    Cert 55672832 56721408 360291 367077 11 11 5811671 5924785 5962555071 ∧
    Cert 56721408 57769984 353752 360291 11 11 5924785 6037560 5760567024) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win68 : Holds (
    Cert 57769984 58818560 347445 353752 11 11 6037560 6150527 5715748718 ∧
    Cert 58818560 59867136 341360 347445 11 11 6150527 6263125 5616706188 ∧
    Cert 59867136 60915712 335484 341360 11 11 6263125 6375767 5592334672) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win69 : Holds (
    Cert 60915712 61964288 329807 335484 11 11 6375767 6488464 5454733595 ∧
    Cert 61964288 63012864 324318 329807 11 11 6488464 6601035 5314157929 ∧
    Cert 63012864 64061440 319010 324318 11 11 6601035 6713500 5184541060) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win70 : Holds (
    Cert 64061440 65110016 313872 319010 11 11 6713500 6825755 5178083196 ∧
    Cert 65110016 66158592 308898 313872 11 11 6825755 6937971 4954647919 ∧
    Cert 66158592 67207168 304078 308898 11 11 6937971 7049926 5202718965) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win71 : Holds (
    Cert 67207168 68255744 299407 304078 11 11 7049926 7161965 5009583531 ∧
    Cert 68255744 69304320 294877 299407 11 11 7161965 7273727 4871717127 ∧
    Cert 69304320 70352896 290482 294877 11 11 7273727 7385613 4954751416) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win72 : Holds (
    Cert 70352896 71401472 286216 290482 11 11 7385613 7497339 4821979783 ∧
    Cert 71401472 72450048 282073 286216 11 11 7497339 7609127 4758213518 ∧
    Cert 72450048 73498624 278049 282073 11 11 7609127 7720774 4645374923) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win73 : Holds (
    Cert 73498624 74547200 274138 278049 11 11 7720774 7832151 4573271330 ∧
    Cert 74547200 75595776 270336 274138 11 11 7832151 7943387 4448974015 ∧
    Cert 75595776 76644352 266637 270336 11 11 7943387 8054629 4367188040) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win74 : Holds (
    Cert 76644352 77692928 263038 266637 11 11 8054629 8165817 4436067098 ∧
    Cert 77692928 78741504 259536 263038 11 11 8165817 8277096 4455848620 ∧
    Cert 78741504 79790080 256125 259536 11 11 8277096 8388028 4416025974) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win75 : Holds (
    Cert 79790080 80838656 252803 256125 11 11 8388028 8499047 4179630097 ∧
    Cert 80838656 81887232 249566 252803 11 11 8499047 8610033 4234427362 ∧
    Cert 81887232 82935808 246410 249566 11 11 8610033 8720704 4237551643) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win76 : Holds (
    Cert 82935808 83984384 243334 246410 11 11 8720704 8831600 4186571848 ∧
    Cert 83984384 85032960 240333 243334 11 11 8831600 8942408 3919535381 ∧
    Cert 85032960 86081536 237406 240333 11 11 8942408 9053134 4103011970) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win77 : Holds (
    Cert 86081536 87130112 234548 237406 11 11 9053134 9163737 4089654202 ∧
    Cert 87130112 88178688 231759 234548 11 11 9163737 9274191 4047142539 ∧
    Cert 88178688 89227264 229036 231759 11 11 9274191 9384719 3666210470) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win78 : Holds (
    Cert 89227264 90275840 226375 229036 11 11 9384719 9495163 3784834724 ∧
    Cert 90275840 91324416 223776 226375 11 11 9495163 9605126 3791265832 ∧
    Cert 91324416 92372992 221236 223776 11 11 9605126 9715446 3797441513) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win79 : Holds (
    Cert 92372992 93421568 218753 221236 11 11 9715446 9825643 3663483631 ∧
    Cert 93421568 94470144 216325 218753 11 11 9825643 9935660 3764743763 ∧
    Cert 94470144 95518720 213950 216325 11 11 9935660 10045581 3845881351) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win80 : Holds (
    Cert 95518720 96567296 211627 213950 11 11 10045581 10155441 3565861803 ∧
    Cert 96567296 97615872 209354 211627 11 11 10155441 10265561 3614711196 ∧
    Cert 97615872 98664448 207129 209354 11 11 10265561 10375189 3622853838) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win81 : Holds (
    Cert 98664448 99713024 204950 207129 11 11 10375189 10484811 3431841545 ∧
    Cert 99713024 100761600 202818 204950 11 11 10484811 10594456 3509398909 ∧
    Cert 100761600 101810176 200729 202818 11 11 10594456 10704050 3279986931) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win82 : Holds (
    Cert 101810176 102858752 198682 200729 11 11 10704050 10813738 3357146882 ∧
    Cert 102858752 103907328 196677 198682 11 11 10813738 10923391 3336922144 ∧
    Cert 103907328 104955904 194713 196677 11 11 10923391 11032863 3600727422) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win83 : Holds (
    Cert 104955904 106004480 192786 194713 11 11 11032863 11142156 3204499880 ∧
    Cert 106004480 107053056 190898 192786 11 11 11142156 11251385 3257831076 ∧
    Cert 107053056 108101632 189046 190898 11 11 11251385 11360840 3267409154) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win84 : Holds (
    Cert 108101632 109150208 187230 189046 11 11 11360840 11470020 3288146459 ∧
    Cert 109150208 110198784 185449 187230 11 11 11470020 11579006 3099791875 ∧
    Cert 110198784 111247360 183701 185449 11 11 11579006 11688189 2943331141) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win85 : Holds (
    Cert 111247360 112295936 181985 183701 11 11 11688189 11797552 3228953429 ∧
    Cert 112295936 113344512 180302 181985 11 11 11797552 11906406 3128402375 ∧
    Cert 113344512 114393088 178649 180302 11 11 11906406 12015362 3014675817) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win86 : Holds (
    Cert 114393088 115441664 177026 178649 11 11 12015362 12124332 2981628023 ∧
    Cert 115441664 116490240 175433 177026 11 11 12124332 12233261 3166519575 ∧
    Cert 116490240 117538816 173868 175433 11 11 12233261 12341915 3010608124) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win87 : Holds (
    Cert 117538816 118587392 172331 173868 11 11 12341915 12450807 3012351504 ∧
    Cert 118587392 119635968 170820 172331 11 11 12450807 12559664 2951284662 ∧
    Cert 119635968 120684544 169336 170820 11 11 12559664 12668492 2812432198) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win88 : Holds (
    Cert 120684544 121733120 167877 169336 11 11 12668492 12776871 2989568675 ∧
    Cert 121733120 122781696 166444 167877 11 11 12776871 12885706 2912664276 ∧
    Cert 122781696 123830272 165034 166444 11 11 12885706 12994056 2821013501) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win89 : Holds (
    Cert 123830272 124878848 163648 165034 11 11 12994056 13102645 2962139350 ∧
    Cert 124878848 125927424 162286 163648 11 11 13102645 13210970 2868671809 ∧
    Cert 125927424 126976000 160946 162286 11 11 13210970 13319440 2745868426) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win90 : Holds (
    Cert 126976000 128024576 159627 160946 11 11 13319440 13427881 2888950186 ∧
    Cert 128024576 129073152 158331 159627 11 11 13427881 13536064 2925635654 ∧
    Cert 129073152 130121728 157055 158331 11 11 13536064 13644255 2731606923) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win91 : Holds (
    Cert 130121728 131170304 155799 157055 11 11 13644255 13752741 2807940042 ∧
    Cert 131170304 132218880 154564 155799 11 11 13752741 13860700 2595829540 ∧
    Cert 132218880 133267456 153347 154564 11 11 13860700 13968818 2630001754) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win92 : Holds (
    Cert 133267456 134316032 152150 153347 11 11 13968818 14076872 2790905404 ∧
    Cert 134316032 135364608 150972 152150 11 11 14076872 14184792 2627942083 ∧
    Cert 135364608 136413184 149811 150972 11 11 14184792 14292608 2719349645) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win93 : Holds (
    Cert 136413184 137461760 148668 149811 11 11 14292608 14400689 2496367624 ∧
    Cert 137461760 138510336 147543 148668 11 11 14400689 14508674 2457134371 ∧
    Cert 138510336 139558912 146434 147543 11 11 14508674 14616457 2460522368) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win94 : Holds (
    Cert 139558912 140607488 145342 146434 11 11 14616457 14724373 2493759335 ∧
    Cert 140607488 141656064 144267 145342 11 11 14724373 14832054 2704278828 ∧
    Cert 141656064 142704640 143206 144267 11 11 14832054 14939667 2352287720) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win95 : Holds (
    Cert 142704640 143753216 142162 143206 11 11 14939667 15047408 2429601381 ∧
    Cert 143753216 144801792 141132 142162 11 11 15047408 15155060 2385878960 ∧
    Cert 144801792 145850368 140118 141132 11 11 15155060 15262569 2615824362) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win96 : Holds (
    Cert 145850368 146898944 139118 140118 11 11 15262569 15370267 2358733946 ∧
    Cert 146898944 147947520 138132 139118 11 11 15370267 15477759 2359887591 ∧
    Cert 147947520 148996096 137160 138132 11 11 15477759 15585381 2469098418) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win97 : Holds (
    Cert 148996096 150044672 136201 137160 11 11 15585381 15692795 2251839016 ∧
    Cert 150044672 151093248 135256 136201 11 11 15692795 15800270 2472043282 ∧
    Cert 151093248 152141824 134324 135256 11 11 15800270 15907360 2457579663) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win98 : Holds (
    Cert 152141824 153190400 133404 134324 11 12 15907360 16014982 2474545823 ∧
    Cert 153190400 154238976 132497 133404 11 12 16014982 16122478 2346095148 ∧
    Cert 154238976 155287552 131603 132497 11 12 16122478 16229664 2361787186) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win99 : Holds (
    Cert 155287552 156336128 130720 131603 11 12 16229664 16336934 2214451823 ∧
    Cert 156336128 157384704 129849 130720 11 12 16336934 16444145 2163428221 ∧
    Cert 157384704 158433280 128990 129849 11 12 16444145 16551258 2375841000) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win100 : Holds (
    Cert 158433280 159481856 128141 128990 11 12 16551258 16658191 2058935681 ∧
    Cert 159481856 160530432 127304 128141 11 12 16658191 16765259 2423395570 ∧
    Cert 160530432 161579008 126478 127304 11 12 16765259 16872187 2085570661) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win101 : Holds (
    Cert 161579008 162627584 125663 126478 11 12 16872187 16979261 2217320776 ∧
    Cert 162627584 163676160 124858 125663 11 12 16979261 17086239 2162812037 ∧
    Cert 163676160 164724736 124063 124858 11 12 17086239 17193153 2262608324) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win102 : Holds (
    Cert 164724736 165773312 123278 124063 11 12 17193153 17299971 2293749573 ∧
    Cert 165773312 166821888 122503 123278 11 12 17299971 17406755 2117116307 ∧
    Cert 166821888 167870464 121738 122503 11 12 17406755 17513725 2252324553) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win103 : Holds (
    Cert 167870464 168919040 120982 121738 11 12 17513725 17620433 2037784652 ∧
    Cert 168919040 169967616 120236 120982 11 12 17620433 17727162 2297311798 ∧
    Cert 169967616 171016192 119499 120236 11 12 17727162 17834094 2062568298) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win104 : Holds (
    Cert 171016192 172064768 118771 119499 11 12 17834094 17940802 2182179960 ∧
    Cert 172064768 173113344 118051 118771 11 12 17940802 18047550 1925535799 ∧
    Cert 173113344 174161920 117340 118051 11 12 18047550 18153977 1991399839) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win105 : Holds (
    Cert 174161920 175210496 116638 117340 11 12 18153977 18260791 2002660236 ∧
    Cert 175210496 176259072 115944 116638 11 12 18260791 18367203 1868085910 ∧
    Cert 176259072 177307648 115259 115944 11 12 18367203 18473799 1970855685) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win106 : Holds (
    Cert 177307648 178356224 114581 115259 11 12 18473799 18580375 2297361288 ∧
    Cert 178356224 179404800 113911 114581 11 12 18580375 18686683 2049364759 ∧
    Cert 179404800 180453376 113249 113911 11 12 18686683 18792968 2023771378) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win107 : Holds (
    Cert 180453376 181501952 112595 113249 11 12 18792968 18899383 1997824048 ∧
    Cert 181501952 182550528 111948 112595 11 12 18899383 19005792 2008934362 ∧
    Cert 182550528 183599104 111309 111948 11 12 19005792 19112306 1982284295) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win108 : Holds (
    Cert 183599104 184647680 110677 111309 11 12 19112306 19218531 1954953320 ∧
    Cert 184647680 185696256 110052 110677 11 12 19218531 19324623 1927052842 ∧
    Cert 185696256 186744832 109434 110052 11 12 19324623 19430874 2092619229) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win109 : Holds (
    Cert 186744832 187793408 108823 109434 11 12 19430874 19537379 1928670312 ∧
    Cert 187793408 188841984 108219 108823 11 12 19537379 19643746 1919747682 ∧
    Cert 188841984 189890560 107621 108219 11 12 19643746 19750160 1812220958) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win110 : Holds (
    Cert 189890560 190939136 107030 107621 11 12 19750160 19856444 1822086200 ∧
    Cert 190939136 191987712 106446 107030 11 12 19856444 19962400 1951053241 ∧
    Cert 191987712 193036288 105867 106446 11 12 19962400 20068349 1661397110) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win111 : Holds (
    Cert 193036288 194084864 105295 105867 11 12 20068349 20174549 1911432758 ∧
    Cert 194084864 195133440 104730 105295 11 12 20174549 20280423 2022817929 ∧
    Cert 195133440 196182016 104170 104730 11 12 20280423 20386600 1911206342) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win112 : Holds (
    Cert 196182016 197230592 103616 104170 11 12 20386600 20492333 2044034180 ∧
    Cert 197230592 198279168 103068 103616 11 12 20492333 20598202 1828807429 ∧
    Cert 198279168 199327744 102526 103068 11 12 20598202 20704171 1879361938) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win113 : Holds (
    Cert 199327744 200376320 101989 102526 11 12 20704171 20810104 1722863020 ∧
    Cert 200376320 201424896 101458 101989 11 12 20810104 20915862 1773348607 ∧
    Cert 201424896 202473472 100933 101458 11 12 20915862 21021763 1740566126) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win114 : Holds (
    Cert 202473472 203522048 100413 100933 11 12 21021763 21127649 1854341192 ∧
    Cert 203522048 204570624 99898 100413 11 12 21127649 21233264 1673514917 ∧
    Cert 204570624 205619200 99389 99898 11 12 21233264 21339064 1745470697) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win115 : Holds (
    Cert 205619200 206667776 98884 99389 11 12 21339064 21444725 1775532938 ∧
    Cert 206667776 207716352 98385 98884 11 12 21444725 21550538 1805647731 ∧
    Cert 207716352 208764928 97891 98385 11 12 21550538 21656248 1728308944) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win116 : Holds (
    Cert 208764928 209813504 97402 97891 11 12 21656248 21761618 1802027530 ∧
    Cert 209813504 210862080 96918 97402 11 12 21761618 21867188 1570861274 ∧
    Cert 210862080 211910656 96438 96918 11 12 21867188 21972841 1775599327) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win117 : Holds (
    Cert 211910656 212959232 95963 96438 11 12 21972841 22078614 1784059175 ∧
    Cert 212959232 214007808 95493 95963 11 12 22078614 22184017 1704051885 ∧
    Cert 214007808 215056384 95027 95493 11 12 22184017 22289535 1578609377) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win118 : Holds (
    Cert 215056384 216104960 94566 95027 11 12 22289535 22394879 1854437400 ∧
    Cert 216104960 217153536 94110 94566 11 12 22394879 22500365 1683665913 ∧
    Cert 217153536 218202112 93657 94110 11 12 22500365 22605800 1556428115) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win119 : Holds (
    Cert 218202112 219250688 93209 93657 11 12 22605800 22711100 1653884720 ∧
    Cert 219250688 220299264 92766 93209 11 12 22711100 22816533 1912380909 ∧
    Cert 220299264 221347840 92326 92766 11 12 22816533 22922117 1623677479) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win120 : Holds (
    Cert 221347840 222396416 91891 92326 11 12 22922117 23027466 1654047327 ∧
    Cert 222396416 223444992 91460 91891 11 12 23027466 23132720 1661794240 ∧
    Cert 223444992 224493568 91033 91460 11 12 23132720 23238040 1715773238) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win121 : Holds (
    Cert 224493568 225542144 90609 91033 11 12 23238040 23343192 1606729790 ∧
    Cert 225542144 226590720 90190 90609 11 12 23343192 23448450 1310151403 ∧
    Cert 226590720 227639296 89775 90190 11 12 23448450 23553672 1833088252) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win122 : Holds (
    Cert 227639296 228687872 89363 89775 11 12 23553672 23658942 1770444307 ∧
    Cert 228687872 229736448 88955 89363 11 12 23658942 23764015 1683458018 ∧
    Cert 229736448 230785024 88551 88955 11 12 23764015 23868996 1381341798) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win123 : Holds (
    Cert 230785024 231833600 88150 88551 11 12 23868996 23974306 1794520916 ∧
    Cert 231833600 232882176 87754 88150 11 12 23974306 24079359 1633655256 ∧
    Cert 232882176 233930752 87360 87754 11 12 24079359 24184612 1375603667) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win124 : Holds (
    Cert 233930752 234979328 86970 87360 11 12 24184612 24289465 1551236038 ∧
    Cert 234979328 236027904 86584 86970 11 12 24289465 24394642 1557737299 ∧
    Cert 236027904 237076480 86201 86584 11 12 24394642 24499439 1564833241) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win125 : Holds (
    Cert 237076480 238125056 85821 86201 11 12 24499439 24604175 1620471651 ∧
    Cert 238125056 239173632 85445 85821 11 12 24604175 24709488 1405312913 ∧
    Cert 239173632 240222208 85072 85445 11 12 24709488 24814496 1708514459) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win126 : Holds (
    Cert 240222208 241270784 84702 85072 11 12 24814496 24919320 1566518243 ∧
    Cert 241270784 242319360 84336 84702 11 12 24919320 25024280 1498220006 ∧
    Cert 242319360 243367936 83973 84336 11 12 25024280 25129124 1304002805) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win127 : Holds (
    Cert 243367936 244416512 83612 83973 11 12 25129124 25233684 1384986623 ∧
    Cert 244416512 245465088 83255 83612 11 12 25233684 25338651 1719296682 ∧
    Cert 245465088 246513664 82901 83255 11 12 25338651 25443418 1320337665) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win128 : Holds (
    Cert 246513664 247562240 82550 82901 11 12 25443418 25548162 1453105653 ∧
    Cert 247562240 248610816 82202 82550 11 12 25548162 25653140 1331327641 ∧
    Cert 248610816 249659392 81856 82202 11 12 25653140 25757706 1542295528) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win129 : Holds (
    Cert 249659392 250707968 81514 81856 11 12 25757706 25862284 1367813228 ∧
    Cert 250707968 251756544 81175 81514 11 12 25862284 25966726 1632413861 ∧
    Cert 251756544 252805120 80838 81175 11 12 25966726 26071203 1327159402) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win130 : Holds (
    Cert 252805120 253853696 80504 80838 11 12 26071203 26175732 1436822209 ∧
    Cert 253853696 254902272 80173 80504 11 12 26175732 26280430 1495049296 ∧
    Cert 254902272 255950848 79844 80173 11 12 26280430 26384696 1448537659) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win131 : Holds (
    Cert 255950848 256999424 79519 79844 11 12 26384696 26489236 1453876337 ∧
    Cert 256999424 258048000 79195 79519 11 12 26489236 26593543 1327151275 ∧
    Cert 258048000 259096576 78875 79195 11 12 26593543 26698391 1332303127) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win132 : Holds (
    Cert 259096576 260145152 78557 78875 11 12 26698391 26802887 1525050308 ∧
    Cert 260145152 261193728 78242 78557 11 12 26802887 26907149 1423370183 ∧
    Cert 261193728 262242304 77929 78242 11 12 26907149 27011832 1078400856) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win133 : Holds (
    Cert 262242304 263290880 77618 77929 11 12 27011832 27116154 1569461430 ∧
    Cert 263290880 264339456 77311 77618 11 12 27116154 27220736 1385501874 ∧
    Cert 264339456 265388032 77005 77311 11 12 27220736 27325154 1445496958) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win134 : Holds (
    Cert 265388032 266436608 76702 77005 11 12 27325154 27429517 1369064083 ∧
    Cert 266436608 267485184 76401 76702 11 12 27429517 27533815 1346830189 ∧
    Cert 267485184 268533760 76103 76401 11 12 27533815 27638325 1351746380) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win135 : Holds (
    Cert 268533760 269582336 75807 76103 11 12 27638325 27742607 1412319024 ∧
    Cert 269582336 270630912 75513 75807 11 12 27742607 27847034 1500659371 ∧
    Cert 270630912 271679488 75222 75513 11 12 27847034 27950983 1311017885) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win136 : Holds (
    Cert 271679488 272728064 74933 75222 11 12 27950983 28055172 1484120905 ∧
    Cert 272728064 273776640 74646 74933 11 12 28055172 28159545 1405510134 ∧
    Cert 273776640 274825216 74361 74646 11 12 28159545 28263806 1523376395) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win137 : Holds (
    Cert 274825216 275873792 74078 74361 11 12 28263806 28368204 1302481494 ∧
    Cert 275873792 276922368 73798 74078 11 12 28368204 28472557 1250619280 ∧
    Cert 276922368 277970944 73519 73798 11 12 28472557 28576597 1369154719) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win138 : Holds (
    Cert 277970944 279019520 73243 73519 11 12 28576597 28680737 1288213337 ∧
    Cert 279019520 280068096 72969 73243 11 12 28680737 28784715 1379301425 ∧
    Cert 280068096 281116672 72697 72969 11 12 28784715 28888945 1442026177) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win139 : Holds (
    Cert 281116672 282165248 72426 72697 11 12 28888945 28992957 1157706831 ∧
    Cert 282165248 283213824 72158 72426 11 12 28992957 29096946 1277906912 ∧
    Cert 283213824 284262400 71892 72158 11 12 29096946 29201023 1224248547) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win140 : Holds (
    Cert 284262400 285310976 71628 71892 11 12 29201023 29304957 1316436509 ∧
    Cert 285310976 286359552 71366 71628 11 12 29304957 29408995 1115705763 ∧
    Cert 286359552 287408128 71105 71366 11 12 29408995 29512981 1148970667) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win141 : Holds (
    Cert 287408128 288456704 70847 71105 11 12 29512981 29617031 1360021933 ∧
    Cert 288456704 289505280 70590 70847 11 12 29617031 29720794 1394375723 ∧
    Cert 289505280 290553856 70335 70590 11 12 29720794 29824791 1280401782) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win142 : Holds (
    Cert 290553856 291602432 70083 70335 11 12 29824791 29928864 1434139022 ∧
    Cert 291602432 292651008 69831 70083 11 12 29928864 30032684 1199391734 ∧
    Cert 292651008 293699584 69582 69831 11 12 30032684 30136558 1323789269) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win143 : Holds (
    Cert 293699584 294748160 69335 69582 11 12 30136558 30240314 996274663 ∧
    Cert 294748160 295796736 69089 69335 11 12 30240314 30344463 1423679271 ∧
    Cert 295796736 296845312 68845 69089 11 12 30344463 30448134 1215841470) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win144 : Holds (
    Cert 296845312 297893888 68602 68845 11 12 30448134 30552269 1189574764 ∧
    Cert 297893888 298942464 68362 68602 11 12 30552269 30656094 1285353936 ∧
    Cert 298942464 299991040 68123 68362 11 12 30656094 30759646 1504847269) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win145 : Holds (
    Cert 299991040 301039616 67886 68123 11 12 30759646 30863556 1109159563 ∧
    Cert 301039616 302088192 67650 67886 11 12 30863556 30967649 1453020256 ∧
    Cert 302088192 303136768 67416 67650 11 12 30967649 31071106 1271846637) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win146 : Holds (
    Cert 303136768 304185344 67183 67416 11 12 31071106 31174890 964888240 ∧
    Cert 304185344 305233920 66953 67183 11 12 31174890 31278495 1311323198 ∧
    Cert 305233920 306282496 66723 66953 11 12 31278495 31382161 1096608524) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win147 : Holds (
    Cert 306282496 307331072 66496 66723 11 12 31382161 31485659 1225874460 ∧
    Cert 307331072 308379648 66270 66496 11 12 31485659 31589368 1324557133 ∧
    Cert 308379648 309428224 66045 66270 11 12 31589368 31692677 1233910280) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win148 : Holds (
    Cert 309428224 310476800 65822 66045 11 12 31692677 31796379 1142869914 ∧
    Cert 310476800 311525376 65601 65822 11 12 31796379 31899774 1242080631 ∧
    Cert 311525376 312573952 65380 65601 11 12 31899774 32003434 990593435) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win149 : Holds (
    Cert 312573952 313622528 65162 65380 11 12 32003434 32106948 1282369140 ∧
    Cert 313622528 314671104 64945 65162 11 12 32106948 32210662 1189915931 ∧
    Cert 314671104 315719680 64729 64945 11 12 32210662 32314078 1129462119) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win150 : Holds (
    Cert 315719680 316768256 64515 64729 11 12 32314078 32417340 1165121519 ∧
    Cert 316768256 317816832 64302 64515 11 12 32417340 32520835 1233630253 ∧
    Cert 317816832 318865408 64090 64302 11 12 32520835 32624507 1368045873) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win151 : Holds (
    Cert 318865408 319913984 63880 64090 11 12 32624507 32727887 1013011612 ∧
    Cert 319913984 320962560 63672 63880 11 12 32727887 32831383 1245279337 ∧
    Cert 320962560 322011136 63464 63672 11 12 32831383 32934578 1117803649) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win152 : Holds (
    Cert 322011136 323059712 63258 63464 11 12 32934578 33037992 1022631690 ∧
    Cert 323059712 324108288 63054 63258 11 12 33037992 33141369 1124948542 ∧
    Cert 324108288 325156864 62850 63054 11 12 33141369 33244839 1228107510) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win153 : Holds (
    Cert 325156864 326205440 62648 62850 11 12 33244839 33347993 1165337315 ∧
    Cert 326205440 327254016 62448 62648 11 12 33347993 33451491 1135587001 ∧
    Cert 327254016 328302592 62248 62448 11 12 33451491 33554669 1072078559) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win154 : Holds (
    Cert 328302592 329351168 62050 62248 11 12 33554669 33658032 1243433602 ∧
    Cert 329351168 330399744 61853 62050 11 12 33658032 33761411 1078880102 ∧
    Cert 330399744 331448320 61657 61853 11 12 33761411 33864834 1217267932) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win155 : Holds (
    Cert 331448320 332496896 61463 61657 11 12 33864834 33967874 1051461052 ∧
    Cert 332496896 333545472 61270 61463 11 12 33967874 34071175 1020520400 ∧
    Cert 333545472 334594048 61078 61270 11 12 34071175 34174224 1228352452) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win156 : Holds (
    Cert 334594048 335642624 60887 61078 11 12 34174224 34277523 1129263352 ∧
    Cert 335642624 336691200 60697 60887 11 12 34277523 34380735 1132986193 ∧
    Cert 336691200 337739776 60509 60697 11 12 34380735 34483657 1136111186) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win157 : Holds (
    Cert 337739776 338788352 60322 60509 11 12 34483657 34586567 1381364462 ∧
    Cert 338788352 339836928 60135 60322 11 12 34586567 34689821 1004497765 ∧
    Cert 339836928 340885504 59950 60135 11 12 34689821 34792797 1077055500) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win158 : Holds (
    Cert 340885504 341934080 59767 59950 11 12 34792797 34895726 1289240399 ∧
    Cert 341934080 342982656 59584 59767 11 12 34895726 34999129 908774888 ∧
    Cert 342982656 344031232 59402 59584 11 12 34999129 35102243 1051488392) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win159 : Holds (
    Cert 344031232 345079808 59222 59402 11 12 35102243 35205486 1054521196 ∧
    Cert 345079808 346128384 59042 59222 11 12 35205486 35308609 951845416 ∧
    Cert 346128384 347176960 58864 59042 11 12 35308609 35411403 1237647329) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win160 : Holds (
    Cert 347176960 348225536 58687 58864 11 12 35411403 35514714 1028272783 ∧
    Cert 348225536 349274112 58511 58687 11 12 35514714 35617409 1138062485 ∧
    Cert 349274112 350322688 58335 58511 11 12 35617409 35720434 1105701841) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win161 : Holds (
    Cert 350322688 351371264 58161 58335 11 12 35720434 35823546 965990714 ∧
    Cert 351371264 352419840 57988 58161 11 12 35823546 35926438 968697745 ∧
    Cert 352419840 353468416 57816 57988 11 12 35926438 36029311 1295178454) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win162 : Holds (
    Cert 353468416 354516992 57645 57816 11 12 36029311 36132319 1082478580 ∧
    Cert 354516992 355565568 57475 57645 11 12 36132319 36235133 976987507 ∧
    Cert 355565568 356614144 57306 57475 11 12 36235133 36338167 1125088617) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win163 : Holds (
    Cert 356614144 357662720 57138 57306 11 12 36338167 36440713 873359481 ∧
    Cert 357662720 358711296 56971 57138 11 12 36440713 36543522 1094832746 ∧
    Cert 358711296 359759872 56805 56971 11 12 36543522 36646447 951435879) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win164 : Holds (
    Cert 359759872 360808448 56640 56805 11 12 36646447 36749262 844104630 ∧
    Cert 360808448 361857024 56476 56640 11 12 36749262 36852207 1324877273 ∧
    Cert 361857024 362905600 56313 56476 11 12 36852207 36955027 885491098) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win165 : Holds (
    Cert 362905600 363954176 56151 56313 11 12 36955027 37057880 925119723 ∧
    Cert 363954176 365002752 55989 56151 11 12 37057880 37160303 1113010869 ∧
    Cert 365002752 366051328 55829 55989 11 12 37160303 37262934 1116264424) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win166 : Holds (
    Cert 366051328 367099904 55669 55829 11 12 37262934 37365678 970073224 ∧
    Cert 367099904 368148480 55511 55669 11 12 37365678 37468346 1010291373 ∧
    Cert 368148480 369197056 55353 55511 11 12 37468346 37571075 1050562259) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win167 : Holds (
    Cert 369197056 370245632 55196 55353 11 12 37571075 37673881 1091055496 ∧
    Cert 370245632 371294208 55041 55196 11 12 37673881 37776831 716734220 ∧
    Cert 371294208 372342784 54886 55041 11 12 37776831 37879319 1097116973) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win168 : Holds (
    Cert 372342784 373391360 54731 54886 11 12 37879319 37981696 948429099 ∧
    Cert 373391360 374439936 54578 54731 11 12 37981696 38084134 1026825575 ∧
    Cert 374439936 375488512 54426 54578 11 12 38084134 38186694 1258596734) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win169 : Holds (
    Cert 375488512 376537088 54274 54426 11 12 38186694 38289320 841200609 ∧
    Cert 376537088 377585664 54123 54274 11 12 38289320 38391794 996820884 ∧
    Cert 377585664 378634240 53974 54123 11 12 38391794 38494672 1076358565) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win170 : Holds (
    Cert 378634240 379682816 53824 53974 11 12 38494672 38597021 1002136123 ∧
    Cert 379682816 380731392 53676 53824 11 12 38597021 38699530 656887191 ∧
    Cert 380731392 381779968 53529 53676 11 12 38699530 38802223 968797432) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win171 : Holds (
    Cert 381779968 382828544 53382 53529 11 12 38802223 38904338 971322701 ∧
    Cert 382828544 383877120 53236 53382 11 12 38904338 39006867 1051515764 ∧
    Cert 383877120 384925696 53091 53236 11 12 39006867 39109591 1249904586) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win172 : Holds (
    Cert 384925696 385974272 52947 53091 11 12 39109591 39212123 900817449 ∧
    Cert 385974272 387022848 52804 52947 11 12 39212123 39314582 785372711 ∧
    Cert 387022848 388071424 52661 52804 11 12 39314582 39416920 1141743213) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win173 : Holds (
    Cert 388071424 389120000 52519 52661 11 12 39416920 39519398 710284201 ∧
    Cert 389120000 390168576 52378 52519 11 12 39519398 39621792 1068429660 ∧
    Cert 390168576 391217152 52238 52378 11 12 39621792 39724293 1071083566) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win174 : Holds (
    Cert 391217152 392265728 52098 52238 11 12 39724293 39826751 875062248 ∧
    Cert 392265728 393314304 51959 52098 11 12 39826751 39929387 1156495699 ∧
    Cert 393314304 394362880 51821 51959 11 12 39929387 40031633 839659734) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win175 : Holds (
    Cert 394362880 395411456 51683 51821 11 12 40031633 40134402 921941426 ∧
    Cert 395411456 396460032 51547 51683 11 12 40134402 40236655 642914369 ∧
    Cert 396460032 397508608 51411 51547 11 12 40236655 40338800 926502269) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win176 : Holds (
    Cert 397508608 398557184 51276 51411 11 12 40338800 40441345 807865068 ∧
    Cert 398557184 399605760 51141 51276 11 12 40441345 40543853 971718288 ∧
    Cert 399605760 400654336 51007 51141 11 12 40543853 40646069 1136709618) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win177 : Holds (
    Cert 400654336 401702912 50874 51007 11 12 40646069 40748118 976632356 ∧
    Cert 401702912 402751488 50742 50874 11 12 40748118 40850586 1060786992 ∧
    Cert 402751488 403800064 50610 50742 11 12 40850586 40952943 940670690) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win178 : Holds (
    Cert 403800064 404848640 50479 50610 11 12 40952943 41055265 1024927023 ∧
    Cert 404848640 405897216 50348 50479 11 12 41055265 41157466 863198308 ∧
    Cert 405897216 406945792 50219 50348 11 12 41157466 41259521 906679505) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win179 : Holds (
    Cert 406945792 407994368 50089 50219 11 12 41259521 41361891 950141693 ∧
    Cert 407994368 409042944 49961 50089 11 12 41361891 41464223 745471207 ∧
    Cert 409042944 410091520 49833 49961 11 12 41464223 41566214 1037946484) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win180 : Holds (
    Cert 410091520 411140096 49706 49833 11 12 41566214 41668266 790650050 ∧
    Cert 411140096 412188672 49580 49706 11 12 41668266 41770483 875989534 ∧
    Cert 412188672 413237248 49454 49580 11 12 41770483 41872602 1129197506) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win181 : Holds (
    Cert 413237248 414285824 49329 49454 11 12 41872602 41974781 964163874 ∧
    Cert 414285824 415334400 49204 49329 11 12 41974781 42076940 924681380 ∧
    Cert 415334400 416382976 49080 49204 11 12 42076940 42178858 842436940) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win182 : Holds (
    Cert 416382976 417431552 48957 49080 11 12 42178858 42281186 802512605 ∧
    Cert 417431552 418480128 48834 48957 11 12 42281186 42383153 804201734 ∧
    Cert 418480128 419528704 48712 48834 11 12 42383153 42485266 933594490) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win183 : Holds (
    Cert 419528704 420577280 48591 48712 11 12 42485266 42587393 723005546 ∧
    Cert 420577280 421625856 48470 48591 11 12 42587393 42689586 938017126 ∧
    Cert 421625856 422674432 48350 48470 11 12 42689586 42791507 940401485) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win184 : Holds (
    Cert 422674432 423723008 48230 48350 11 12 42791507 42893371 814126632 ∧
    Cert 423723008 424771584 48111 48230 11 12 42893371 42995483 858914799) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win185 : Holds (
    Cert 424771584 425295872 48052 48111 10 12 42995483 43046503 387131374) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win186 : Holds (
    Cert 425295872 425558016 48022 48052 9 12 43046503 43071966 172240300) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win187 : Holds (
    Cert 425558016 425689088 48007 48022 8 12 43071966 43084726 86156321) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win188 : Holds (
    Cert 425689088 425721856 48004 48007 6 12 43084726 43087903 43085493) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def lastWin : Holds (EndCert 21700 48004 43087903 203719605384) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem whole : Segment 4194304 425721856 21700 4520645 0 43087903 1447487310225 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (checked win0.ok) (checked win1.ok)) (merge (checked win2.ok.1) (checked win2.ok.2.1))) (merge (merge (checked win2.ok.2.2) (checked win3.ok.1)) (merge (checked win3.ok.2.1) (checked win3.ok.2.2)))) (merge (merge (merge (checked win4.ok.1) (checked win4.ok.2.1)) (merge (checked win4.ok.2.2) (checked win5.ok.1))) (merge (merge (checked win5.ok.2.1) (checked win5.ok.2.2)) (merge (checked win6.ok.1) (merge (checked win6.ok.2.1) (checked win6.ok.2.2)))))) (merge (merge (merge (merge (checked win7.ok.1) (checked win7.ok.2.1)) (merge (checked win7.ok.2.2) (checked win8.ok.1))) (merge (merge (checked win8.ok.2.1) (checked win8.ok.2.2)) (merge (checked win9.ok.1) (checked win9.ok.2.1)))) (merge (merge (merge (checked win9.ok.2.2) (checked win10.ok.1)) (merge (checked win10.ok.2.1) (checked win10.ok.2.2))) (merge (merge (checked win11.ok.1) (checked win11.ok.2.1)) (merge (checked win11.ok.2.2) (merge (checked win12.ok.1) (checked win12.ok.2.1))))))) (merge (merge (merge (merge (merge (checked win12.ok.2.2) (checked win13.ok.1)) (merge (checked win13.ok.2.1) (checked win13.ok.2.2))) (merge (merge (checked win14.ok.1) (checked win14.ok.2.1)) (merge (checked win14.ok.2.2) (checked win15.ok.1)))) (merge (merge (merge (checked win15.ok.2.1) (checked win15.ok.2.2)) (merge (checked win16.ok.1) (checked win16.ok.2.1))) (merge (merge (checked win16.ok.2.2) (checked win17.ok.1)) (merge (checked win17.ok.2.1) (merge (checked win17.ok.2.2) (checked win18.ok.1)))))) (merge (merge (merge (merge (checked win18.ok.2.1) (checked win18.ok.2.2)) (merge (checked win19.ok.1) (checked win19.ok.2.1))) (merge (merge (checked win19.ok.2.2) (checked win20.ok.1)) (merge (checked win20.ok.2.1) (checked win20.ok.2.2)))) (merge (merge (merge (checked win21.ok.1) (checked win21.ok.2.1)) (merge (checked win21.ok.2.2) (checked win22.ok))) (merge (merge (checked win23.ok.1) (checked win23.ok.2.1)) (merge (checked win23.ok.2.2) (merge (checked win24.ok.1) (checked win24.ok.2.1)))))))) (merge (merge (merge (merge (merge (merge (checked win24.ok.2.2) (checked win25.ok.1)) (merge (checked win25.ok.2.1) (checked win25.ok.2.2))) (merge (merge (checked win26.ok.1) (checked win26.ok.2.1)) (merge (checked win26.ok.2.2) (checked win27.ok.1)))) (merge (merge (merge (checked win27.ok.2.1) (checked win27.ok.2.2)) (merge (checked win28.ok.1) (checked win28.ok.2.1))) (merge (merge (checked win28.ok.2.2) (checked win29.ok.1)) (merge (checked win29.ok.2.1) (merge (checked win29.ok.2.2) (checked win30.ok.1)))))) (merge (merge (merge (merge (checked win30.ok.2.1) (checked win30.ok.2.2)) (merge (checked win31.ok.1) (checked win31.ok.2.1))) (merge (merge (checked win31.ok.2.2) (checked win32.ok.1)) (merge (checked win32.ok.2.1) (checked win32.ok.2.2)))) (merge (merge (merge (checked win33.ok.1) (checked win33.ok.2.1)) (merge (checked win33.ok.2.2) (checked win34.ok.1))) (merge (merge (checked win34.ok.2.1) (checked win34.ok.2.2)) (merge (checked win35.ok.1) (merge (checked win35.ok.2.1) (checked win35.ok.2.2))))))) (merge (merge (merge (merge (merge (checked win36.ok.1) (checked win36.ok.2.1)) (merge (checked win36.ok.2.2) (checked win37.ok.1))) (merge (merge (checked win37.ok.2.1) (checked win37.ok.2.2)) (merge (checked win38.ok.1) (checked win38.ok.2.1)))) (merge (merge (merge (checked win38.ok.2.2) (checked win39.ok.1)) (merge (checked win39.ok.2.1) (checked win39.ok.2.2))) (merge (merge (checked win40.ok.1) (checked win40.ok.2.1)) (merge (checked win40.ok.2.2) (merge (checked win41.ok.1) (checked win41.ok.2.1)))))) (merge (merge (merge (merge (checked win41.ok.2.2) (checked win42.ok.1)) (merge (checked win42.ok.2.1) (checked win42.ok.2.2))) (merge (merge (checked win43.ok.1) (checked win43.ok.2.1)) (merge (checked win43.ok.2.2) (checked win44.ok)))) (merge (merge (merge (checked win45.ok.1) (checked win45.ok.2.1)) (merge (checked win45.ok.2.2) (checked win46.ok.1))) (merge (merge (checked win46.ok.2.1) (checked win46.ok.2.2)) (merge (checked win47.ok.1) (merge (checked win47.ok.2.1) (checked win47.ok.2.2))))))))) (merge (merge (merge (merge (merge (merge (merge (checked win48.ok.1) (checked win48.ok.2.1)) (merge (checked win48.ok.2.2) (checked win49.ok.1))) (merge (merge (checked win49.ok.2.1) (checked win49.ok.2.2)) (merge (checked win50.ok.1) (checked win50.ok.2.1)))) (merge (merge (merge (checked win50.ok.2.2) (checked win51.ok.1)) (merge (checked win51.ok.2) (checked win52.ok.1))) (merge (merge (checked win52.ok.2.1) (checked win52.ok.2.2)) (merge (checked win53.ok.1) (merge (checked win53.ok.2.1) (checked win53.ok.2.2)))))) (merge (merge (merge (merge (checked win54.ok.1) (checked win54.ok.2.1)) (merge (checked win54.ok.2.2) (checked win55.ok.1))) (merge (merge (checked win55.ok.2.1) (checked win55.ok.2.2)) (merge (checked win56.ok.1) (checked win56.ok.2)))) (merge (merge (merge (checked win57.ok.1) (checked win57.ok.2.1)) (merge (checked win57.ok.2.2) (checked win58.ok.1))) (merge (merge (checked win58.ok.2.1) (checked win58.ok.2.2)) (merge (checked win59.ok) (merge (checked win60.ok.1) (checked win60.ok.2.1))))))) (merge (merge (merge (merge (merge (checked win60.ok.2.2) (checked win61.ok.1)) (merge (checked win61.ok.2.1) (checked win61.ok.2.2))) (merge (merge (checked win62.ok.1) (checked win62.ok.2.1)) (merge (checked win62.ok.2.2) (checked win63.ok.1)))) (merge (merge (merge (checked win63.ok.2.1) (checked win63.ok.2.2)) (merge (checked win64.ok.1) (checked win64.ok.2.1))) (merge (merge (checked win64.ok.2.2) (checked win65.ok.1)) (merge (checked win65.ok.2.1) (merge (checked win65.ok.2.2) (checked win66.ok.1)))))) (merge (merge (merge (merge (checked win66.ok.2.1) (checked win66.ok.2.2)) (merge (checked win67.ok.1) (checked win67.ok.2.1))) (merge (merge (checked win67.ok.2.2) (checked win68.ok.1)) (merge (checked win68.ok.2.1) (checked win68.ok.2.2)))) (merge (merge (merge (checked win69.ok.1) (checked win69.ok.2.1)) (merge (checked win69.ok.2.2) (checked win70.ok.1))) (merge (merge (checked win70.ok.2.1) (checked win70.ok.2.2)) (merge (checked win71.ok.1) (merge (checked win71.ok.2.1) (checked win71.ok.2.2)))))))) (merge (merge (merge (merge (merge (merge (checked win72.ok.1) (checked win72.ok.2.1)) (merge (checked win72.ok.2.2) (checked win73.ok.1))) (merge (merge (checked win73.ok.2.1) (checked win73.ok.2.2)) (merge (checked win74.ok.1) (checked win74.ok.2.1)))) (merge (merge (merge (checked win74.ok.2.2) (checked win75.ok.1)) (merge (checked win75.ok.2.1) (checked win75.ok.2.2))) (merge (merge (checked win76.ok.1) (checked win76.ok.2.1)) (merge (checked win76.ok.2.2) (merge (checked win77.ok.1) (checked win77.ok.2.1)))))) (merge (merge (merge (merge (checked win77.ok.2.2) (checked win78.ok.1)) (merge (checked win78.ok.2.1) (checked win78.ok.2.2))) (merge (merge (checked win79.ok.1) (checked win79.ok.2.1)) (merge (checked win79.ok.2.2) (checked win80.ok.1)))) (merge (merge (merge (checked win80.ok.2.1) (checked win80.ok.2.2)) (merge (checked win81.ok.1) (checked win81.ok.2.1))) (merge (merge (checked win81.ok.2.2) (checked win82.ok.1)) (merge (checked win82.ok.2.1) (merge (checked win82.ok.2.2) (checked win83.ok.1))))))) (merge (merge (merge (merge (merge (checked win83.ok.2.1) (checked win83.ok.2.2)) (merge (checked win84.ok.1) (checked win84.ok.2.1))) (merge (merge (checked win84.ok.2.2) (checked win85.ok.1)) (merge (checked win85.ok.2.1) (checked win85.ok.2.2)))) (merge (merge (merge (checked win86.ok.1) (checked win86.ok.2.1)) (merge (checked win86.ok.2.2) (checked win87.ok.1))) (merge (merge (checked win87.ok.2.1) (checked win87.ok.2.2)) (merge (checked win88.ok.1) (merge (checked win88.ok.2.1) (checked win88.ok.2.2)))))) (merge (merge (merge (merge (checked win89.ok.1) (checked win89.ok.2.1)) (merge (checked win89.ok.2.2) (checked win90.ok.1))) (merge (merge (checked win90.ok.2.1) (checked win90.ok.2.2)) (merge (checked win91.ok.1) (merge (checked win91.ok.2.1) (checked win91.ok.2.2))))) (merge (merge (merge (checked win92.ok.1) (checked win92.ok.2.1)) (merge (checked win92.ok.2.2) (checked win93.ok.1))) (merge (merge (checked win93.ok.2.1) (checked win93.ok.2.2)) (merge (checked win94.ok.1) (merge (checked win94.ok.2.1) (checked win94.ok.2.2)))))))))) (merge (merge (merge (merge (merge (merge (merge (merge (checked win95.ok.1) (checked win95.ok.2.1)) (merge (checked win95.ok.2.2) (checked win96.ok.1))) (merge (merge (checked win96.ok.2.1) (checked win96.ok.2.2)) (merge (checked win97.ok.1) (checked win97.ok.2.1)))) (merge (merge (merge (checked win97.ok.2.2) (checked win98.ok.1)) (merge (checked win98.ok.2.1) (checked win98.ok.2.2))) (merge (merge (checked win99.ok.1) (checked win99.ok.2.1)) (merge (checked win99.ok.2.2) (merge (checked win100.ok.1) (checked win100.ok.2.1)))))) (merge (merge (merge (merge (checked win100.ok.2.2) (checked win101.ok.1)) (merge (checked win101.ok.2.1) (checked win101.ok.2.2))) (merge (merge (checked win102.ok.1) (checked win102.ok.2.1)) (merge (checked win102.ok.2.2) (checked win103.ok.1)))) (merge (merge (merge (checked win103.ok.2.1) (checked win103.ok.2.2)) (merge (checked win104.ok.1) (checked win104.ok.2.1))) (merge (merge (checked win104.ok.2.2) (checked win105.ok.1)) (merge (checked win105.ok.2.1) (merge (checked win105.ok.2.2) (checked win106.ok.1))))))) (merge (merge (merge (merge (merge (checked win106.ok.2.1) (checked win106.ok.2.2)) (merge (checked win107.ok.1) (checked win107.ok.2.1))) (merge (merge (checked win107.ok.2.2) (checked win108.ok.1)) (merge (checked win108.ok.2.1) (checked win108.ok.2.2)))) (merge (merge (merge (checked win109.ok.1) (checked win109.ok.2.1)) (merge (checked win109.ok.2.2) (checked win110.ok.1))) (merge (merge (checked win110.ok.2.1) (checked win110.ok.2.2)) (merge (checked win111.ok.1) (merge (checked win111.ok.2.1) (checked win111.ok.2.2)))))) (merge (merge (merge (merge (checked win112.ok.1) (checked win112.ok.2.1)) (merge (checked win112.ok.2.2) (checked win113.ok.1))) (merge (merge (checked win113.ok.2.1) (checked win113.ok.2.2)) (merge (checked win114.ok.1) (checked win114.ok.2.1)))) (merge (merge (merge (checked win114.ok.2.2) (checked win115.ok.1)) (merge (checked win115.ok.2.1) (checked win115.ok.2.2))) (merge (merge (checked win116.ok.1) (checked win116.ok.2.1)) (merge (checked win116.ok.2.2) (merge (checked win117.ok.1) (checked win117.ok.2.1)))))))) (merge (merge (merge (merge (merge (merge (checked win117.ok.2.2) (checked win118.ok.1)) (merge (checked win118.ok.2.1) (checked win118.ok.2.2))) (merge (merge (checked win119.ok.1) (checked win119.ok.2.1)) (merge (checked win119.ok.2.2) (checked win120.ok.1)))) (merge (merge (merge (checked win120.ok.2.1) (checked win120.ok.2.2)) (merge (checked win121.ok.1) (checked win121.ok.2.1))) (merge (merge (checked win121.ok.2.2) (checked win122.ok.1)) (merge (checked win122.ok.2.1) (merge (checked win122.ok.2.2) (checked win123.ok.1)))))) (merge (merge (merge (merge (checked win123.ok.2.1) (checked win123.ok.2.2)) (merge (checked win124.ok.1) (checked win124.ok.2.1))) (merge (merge (checked win124.ok.2.2) (checked win125.ok.1)) (merge (checked win125.ok.2.1) (checked win125.ok.2.2)))) (merge (merge (merge (checked win126.ok.1) (checked win126.ok.2.1)) (merge (checked win126.ok.2.2) (checked win127.ok.1))) (merge (merge (checked win127.ok.2.1) (checked win127.ok.2.2)) (merge (checked win128.ok.1) (merge (checked win128.ok.2.1) (checked win128.ok.2.2))))))) (merge (merge (merge (merge (merge (checked win129.ok.1) (checked win129.ok.2.1)) (merge (checked win129.ok.2.2) (checked win130.ok.1))) (merge (merge (checked win130.ok.2.1) (checked win130.ok.2.2)) (merge (checked win131.ok.1) (checked win131.ok.2.1)))) (merge (merge (merge (checked win131.ok.2.2) (checked win132.ok.1)) (merge (checked win132.ok.2.1) (checked win132.ok.2.2))) (merge (merge (checked win133.ok.1) (checked win133.ok.2.1)) (merge (checked win133.ok.2.2) (merge (checked win134.ok.1) (checked win134.ok.2.1)))))) (merge (merge (merge (merge (checked win134.ok.2.2) (checked win135.ok.1)) (merge (checked win135.ok.2.1) (checked win135.ok.2.2))) (merge (merge (checked win136.ok.1) (checked win136.ok.2.1)) (merge (checked win136.ok.2.2) (merge (checked win137.ok.1) (checked win137.ok.2.1))))) (merge (merge (merge (checked win137.ok.2.2) (checked win138.ok.1)) (merge (checked win138.ok.2.1) (checked win138.ok.2.2))) (merge (merge (checked win139.ok.1) (checked win139.ok.2.1)) (merge (checked win139.ok.2.2) (merge (checked win140.ok.1) (checked win140.ok.2.1))))))))) (merge (merge (merge (merge (merge (merge (merge (checked win140.ok.2.2) (checked win141.ok.1)) (merge (checked win141.ok.2.1) (checked win141.ok.2.2))) (merge (merge (checked win142.ok.1) (checked win142.ok.2.1)) (merge (checked win142.ok.2.2) (checked win143.ok.1)))) (merge (merge (merge (checked win143.ok.2.1) (checked win143.ok.2.2)) (merge (checked win144.ok.1) (checked win144.ok.2.1))) (merge (merge (checked win144.ok.2.2) (checked win145.ok.1)) (merge (checked win145.ok.2.1) (merge (checked win145.ok.2.2) (checked win146.ok.1)))))) (merge (merge (merge (merge (checked win146.ok.2.1) (checked win146.ok.2.2)) (merge (checked win147.ok.1) (checked win147.ok.2.1))) (merge (merge (checked win147.ok.2.2) (checked win148.ok.1)) (merge (checked win148.ok.2.1) (checked win148.ok.2.2)))) (merge (merge (merge (checked win149.ok.1) (checked win149.ok.2.1)) (merge (checked win149.ok.2.2) (checked win150.ok.1))) (merge (merge (checked win150.ok.2.1) (checked win150.ok.2.2)) (merge (checked win151.ok.1) (merge (checked win151.ok.2.1) (checked win151.ok.2.2))))))) (merge (merge (merge (merge (merge (checked win152.ok.1) (checked win152.ok.2.1)) (merge (checked win152.ok.2.2) (checked win153.ok.1))) (merge (merge (checked win153.ok.2.1) (checked win153.ok.2.2)) (merge (checked win154.ok.1) (checked win154.ok.2.1)))) (merge (merge (merge (checked win154.ok.2.2) (checked win155.ok.1)) (merge (checked win155.ok.2.1) (checked win155.ok.2.2))) (merge (merge (checked win156.ok.1) (checked win156.ok.2.1)) (merge (checked win156.ok.2.2) (merge (checked win157.ok.1) (checked win157.ok.2.1)))))) (merge (merge (merge (merge (checked win157.ok.2.2) (checked win158.ok.1)) (merge (checked win158.ok.2.1) (checked win158.ok.2.2))) (merge (merge (checked win159.ok.1) (checked win159.ok.2.1)) (merge (checked win159.ok.2.2) (checked win160.ok.1)))) (merge (merge (merge (checked win160.ok.2.1) (checked win160.ok.2.2)) (merge (checked win161.ok.1) (checked win161.ok.2.1))) (merge (merge (checked win161.ok.2.2) (checked win162.ok.1)) (merge (checked win162.ok.2.1) (merge (checked win162.ok.2.2) (checked win163.ok.1)))))))) (merge (merge (merge (merge (merge (merge (checked win163.ok.2.1) (checked win163.ok.2.2)) (merge (checked win164.ok.1) (checked win164.ok.2.1))) (merge (merge (checked win164.ok.2.2) (checked win165.ok.1)) (merge (checked win165.ok.2.1) (checked win165.ok.2.2)))) (merge (merge (merge (checked win166.ok.1) (checked win166.ok.2.1)) (merge (checked win166.ok.2.2) (checked win167.ok.1))) (merge (merge (checked win167.ok.2.1) (checked win167.ok.2.2)) (merge (checked win168.ok.1) (merge (checked win168.ok.2.1) (checked win168.ok.2.2)))))) (merge (merge (merge (merge (checked win169.ok.1) (checked win169.ok.2.1)) (merge (checked win169.ok.2.2) (checked win170.ok.1))) (merge (merge (checked win170.ok.2.1) (checked win170.ok.2.2)) (merge (checked win171.ok.1) (checked win171.ok.2.1)))) (merge (merge (merge (checked win171.ok.2.2) (checked win172.ok.1)) (merge (checked win172.ok.2.1) (checked win172.ok.2.2))) (merge (merge (checked win173.ok.1) (checked win173.ok.2.1)) (merge (checked win173.ok.2.2) (merge (checked win174.ok.1) (checked win174.ok.2.1))))))) (merge (merge (merge (merge (merge (checked win174.ok.2.2) (checked win175.ok.1)) (merge (checked win175.ok.2.1) (checked win175.ok.2.2))) (merge (merge (checked win176.ok.1) (checked win176.ok.2.1)) (merge (checked win176.ok.2.2) (checked win177.ok.1)))) (merge (merge (merge (checked win177.ok.2.1) (checked win177.ok.2.2)) (merge (checked win178.ok.1) (checked win178.ok.2.1))) (merge (merge (checked win178.ok.2.2) (checked win179.ok.1)) (merge (checked win179.ok.2.1) (merge (checked win179.ok.2.2) (checked win180.ok.1)))))) (merge (merge (merge (merge (checked win180.ok.2.1) (checked win180.ok.2.2)) (merge (checked win181.ok.1) (checked win181.ok.2.1))) (merge (merge (checked win181.ok.2.2) (checked win182.ok.1)) (merge (checked win182.ok.2.1) (merge (checked win182.ok.2.2) (checked win183.ok.1))))) (merge (merge (merge (checked win183.ok.2.1) (checked win183.ok.2.2)) (merge (checked win184.ok.1) (checked win184.ok.2))) (merge (merge (checked win185.ok) (checked win186.ok)) (merge (checked win187.ok) (merge (checked win188.ok) (endpoint lastWin.ok)))))))))))

private theorem result :
    primeSum 21700 4520645 (score (Nat.primeCounting' 8388608)) = 1447487310225 :=
  finish (A:=4194304) (by decide) whole

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251484
-- We adapt the block rearrangement of @7fff-zip and @absane to an upper cutoff.

private lemma tele (W lo n : ℕ) :
    ∑ b ∈ Ico lo (lo + n), (Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) =
      Nat.primeCounting' ((lo + n) * W) - Nat.primeCounting' (lo * W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    have h1 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo ≤ lo + n by omega))
    have h2 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo + n ≤ lo + n + 1 by omega))
    omega

private lemma single (W lo hi q T : ℕ) (hlo : lo ≤ q) (hhi : q < hi)
    (hT : Nat.primeCounting' (q * W) ≤ T) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) * (if b < q then 1 else 0)
        + (if q = b then T - Nat.primeCounting' (b * W) else 0))
      = T - Nat.primeCounting' (lo * W) := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)]
  have cut : (Ico lo hi).filter (fun b => b < q) = Ico lo (lo + (q - lo)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have e1 : ∑ b ∈ Ico lo hi,
      (Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) * (if b < q then 1 else 0)
      = Nat.primeCounting' (q * W) - Nat.primeCounting' (lo * W) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, cut, tele, show lo + (q - lo) = q by omega]
  rw [e1]
  have mono := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W hlo)
  omega

private lemma swap_sum (S I : Finset ℕ) (c q : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ b ∈ I, (c b * (S.filter (fun p => b < q p)).card + ∑ p ∈ S.filter (fun p => q p = b), g p b)
      = ∑ p ∈ S, ∑ b ∈ I, (c b * (if b < q p then 1 else 0) + (if q p = b then g p b else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter, Finset.sum_filter]

private lemma clipped (lo hi t : ℕ) (hl : lo ≤ hi) (hq : lo ≤ t/65536) (ht : 2 < t) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (if b < t/65536 then 1 else 0)
        + (if t/65536 = b then Nat.primeCounting t - Nat.primeCounting' (b*65536) else 0))
      = Nat.primeCounting' (2 * min (hi*32768) ((t+1)/2)) - Nat.primeCounting' (lo*65536) := by
  by_cases h : t/65536 < hi
  · have hmin : (t+1)/2 ≤ hi*32768 := by omega
    have hu : t/65536*65536 ≤ t+1 := by omega
    rw [min_eq_right hmin, ← count_half ht]
    exact single 65536 lo hi _ _ hq h (Nat.monotone_primeCounting' hu)
  · have hmin : hi*32768 ≤ (t+1)/2 := by omega
    rw [min_eq_left hmin, show 2*(hi*32768) = hi*65536 by omega]
    have eq := tele 65536 lo (hi-lo)
    rw [Nat.add_sub_of_le hl] at eq
    refine Eq.trans ?_ eq
    apply Finset.sum_congr rfl
    intro b hb
    have h1 := (mem_Ico.mp hb).2
    rw [if_pos (show b < t/65536 by omega), if_neg (show t/65536 ≠ b by omega), mul_one, add_zero]

private theorem solve :
  ∑ b ∈ Finset.Ico 128 12992,
    ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066/p/65536)).card
      + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066/p/65536 = b),
          (Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)))
    = 1447487310225 := by
  let S := (Nat.primesLE 9041289).filter (43399 < ·)
  let q := fun p => 81744924555066 / p / 65536
  let c := fun b : ℕ => Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)
  let g := fun p b : ℕ => Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)
  refine (swap_sum S (Ico 128 12992) c q g).trans ?_
  refine Eq.trans ?_ result
  symm
  rw [primeSum, ← sum_filter]
  apply sum_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [S,mem_filter,Nat.mem_primesLE,mem_Ico] at hi ⊢
    exact ⟨⟨by omega,hi.2⟩,by omega⟩
  · intro i _ j _ e
    omega
  · intro p hp
    simp only [S,mem_filter,Nat.mem_primesLE] at hp
    have hp2 : p % 2 = 1 := by
      rcases hp.1.2.eq_two_or_odd with h | h <;> omega
    refine ⟨p/2,?_,by omega⟩
    simp only [mem_filter,mem_Ico]
    rw [show 2*(p/2)+1 = p by omega]
    exact ⟨⟨by omega,by omega⟩,hp.1.2⟩
  · intro i hi
    simp only [mem_filter,mem_Ico] at hi
    have ht : 8388608 ≤ 81744924555066 / (2*i+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq : 128 ≤ 81744924555066 / (2*i+1) / 65536 := by omega
    exact (clipped 128 12992 _ (by decide) hq (by omega)).symm

end OMA.LowerBand

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1.H2 :=
  OMA.LowerBand.solve
