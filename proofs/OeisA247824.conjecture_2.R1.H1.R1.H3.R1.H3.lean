import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1
import Mathlib
/-!
# The middle band of prime-rank queries

The packed table contains the odd primes below 38000. A second, much
smaller sieve certifies that no possible least prime factor is skipped.
Each segment intersects the complements of periodic masks, one mask per
table entry. Its bits give the prime indicator on an interval of odds.

We count bits in residue classes modulo 24 by reducing the resulting
integers modulo 2^24 - 1. Prefix counts answer all the rank queries
inside the segment using the same sieve. Each checked segment supplies
the initial rank for the next one.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H4.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/255018
-- Periodic mask and modular popcount lemmas by @tushargupta-hy,
-- via @Chengrui2022. We use a packed divisor table and evaluate a
-- batch of rank queries per segment.

namespace OMA.MiddleBand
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

private def pp : Nat := 0x946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b000700050003
private def pAt (j : Nat) : Nat := Nat.land (Nat.shiftRight pp (Nat.mul 16 j)) 65535

private def valid : Nat → Nat → Bool
  | 0, j => cond (Nat.blt j 4016)
      (Nat.ble 3 (pAt j) && Nat.blt (pAt j) 38000 && Nat.beq (Nat.mod (pAt j) 2) 1) true
  | d+1, j => valid d j && valid d (j + 2^d)

private theorem valid_sound (d : Nat) : ∀ j k, valid d j = true →
    j ≤ k → k < j+2^d → k < 4016 →
    3 ≤ pAt k ∧ pAt k < 38000 ∧ pAt k % 2 = 1 := by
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

private theorem pAt_valid (k : ℕ) (hk : k < 4016) :
    3 ≤ pAt k ∧ pAt k < 38000 ∧ pAt k % 2 = 1 :=
  valid_sound 12 0 k valid_check.ok (by omega) (by omega) hk

private def table : Nat → Nat → Nat
  | 0, j => cond (Nat.blt j 4016) (Nat.shiftLeft 1 (pAt j)) 0
  | d+1, j => Nat.lor (table d j) (table d (j + 2^d))

private theorem table_sound (d : Nat) : ∀ j p, (table d j).testBit p = true →
    ∃ k, k < 4016 ∧ pAt k = p := by
  induction d with
  | zero =>
    intro j p h
    rw [table] at h
    cases hj : Nat.blt j 4016 with
    | false => simp [hj] at h
    | true =>
      have e : Nat.shiftLeft 1 (pAt j) = 2 ^ pAt j := by
        show 1 <<< pAt j = _
        rw [Nat.shiftLeft_eq, one_mul]
      rw [hj, cond_true, e, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨j, Nat.blt_eq.mp hj, h⟩
  | succ d ih =>
    intro j p h
    rw [table] at h
    change (table d j ||| table d (j+2^d)).testBit p = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (ih _ p) (ih _ p)

private def composite : Nat → Nat
  | 0 => 7
  | d+1 => Nat.lor (composite d) (Nat.shiftLeft
      (periodic (d+2) (Nat.log2 (38000 / (d+2)) + 1)) (2*(d+2)))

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
    change (composite d ||| (periodic (d+2) (Nat.log2 (38000 / (d+2)) + 1) <<< (2*(d+2)))).testBit p = false
    rw [Nat.testBit_or, ih, Bool.false_or, Nat.testBit_shiftLeft, testBit_periodic (by omega)]
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h, -, hd⟩
    have he : d+2 ∣ p := by
      have := dvd_add (Nat.dvd_of_mod_eq_zero hd) (show d+2 ∣ 2*(d+2) from dvd_mul_left _ _)
      rwa [Nat.sub_add_cancel h] at this
    rcases hp.eq_one_or_self_of_dvd _ he with h' | h' <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def coverage : Holds (((table 12 0 ||| composite 211) &&& (2^38000-1)) = 2^38000-1) :=
  ⟨by decide +kernel⟩

private theorem pAt_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hb : p < 38000) :
    ∃ k, k < 4016 ∧ pAt k = p := by
  have h := congrArg (fun n : Nat => n.testBit p) coverage.ok
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hb, Bool.and_true, composite_sound p hp hp3, Bool.or_false] at h
  exact table_sound 12 0 p h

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
  | 0, j => cond (Nat.blt j 4016) (comp A S (pAt j)) 0
  | d+1, j =>
    cond (Nat.blt j 4016)
      (Nat.lor (mask A S d j) (mask A S d (Nat.add j (Nat.shiftLeft 1 d)))) 0

private theorem mask_spec {A S i : ℕ} (hi : i < S) (d : Nat) : ∀ j,
    ((mask A S d j).testBit i = false ↔
     ∀ k, j ≤ k → k < j+2^d → k < 4016 → ¬pAt k ∣ 2*(A+i)+1) := by
  induction d with
  | zero =>
    intro j
    by_cases h : j < 4016
    · rw [mask, Nat.blt_eq.mpr h, cond_true, comp_spec (pAt_valid j h).2.2 hi]
      simp only [pow_zero]
      constructor
      · intro hn k l r _
        have : k = j := by omega
        rwa [this]
      · exact fun hn => hn j le_rfl (by omega) h
    · have hj : Nat.blt j 4016 = false := Bool.eq_false_iff.mpr (fun hh => h (Nat.blt_eq.mp hh))
      rw [mask, hj, cond_false, Nat.zero_testBit]
      exact iff_of_true rfl (by intros; omega)
  | succ d ih =>
    intro j
    rw [mask]
    cases h : Nat.blt j 4016 with
    | false =>
      have hj' : ¬ j < 4016 := fun hj0 => by rw [Nat.blt_eq.mpr hj0] at h; contradiction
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


private def tab (A S : Nat) : Nat :=
  Nat.xor (Nat.land (mask A S 12 0) (Nat.sub (Nat.shiftLeft 1 S) 1)) (Nat.sub (Nat.shiftLeft 1 S) 1)

private theorem tab_spec {A S i : ℕ} (hA : 38000 ≤ 2*A) (hB : 2*(A+S) < 38000^2) (hi : i < S) :
    (tab A S).testBit i = true ↔ Nat.Prime (2*(A+i)+1) := by
  have e : Nat.shiftLeft 1 S = 2^S := by
    show 1 <<< S = _
    rw [Nat.shiftLeft_eq, one_mul]
  have t : tab A S = (mask A S 12 0 &&& (2^S - 1)) ^^^ (2^S - 1) := by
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
    have hd : p ∣ 2*(A+i)+1 := Nat.minFac_dvd _
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      by_contra hc
      have h2 : p = 2 := by omega
      rw [h2] at hd
      omega
    have hpB : p < 38000 := by
      have h1 : p^2 ≤ 2*(A+i)+1 := Nat.minFac_sq_le_self (by omega) hn
      by_contra! hc
      have : 38000^2 ≤ p^2 := Nat.pow_le_pow_left hc _
      omega
    obtain ⟨j, hj, he⟩ := pAt_prime p hp hp3 hpB
    rw [← he] at hd
    exact hf j (by omega) (by omega) hj hd
  · intro hp k _ _ hk
    obtain ⟨h1,h2,_⟩ := pAt_valid k hk
    exact (Nat.prime_def_lt'.mp hp).2 _ (by omega) (by omega)

private def pop (t x : Nat) : Nat :=
  Nat.mod (classSum (Nat.land t (Nat.sub (Nat.shiftLeft 1 x) 1)) 24 16 24) 16777215

private theorem pop_spec {t x : ℕ} (hx : x ≤ 1048576) :
    pop t x = ((range x).filter (fun j => t.testBit j)).card := by
  have he : Nat.shiftLeft 1 x = 2^x := by
    show 1 <<< x = _
    rw [Nat.shiftLeft_eq, one_mul]
  have hm := classSum_count (s := t &&& (2^x-1)) (g:=24) (W:=16) (M:=16777215)
    (by decide) (by decide +kernel)
  have eq : cntBits (t &&& (2^x-1)) (24*2^16) = ((range x).filter (fun j => t.testBit j)).card := by
    unfold cntBits
    refine congrArg Finset.card ?_
    ext i
    simp only [mem_filter, mem_range, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.2.2,h.2.1⟩
    · exact fun h => ⟨by omega,h.2,h.1⟩
  have lt : ((range x).filter (fun j => t.testBit j)).card < 16777215 := by
    have := card_filter_le (range x) (fun j => t.testBit j = true)
    rw [card_range] at this
    omega
  rw [eq] at hm
  change classSum (t &&& (2^x-1)) 24 16 24 % 16777215 = _ % 16777215 at hm
  rw [Nat.mod_eq_of_lt lt] at hm
  unfold pop
  rw [he]
  exact hm

private theorem count_seg {A S x : ℕ} (hA : 38000 ≤ 2*A) (hB : 2*(A+S) < 38000^2)
    (hS : S ≤ 1048576) (hx : x ≤ S) :
    Nat.primeCounting' (2*(A+x)) = Nat.primeCounting' (2*A) + pop (tab A S) x := by
  rw [pop_spec (hx.trans hS), mul_add, Nat.primeCounting',
    Nat.count_add, Nat.count_eq_card_filter_range (fun k => Nat.Prime (2*A+k))]
  refine congrArg (Nat.count Nat.Prime (2*A) + ·) ?_
  symm
  apply card_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    have := (tab_spec hA hB (hi.1.trans_le hx)).mp hi.2
    exact ⟨by omega, by rwa [show 2*A+(2*i+1) = 2*(A+i)+1 by omega]⟩
  · intro i _ j _ h; omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    have hj2 : j%2 = 1 := by
      rcases hj.2.eq_two_or_odd with h | h <;> omega
    refine ⟨j/2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, (tab_spec hA hB (by omega)).mpr ?_⟩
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


private def cut (p : ℕ) : ℕ := min 704643072 (Nat.div (Nat.add (Nat.div 81744924555066 p) 1) 2)
private def score (z p : ℕ) : ℕ :=
  Nat.primeCounting' (2*cut p) - z

private def inside (A B : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => Nat.ble A (cut p) && Nat.ble (cut p) B && inside A B ps

private def localSum (s A c : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.add c (pop s (Nat.sub (cut p) A))) (localSum s A c ps)

private def Segment (A B c d : ℕ) (ps : List ℕ) (v : ℕ) : Prop :=
  ∀ z, Nat.primeCounting' (2*A) = z + c →
    Nat.primeCounting' (2*B) = z + d ∧
      (ps.map (score z)).sum = v

private def Cert (A B c d : ℕ) (ps : List ℕ) (v : ℕ) : Prop :=
  38000 ≤ 2*A ∧ A ≤ B ∧ 2*B < 38000^2 ∧ B-A ≤ 1048576 ∧ inside A B ps = true ∧
    c + pop (tab A (B-A)) (B-A) = d ∧ localSum (tab A (B-A)) A c ps = v

private instance (A B c d : ℕ) (ps : List ℕ) (v : ℕ) :
    Decidable (Cert A B c d ps v) := by unfold Cert; infer_instance

private theorem checked {A B c d : ℕ} {ps : List ℕ} {v : ℕ}
    (hc : Holds (Cert A B c d ps v)) : Segment A B c d ps v := by
  obtain ⟨ha, hab, hb, hs, hi, hd, hv⟩ := hc.ok
  intro z he
  have step : ∀ x, A ≤ x → x ≤ B →
      Nat.primeCounting' (2*x) =
        z + (c + pop (tab A (B-A)) (x-A)) := by
    intro x h1 h2
    have e := count_seg (A:=A) (S:=B-A) (x:=x-A) ha (by omega) hs (by omega)
    rw [Nat.add_sub_of_le h1, he, add_assoc] at e
    exact e
  refine ⟨by rw [step B hab le_rfl, hd], ?_⟩
  rw [← hv]
  clear hc hv hd
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [inside, Bool.and_eq_true, Bool.and_eq_true] at hi
    have hp := Nat.ble_eq.mp hi.1.1
    have hq := Nat.ble_eq.mp hi.1.2
    have hr : score z p = c + pop (tab A (B-A)) (cut p - A) := by
      unfold score
      rw [step _ hp hq, Nat.add_sub_cancel_left]
    rw [List.map_cons, List.sum_cons, hr, ih hi.2]
    rfl

private theorem merge {A B C c d e : ℕ} {ps qs : List ℕ} {v w : ℕ}
    (l : Segment A B c d ps v) (r : Segment B C d e qs w) :
    Segment A C c e (ps ++ qs) (v+w) := by
  intro z h
  obtain ⟨h1,h2⟩ := l z h
  obtain ⟨h3,h4⟩ := r z h1
  exact ⟨h3, by rw [List.map_append, List.sum_append, h2, h4]⟩

private theorem endpoint {A c : ℕ} {ps : List ℕ} {v : ℕ}
    (hc : Holds (inside A A ps = true ∧ c * ps.length = v)) :
    Segment A A c c ps v := by
  intro z hz
  refine ⟨hz,?_⟩
  obtain ⟨hi, hv⟩ := hc.ok
  rw [← hv]
  clear hc hv
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [inside, Bool.and_eq_true, Bool.and_eq_true] at hi
    have eq := Nat.le_antisymm (Nat.ble_eq.mp hi.1.2) (Nat.ble_eq.mp hi.1.1)
    have hp : score z p = c := by
      rw [score, eq, hz, Nat.add_sub_cancel_left]
    rw [List.map_cons, List.sum_cons, hp, ih hi.2, List.length_cons, Nat.mul_succ, add_comm]


private def scan (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, j =>
    cond (Nat.ble 1 j && Nat.ble j 26304 && Nat.testBit s j) [2*(21699+j)+1] []
  | d+1, j =>
    scan s d (Nat.add j (Nat.shiftLeft 1 d)) ++ scan s d j

private theorem scan_spec (s d : ℕ) :
    ∀ j, (scan s d j).Nodup ∧ (∀ p, p ∈ scan s d j ↔
      ∃ k, j ≤ k ∧ k < j + 2^d ∧ 1 ≤ k ∧ k ≤ 26304 ∧ s.testBit k ∧ p = 2*(21699+k)+1) := by
  induction d with
  | zero =>
    intro j
    rw [scan]
    let b := Nat.ble 1 j && Nat.ble j 26304 && Nat.testBit s j
    have h : b = true ↔ 1 ≤ j ∧ j ≤ 26304 ∧ s.testBit j := by
      simp only [b, Bool.and_eq_true, Nat.ble_eq, and_assoc]
    change (cond b [2*(21699+j)+1] []).Nodup ∧ ∀ p, p ∈ cond b [2*(21699+j)+1] [] ↔ _
    refine ⟨by cases b <;> simp, fun p => ?_⟩
    rw [pow_zero]
    have h' : p ∈ cond b [2*(21699+j)+1] [] ↔ b = true ∧ p = 2*(21699+j)+1 := by
      cases b <;> simp
    rw [h', h]
    constructor
    · rintro ⟨⟨hl,hu,hb⟩,hp⟩
      exact ⟨j,le_rfl,by omega,hl,hu,hb,hp⟩
    · rintro ⟨k,h1,h2,hl,hu,hb,hp⟩
      have : k = j := by omega
      subst k
      exact ⟨⟨hl,hu,hb⟩,hp⟩
  | succ d ih =>
    intro j
    have e : Nat.shiftLeft 1 d = 2^d := by
      show 1 <<< d = _
      rw [Nat.shiftLeft_eq,one_mul]
    rw [scan,e]
    obtain ⟨ln,lm⟩ := ih j
    obtain ⟨rn,rm⟩ := ih (j+2^d)
    refine ⟨List.nodup_append.mpr ⟨rn,ln,?_⟩, fun p => ?_⟩
    · intro p hr q hl heq
      obtain ⟨r,hr1,hr2,-,-,-,he⟩ := (rm _).mp hr
      obtain ⟨l,hl1,hl2,-,-,-,hf⟩ := (lm _).mp hl
      omega
    · change p ∈ (scan s d (j+2^d) ++ scan s d j) ↔ _
      rw [List.mem_append, rm, lm, pow_succ]
      constructor
      · rintro (⟨k,h1,h2,h3,h4,h5,h6⟩ | ⟨k,h1,h2,h3,h4,h5,h6⟩) <;>
          exact ⟨k,by omega,by omega,h3,h4,h5,h6⟩
      · rintro ⟨k,h1,h2,h3,h4,h5,h6⟩
        by_cases h : j + 2^d ≤ k
        · exact Or.inl ⟨k,h,by omega,h3,h4,h5,h6⟩
        · exact Or.inr ⟨k,h1,by omega,h3,h4,h5,h6⟩

private def primes : List ℕ := scan (tab 21699 32768) 15 0

private theorem primes_spec : primes.Nodup ∧
    (∀ p, p ∈ primes ↔ (p ≤ 96007 ∧ p.Prime) ∧ 43399 < p) := by
  obtain ⟨hn,hm⟩ := scan_spec (tab 21699 32768) 15 0
  refine ⟨hn, fun p => ?_⟩
  rw [primes, hm]
  constructor
  · rintro ⟨k, -, _, hl, hu, h, rfl⟩
    exact ⟨⟨by omega, (tab_spec (by decide) (by decide) (by omega)).mp h⟩, by omega⟩
  · rintro ⟨⟨hle,hp⟩,hgt⟩
    have hp2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    let k := p/2 - 21699
    have e : p = 2*(21699+k)+1 := by unfold k; omega
    refine ⟨k, by omega, by omega, by omega, by omega, ?_, e⟩
    exact (tab_spec (by decide) (by decide) (by omega)).mpr (e ▸ hp)

private theorem finish (A n : ℕ) (e : 2*A = n)
    {B d : ℕ} {ps : List ℕ} {v : ℕ}
    (h : Segment A B 0 d ps v) (he : Holds (primes = ps)) :
    ∑ p ∈ (Nat.primesLE 96007).filter (43399 < ·), score (Nat.primeCounting' n) p = v := by
  obtain ⟨hn,hm⟩ := primes_spec
  rw [he.ok] at hn hm
  have hp : (Nat.primesLE 96007).filter (43399 < ·) = ps.toFinset := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, List.mem_toFinset, hm]
  rw [hp, List.sum_toFinset _ hn]
  exact (h (Nat.primeCounting' n) ((congrArg Nat.primeCounting' e).trans (Nat.add_zero _).symm)).2

private def same : List Nat → List Nat → Bool
  | [], [] => true
  | a::l, b::r => Nat.beq a b && same l r
  | _, _ => false

private def same_eq {a b : List Nat} (h : Holds (same a b = true)) : Holds (a = b) := by
  have he := h.ok
  clear h
  constructor
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y ys => simp [same] at he
  | cons x xs ih =>
    cases b with
    | nil => simp [same] at he
    | cons y ys =>
      rw [same, Bool.and_eq_true, Nat.beq_eq] at he
      rw [he.1, ih he.2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group0 : List Nat := [96001, 95989, 95987, 95971, 95959, 95957, 95947, 95929, 95923, 95917, 95911, 95891, 95881, 95873, 95869, 95857, 95819, 95813, 95803, 95801, 95791, 95789, 95783, 95773]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win0 : Holds (Cert 425721856 426770432 0 101963 (group0) 1270799) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group1 : List Nat := [95747, 95737, 95731, 95723, 95717, 95713, 95707, 95701, 95651, 95633, 95629, 95621, 95617, 95603, 95597, 95581, 95569, 95561, 95549, 95539]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win1 : Holds (Cert 426770432 427819008 101963 204013 (group1) 3127449) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group2 : List Nat := [95531, 95527, 95507, 95483, 95479, 95471, 95467, 95461, 95443, 95441, 95429, 95419, 95413, 95401, 95393, 95383, 95369, 95339, 95327, 95317, 95311]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win2 : Holds (Cert 427819008 428867584 204013 305854 (group2) 5313650) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group3 : List Nat := [95287, 95279, 95273, 95267, 95261, 95257, 95239, 95233, 95231, 95219, 95213, 95203, 95191, 95189, 95177, 95153, 95143, 95131, 95111, 95107, 95101, 95093, 95089, 95087, 95083, 95071]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win3 : Holds (Cert 428867584 429916160 305854 407648 (group3) 9352961) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group4 : List Nat := [95063, 95027, 95021, 95009, 95003, 94999, 94993, 94961, 94951, 94949, 94933, 94907, 94903, 94889, 94873, 94849, 94847, 94841]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win4 : Holds (Cert 429916160 430964736 407648 509379 (group4) 8329080) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group5 : List Nat := [94837, 94823, 94819, 94811, 94793, 94789, 94781, 94777, 94771, 94747, 94727, 94723, 94709, 94693, 94687, 94651, 94649, 94621, 94613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win5 : Holds (Cert 430964736 432013312 509379 611370 (group5) 10532724) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group6 : List Nat := [94603, 94597, 94583, 94573, 94561, 94559, 94547, 94543, 94541, 94531, 94529, 94513, 94483, 94477, 94463, 94447, 94441, 94439, 94433, 94427, 94421, 94399, 94397]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win6 : Holds (Cert 432013312 433061888 611370 713337 (group6) 15178553) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group7 : List Nat := [94379, 94351, 94349, 94343, 94331, 94327, 94321, 94309, 94307, 94291, 94273, 94261, 94253, 94229, 94219, 94207, 94201, 94169, 94153]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win7 : Holds (Cert 433061888 434110464 713337 815343 (group7) 14424915) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group8 : List Nat := [94151, 94121, 94117, 94111, 94109, 94099, 94079, 94063, 94057, 94049, 94033, 94009, 94007, 93997, 93983, 93979, 93971, 93967, 93949, 93941, 93937]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win8 : Holds (Cert 434110464 435159040 815343 917290 (group8) 18229616) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group9 : List Nat := [93923, 93913, 93911, 93901, 93893, 93889, 93887, 93871, 93851, 93827, 93811, 93809, 93787, 93763, 93761, 93739, 93719, 93703, 93701]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win9 : Holds (Cert 435159040 436207616 917290 1019087 (group9) 18294476) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group10 : List Nat := [93683, 93637, 93629, 93607, 93601, 93581, 93563, 93559, 93557, 93553, 93529, 93523, 93503, 93497, 93493, 93491, 93487, 93481, 93479]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win10 : Holds (Cert 436207616 437256192 1019087 1120982 (group10) 20649576) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group11 : List Nat := [93463, 93427, 93419, 93407, 93383, 93377, 93371, 93337, 93329, 93323, 93319, 93307, 93287, 93283, 93281, 93263, 93257, 93253]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win11 : Holds (Cert 437256192 438304768 1120982 1222662 (group11) 21297184) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group12 : List Nat := [93251, 93241, 93239, 93229, 93199, 93187, 93179, 93169, 93151, 93139, 93133, 93131, 93113, 93103, 93097, 93089, 93083, 93077, 93059, 93053, 93047]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win12 : Holds (Cert 438304768 439353344 1222662 1324373 (group12) 26728546) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group13 : List Nat := [93001, 92993, 92987, 92959, 92957, 92951, 92941, 92927, 92921, 92899, 92893, 92867, 92863, 92861, 92857, 92849, 92831, 92821, 92809]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win13 : Holds (Cert 439353344 440401920 1324373 1426086 (group13) 26247656) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group14 : List Nat := [92801, 92791, 92789, 92779, 92767, 92761, 92753, 92737, 92723, 92717, 92707, 92699, 92693, 92683, 92681, 92671, 92669, 92657, 92647, 92641, 92639, 92627, 92623, 92593]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win14 : Holds (Cert 440401920 441450496 1426086 1528069 (group14) 35392190) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group15 : List Nat := [92581, 92569, 92567, 92557, 92551, 92507, 92503, 92489, 92479, 92467, 92461, 92459, 92431, 92419, 92413, 92401, 92399, 92387, 92383, 92381, 92377, 92369]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win15 : Holds (Cert 441450496 442499072 1528069 1629709 (group15) 34895116) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group16 : List Nat := [92363, 92357, 92353, 92347, 92333, 92317, 92311, 92297, 92269, 92251, 92243, 92237, 92233, 92227, 92221, 92219, 92203, 92189, 92179, 92177, 92173, 92153]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win16 : Holds (Cert 442499072 443547648 1629709 1731403 (group16) 36982961) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group17 : List Nat := [92143, 92119, 92111, 92107, 92083, 92077, 92051, 92041, 92033, 92009, 92003, 91997, 91969, 91967, 91961, 91957, 91951, 91943, 91939]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win17 : Holds (Cert 443547648 444596224 1731403 1833242 (group17) 34006922) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group18 : List Nat := [91921, 91909, 91873, 91867, 91841, 91837, 91823, 91813, 91811, 91807, 91801, 91781, 91771, 91757, 91753, 91733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win18 : Holds (Cert 444596224 445644800 1833242 1934867 (group18) 30181256) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group19 : List Nat := [91711, 91703, 91691, 91673, 91639, 91631, 91621, 91591, 91583, 91577, 91573, 91571, 91541, 91529, 91513]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win19 : Holds (Cert 445644800 446693376 1934867 2036747 (group19) 29769708) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group20 : List Nat := [91499, 91493, 91463, 91459, 91457, 91453, 91433, 91423, 91411, 91397, 91393, 91387, 91381, 91373, 91369, 91367, 91331, 91309, 91303, 91297, 91291]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win20 : Holds (Cert 446693376 447741952 2036747 2138316 (group20) 43819945) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group21 : List Nat := [91283, 91253, 91249, 91243, 91237, 91229, 91199, 91193, 91183, 91163, 91159, 91153, 91151, 91141, 91139, 91129, 91127, 91121, 91099, 91097, 91081, 91079]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win21 : Holds (Cert 447741952 448790528 2138316 2239932 (group21) 48271028) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group22 : List Nat := [91033, 91019, 91009, 90997, 90989, 90977, 90971, 90947, 90931, 90917, 90911, 90907, 90901, 90887, 90863]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win22 : Holds (Cert 448790528 449839104 2239932 2341605 (group22) 34474288) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group23 : List Nat := [90847, 90841, 90833, 90823, 90821, 90803, 90793, 90787, 90749, 90731, 90709, 90703, 90697, 90679, 90677, 90659]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win23 : Holds (Cert 449839104 450887680 2341605 2443490 (group23) 38240831) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group24 : List Nat := [90647, 90641, 90631, 90619, 90617, 90599, 90583, 90547, 90533, 90529, 90527, 90523, 90511, 90499, 90481, 90473, 90469, 90439]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win24 : Holds (Cert 450887680 451936256 2443490 2544987 (group24) 44854719) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group25 : List Nat := [90437, 90407, 90403, 90401, 90397, 90379, 90373, 90371, 90359, 90353, 90313, 90289, 90281, 90271, 90263, 90247, 90239]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win25 : Holds (Cert 451936256 452984832 2544987 2646682 (group25) 44075919) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group26 : List Nat := [90227, 90217, 90203, 90199, 90197, 90191, 90187, 90173, 90163, 90149, 90127, 90121, 90107, 90089, 90073, 90071, 90067, 90059, 90053, 90031, 90023]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win26 : Holds (Cert 452984832 454033408 2646682 2748552 (group26) 56599186) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group27 : List Nat := [90019, 90017, 90011, 90007, 90001, 89989, 89983, 89977, 89963, 89959, 89939, 89923, 89917, 89909, 89899, 89897, 89891, 89867, 89849, 89839, 89833, 89821, 89819]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win27 : Holds (Cert 454033408 455081984 2748552 2850487 (group27) 64270245) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group28 : List Nat := [89809, 89797, 89783, 89779, 89767, 89759, 89753, 89689, 89681, 89671, 89669, 89659, 89657, 89653, 89633, 89627, 89611]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win28 : Holds (Cert 455081984 456130560 2850487 2952275 (group28) 49359282) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group29 : List Nat := [89603, 89599, 89597, 89591, 89567, 89563, 89561, 89533, 89527, 89521, 89519, 89513, 89501, 89491, 89477, 89459, 89449, 89443, 89431, 89417, 89413]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win29 : Holds (Cert 456130560 457179136 2952275 3053888 (group29) 62972025) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group30 : List Nat := [89399, 89393, 89387, 89381, 89371, 89363, 89329, 89317, 89303, 89293, 89273, 89269, 89261, 89237, 89231, 89227, 89213, 89209, 89203]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win30 : Holds (Cert 457179136 458227712 3053888 3155767 (group30) 59003279) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group31 : List Nat := [89189, 89153, 89137, 89123, 89119, 89113, 89107, 89101, 89087, 89083, 89071, 89069, 89057, 89051, 89041, 89021, 89017, 89009, 89003, 88997]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win31 : Holds (Cert 458227712 459276288 3155767 3257189 (group31) 64303662) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group32 : List Nat := [88993, 88969, 88951, 88937, 88919, 88903, 88897, 88883, 88873, 88867, 88861, 88853, 88843, 88819, 88817, 88813, 88811, 88807, 88801, 88799, 88793]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win32 : Holds (Cert 459276288 460324864 3257189 3359025 (group32) 69730822) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group33 : List Nat := [88789, 88771, 88747, 88741, 88729, 88721, 88681, 88667, 88663, 88661, 88657, 88651, 88643, 88609, 88607, 88591, 88589]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win33 : Holds (Cert 460324864 461373440 3359025 3460476 (group33) 58070214) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group34 : List Nat := [88547, 88523, 88513, 88499, 88493, 88471, 88469, 88463, 88427, 88423, 88411, 88397]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win34 : Holds (Cert 461373440 462422016 3460476 3562061 (group34) 42247239) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group35 : List Nat := [88379, 88339, 88337, 88327, 88321, 88301, 88289, 88261, 88259, 88241, 88237, 88223, 88211]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win35 : Holds (Cert 462422016 463470592 3562061 3663665 (group35) 46975089) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group36 : List Nat := [88177, 88169, 88129, 88117, 88093, 88079, 88069, 88037, 88019, 88007, 88003, 88001, 87991]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win36 : Holds (Cert 463470592 464519168 3663665 3764923 (group36) 48416364) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group37 : List Nat := [87977, 87973, 87961, 87959, 87943, 87931, 87917, 87911, 87887, 87881, 87877, 87869, 87853, 87833, 87811, 87803, 87797, 87793]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win37 : Holds (Cert 464519168 465567744 3764923 3866361 (group37) 68699787) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group38 : List Nat := [87767, 87751, 87743, 87739, 87721, 87719, 87701, 87697, 87691, 87683, 87679, 87671, 87649, 87643, 87641, 87631, 87629, 87623, 87613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win38 : Holds (Cert 465567744 466616320 3866361 3968016 (group38) 74505599) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group39 : List Nat := [87589, 87587, 87583, 87559, 87557, 87553, 87547, 87541, 87539, 87523, 87517, 87511, 87509, 87491, 87481, 87473, 87443, 87433, 87427, 87421, 87407, 87403]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win39 : Holds (Cert 466616320 467664896 3968016 4069655 (group39) 88308678) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group40 : List Nat := [87383, 87359, 87337, 87323, 87317, 87313, 87299, 87293, 87281, 87277, 87257, 87253, 87251, 87223, 87221, 87211]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win40 : Holds (Cert 467664896 468713472 4069655 4171113 (group40) 66024041) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group41 : List Nat := [87187, 87181, 87179, 87151, 87149, 87133, 87121, 87119, 87107, 87103, 87083, 87071, 87049, 87041, 87037, 87013, 87011]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win41 : Holds (Cert 468713472 469762048 4171113 4272505 (group41) 71788016) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group42 : List Nat := [86993, 86981, 86969, 86959, 86951, 86939, 86929, 86927, 86923, 86869, 86861, 86857, 86851, 86843, 86837, 86813]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win42 : Holds (Cert 469762048 470810624 4272505 4374010 (group42) 69198805) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group43 : List Nat := [86783, 86771, 86767, 86753, 86743, 86729, 86719, 86711, 86693, 86689, 86677, 86629, 86627]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win43 : Holds (Cert 470810624 471859200 4374010 4475303 (group43) 57531519) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group44 : List Nat := [86599, 86587, 86579, 86573, 86561, 86539, 86533, 86531, 86509, 86501, 86491, 86477, 86467, 86461, 86453, 86441]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win44 : Holds (Cert 471859200 472907776 4475303 4576824 (group44) 72460928) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group45 : List Nat := [86423, 86413, 86399, 86389, 86381, 86371, 86369, 86357, 86353, 86351, 86341, 86323, 86311, 86297, 86293, 86291, 86287, 86269, 86263, 86257, 86249, 86243, 86239]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win45 : Holds (Cert 472907776 473956352 4576824 4678485 (group45) 106528489) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group46 : List Nat := [86209, 86201, 86197, 86183, 86179, 86171, 86161, 86143, 86137, 86131, 86117, 86113, 86111, 86083, 86077, 86069]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win46 : Holds (Cert 473956352 475004928 4678485 4779868 (group46) 75657268) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group47 : List Nat := [86029, 86027, 86017, 86011, 85999, 85991, 85933, 85931, 85909, 85903, 85889]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win47 : Holds (Cert 475004928 476053504 4779868 4881183 (group47) 53043411) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group48 : List Nat := [85853, 85847, 85843, 85837, 85831, 85829, 85819, 85817, 85793, 85781, 85751, 85733, 85717, 85711, 85703, 85691, 85669]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win48 : Holds (Cert 476053504 477102080 4881183 4982744 (group48) 83701602) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group49 : List Nat := [85667, 85661, 85643, 85639, 85627, 85621, 85619, 85607, 85601, 85597, 85577, 85571, 85549, 85531, 85523, 85517, 85513, 85487]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win49 : Holds (Cert 477102080 478150656 4982744 5084085 (group49) 90486090) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group50 : List Nat := [85469, 85453, 85451, 85447, 85439, 85429, 85427, 85411, 85381, 85369, 85363, 85361, 85333, 85331, 85313, 85303, 85297]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win50 : Holds (Cert 478150656 479199232 5084085 5185627 (group50) 87291460) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group51 : List Nat := [85259, 85247, 85243, 85237, 85229, 85223, 85213, 85201, 85199, 85193, 85159, 85147, 85133, 85121, 85109]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win51 : Holds (Cert 479199232 480247808 5185627 5287397 (group51) 78595467) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group52 : List Nat := [85103, 85093, 85091, 85087, 85081, 85061, 85049, 85037, 85027, 85021, 85009, 84991, 84979, 84977, 84967, 84961, 84947]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win52 : Holds (Cert 480247808 481296384 5287397 5388705 (group52) 90615950) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group53 : List Nat := [84919, 84913, 84871, 84869, 84859, 84857, 84827, 84811, 84809, 84793, 84787, 84761, 84751, 84737]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win53 : Holds (Cert 481296384 482344960 5388705 5490167 (group53) 76177542) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group54 : List Nat := [84731, 84719, 84713, 84701, 84697, 84691, 84673, 84659, 84653, 84649, 84631, 84629, 84589, 84559]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win54 : Holds (Cert 482344960 483393536 5490167 5591437 (group54) 77425674) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group55 : List Nat := [84551, 84533, 84523, 84521, 84509, 84503, 84499, 84481, 84467, 84463, 84457, 84449, 84443, 84437, 84431, 84421, 84407, 84401, 84391, 84389, 84377]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win55 : Holds (Cert 483393536 484442112 5591437 5692749 (group55) 118506343) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group56 : List Nat := [84349, 84347, 84319, 84317, 84313, 84307, 84299, 84263, 84247, 84239, 84229, 84223, 84221, 84211, 84199, 84191]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win56 : Holds (Cert 484442112 485490688 5692749 5794304 (group56) 92002319) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group57 : List Nat := [84181, 84179, 84163, 84143, 84137, 84131, 84127, 84121, 84089, 84067, 84061, 84059, 84053, 84047, 84017, 84011]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win57 : Holds (Cert 485490688 486539264 5794304 5895441 (group57) 93500427) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group58 : List Nat := [83987, 83983, 83969, 83939, 83933, 83921, 83911, 83903, 83891, 83873, 83869, 83857, 83843, 83833]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win58 : Holds (Cert 486539264 487587840 5895441 5996764 (group58) 83308304) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group59 : List Nat := [83813, 83791, 83777, 83773, 83761, 83737, 83719, 83717, 83701, 83689, 83663, 83653]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win59 : Holds (Cert 487587840 488636416 5996764 6098001 (group59) 72587107) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group60 : List Nat := [83641, 83639, 83621, 83617, 83609, 83597, 83591, 83579, 83563, 83561, 83557, 83537, 83497, 83477, 83471]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win60 : Holds (Cert 488636416 489684992 6098001 6199185 (group60) 92108701) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group61 : List Nat := [83459, 83449, 83443, 83437, 83431, 83423, 83417, 83407, 83401, 83399, 83389, 83383, 83357, 83341, 83339, 83311, 83299]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win61 : Holds (Cert 489684992 490733568 6199185 6300396 (group61) 106094640) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group62 : List Nat := [83273, 83269, 83267, 83257, 83243, 83233, 83231, 83227, 83221, 83219, 83207, 83203, 83177, 83137, 83117]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win62 : Holds (Cert 490733568 491782144 6300396 6401732 (group62) 95101610) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group63 : List Nat := [83101, 83093, 83089, 83077, 83071, 83063, 83059, 83047, 83023, 83009, 83003, 82997, 82981, 82963, 82939]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win63 : Holds (Cert 491782144 492830720 6401732 6503275 (group63) 96685467) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group64 : List Nat := [82913, 82903, 82891, 82889, 82883, 82847, 82837, 82813, 82811, 82799, 82793, 82787, 82781, 82763, 82759]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win64 : Holds (Cert 492830720 493879296 6503275 6604507 (group64) 98434818) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group65 : List Nat := [82757, 82729, 82727, 82723, 82721, 82699, 82657, 82651, 82633, 82619, 82613, 82609, 82601, 82591]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win65 : Holds (Cert 493879296 494927872 6604507 6705741 (group65) 93202766) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group66 : List Nat := [82571, 82567, 82561, 82559, 82549, 82531, 82529, 82507, 82499, 82493, 82487, 82483, 82471, 82469, 82463, 82457, 82421]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win66 : Holds (Cert 494927872 495976448 6705741 6806987 (group66) 114744124) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group67 : List Nat := [82393, 82387, 82373, 82361, 82351, 82349, 82339, 82307, 82301, 82279, 82267, 82261, 82241, 82237]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win67 : Holds (Cert 495976448 497025024 6806987 6908171 (group67) 96034938) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group68 : List Nat := [82231, 82223, 82219, 82217, 82207, 82193, 82189, 82183, 82171, 82163, 82153, 82141, 82139, 82129, 82073, 82067]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win68 : Holds (Cert 497025024 498073600 6908171 7009506 (group68) 111144671) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group69 : List Nat := [82051, 82039, 82037, 82031, 82021, 82013, 82009, 82007, 82003, 81973, 81971, 81967, 81953, 81943, 81937, 81931, 81929, 81919, 81901, 81899]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win69 : Holds (Cert 498073600 499122176 7009506 7110799 (group69) 141180880) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group70 : List Nat := [81883, 81869, 81853, 81847, 81839, 81817, 81799, 81773, 81769, 81761, 81749, 81737, 81727]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win70 : Holds (Cert 499122176 500170752 7110799 7211891 (group70) 93107062) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group71 : List Nat := [81707, 81703, 81701, 81689, 81677, 81671, 81667, 81649, 81647, 81637, 81629, 81619, 81611, 81569, 81563, 81559, 81553, 81551, 81547]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win71 : Holds (Cert 500170752 501219328 7211891 7312934 (group71) 138015556) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group72 : List Nat := [81533, 81527, 81517, 81509, 81463, 81457, 81439, 81421, 81409, 81401]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win72 : Holds (Cert 501219328 502267904 7312934 7414194 (group72) 73595464) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group73 : List Nat := [81373, 81371, 81359, 81353, 81349, 81343, 81331, 81307, 81299, 81293, 81283, 81281, 81239, 81233, 81223]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win73 : Holds (Cert 502267904 503316480 7414194 7515360 (group73) 111810927) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group74 : List Nat := [81203, 81199, 81197, 81181, 81173, 81163, 81157, 81131, 81119, 81101, 81097, 81083, 81077, 81071, 81049, 81047, 81043, 81041]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win74 : Holds (Cert 503316480 504365056 7515360 7616619 (group74) 136225752) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group75 : List Nat := [81031, 81023, 81019, 81017, 81013, 81001, 80989, 80963, 80953, 80933, 80929, 80923, 80917, 80911, 80909, 80897]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win75 : Holds (Cert 504365056 505413632 7616619 7717764 (group75) 122569943) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group76 : List Nat := [80863, 80849, 80833, 80831, 80819, 80809, 80803, 80789, 80783, 80779, 80777, 80761, 80749, 80747, 80737, 80713]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win76 : Holds (Cert 505413632 506462208 7717764 7819055 (group76) 124250518) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group77 : List Nat := [80701, 80687, 80683, 80681, 80677, 80671, 80669, 80657, 80651, 80629, 80627, 80621, 80611, 80603, 80599, 80567, 80557, 80537]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win77 : Holds (Cert 506462208 507510784 7819055 7920208 (group77) 141472386) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group78 : List Nat := [80527, 80513, 80491, 80489, 80473, 80471, 80449, 80447, 80429, 80407, 80387]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win78 : Holds (Cert 507510784 508559360 7920208 8021387 (group78) 87612055) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group79 : List Nat := [80369, 80363, 80347, 80341, 80329, 80317, 80309, 80287, 80279, 80273, 80263, 80251, 80239, 80233, 80231, 80221, 80209, 80207]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win79 : Holds (Cert 508559360 509607936 8021387 8122483 (group79) 145348731) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group80 : List Nat := [80191, 80177, 80173, 80167, 80153, 80149, 80147, 80141, 80111, 80107, 80077, 80071, 80051]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win80 : Holds (Cert 509607936 510656512 8122483 8223590 (group80) 106165063) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group81 : List Nat := [80039, 80021, 79999, 79997, 79987, 79979, 79973, 79967, 79943, 79939, 79907, 79903, 79901, 79889]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win81 : Holds (Cert 510656512 511705088 8223590 8324666 (group81) 115809550) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group82 : List Nat := [79873, 79867, 79861, 79847, 79843, 79841, 79829, 79823, 79817, 79813, 79811, 79801, 79777, 79769, 79757]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win82 : Holds (Cert 511705088 512753664 8324666 8425862 (group82) 125362011) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group83 : List Nat := [79699, 79697, 79693, 79691, 79687, 79669, 79657, 79633, 79631, 79627, 79621, 79613, 79609, 79601, 79589, 79579, 79561, 79559]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win83 : Holds (Cert 512753664 513802240 8425862 8526696 (group83) 152530712) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group84 : List Nat := [79549, 79537, 79531, 79493, 79481, 79451, 79433, 79427, 79423, 79411, 79399, 79397, 79393]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win84 : Holds (Cert 513802240 514850816 8526696 8627889 (group84) 111604141) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group85 : List Nat := [79379, 79367, 79357, 79349, 79337, 79333, 79319, 79309, 79301, 79283, 79279, 79273, 79259, 79241, 79231, 79229]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win85 : Holds (Cert 514850816 515899392 8627889 8728929 (group85) 138888933) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group86 : List Nat := [79201, 79193, 79187, 79181, 79159, 79153, 79151, 79147, 79139, 79133, 79111, 79103, 79087]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win86 : Holds (Cert 515899392 516947968 8728929 8829821 (group86) 114097024) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group87 : List Nat := [79063, 79043, 79039, 79031, 78989, 78979, 78977, 78941, 78929, 78919]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win87 : Holds (Cert 516947968 517996544 8829821 8930834 (group87) 88764860) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group88 : List Nat := [78901, 78893, 78889, 78887, 78877, 78857, 78853, 78839, 78823, 78809, 78803, 78797, 78791, 78787, 78781, 78779]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win88 : Holds (Cert 517996544 519045120 8930834 9031972 (group88) 143598373) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group89 : List Nat := [78737, 78721, 78713, 78707, 78697, 78691, 78653, 78649, 78643, 78623, 78607, 78593]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win89 : Holds (Cert 519045120 520093696 9031972 9133161 (group89) 108964401) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group90 : List Nat := [78583, 78577, 78571, 78569, 78553, 78541, 78539, 78517, 78511, 78509, 78497, 78487, 78479, 78467, 78439, 78437]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win90 : Holds (Cert 520093696 521142272 9133161 9234199 (group90) 146840251) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group91 : List Nat := [78427, 78401, 78367, 78347, 78341, 78317, 78311, 78307, 78301, 78283, 78277]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win91 : Holds (Cert 521142272 522190848 9234199 9335222 (group91) 102240783) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group92 : List Nat := [78259, 78241, 78233, 78229, 78203, 78193, 78191, 78179, 78173, 78167, 78163, 78157, 78139, 78137, 78121]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win92 : Holds (Cert 522190848 523239424 9335222 9436134 (group92) 140851534) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group93 : List Nat := [78101, 78079, 78059, 78049, 78041, 78031, 78017, 78007, 77999, 77983, 77977, 77969]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win93 : Holds (Cert 523239424 524288000 9436134 9536882 (group93) 113915930) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group94 : List Nat := [77951, 77933, 77929, 77899, 77893, 77867, 77863, 77849, 77839, 77813]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win94 : Holds (Cert 524288000 525336576 9536882 9637728 (group94) 95850516) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group95 : List Nat := [77801, 77797, 77783, 77773, 77761, 77747, 77743, 77731, 77723, 77719, 77713, 77711, 77699, 77689, 77687, 77681, 77659]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win95 : Holds (Cert 525336576 526385152 9637728 9738830 (group95) 164638729) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group96 : List Nat := [77647, 77641, 77621, 77617, 77611, 77591, 77587, 77573, 77569, 77563, 77557, 77551, 77549, 77543, 77527, 77521, 77513, 77509]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win96 : Holds (Cert 526385152 527433728 9738830 9839683 (group96) 176188827) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group97 : List Nat := [77491, 77489, 77479, 77477, 77471, 77447, 77431, 77419, 77417, 77383, 77377, 77369, 77359, 77351, 77347]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win97 : Holds (Cert 527433728 528482304 9839683 9940430 (group97) 148307783) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group98 : List Nat := [77339, 77323, 77317, 77291, 77279, 77269, 77267, 77263, 77261, 77249, 77243, 77239, 77237, 77213, 77201, 77191]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win98 : Holds (Cert 528482304 529530880 9940430 10041399 (group98) 159867167) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group99 : List Nat := [77171, 77167, 77153, 77141, 77137, 77101, 77093, 77081, 77069, 77047, 77041]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win99 : Holds (Cert 529530880 530579456 10041399 10142209 (group99) 111014481) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group100 : List Nat := [77029, 77023, 77017, 77003, 76991, 76963, 76961, 76949, 76943, 76919, 76913, 76907, 76883]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win100 : Holds (Cert 530579456 531628032 10142209 10242925 (group100) 132469341) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group101 : List Nat := [76873, 76871, 76847, 76837, 76831, 76829, 76819, 76801, 76781, 76777, 76771, 76757, 76753, 76733]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win101 : Holds (Cert 531628032 532676608 10242925 10344126 (group101) 144112174) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group102 : List Nat := [76717, 76697, 76679, 76673, 76667, 76651, 76649, 76631, 76607, 76603, 76597]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win102 : Holds (Cert 532676608 533725184 10344126 10445255 (group102) 114363294) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group103 : List Nat := [76579, 76561, 76543, 76541, 76537, 76519, 76511, 76507, 76493, 76487, 76481, 76471, 76463, 76441]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win103 : Holds (Cert 533725184 534773760 10445255 10546193 (group103) 146892372) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group104 : List Nat := [76423, 76421, 76403, 76387, 76379, 76369, 76367, 76343, 76333, 76303, 76289, 76283]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win104 : Holds (Cert 534773760 535822336 10546193 10647195 (group104) 127129906) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group105 : List Nat := [76261, 76259, 76253, 76249, 76243, 76231, 76213, 76207, 76163, 76159, 76157, 76147]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win105 : Holds (Cert 535822336 536870912 10647195 10747962 (group105) 128319061) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group106 : List Nat := [76129, 76123, 76103, 76099, 76091, 76081, 76079, 76039, 76031, 76003, 76001, 75997, 75991, 75989, 75983]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win106 : Holds (Cert 536870912 537919488 10747962 10848660 (group106) 162050310) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group107 : List Nat := [75979, 75967, 75941, 75937, 75931, 75913, 75883, 75869, 75853]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win107 : Holds (Cert 537919488 538968064 10848660 10949372 (group107) 98025558) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group108 : List Nat := [75833, 75821, 75797, 75793, 75787, 75781, 75773, 75767, 75743, 75731, 75721, 75709, 75707, 75703, 75689]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win108 : Holds (Cert 538968064 540016640 10949372 11050204 (group108) 165037389) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group109 : List Nat := [75683, 75679, 75659, 75653, 75641, 75629, 75619, 75617, 75611, 75583, 75577, 75571, 75557, 75553, 75541]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win109 : Holds (Cert 540016640 541065216 11050204 11151200 (group109) 166535500) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group110 : List Nat := [75539, 75533, 75527, 75521, 75511, 75503, 75479, 75437, 75431, 75407, 75403, 75401]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win110 : Holds (Cert 541065216 542113792 11151200 11252187 (group110) 134364506) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group111 : List Nat := [75391, 75389, 75377, 75367, 75353, 75347, 75337, 75329, 75323, 75307, 75289, 75277, 75269, 75253]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win111 : Holds (Cert 542113792 543162368 11252187 11352995 (group111) 158165266) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group112 : List Nat := [75239, 75227, 75223, 75217, 75211, 75209, 75193, 75181, 75169, 75167, 75161, 75149, 75133, 75109]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win112 : Holds (Cert 543162368 544210944 11352995 11453939 (group112) 159568305) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group113 : List Nat := [75083, 75079, 75041, 75037, 75029, 75017, 75013, 75011]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win113 : Holds (Cert 544210944 545259520 11453939 11554675 (group113) 91994968) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group114 : List Nat := [74959, 74941, 74933, 74929, 74923, 74903, 74897, 74891, 74887, 74873, 74869, 74861, 74857, 74843, 74831, 74827, 74821]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win114 : Holds (Cert 545259520 546308096 11554675 11655474 (group114) 197317675) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group115 : List Nat := [74797, 74779, 74771, 74761, 74759, 74747, 74731, 74729, 74719, 74717, 74713, 74707, 74699, 74687]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win115 : Holds (Cert 546308096 547356672 11655474 11756289 (group115) 163954913) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group116 : List Nat := [74653, 74623, 74611, 74609, 74597, 74587, 74573, 74567, 74561, 74551, 74531]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win116 : Holds (Cert 547356672 548405248 11756289 11857084 (group116) 129977538) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group117 : List Nat := [74527, 74521, 74509, 74507, 74489, 74471, 74453, 74449, 74441, 74419, 74413, 74411]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win117 : Holds (Cert 548405248 549453824 11857084 11957879 (group117) 142813870) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group118 : List Nat := [74383, 74381, 74377, 74363, 74357, 74353, 74323, 74317, 74311, 74297, 74293, 74287, 74279, 74257]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win118 : Holds (Cert 549453824 550502400 11957879 12058596 (group118) 168011076) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group119 : List Nat := [74231, 74219, 74209, 74203, 74201, 74197, 74189, 74177, 74167, 74161, 74159, 74149, 74143, 74131]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win119 : Holds (Cert 550502400 551550976 12058596 12159306 (group119) 169463638) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group120 : List Nat := [74101, 74099, 74093, 74077, 74071, 74051, 74047, 74027, 74021, 74017, 73999, 73973]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win120 : Holds (Cert 551550976 552599552 12159306 12260137 (group120) 146399440) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group121 : List Nat := [73961, 73951, 73943, 73939, 73907, 73897, 73883, 73877, 73867, 73859, 73849, 73847]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win121 : Holds (Cert 552599552 553648128 12260137 12360780 (group121) 147686580) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group122 : List Nat := [73823, 73819, 73783, 73771, 73757, 73751, 73727, 73721, 73709, 73699, 73693]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win122 : Holds (Cert 553648128 554696704 12360780 12461702 (group122) 136554157) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group123 : List Nat := [73681, 73679, 73673, 73651, 73643, 73637, 73613, 73609, 73607, 73597, 73589, 73583, 73571, 73561, 73553, 73547]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win123 : Holds (Cert 554696704 555745280 12461702 12562348 (group123) 200222867) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group124 : List Nat := [73529, 73523, 73517, 73483, 73477, 73471, 73459, 73453, 73433, 73421, 73417]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win124 : Holds (Cert 555745280 556793856 12562348 12662877 (group124) 138777229) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group125 : List Nat := [73387, 73379, 73369, 73363, 73361, 73351, 73331, 73327, 73309, 73303, 73291, 73277]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win125 : Holds (Cert 556793856 557842432 12662877 12763611 (group125) 152562917) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group126 : List Nat := [73259, 73243, 73237, 73189, 73181, 73141, 73133]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win126 : Holds (Cert 557842432 558891008 12763611 12864016 (group126) 89709211) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group127 : List Nat := [73127, 73121, 73091, 73079, 73063, 73061, 73043, 73039, 73037, 73019, 73013, 73009, 72997]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win127 : Holds (Cert 558891008 559939584 12864016 12964795 (group127) 167974492) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group128 : List Nat := [72977, 72973, 72959, 72953, 72949, 72937, 72931, 72923, 72911, 72907, 72901, 72893, 72889, 72883, 72871, 72869, 72859]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win128 : Holds (Cert 559939584 560988160 12964795 13065529 (group128) 221375340) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group129 : List Nat := [72823, 72817, 72797, 72767, 72763, 72739, 72733, 72727]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win129 : Holds (Cert 560988160 562036736 13065529 13166136 (group129) 105040659) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group130 : List Nat := [72719, 72707, 72701, 72689, 72679, 72673, 72671, 72661, 72649, 72647, 72643, 72623, 72617, 72613]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win130 : Holds (Cert 562036736 563085312 13166136 13266578 (group130) 184928964) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group131 : List Nat := [72577, 72559, 72551, 72547, 72533, 72503, 72497, 72493, 72481, 72469, 72467, 72461]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win131 : Holds (Cert 563085312 564133888 13266578 13367160 (group131) 159870607) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group132 : List Nat := [72431, 72421, 72383, 72379, 72367, 72353, 72341, 72337]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win132 : Holds (Cert 564133888 565182464 13367160 13467668 (group132) 107387205) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group133 : List Nat := [72313, 72307, 72287, 72277, 72271, 72269, 72253, 72251, 72229, 72227, 72223, 72221, 72211]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win133 : Holds (Cert 565182464 566231040 13467668 13568252 (group133) 175668772) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group134 : List Nat := [72173, 72169, 72167, 72161, 72139, 72109, 72103, 72101, 72091, 72089, 72077, 72073, 72053]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win134 : Holds (Cert 566231040 567279616 13568252 13668524 (group134) 177048239) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group135 : List Nat := [72047, 72043, 72031, 72019, 71999, 71993, 71987, 71983, 71971, 71963, 71947, 71941, 71933]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win135 : Holds (Cert 567279616 568328192 13668524 13768969 (group135) 178288853) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group136 : List Nat := [71917, 71909, 71899, 71887, 71881, 71879, 71867, 71861, 71849, 71843, 71837, 71821, 71809, 71807, 71789]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win136 : Holds (Cert 568328192 569376768 13768969 13869515 (group136) 207215378) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group137 : List Nat := [71777, 71761, 71741, 71719, 71713, 71711, 71707, 71699, 71693, 71671, 71663]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win137 : Holds (Cert 569376768 570425344 13869515 13970075 (group137) 153155398) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group138 : List Nat := [71647, 71633, 71597, 71593, 71569, 71563, 71551, 71549, 71537, 71527]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win138 : Holds (Cert 570425344 571473920 13970075 14070328 (group138) 140280073) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group139 : List Nat := [71503, 71483, 71479, 71473, 71471, 71453, 71443, 71437, 71429, 71419, 71413, 71411, 71399]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win139 : Holds (Cert 571473920 572522496 14070328 14170536 (group139) 183649548) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group140 : List Nat := [71389, 71387, 71363, 71359, 71353, 71347, 71341, 71339, 71333, 71329, 71327, 71317, 71293, 71287, 71263, 71261]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win140 : Holds (Cert 572522496 573571072 14170536 14271188 (group140) 227464101) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group141 : List Nat := [71257, 71249, 71237, 71233, 71209, 71191, 71171, 71167, 71161, 71153, 71147, 71143]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win141 : Holds (Cert 573571072 574619648 14271188 14371816 (group141) 171870779) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group142 : List Nat := [71129, 71119, 71089, 71081, 71069, 71059, 71039, 71023, 71011]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win142 : Holds (Cert 574619648 575668224 14371816 14472268 (group142) 129770505) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group143 : List Nat := [70999, 70997, 70991, 70981, 70979, 70969, 70957, 70951, 70949, 70937, 70921, 70919, 70913, 70901, 70891, 70879, 70877]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win143 : Holds (Cert 575668224 576716800 14472268 14573120 (group143) 246801586) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group144 : List Nat := [70867, 70853, 70849, 70843, 70841, 70823, 70793, 70783, 70769, 70753]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win144 : Holds (Cert 576716800 577765376 14573120 14673623 (group144) 146149322) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group145 : List Nat := [70729, 70717, 70709, 70687, 70667, 70663, 70657, 70639, 70627, 70621, 70619]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win145 : Holds (Cert 577765376 578813952 14673623 14774247 (group145) 162061433) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group146 : List Nat := [70607, 70589, 70583, 70573, 70571, 70549, 70537, 70529, 70507, 70501, 70489, 70487]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win146 : Holds (Cert 578813952 579862528 14774247 14874503 (group146) 177956510) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group147 : List Nat := [70481, 70459, 70457, 70451, 70439, 70429, 70423, 70393, 70381, 70379, 70373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win147 : Holds (Cert 579862528 580911104 14874503 14975162 (group147) 164161050) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group148 : List Nat := [70351, 70327, 70321, 70313, 70309, 70297, 70289, 70271, 70249, 70241, 70237]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win148 : Holds (Cert 580911104 581959680 14975162 15075700 (group148) 165318129) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group149 : List Nat := [70229, 70223, 70207, 70201, 70199, 70183, 70181, 70177, 70163, 70157, 70141, 70139, 70123, 70121, 70117, 70111]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win149 : Holds (Cert 581959680 583008256 15075700 15176255 (group149) 242045189) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group150 : List Nat := [70099, 70079, 70067, 70061, 70051, 70039, 70019, 70009, 70003, 70001, 69997, 69991]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win150 : Holds (Cert 583008256 584056832 15176255 15276584 (group150) 182798934) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group151 : List Nat := [69959, 69941, 69931, 69929, 69911, 69899, 69877, 69859, 69857]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win151 : Holds (Cert 584056832 585105408 15276584 15377163 (group151) 138017579) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group152 : List Nat := [69847, 69833, 69829, 69827, 69821, 69809, 69779, 69767, 69763, 69761, 69739, 69737]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win152 : Holds (Cert 585105408 586153984 15377163 15477662 (group152) 185125076) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group153 : List Nat := [69709, 69697, 69691, 69677, 69661, 69653, 69623]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win153 : Holds (Cert 586153984 587202560 15477662 15578090 (group153) 108664869) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group154 : List Nat := [69593, 69557, 69539, 69499, 69497, 69493, 69491]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win154 : Holds (Cert 587202560 588251136 15578090 15678585 (group154) 109506902) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group155 : List Nat := [69481, 69473, 69467, 69463, 69457, 69439, 69431, 69427, 69403, 69401, 69389, 69383, 69379, 69371]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win155 : Holds (Cert 588251136 589299712 15678585 15778786 (group155) 220128445) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group156 : List Nat := [69341, 69337, 69317, 69313, 69263, 69259, 69257, 69247, 69239]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win156 : Holds (Cert 589299712 590348288 15778786 15879257 (group156) 142535901) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group157 : List Nat := [69233, 69221, 69203, 69197, 69193, 69191, 69163, 69151, 69149, 69143, 69127, 69119]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win157 : Holds (Cert 590348288 591396864 15879257 15979380 (group157) 191140676) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group158 : List Nat := [69109, 69073, 69067, 69061, 69031, 69029, 69019, 69011, 69001, 68993]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win158 : Holds (Cert 591396864 592445440 15979380 16079685 (group158) 160386695) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group159 : List Nat := [68963, 68947, 68927, 68917, 68909, 68903, 68899, 68897, 68891, 68881, 68879]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win159 : Holds (Cert 592445440 593494016 16079685 16179914 (group159) 177592027) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group160 : List Nat := [68863, 68821, 68819, 68813, 68791, 68777, 68771, 68767, 68749]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win160 : Holds (Cert 593494016 594542592 16179914 16280472 (group160) 146146048) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group161 : List Nat := [68743, 68737, 68729, 68713, 68711, 68699, 68687, 68683, 68669, 68659, 68639, 68633]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win161 : Holds (Cert 594542592 595591168 16280472 16380725 (group161) 195904295) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group162 : List Nat := [68611, 68597, 68581, 68567, 68543, 68539, 68531, 68521, 68507]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win162 : Holds (Cert 595591168 596639744 16380725 16481073 (group162) 147948587) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group163 : List Nat := [68501, 68491, 68489, 68483, 68477, 68473, 68449, 68447, 68443, 68437, 68399, 68389]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win163 : Holds (Cert 596639744 597688320 16481073 16581363 (group163) 198252083) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group164 : List Nat := [68371, 68351, 68329, 68311, 68281, 68279]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win164 : Holds (Cert 597688320 598736896 16581363 16681611 (group164) 99808923) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group165 : List Nat := [68261, 68239, 68227, 68219, 68213, 68209, 68207, 68171, 68161, 68147]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win165 : Holds (Cert 598736896 599785472 16681611 16782114 (group165) 167314254) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group166 : List Nat := [68141, 68113, 68111, 68099, 68087, 68071, 68059, 68053, 68041]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win166 : Holds (Cert 599785472 600834048 16782114 16882347 (group166) 151485845) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group167 : List Nat := [68023, 67993, 67987, 67979, 67967, 67961, 67957, 67943, 67939, 67933, 67931, 67927]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win167 : Holds (Cert 600834048 601882624 16882347 16982406 (group167) 203241272) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group168 : List Nat := [67901, 67891, 67883, 67867, 67853, 67843, 67829, 67819, 67807, 67801]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win168 : Holds (Cert 601882624 602931200 16982406 17082696 (group168) 170318068) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group169 : List Nat := [67789, 67783, 67777, 67763, 67759, 67757, 67751, 67741, 67733, 67723, 67709, 67699, 67679]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win169 : Holds (Cert 602931200 603979776 17082696 17183093 (group169) 222587952) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group170 : List Nat := [67651, 67631, 67619, 67607, 67601, 67589, 67579, 67577, 67567, 67559]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win170 : Holds (Cert 603979776 605028352 17183093 17283418 (group170) 172462467) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group171 : List Nat := [67547, 67537, 67531, 67523, 67511, 67499, 67493, 67489, 67481, 67477, 67453, 67447]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win171 : Holds (Cert 605028352 606076928 17283418 17383705 (group171) 207973089) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group172 : List Nat := [67433, 67429, 67427, 67421, 67411, 67409, 67399, 67391, 67369, 67349, 67343, 67339]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win172 : Holds (Cert 606076928 607125504 17383705 17483984 (group172) 209063580) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group173 : List Nat := [67307, 67289, 67273, 67271, 67261, 67247, 67231, 67219, 67217, 67213, 67211]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win173 : Holds (Cert 607125504 608174080 17483984 17584239 (group173) 193009559) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group174 : List Nat := [67189, 67187, 67181, 67169, 67157, 67153, 67141, 67139, 67129, 67121, 67103]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win174 : Holds (Cert 608174080 609222656 17584239 17684415 (group174) 193936270) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group175 : List Nat := [67079, 67073, 67061, 67057, 67049, 67043, 67033, 67021, 67003, 66977]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win175 : Holds (Cert 609222656 610271232 17684415 17784992 (group175) 177279606) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group176 : List Nat := [66973, 66959, 66949, 66947, 66943, 66931, 66923, 66919, 66889, 66883, 66877, 66863]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win176 : Holds (Cert 610271232 611319808 17784992 17885039 (group176) 213971800) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group177 : List Nat := [66853, 66851, 66841, 66821, 66809, 66797, 66791, 66763, 66751, 66749]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win177 : Holds (Cert 611319808 612368384 17885039 17985298 (group177) 179347054) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group178 : List Nat := [66739, 66733, 66721, 66713, 66701, 66697, 66683, 66653, 66643]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win178 : Holds (Cert 612368384 613416960 17985298 18085001 (group178) 162235570) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group179 : List Nat := [66629, 66617, 66601, 66593, 66587, 66571, 66569, 66553, 66541, 66533, 66529, 66523]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win179 : Holds (Cert 613416960 614465536 18085001 18185072 (group179) 217657587) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group180 : List Nat := [66509, 66499, 66491, 66467, 66463, 66457, 66449, 66431, 66413]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win180 : Holds (Cert 614465536 615514112 18185072 18285640 (group180) 164086725) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group181 : List Nat := [66403, 66383, 66377, 66373, 66361, 66359, 66347, 66343, 66337, 66301, 66293]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win181 : Holds (Cert 615514112 616562688 18285640 18385635 (group181) 201642501) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group182 : List Nat := [66271, 66239, 66221, 66191, 66179]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win182 : Holds (Cert 616562688 617611264 18385635 18485869 (group182) 92242489) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group183 : List Nat := [66173, 66169, 66161, 66137, 66109, 66107, 66103, 66089, 66083, 66071, 66067]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win183 : Holds (Cert 617611264 618659840 18485869 18586091 (group183) 203962824) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group184 : List Nat := [66047, 66041, 66037, 66029, 65993, 65983, 65981, 65963, 65957]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win184 : Holds (Cert 618659840 619708416 18586091 18686131 (group184) 167780236) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group185 : List Nat := [65951, 65929, 65927, 65921, 65899, 65881, 65867, 65851, 65843]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win185 : Holds (Cert 619708416 620756992 18686131 18786167 (group185) 168641891) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group186 : List Nat := [65839, 65837, 65831, 65827, 65809, 65789, 65777, 65761]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win186 : Holds (Cert 620756992 621805568 18786167 18886089 (group186) 150535442) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group187 : List Nat := [65731, 65729, 65719, 65717, 65713, 65707, 65701, 65699, 65687, 65677, 65657, 65651, 65647, 65633, 65629]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win187 : Holds (Cert 621805568 622854144 18886089 18986336 (group187) 283908695) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group188 : List Nat := [65617, 65609, 65599, 65587, 65581, 65579, 65563, 65557, 65551, 65543, 65539, 65537, 65521, 65519]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win188 : Holds (Cert 622854144 623902720 18986336 19086593 (group188) 266533077) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group189 : List Nat := [65497, 65479, 65449, 65447, 65437, 65423, 65419, 65413, 65407]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win189 : Holds (Cert 623902720 624951296 19086593 19186978 (group189) 172352544) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group190 : List Nat := [65393, 65381, 65371, 65357, 65353, 65327, 65323, 65309, 65293]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win190 : Holds (Cert 624951296 625999872 19186978 19287169 (group190) 173142472) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group191 : List Nat := [65287, 65269, 65267, 65257, 65239, 65213, 65203, 65183]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win191 : Holds (Cert 625999872 627048448 19287169 19387356 (group191) 154676358) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group192 : List Nat := [65179, 65173, 65171, 65167, 65147, 65141, 65129, 65123, 65119, 65111, 65101, 65099, 65089]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win192 : Holds (Cert 627048448 628097024 19387356 19487255 (group192) 252606251) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group193 : List Nat := [65071, 65063, 65053, 65033, 65029, 65027, 65011, 65003, 64997, 64969]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win193 : Holds (Cert 628097024 629145600 19487255 19587229 (group193) 195314176) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group194 : List Nat := [64951, 64937, 64927, 64921, 64919, 64901, 64891, 64879, 64877, 64871]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win194 : Holds (Cert 629145600 630194176 19587229 19687454 (group194) 196406714) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group195 : List Nat := [64853, 64849, 64817, 64811, 64793, 64783, 64781, 64763]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win195 : Holds (Cert 630194176 631242752 19687454 19787551 (group195) 157876036) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group196 : List Nat := [64747, 64717, 64709, 64693, 64679, 64667, 64663, 64661]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win196 : Holds (Cert 631242752 632291328 19787551 19887530 (group196) 158726579) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group197 : List Nat := [64633, 64627, 64621, 64613, 64609, 64601, 64591, 64579, 64577, 64567, 64553]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win197 : Holds (Cert 632291328 633339904 19887530 19987665 (group197) 219220018) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group198 : List Nat := [64513, 64499, 64489, 64483, 64453, 64451, 64439, 64433]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win198 : Holds (Cert 633339904 634388480 19987665 20088007 (group198) 160388931) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group199 : List Nat := [64403, 64399, 64381, 64373, 64333, 64327]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win199 : Holds (Cert 634388480 635437056 20088007 20188158 (group199) 120860649) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group200 : List Nat := [64319, 64303, 64301, 64283, 64279, 64271, 64237, 64231, 64223, 64217]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win200 : Holds (Cert 635437056 636485632 20188158 20288245 (group200) 202404767) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group201 : List Nat := [64189, 64187, 64171, 64157, 64153, 64151, 64123]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win201 : Holds (Cert 636485632 637534208 20288245 20388115 (group201) 142376598) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group202 : List Nat := [64109, 64091, 64081, 64067, 64063, 64037, 64033, 64019, 64013, 64007]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win202 : Holds (Cert 637534208 638582784 20388115 20488138 (group202) 204434026) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group203 : List Nat := [63997, 63977, 63949, 63929, 63913, 63907, 63901]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win203 : Holds (Cert 638582784 639631360 20488138 20588220 (group203) 143857075) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group204 : List Nat := [63863, 63857, 63853, 63841, 63839, 63823, 63809, 63803, 63799]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win204 : Holds (Cert 639631360 640679936 20588220 20688188 (group204) 185880681) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group205 : List Nat := [63793, 63781, 63773, 63761, 63743, 63737, 63727, 63719, 63709, 63703, 63697]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win205 : Holds (Cert 640679936 641728512 20688188 20788152 (group205) 228151728) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group206 : List Nat := [63691, 63689, 63671, 63667, 63659, 63649, 63647, 63629, 63617, 63611, 63607, 63601, 63599, 63589]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win206 : Holds (Cert 641728512 642777088 20788152 20888013 (group206) 291755617) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group207 : List Nat := [63587, 63577, 63559, 63541, 63533, 63527, 63521, 63499, 63493, 63487]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win207 : Holds (Cert 642777088 643825664 20888013 20988155 (group207) 209411357) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group208 : List Nat := [63473, 63467, 63463, 63443, 63439, 63421, 63419, 63409, 63397, 63391, 63389]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win208 : Holds (Cert 643825664 644874240 20988155 21088066 (group208) 231459607) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group209 : List Nat := [63377, 63367, 63361, 63353, 63347, 63337, 63331, 63317, 63313, 63311, 63299, 63281]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win209 : Holds (Cert 644874240 645922816 21088066 21188237 (group209) 253613540) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group210 : List Nat := [63277, 63247, 63241, 63211, 63199, 63197, 63179]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win210 : Holds (Cert 645922816 646971392 21188237 21288051 (group210) 148699248) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group211 : List Nat := [63149, 63131, 63127, 63113, 63103, 63097, 63079, 63073]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win211 : Holds (Cert 646971392 648019968 21288051 21387766 (group211) 170819908) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group212 : List Nat := [63067, 63059, 63031, 63029, 62989, 62987, 62983, 62981, 62971]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win212 : Holds (Cert 648019968 649068544 21387766 21487589 (group212) 193036530) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group213 : List Nat := [62969, 62939, 62929, 62927, 62921, 62903, 62897, 62873]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win213 : Holds (Cert 649068544 650117120 21487589 21587460 (group213) 172303347) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group214 : List Nat := [62869, 62861, 62851, 62827, 62819, 62801, 62791, 62773]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win214 : Holds (Cert 650117120 651165696 21587460 21687531 (group214) 173058454) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group215 : List Nat := [62761, 62753, 62743, 62731, 62723, 62701, 62687, 62683]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win215 : Holds (Cert 651165696 652214272 21687531 21787328 (group215) 173858988) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group216 : List Nat := [62659, 62653, 62639, 62633, 62627, 62617, 62603, 62597, 62591, 62581]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win216 : Holds (Cert 652214272 653262848 21787328 21887468 (group216) 218343176) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group217 : List Nat := [62563, 62549, 62539, 62533, 62507, 62501, 62497, 62483, 62477, 62473, 62467]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win217 : Holds (Cert 653262848 654311424 21887468 21987568 (group217) 241403795) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group218 : List Nat := [62459, 62423, 62417, 62401, 62383]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win218 : Holds (Cert 654311424 655360000 21987568 22087484 (group218) 110186580) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group219 : List Nat := [62351, 62347, 62327, 62323, 62311, 62303, 62299, 62297, 62273]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win219 : Holds (Cert 655360000 656408576 22087484 22187421 (group219) 199255793) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group220 : List Nat := [62233, 62219, 62213, 62207, 62201, 62191, 62189, 62171]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win220 : Holds (Cert 656408576 657457152 22187421 22287270 (group220) 178011666) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group221 : List Nat := [62143, 62141, 62137, 62131, 62129, 62119, 62099, 62081, 62071]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win221 : Holds (Cert 657457152 658505728 22287270 22386839 (group221) 201043235) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group222 : List Nat := [62057, 62053, 62047, 62039, 62017, 62011, 62003, 61991, 61987, 61981, 61979]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win222 : Holds (Cert 658505728 659554304 22386839 22486733 (group222) 246850353) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group223 : List Nat := [61967, 61961, 61949, 61933, 61927, 61909, 61879]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win223 : Holds (Cert 659554304 660602880 22486733 22586662 (group223) 157674449) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group224 : List Nat := [61871, 61861, 61843, 61837, 61819, 61813, 61781]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win224 : Holds (Cert 660602880 661651456 22586662 22686374 (group224) 158386721) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group225 : List Nat := [61757, 61751, 61729, 61723, 61717, 61703, 61687, 61681]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win225 : Holds (Cert 661651456 662700032 22686374 22786147 (group225) 181938760) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group226 : List Nat := [61673, 61667, 61657, 61651, 61643, 61637, 61631, 61627, 61613, 61609, 61603, 61583]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win226 : Holds (Cert 662700032 663748608 22786147 22885984 (group226) 273960175) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group227 : List Nat := [61561, 61559, 61553, 61547, 61543, 61519, 61511, 61507, 61493, 61487, 61483]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win227 : Holds (Cert 663748608 664797184 22885984 22985772 (group227) 252359396) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group228 : List Nat := [61471, 61469, 61463, 61441, 61417, 61409, 61403]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win228 : Holds (Cert 664797184 665845760 22985772 23085240 (group228) 161203363) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group229 : List Nat := [61381, 61379, 61363, 61357, 61343, 61339, 61333, 61331, 61297, 61291]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win229 : Holds (Cert 665845760 666894336 23085240 23185427 (group229) 231298099) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group230 : List Nat := [61283, 61261, 61253, 61231, 61223, 61211]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win230 : Holds (Cert 666894336 667942912 23185427 23285413 (group230) 139387868) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group231 : List Nat := [61169, 61153, 61151, 61141, 61129, 61121, 61099]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win231 : Holds (Cert 667942912 668991488 23285413 23385571 (group231) 163392026) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group232 : List Nat := [61091, 61057, 61051, 61043, 61031, 61027, 61007, 61001]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win232 : Holds (Cert 668991488 670040064 23385571 23484973 (group232) 187560189) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group233 : List Nat := [60961, 60953, 60943, 60937, 60923, 60919, 60917, 60913]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win233 : Holds (Cert 670040064 671088640 23484973 23585077 (group233) 188440448) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group234 : List Nat := [60901, 60899, 60889, 60887, 60869, 60859, 60821, 60811]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win234 : Holds (Cert 671088640 672137216 23585077 23684948 (group234) 188997197) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group235 : List Nat := [60793, 60779, 60773, 60763, 60761, 60757, 60737, 60733, 60727, 60719]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win235 : Holds (Cert 672137216 673185792 23684948 23784382 (group235) 237431929) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group236 : List Nat := [60703, 60689, 60679, 60661, 60659, 60649, 60647, 60637, 60631, 60623]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win236 : Holds (Cert 673185792 674234368 23784382 23884401 (group236) 238449826) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group237 : List Nat := [60617, 60611, 60607, 60601, 60589, 60539, 60527]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win237 : Holds (Cert 674234368 675282944 23884401 23984060 (group237) 167458509) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group238 : List Nat := [60521, 60509, 60497, 60493, 60457, 60449, 60443]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win238 : Holds (Cert 675282944 676331520 23984060 24083702 (group238) 168223744) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group239 : List Nat := [60427, 60413, 60397, 60383, 60373, 60353, 60343]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win239 : Holds (Cert 676331520 677380096 24083702 24183680 (group239) 168948341) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group240 : List Nat := [60337, 60331, 60317, 60293, 60289, 60271, 60259, 60257, 60251]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win240 : Holds (Cert 677380096 678428672 24183680 24283626 (group240) 218131868) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group241 : List Nat := [60223, 60217, 60209, 60169, 60167, 60161]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win241 : Holds (Cert 678428672 679477248 24283626 24383396 (group241) 146054622) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group242 : List Nat := [60149, 60139, 60133, 60127, 60107, 60103, 60101, 60091, 60089, 60083, 60077]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win242 : Holds (Cert 679477248 680525824 24383396 24483137 (group242) 268736012) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group243 : List Nat := [60041, 60037, 60029, 60017, 60013, 59999, 59981, 59971]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win243 : Holds (Cert 680525824 681574400 24483137 24582871 (group243) 196289265) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group244 : List Nat := [59957, 59951, 59929, 59921, 59887, 59879]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win244 : Holds (Cert 681574400 682622976 24582871 24682625 (group244) 147803012) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group245 : List Nat := [59863, 59833, 59809, 59797, 59791]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win245 : Holds (Cert 682622976 683671552 24682625 24782271 (group245) 123722355) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group246 : List Nat := [59779, 59771, 59753, 59747, 59743, 59729, 59723, 59707, 59699, 59693]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win246 : Holds (Cert 683671552 684720128 24782271 24881826 (group246) 248359753) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group247 : List Nat := [59671, 59669, 59663, 59659, 59651, 59629, 59627, 59621, 59617, 59611]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win247 : Holds (Cert 684720128 685768704 24881826 24981622 (group247) 249369515) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group248 : List Nat := [59581, 59567, 59561, 59557, 59539, 59513]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win248 : Holds (Cert 685768704 686817280 24981622 25081186 (group248) 150204297) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group249 : List Nat := [59509, 59497, 59473, 59471, 59467, 59453, 59447, 59443, 59441]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win249 : Holds (Cert 686817280 687865856 25081186 25180669 (group249) 226156718) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group250 : List Nat := [59419, 59417, 59407, 59399, 59393, 59387, 59377, 59369, 59359, 59357, 59351, 59341, 59333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win250 : Holds (Cert 687865856 688914432 25180669 25280267 (group250) 327944856) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group251 : List Nat := [59281, 59273, 59263, 59243, 59239]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win251 : Holds (Cert 688914432 689963008 25280267 25379850 (group251) 126782004) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group252 : List Nat := [59233, 59221, 59219, 59209, 59207, 59197, 59183, 59167, 59159, 59149]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win252 : Holds (Cert 689963008 691011584 25379850 25479552 (group252) 254288385) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group253 : List Nat := [59141, 59123, 59119, 59113, 59107, 59093, 59083, 59077, 59069, 59063]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win253 : Holds (Cert 691011584 692060160 25479552 25579079 (group253) 255350425) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group254 : List Nat := [59053, 59051, 59029, 59023, 59021, 59011, 59009, 58997, 58991, 58979]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win254 : Holds (Cert 692060160 693108736 25579079 25678820 (group254) 256266749) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group255 : List Nat := [58967, 58963, 58943, 58937, 58921, 58913, 58909, 58907, 58901, 58897, 58889]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win255 : Holds (Cert 693108736 694157312 25678820 25778164 (group255) 283046214) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group256 : List Nat := [58831]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win256 : Holds (Cert 694157312 695205888 25778164 25877934 (group256) 25833733) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group257 : List Nat := [58789, 58787, 58771, 58763, 58757, 58741, 58733, 58727, 58711]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win257 : Holds (Cert 695205888 696254464 25877934 25977780 (group257) 233293423) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group258 : List Nat := [58699, 58693, 58687, 58679, 58661, 58657, 58631]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win258 : Holds (Cert 696254464 697303040 25977780 26077189 (group258) 182087826) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group259 : List Nat := [58613, 58603, 58601, 58579, 58573, 58567, 58549, 58543, 58537]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win259 : Holds (Cert 697303040 698351616 26077189 26176839 (group259) 235114567) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group260 : List Nat := [58511, 58481, 58477, 58453, 58451, 58441]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win260 : Holds (Cert 698351616 699400192 26176839 26276389 (group260) 157456106) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group261 : List Nat := [58439, 58427, 58417, 58411, 58403, 58393, 58391, 58379, 58369, 58367, 58363]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win261 : Holds (Cert 699400192 700448768 26276389 26375947 (group261) 289579010) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group262 : List Nat := [58337, 58321, 58313, 58309, 58271]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win262 : Holds (Cert 700448768 701497344 26375947 26475419 (group262) 132116893) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group263 : List Nat := [58243, 58237, 58231, 58229, 58217, 58211, 58207, 58199, 58193, 58189]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win263 : Holds (Cert 701497344 702545920 26475419 26574797 (group263) 265314623) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group264 : List Nat := [58171, 58169, 58153, 58151, 58147, 58129, 58111, 58109, 58099]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win264 : Holds (Cert 702545920 703594496 26574797 26674427 (group264) 239586168) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group265 : List Nat := [58073, 58067, 58061, 58057, 58049, 58043, 58031, 58027, 58013]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win265 : Holds (Cert 703594496 704643072 26674427 26773971 (group265) 240526919) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def group266 : List Nat := (((((([57991, 57977, 57973, 57947, 57943, 57923, 57917, 57901, 57899, 57881, 57859, 57853, 57847, 57839, 57829, 57809, 57803, 57793, 57791, 57787, 57781] ++ [57773, 57751, 57737, 57731, 57727, 57719, 57713, 57709, 57697, 57689, 57679, 57667, 57653, 57649, 57641, 57637, 57601, 57593, 57587, 57571, 57559]) ++ ([57557, 57529, 57527, 57503, 57493, 57487, 57467, 57457, 57427, 57413, 57397, 57389, 57383, 57373, 57367, 57349, 57347, 57331, 57329, 57301, 57287] ++ [57283, 57271, 57269, 57259, 57251, 57241, 57223, 57221, 57203, 57193, 57191, 57179, 57173, 57163, 57149, 57143, 57139, 57131, 57119, 57107, 57097])) ++ (([57089, 57077, 57073, 57059, 57047, 57041, 57037, 56999, 56993, 56989, 56983, 56963, 56957, 56951, 56941, 56929, 56923, 56921, 56911, 56909, 56897] ++ [56893, 56891, 56873, 56857, 56843, 56827, 56821, 56813, 56809, 56807, 56783, 56779, 56773, 56767, 56747, 56737, 56731, 56713, 56711, 56701, 56687]) ++ ([56681, 56671, 56663, 56659, 56633, 56629, 56611, 56599, 56597, 56591, 56569, 56543, 56533, 56531, 56527, 56519, 56509, 56503, 56501, 56489, 56479] ++ [56477, 56473, 56467, 56453, 56443, 56437, 56431, 56417, 56401, 56393, 56383, 56377, 56369, 56359, 56333, 56311, 56299, 56269, 56267, 56263, 56249]))) ++ ((([56239, 56237, 56209, 56207, 56197, 56179, 56171, 56167, 56149, 56131, 56123, 56113, 56101, 56099, 56093, 56087, 56081, 56053, 56041, 56039, 56009] ++ [56003, 55997, 55987, 55967, 55949, 55933, 55931, 55927, 55921, 55903, 55901, 55897, 55889, 55871, 55849, 55843, 55837, 55829, 55823, 55819, 55817]) ++ ([55813, 55807, 55799, 55793, 55787, 55763, 55733, 55721, 55717, 55711, 55697, 55691, 55681, 55673, 55667, 55663, 55661, 55639, 55633, 55631, 55621] ++ [55619, 55609, 55603, 55589, 55579, 55547, 55541, 55529, 55511, 55501, 55487, 55469, 55457, 55441, 55439, 55411, 55399, 55381, 55373, 55351, 55343])) ++ (([55339, 55337, 55333, 55331, 55313, 55291, 55259, 55249, 55243, 55229, 55219, 55217, 55213, 55207, 55201, 55171, 55163, 55147, 55127, 55117, 55109] ++ [55103, 55079, 55073, 55061, 55057, 55051, 55049, 55021, 55009, 55001, 54983, 54979, 54973, 54959, 54949, 54941, 54919, 54917, 54907, 54881, 54877]) ++ ([54869, 54851, 54833, 54829, 54799, 54787, 54779, 54773, 54767, 54751, 54727, 54721, 54713, 54709, 54679, 54673, 54667, 54647, 54631, 54629, 54623] ++ [54617, 54601, 54583, 54581, 54577, 54563, 54559, 54547, 54541, 54539, 54521, 54517, 54503, 54499, 54497, 54493, 54469, 54449, 54443, 54437, 54421, 54419])))) ++ (((([54413, 54409, 54403, 54401, 54377, 54371, 54367, 54361, 54347, 54331, 54323, 54319, 54311, 54293, 54287, 54277, 54269, 54251, 54217, 54193, 54181] ++ [54167, 54163, 54151, 54139, 54133, 54121, 54101, 54091, 54083, 54059, 54049, 54037, 54013, 54011, 54001, 53993, 53987, 53959, 53951, 53939, 53927]) ++ ([53923, 53917, 53899, 53897, 53891, 53887, 53881, 53861, 53857, 53849, 53831, 53819, 53813, 53791, 53783, 53777, 53773, 53759, 53731, 53719, 53717] ++ [53699, 53693, 53681, 53657, 53653, 53639, 53633, 53629, 53623, 53617, 53611, 53609, 53597, 53593, 53591, 53569, 53551, 53549, 53527, 53507, 53503])) ++ (([53479, 53453, 53441, 53437, 53419, 53411, 53407, 53401, 53381, 53377, 53359, 53353, 53327, 53323, 53309, 53299, 53281, 53279, 53269, 53267, 53239] ++ [53233, 53231, 53201, 53197, 53189, 53173, 53171, 53161, 53149, 53147, 53129, 53117, 53113, 53101, 53093, 53089, 53087, 53077, 53069, 53051, 53047]) ++ ([53017, 53003, 52999, 52981, 52973, 52967, 52963, 52957, 52951, 52937, 52919, 52903, 52901, 52889, 52883, 52879, 52861, 52859, 52837, 52817, 52813] ++ [52807, 52783, 52769, 52757, 52747, 52733, 52727, 52721, 52711, 52709, 52697, 52691, 52673, 52667, 52639, 52631, 52627, 52609, 52583, 52579, 52571]))) ++ ((([52567, 52561, 52553, 52543, 52541, 52529, 52517, 52511, 52501, 52489, 52457, 52453, 52433, 52391, 52387, 52379, 52369, 52363, 52361, 52321, 52313] ++ [52301, 52291, 52289, 52267, 52259, 52253, 52249, 52237, 52223, 52201, 52189, 52183, 52181, 52177, 52163, 52153, 52147, 52127, 52121, 52103, 52081]) ++ ([52069, 52067, 52057, 52051, 52027, 52021, 52009, 51991, 51977, 51973, 51971, 51949, 51941, 51929, 51913, 51907, 51899, 51893, 51871, 51869, 51859] ++ [51853, 51839, 51829, 51827, 51817, 51803, 51797, 51787, 51769, 51767, 51749, 51721, 51719, 51713, 51691, 51683, 51679, 51673, 51659, 51647, 51637])) ++ (([51631, 51613, 51607, 51599, 51593, 51581, 51577, 51563, 51551, 51539, 51521, 51517, 51511, 51503, 51487, 51481, 51479, 51473, 51461, 51449, 51439] ++ [51437, 51431, 51427, 51421, 51419, 51413, 51407, 51383, 51361, 51349, 51347, 51343, 51341, 51329, 51307, 51287, 51283, 51263, 51257, 51241, 51239]) ++ ([51229, 51217, 51203, 51199, 51197, 51193, 51169, 51157, 51151, 51137, 51133, 51131, 51109, 51071, 51061, 51059, 51047, 51043, 51031, 51001, 50993] ++ [50989, 50971, 50969, 50957, 50951, 50929, 50923, 50909, 50893, 50891, 50873, 50867, 50857, 50849, 50839, 50833, 50821, 50789, 50777, 50773, 50767, 50753]))))) ++ ((((([50741, 50723, 50707, 50683, 50671, 50651, 50647, 50627, 50599, 50593, 50591, 50587, 50581, 50551, 50549, 50543, 50539, 50527, 50513, 50503, 50497] ++ [50461, 50459, 50441, 50423, 50417, 50411, 50387, 50383, 50377, 50363, 50359, 50341, 50333, 50329, 50321, 50311, 50291, 50287, 50273, 50263, 50261]) ++ ([50231, 50227, 50221, 50207, 50177, 50159, 50153, 50147, 50131, 50129, 50123, 50119, 50111, 50101, 50093, 50087, 50077, 50069, 50053, 50051, 50047] ++ [50033, 50023, 50021, 49999, 49993, 49991, 49957, 49943, 49939, 49937, 49927, 49921, 49919, 49891, 49877, 49871, 49853, 49843, 49831, 49823, 49811])) ++ (([49807, 49801, 49789, 49787, 49783, 49757, 49747, 49741, 49739, 49727, 49711, 49697, 49681, 49669, 49667, 49663, 49639, 49633, 49627, 49613, 49603] ++ [49597, 49559, 49549, 49547, 49537, 49531, 49529, 49523, 49499, 49481, 49477, 49463, 49459, 49451, 49433, 49429, 49417, 49411, 49409, 49393, 49391]) ++ ([49369, 49367, 49363, 49339, 49333, 49331, 49307, 49297, 49279, 49277, 49261, 49253, 49223, 49211, 49207, 49201, 49199, 49193, 49177, 49171, 49169] ++ [49157, 49139, 49123, 49121, 49117, 49109, 49103, 49081, 49069, 49057, 49043, 49037, 49033, 49031, 49019, 49009, 49003, 48991, 48989, 48973, 48953]))) ++ ((([48947, 48907, 48889, 48883, 48871, 48869, 48859, 48857, 48847, 48823, 48821, 48817, 48809, 48799, 48787, 48781, 48779, 48767, 48761, 48757, 48751] ++ [48733, 48731, 48679, 48677, 48673, 48661, 48649, 48647, 48623, 48619, 48611, 48593, 48589, 48571, 48563, 48541, 48539, 48533, 48527, 48523, 48497]) ++ ([48491, 48487, 48481, 48479, 48473, 48463, 48449, 48437, 48413, 48409, 48407, 48397, 48383, 48371, 48353, 48341, 48337, 48313, 48311, 48299, 48281] ++ [48271, 48259, 48247, 48239, 48221, 48197, 48193, 48187, 48179, 48163, 48157, 48131, 48121, 48119, 48109, 48091, 48079, 48073, 48049, 48029, 48023])) ++ (([48017, 47981, 47977, 47969, 47963, 47951, 47947, 47939, 47933, 47917, 47911, 47903, 47881, 47869, 47857, 47843, 47837, 47819, 47809, 47807, 47797] ++ [47791, 47779, 47777, 47743, 47741, 47737, 47717, 47713, 47711, 47701, 47699, 47681, 47659, 47657, 47653, 47639, 47629, 47623, 47609, 47599, 47591]) ++ ([47581, 47569, 47563, 47543, 47533, 47527, 47521, 47513, 47507, 47501, 47497, 47491, 47459, 47441, 47431, 47419, 47417, 47407, 47389, 47387, 47381] ++ [47363, 47353, 47351, 47339, 47317, 47309, 47303, 47297, 47293, 47287, 47279, 47269, 47251, 47237, 47221, 47207, 47189, 47161, 47149, 47147, 47143, 47137])))) ++ (((([47129, 47123, 47119, 47111, 47093, 47087, 47059, 47057, 47051, 47041, 47017, 46997, 46993, 46957, 46933, 46919, 46901, 46889, 46877, 46867, 46861] ++ [46853, 46831, 46829, 46819, 46817, 46811, 46807, 46771, 46769, 46757, 46751, 46747, 46727, 46723, 46703, 46691, 46687, 46681, 46679, 46663, 46649]) ++ ([46643, 46639, 46633, 46619, 46601, 46591, 46589, 46573, 46567, 46559, 46549, 46523, 46511, 46507, 46499, 46489, 46477, 46471, 46457, 46451, 46447] ++ [46441, 46439, 46411, 46399, 46381, 46351, 46349, 46337, 46327, 46309, 46307, 46301, 46279, 46273, 46271, 46261, 46237, 46229, 46219, 46199, 46187])) ++ (([46183, 46181, 46171, 46153, 46147, 46141, 46133, 46103, 46099, 46093, 46091, 46073, 46061, 46051, 46049, 46027, 46021, 45989, 45979, 45971, 45959] ++ [45953, 45949, 45943, 45893, 45887, 45869, 45863, 45853, 45841, 45833, 45827, 45823, 45821, 45817, 45779, 45767, 45763, 45757, 45751, 45737, 45707]) ++ ([45697, 45691, 45677, 45673, 45667, 45659, 45641, 45631, 45613, 45599, 45589, 45587, 45569, 45557, 45553, 45541, 45533, 45523, 45503, 45497, 45491] ++ [45481, 45439, 45433, 45427, 45413, 45403, 45389, 45377, 45361, 45343, 45341, 45337, 45329, 45319, 45317, 45307, 45293, 45289, 45281, 45263, 45259]))) ++ ((([45247, 45233, 45197, 45191, 45181, 45179, 45161, 45139, 45137, 45131, 45127, 45121, 45119, 45083, 45077, 45061, 45053, 45013, 45007, 44987, 44983] ++ [44971, 44963, 44959, 44953, 44939, 44927, 44917, 44909, 44893, 44887, 44879, 44867, 44851, 44843, 44839, 44819, 44809, 44797, 44789, 44777, 44773]) ++ ([44771, 44753, 44741, 44729, 44711, 44701, 44699, 44687, 44683, 44657, 44651, 44647, 44641, 44633, 44623, 44621, 44617, 44587, 44579, 44563, 44549] ++ [44543, 44537, 44533, 44531, 44519, 44507, 44501, 44497, 44491, 44483, 44453, 44449, 44417, 44389, 44383, 44381, 44371, 44357, 44351, 44293, 44281])) ++ (([44279, 44273, 44269, 44267, 44263, 44257, 44249, 44221, 44207, 44203, 44201, 44189, 44179, 44171, 44159, 44131, 44129, 44123, 44119, 44111, 44101] ++ [44089, 44087, 44071, 44059, 44053, 44041, 44029, 44027, 44021, 44017, 43997, 43991, 43987, 43973, 43969, 43963, 43961, 43951, 43943, 43933, 43913]) ++ ([43891, 43889, 43867, 43853, 43801, 43793, 43789, 43787, 43783, 43781, 43777, 43759, 43753, 43721, 43717, 43711, 43691, 43669, 43661, 43651, 43649] ++ [43633, 43627, 43613, 43609, 43607, 43597, 43591, 43579, 43577, 43573, 43543, 43541, 43517, 43499, 43487, 43481, 43457, 43451, 43441, 43427, 43411, 43403]))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win266 : Holds (inside 704643072 704643072 group266 = true ∧ 26773971 * group266.length = 36091312908) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def allPrimes : List Nat :=
  ((((((((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ group7))) ++ (((group8 ++ group9) ++ (group10 ++ group11)) ++ ((group12 ++ group13) ++ (group14 ++ group15)))) ++ ((((group16 ++ group17) ++ (group18 ++ group19)) ++ ((group20 ++ group21) ++ (group22 ++ group23))) ++ (((group24 ++ group25) ++ (group26 ++ group27)) ++ ((group28 ++ group29) ++ (group30 ++ (group31 ++ group32)))))) ++ (((((group33 ++ group34) ++ (group35 ++ group36)) ++ ((group37 ++ group38) ++ (group39 ++ group40))) ++ (((group41 ++ group42) ++ (group43 ++ group44)) ++ ((group45 ++ group46) ++ (group47 ++ group48)))) ++ ((((group49 ++ group50) ++ (group51 ++ group52)) ++ ((group53 ++ group54) ++ (group55 ++ group56))) ++ (((group57 ++ group58) ++ (group59 ++ group60)) ++ ((group61 ++ group62) ++ (group63 ++ (group64 ++ group65))))))) ++ ((((((group66 ++ group67) ++ (group68 ++ group69)) ++ ((group70 ++ group71) ++ (group72 ++ group73))) ++ (((group74 ++ group75) ++ (group76 ++ group77)) ++ ((group78 ++ group79) ++ (group80 ++ group81)))) ++ ((((group82 ++ group83) ++ (group84 ++ group85)) ++ ((group86 ++ group87) ++ (group88 ++ group89))) ++ (((group90 ++ group91) ++ (group92 ++ group93)) ++ ((group94 ++ group95) ++ (group96 ++ (group97 ++ group98)))))) ++ (((((group99 ++ group100) ++ (group101 ++ group102)) ++ ((group103 ++ group104) ++ (group105 ++ group106))) ++ (((group107 ++ group108) ++ (group109 ++ group110)) ++ ((group111 ++ group112) ++ (group113 ++ (group114 ++ group115))))) ++ ((((group116 ++ group117) ++ (group118 ++ group119)) ++ ((group120 ++ group121) ++ (group122 ++ group123))) ++ (((group124 ++ group125) ++ (group126 ++ group127)) ++ ((group128 ++ group129) ++ (group130 ++ (group131 ++ group132)))))))) ++ (((((((group133 ++ group134) ++ (group135 ++ group136)) ++ ((group137 ++ group138) ++ (group139 ++ group140))) ++ (((group141 ++ group142) ++ (group143 ++ group144)) ++ ((group145 ++ group146) ++ (group147 ++ group148)))) ++ ((((group149 ++ group150) ++ (group151 ++ group152)) ++ ((group153 ++ group154) ++ (group155 ++ group156))) ++ (((group157 ++ group158) ++ (group159 ++ group160)) ++ ((group161 ++ group162) ++ (group163 ++ (group164 ++ group165)))))) ++ (((((group166 ++ group167) ++ (group168 ++ group169)) ++ ((group170 ++ group171) ++ (group172 ++ group173))) ++ (((group174 ++ group175) ++ (group176 ++ group177)) ++ ((group178 ++ group179) ++ (group180 ++ (group181 ++ group182))))) ++ ((((group183 ++ group184) ++ (group185 ++ group186)) ++ ((group187 ++ group188) ++ (group189 ++ group190))) ++ (((group191 ++ group192) ++ (group193 ++ group194)) ++ ((group195 ++ group196) ++ (group197 ++ (group198 ++ group199))))))) ++ ((((((group200 ++ group201) ++ (group202 ++ group203)) ++ ((group204 ++ group205) ++ (group206 ++ group207))) ++ (((group208 ++ group209) ++ (group210 ++ group211)) ++ ((group212 ++ group213) ++ (group214 ++ group215)))) ++ ((((group216 ++ group217) ++ (group218 ++ group219)) ++ ((group220 ++ group221) ++ (group222 ++ group223))) ++ (((group224 ++ group225) ++ (group226 ++ group227)) ++ ((group228 ++ group229) ++ (group230 ++ (group231 ++ group232)))))) ++ (((((group233 ++ group234) ++ (group235 ++ group236)) ++ ((group237 ++ group238) ++ (group239 ++ group240))) ++ (((group241 ++ group242) ++ (group243 ++ group244)) ++ ((group245 ++ group246) ++ (group247 ++ (group248 ++ group249))))) ++ ((((group250 ++ group251) ++ (group252 ++ group253)) ++ ((group254 ++ group255) ++ (group256 ++ group257))) ++ (((group258 ++ group259) ++ (group260 ++ group261)) ++ ((group262 ++ group263) ++ (group264 ++ (group265 ++ group266)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private def primes_ok : Holds (same primes allPrimes = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem whole : Segment 425721856 704643072 0 26773971 allPrimes 74078838528 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (checked win0) (checked win1)) (merge (checked win2) (checked win3))) (merge (merge (checked win4) (checked win5)) (merge (checked win6) (checked win7)))) (merge (merge (merge (checked win8) (checked win9)) (merge (checked win10) (checked win11))) (merge (merge (checked win12) (checked win13)) (merge (checked win14) (checked win15))))) (merge (merge (merge (merge (checked win16) (checked win17)) (merge (checked win18) (checked win19))) (merge (merge (checked win20) (checked win21)) (merge (checked win22) (checked win23)))) (merge (merge (merge (checked win24) (checked win25)) (merge (checked win26) (checked win27))) (merge (merge (checked win28) (checked win29)) (merge (checked win30) (merge (checked win31) (checked win32))))))) (merge (merge (merge (merge (merge (checked win33) (checked win34)) (merge (checked win35) (checked win36))) (merge (merge (checked win37) (checked win38)) (merge (checked win39) (checked win40)))) (merge (merge (merge (checked win41) (checked win42)) (merge (checked win43) (checked win44))) (merge (merge (checked win45) (checked win46)) (merge (checked win47) (checked win48))))) (merge (merge (merge (merge (checked win49) (checked win50)) (merge (checked win51) (checked win52))) (merge (merge (checked win53) (checked win54)) (merge (checked win55) (checked win56)))) (merge (merge (merge (checked win57) (checked win58)) (merge (checked win59) (checked win60))) (merge (merge (checked win61) (checked win62)) (merge (checked win63) (merge (checked win64) (checked win65)))))))) (merge (merge (merge (merge (merge (merge (checked win66) (checked win67)) (merge (checked win68) (checked win69))) (merge (merge (checked win70) (checked win71)) (merge (checked win72) (checked win73)))) (merge (merge (merge (checked win74) (checked win75)) (merge (checked win76) (checked win77))) (merge (merge (checked win78) (checked win79)) (merge (checked win80) (checked win81))))) (merge (merge (merge (merge (checked win82) (checked win83)) (merge (checked win84) (checked win85))) (merge (merge (checked win86) (checked win87)) (merge (checked win88) (checked win89)))) (merge (merge (merge (checked win90) (checked win91)) (merge (checked win92) (checked win93))) (merge (merge (checked win94) (checked win95)) (merge (checked win96) (merge (checked win97) (checked win98))))))) (merge (merge (merge (merge (merge (checked win99) (checked win100)) (merge (checked win101) (checked win102))) (merge (merge (checked win103) (checked win104)) (merge (checked win105) (checked win106)))) (merge (merge (merge (checked win107) (checked win108)) (merge (checked win109) (checked win110))) (merge (merge (checked win111) (checked win112)) (merge (checked win113) (merge (checked win114) (checked win115)))))) (merge (merge (merge (merge (checked win116) (checked win117)) (merge (checked win118) (checked win119))) (merge (merge (checked win120) (checked win121)) (merge (checked win122) (checked win123)))) (merge (merge (merge (checked win124) (checked win125)) (merge (checked win126) (checked win127))) (merge (merge (checked win128) (checked win129)) (merge (checked win130) (merge (checked win131) (checked win132))))))))) (merge (merge (merge (merge (merge (merge (merge (checked win133) (checked win134)) (merge (checked win135) (checked win136))) (merge (merge (checked win137) (checked win138)) (merge (checked win139) (checked win140)))) (merge (merge (merge (checked win141) (checked win142)) (merge (checked win143) (checked win144))) (merge (merge (checked win145) (checked win146)) (merge (checked win147) (checked win148))))) (merge (merge (merge (merge (checked win149) (checked win150)) (merge (checked win151) (checked win152))) (merge (merge (checked win153) (checked win154)) (merge (checked win155) (checked win156)))) (merge (merge (merge (checked win157) (checked win158)) (merge (checked win159) (checked win160))) (merge (merge (checked win161) (checked win162)) (merge (checked win163) (merge (checked win164) (checked win165))))))) (merge (merge (merge (merge (merge (checked win166) (checked win167)) (merge (checked win168) (checked win169))) (merge (merge (checked win170) (checked win171)) (merge (checked win172) (checked win173)))) (merge (merge (merge (checked win174) (checked win175)) (merge (checked win176) (checked win177))) (merge (merge (checked win178) (checked win179)) (merge (checked win180) (merge (checked win181) (checked win182)))))) (merge (merge (merge (merge (checked win183) (checked win184)) (merge (checked win185) (checked win186))) (merge (merge (checked win187) (checked win188)) (merge (checked win189) (checked win190)))) (merge (merge (merge (checked win191) (checked win192)) (merge (checked win193) (checked win194))) (merge (merge (checked win195) (checked win196)) (merge (checked win197) (merge (checked win198) (checked win199)))))))) (merge (merge (merge (merge (merge (merge (checked win200) (checked win201)) (merge (checked win202) (checked win203))) (merge (merge (checked win204) (checked win205)) (merge (checked win206) (checked win207)))) (merge (merge (merge (checked win208) (checked win209)) (merge (checked win210) (checked win211))) (merge (merge (checked win212) (checked win213)) (merge (checked win214) (checked win215))))) (merge (merge (merge (merge (checked win216) (checked win217)) (merge (checked win218) (checked win219))) (merge (merge (checked win220) (checked win221)) (merge (checked win222) (checked win223)))) (merge (merge (merge (checked win224) (checked win225)) (merge (checked win226) (checked win227))) (merge (merge (checked win228) (checked win229)) (merge (checked win230) (merge (checked win231) (checked win232))))))) (merge (merge (merge (merge (merge (checked win233) (checked win234)) (merge (checked win235) (checked win236))) (merge (merge (checked win237) (checked win238)) (merge (checked win239) (checked win240)))) (merge (merge (merge (checked win241) (checked win242)) (merge (checked win243) (checked win244))) (merge (merge (checked win245) (checked win246)) (merge (checked win247) (merge (checked win248) (checked win249)))))) (merge (merge (merge (merge (checked win250) (checked win251)) (merge (checked win252) (checked win253))) (merge (merge (checked win254) (checked win255)) (merge (checked win256) (checked win257)))) (merge (merge (merge (checked win258) (checked win259)) (merge (checked win260) (checked win261))) (merge (merge (checked win262) (checked win263)) (merge (checked win264) (merge (checked win265) (endpoint win266))))))))))

private theorem result :
    ∑ p ∈ (Nat.primesLE 96007).filter (43399 < ·),
      score (Nat.primeCounting' 851443712) p = 74078838528 :=
  finish 425721856 851443712 (by decide) whole (same_eq primes_ok)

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
  ∑ b ∈ Finset.Ico 12992 21504,
    ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066/p/65536)).card
      + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066/p/65536 = b),
          (Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)))
    = 74078838528 := by
  let S := (Nat.primesLE 9041289).filter (43399 < ·)
  let U := (Nat.primesLE 96007).filter (43399 < ·)
  let q := fun p => 81744924555066 / p / 65536
  let c := fun b : ℕ => Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)
  let g := fun p b : ℕ => Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)
  refine (swap_sum S (Ico 12992 21504) c q g).trans ?_
  have sub : U ⊆ S := by
    intro p hp
    simp only [S, U, mem_filter, Nat.mem_primesLE] at hp ⊢
    exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
  rw [← Finset.sum_subset sub]
  · refine Eq.trans ?_ result
    apply Finset.sum_congr rfl
    intro p hp
    simp only [U, mem_filter, Nat.mem_primesLE] at hp
    have ht : 851443712 ≤ 81744924555066 / p :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq : 12992 ≤ 81744924555066 / p / 65536 := by omega
    exact clipped 12992 21504 _ (by decide) hq (by omega)
  · intro p hp hn
    simp only [U,S,mem_filter,Nat.mem_primesLE] at hp hn
    have hgt : 96007 < p := by
      by_contra! he
      exact hn ⟨⟨he,hp.1.2⟩,hp.2⟩
    have ht : 81744924555066 / p < 851443712 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hq : q p < 12992 := by unfold q; omega
    apply Finset.sum_eq_zero
    intro b hb
    have := (mem_Ico.mp hb).1
    rw [if_neg (show ¬ b < q p by omega), if_neg (show q p ≠ b by omega), mul_zero, add_zero]

end OMA.MiddleBand

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1.H3 :=
  OMA.MiddleBand.solve
