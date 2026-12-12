import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1
import Mathlib
/-!
# Sums of prime ranks over a short prime interval

The packed table contains the odd primes below 45000. A second, much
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

namespace OMA.RankBand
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

private def pp : Nat := 0xafbbafb7afabafa3af9faf99af8baf7faf75af6daf5daf57af4faf43af33af2baf27af13af09aefdaef5aee9aee5aee3aed1aec5aeb9aea7ae9dae9bae8fae8bae71ae6bae67ae61ae59ae4fae4dae49ae2bae23ae13ae05adffadf9adf5adf3ade7addbadd5add1adcbadc3ada5ada1ad81ad65ad5fad5dad53ad45ad3fad05acf9acf7acf1acedacebace7ace1acd9acbdacafacabaca9ac9dac93ac8bac7fac63ac61ac5bac57ac4fac45ac39ac37ac27ac1bac15ac09abfdabfbabf5abf1abddabd7abd3abc5abc1abbbabb9abafaba7ab9dab89ab73ab71ab5bab4dab19ab11ab0dab0bab07ab05ab01aaefaae9aac9aac5aabfaaabaa95aa8daa83aa81aa71aa6baa5daa59aa57aa4daa47aa3baa39aa35aa17aa15a9fda9eba9dfa9d9a9c1a9bba9b1a9a3a993a98ba987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7a8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829a81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765a759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649a63da625a60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1a5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12fa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0dba0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da0019ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f619f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea19e959e8f9e879e819e6f9e5f9e539e519e479e3b9e339e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d279d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c979c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc59bbd9bb79bb19ba79ba19b9f9b959b939b8d9b779b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b99319929991f9917990d98fb98f998f598e398dd98cf98c998c398bf98b998b198a7988798839881986f986b98519841983b982f98299815980b9809980597f797eb97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d96fd96fb96ef96e596d396d196cb96c196a996a796a1969d968f9665963d963b96359631962f961f95f995e995e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b95399535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b000700050003
private def pAt (j : Nat) : Nat := Nat.land (Nat.shiftRight pp (Nat.mul 16 j)) 65535

private def valid : Nat → Nat → Bool
  | 0, j => cond (Nat.blt j 4674)
      (Nat.ble 3 (pAt j) && Nat.blt (pAt j) 45000 && Nat.beq (Nat.mod (pAt j) 2) 1) true
  | d+1, j => valid d j && valid d (j + 2^d)

private theorem valid_sound (d : Nat) : ∀ j k, valid d j = true →
    j ≤ k → k < j+2^d → k < 4674 →
    3 ≤ pAt k ∧ pAt k < 45000 ∧ pAt k % 2 = 1 := by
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
private def valid_check : Holds (valid 13 0 = true) := ⟨by decide +kernel⟩

private theorem pAt_valid (k : ℕ) (hk : k < 4674) :
    3 ≤ pAt k ∧ pAt k < 45000 ∧ pAt k % 2 = 1 :=
  valid_sound 13 0 k valid_check.ok (by omega) (by omega) hk

private def table : Nat → Nat → Nat
  | 0, j => cond (Nat.blt j 4674) (Nat.shiftLeft 1 (pAt j)) 0
  | d+1, j => Nat.lor (table d j) (table d (j + 2^d))

private theorem table_sound (d : Nat) : ∀ j p, (table d j).testBit p = true →
    ∃ k, k < 4674 ∧ pAt k = p := by
  induction d with
  | zero =>
    intro j p h
    rw [table] at h
    cases hj : Nat.blt j 4674 with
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
      (periodic (d+2) (Nat.log2 (45000 / (d+2)) + 1)) (2*(d+2)))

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
    change (composite d ||| (periodic (d+2) (Nat.log2 (45000 / (d+2)) + 1) <<< (2*(d+2)))).testBit p = false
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
private def coverage : Holds (((table 13 0 ||| composite 211) &&& (2^45000-1)) = 2^45000-1) :=
  ⟨by decide +kernel⟩

private theorem pAt_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hb : p < 45000) :
    ∃ k, k < 4674 ∧ pAt k = p := by
  have h := congrArg (fun n : Nat => n.testBit p) coverage.ok
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hb, Bool.and_true, composite_sound p hp hp3, Bool.or_false] at h
  exact table_sound 13 0 p h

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
  | 0, j => cond (Nat.blt j 4674) (comp A S (pAt j)) 0
  | d+1, j =>
    cond (Nat.blt j 4674)
      (Nat.lor (mask A S d j) (mask A S d (Nat.add j (Nat.shiftLeft 1 d)))) 0

private theorem mask_spec {A S i : ℕ} (hi : i < S) (d : Nat) : ∀ j,
    ((mask A S d j).testBit i = false ↔
     ∀ k, j ≤ k → k < j+2^d → k < 4674 → ¬pAt k ∣ 2*(A+i)+1) := by
  induction d with
  | zero =>
    intro j
    by_cases h : j < 4674
    · rw [mask, Nat.blt_eq.mpr h, cond_true, comp_spec (pAt_valid j h).2.2 hi]
      simp only [pow_zero]
      constructor
      · intro hn k l r _
        have : k = j := by omega
        rwa [this]
      · exact fun hn => hn j le_rfl (by omega) h
    · have hj : Nat.blt j 4674 = false := Bool.eq_false_iff.mpr (fun hh => h (Nat.blt_eq.mp hh))
      rw [mask, hj, cond_false, Nat.zero_testBit]
      exact iff_of_true rfl (by intros; omega)
  | succ d ih =>
    intro j
    rw [mask]
    cases h : Nat.blt j 4674 with
    | false =>
      have hj' : ¬ j < 4674 := fun hj0 => by rw [Nat.blt_eq.mpr hj0] at h; contradiction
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
  Nat.xor (Nat.land (mask A S 13 0) (Nat.sub (Nat.shiftLeft 1 S) 1)) (Nat.sub (Nat.shiftLeft 1 S) 1)

private theorem tab_spec {A S i : ℕ} (hA : 45000 ≤ A) (hB : 2*(A+S) < 45000^2) (hi : i < S) :
    (tab A S).testBit i = true ↔ Nat.Prime (2*(A+i)+1) := by
  have e : Nat.shiftLeft 1 S = 2^S := by
    show 1 <<< S = _
    rw [Nat.shiftLeft_eq, one_mul]
  have t : tab A S = (mask A S 13 0 &&& (2^S - 1)) ^^^ (2^S - 1) := by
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
    have hpB : p < 45000 := by
      have h1 : p^2 ≤ 2*(A+i)+1 := Nat.minFac_sq_le_self (by omega) hn
      by_contra! hc
      have : 45000^2 ≤ p^2 := Nat.pow_le_pow_left hc _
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

private theorem count_seg {A S x : ℕ} (hA : 45000 ≤ A) (hB : 2*(A+S) < 45000^2)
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


private def cut (p : ℕ) : ℕ := Nat.div (Nat.add (Nat.div 81744924555066 p) 1) 2
private def score (z p : ℕ) : ℕ :=
  Nat.primeCounting (81744924555066 / p) - z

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
  45000 ≤ A ∧ A ≤ B ∧ 2*B < 45000^2 ∧ B-A ≤ 1048576 ∧ inside A B ps = true ∧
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
      have hk : 2 < 81744924555066 / p := by
        change A ≤ (81744924555066 / p + 1)/2 at hp
        omega
      unfold score
      rw [count_half hk]
      change Nat.primeCounting' (2*cut p) - _ = _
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

private def primes (a : Nat) : Nat → List ℕ
  | 0 => []
  | d+1 =>
    let p := Nat.add a (Nat.add d 1)
    let l := primes a d
    cond (Nat.beq (Nat.minFac p) p) (p :: l) l

private theorem primes_spec (a : ℕ) (ha : 2 ≤ a) (d : ℕ) :
    (primes a d).Nodup ∧ (∀ p, p ∈ primes a d ↔ (p ≤ a+d ∧ p.Prime) ∧ a < p) := by
  induction d with
  | zero =>
    refine ⟨List.nodup_nil, fun p => ?_⟩
    simp only [primes, List.not_mem_nil, false_iff]
    omega
  | succ d ih =>
    let q := a + (d+1)
    have hf : Nat.beq (Nat.minFac q) q = true ↔ q.Prime := by
      rw [Nat.beq_eq, Nat.prime_def_minFac]
      have : 2 ≤ q := by unfold q; omega
      exact ⟨fun h => ⟨this,h⟩, fun h => h.2⟩
    rw [primes]
    change (cond (Nat.beq (Nat.minFac q) q) (q :: primes a d) (primes a d)).Nodup ∧ _
    by_cases hq : q.Prime
    · have hb := hf.mpr hq
      change (cond (Nat.beq (Nat.minFac q) q) (q :: primes a d) (primes a d)).Nodup ∧
        ∀ p, p ∈ cond (Nat.beq (Nat.minFac q) q) (q :: primes a d) (primes a d) ↔
          (p ≤ q ∧ p.Prime) ∧ a < p
      rw [hb, cond_true, List.nodup_cons, ih.2]
      refine ⟨⟨by unfold q; omega, ih.1⟩, fun p => ?_⟩
      rw [List.mem_cons, ih.2]
      by_cases he : p = q
      · subst p
        exact iff_of_true (Or.inl rfl) ⟨⟨le_rfl,hq⟩, by unfold q; omega⟩
      · have hl : p ≤ q ↔ p ≤ a+d := by unfold q at *; omega
        simp only [he, false_or, hl]
    · have hb := Bool.eq_false_iff.mpr (fun h => hq (hf.mp h))
      change (cond (Nat.beq (Nat.minFac q) q) (q :: primes a d) (primes a d)).Nodup ∧
        ∀ p, p ∈ cond (Nat.beq (Nat.minFac q) q) (q :: primes a d) (primes a d) ↔
          (p ≤ q ∧ p.Prime) ∧ a < p
      rw [hb, cond_false]
      refine ⟨ih.1, fun p => ?_⟩
      rw [ih.2]
      by_cases he : p = q
      · subst p
        simp [hq]
      · have hl : p ≤ q ↔ p ≤ a+d := by unfold q at *; omega
        simp only [hl]

private theorem finish (a b A n : ℕ) (e : 2*A = n) (ha : 2 ≤ a) (hab : a ≤ b)
    {B d : ℕ} {ps : List ℕ} {v : ℕ}
    (h : Segment A B 0 d ps v) (he : Holds (primes a (b-a) = ps)) :
    ∑ p ∈ (Nat.primesLE b).filter (a < ·),
      (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' n) = v := by
  obtain ⟨hn,hm⟩ := primes_spec a ha (b-a)
  rw [he.ok, Nat.add_sub_of_le hab] at hm
  rw [he.ok] at hn
  have hp : (Nat.primesLE b).filter (a < ·) = ps.toFinset := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, List.mem_toFinset, hm]
  rw [hp, List.sum_toFinset _ hn]
  exact (h (Nat.primeCounting' n) ((congrArg Nat.primeCounting' e).trans (Nat.add_zero _).symm)).2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win0 : Holds (Cert 704643072 705167360 0 49756 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win1 : Holds (Cert 705167360 705691648 49756 99377 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win2 : Holds (Cert 705691648 706215936 99377 149061 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win3 : Holds (Cert 706215936 706740224 149061 199077 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win4 : Holds (Cert 706740224 707264512 199077 248811 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win5 : Holds (Cert 707264512 707788800 248811 298649 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win6 : Holds (Cert 707788800 708313088 298649 348263 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win7 : Holds (Cert 708313088 708837376 348263 398002 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win8 : Holds (Cert 708837376 709361664 398002 447899 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win9 : Holds (Cert 709361664 709885952 447899 497823 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win10 : Holds (Cert 709885952 710410240 497823 547579 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win11 : Holds (Cert 710410240 710934528 547579 597276 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win12 : Holds (Cert 710934528 711458816 597276 646948 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win13 : Holds (Cert 711458816 711983104 646948 696801 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win14 : Holds (Cert 711983104 712507392 696801 746439 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win15 : Holds (Cert 712507392 713031680 746439 796316 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win16 : Holds (Cert 713031680 713555968 796316 845805 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win17 : Holds (Cert 713555968 714080256 845805 895604 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win18 : Holds (Cert 714080256 714604544 895604 945346 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win19 : Holds (Cert 714604544 715128832 945346 995275 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win20 : Holds (Cert 715128832 715653120 995275 1044938 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win21 : Holds (Cert 715653120 716177408 1044938 1094750 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win22 : Holds (Cert 716177408 716701696 1094750 1144317 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win23 : Holds (Cert 716701696 717225984 1144317 1194017 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win24 : Holds (Cert 717225984 717750272 1194017 1243854 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win25 : Holds (Cert 717750272 718274560 1243854 1293598 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win26 : Holds (Cert 718274560 718798848 1293598 1343278 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win27 : Holds (Cert 718798848 719323136 1343278 1392790 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win28 : Holds (Cert 719323136 719847424 1392790 1442541 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win29 : Holds (Cert 719847424 720371712 1442541 1492274 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win30 : Holds (Cert 720371712 720896000 1492274 1542029 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win31 : Holds (Cert 720896000 721420288 1542029 1591672 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win32 : Holds (Cert 721420288 721944576 1591672 1641480 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win33 : Holds (Cert 721944576 722468864 1641480 1691092 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win34 : Holds (Cert 722468864 722993152 1691092 1740995 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win35 : Holds (Cert 722993152 723517440 1740995 1790723 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win36 : Holds (Cert 723517440 724041728 1790723 1840418 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win37 : Holds (Cert 724041728 724566016 1840418 1890237 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win38 : Holds (Cert 724566016 725090304 1890237 1939993 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win39 : Holds (Cert 725090304 725614592 1939993 1989633 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win40 : Holds (Cert 725614592 726138880 1989633 2039177 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win41 : Holds (Cert 726138880 726663168 2039177 2088783 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win42 : Holds (Cert 726663168 727187456 2088783 2138499 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win43 : Holds (Cert 727187456 727711744 2138499 2188354 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win44 : Holds (Cert 727711744 728236032 2188354 2238013 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win45 : Holds (Cert 728236032 728760320 2238013 2287723 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win46 : Holds (Cert 728760320 729284608 2287723 2337549 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win47 : Holds (Cert 729284608 729808896 2337549 2387317 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win48 : Holds (Cert 729808896 730333184 2387317 2436938 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win49 : Holds (Cert 730333184 730857472 2436938 2486704 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win50 : Holds (Cert 730857472 731381760 2486704 2536337 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win51 : Holds (Cert 731381760 731906048 2536337 2586200 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win52 : Holds (Cert 731906048 732430336 2586200 2635781 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win53 : Holds (Cert 732430336 732954624 2635781 2685387 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win54 : Holds (Cert 732954624 733478912 2685387 2735020 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win55 : Holds (Cert 733478912 734003200 2735020 2784620 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win56 : Holds (Cert 734003200 734527488 2784620 2834203 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win57 : Holds (Cert 734527488 735051776 2834203 2883773 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win58 : Holds (Cert 735051776 735576064 2883773 2933404 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win59 : Holds (Cert 735576064 736100352 2933404 2983109 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win60 : Holds (Cert 736100352 736624640 2983109 3032935 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win61 : Holds (Cert 736624640 737148928 3032935 3082371 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win62 : Holds (Cert 737148928 737673216 3082371 3132177 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win63 : Holds (Cert 737673216 738197504 3132177 3182028 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win64 : Holds (Cert 738197504 738721792 3182028 3231850 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win65 : Holds (Cert 738721792 739246080 3231850 3281685 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win66 : Holds (Cert 739246080 739770368 3281685 3331356 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win67 : Holds (Cert 739770368 740294656 3331356 3380920 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win68 : Holds (Cert 740294656 740818944 3380920 3430476 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win69 : Holds (Cert 740818944 741343232 3430476 3480052 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win70 : Holds (Cert 741343232 741867520 3480052 3529756 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win71 : Holds (Cert 741867520 742391808 3529756 3579329 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win72 : Holds (Cert 742391808 742916096 3579329 3629134 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win73 : Holds (Cert 742916096 743440384 3629134 3678844 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win74 : Holds (Cert 743440384 743964672 3678844 3728651 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win75 : Holds (Cert 743964672 744488960 3728651 3778424 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win76 : Holds (Cert 744488960 745013248 3778424 3827894 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win77 : Holds (Cert 745013248 745537536 3827894 3877781 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win78 : Holds (Cert 745537536 746061824 3877781 3927402 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win79 : Holds (Cert 746061824 746586112 3927402 3977176 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win80 : Holds (Cert 746586112 747110400 3977176 4026838 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win81 : Holds (Cert 747110400 747634688 4026838 4076613 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win82 : Holds (Cert 747634688 748158976 4076613 4126246 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win83 : Holds (Cert 748158976 748683264 4126246 4175968 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win84 : Holds (Cert 748683264 749207552 4175968 4225554 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win85 : Holds (Cert 749207552 749731840 4225554 4275125 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win86 : Holds (Cert 749731840 750256128 4275125 4324755 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win87 : Holds (Cert 750256128 750780416 4324755 4374371 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win88 : Holds (Cert 750780416 751304704 4374371 4423824 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win89 : Holds (Cert 751304704 751828992 4423824 4473348 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win90 : Holds (Cert 751828992 752353280 4473348 4523120 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win91 : Holds (Cert 752353280 752877568 4523120 4572949 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win92 : Holds (Cert 752877568 753401856 4572949 4622542 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win93 : Holds (Cert 753401856 753926144 4622542 4672154 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win94 : Holds (Cert 753926144 754450432 4672154 4721982 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win95 : Holds (Cert 754450432 754974720 4721982 4771277 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win96 : Holds (Cert 754974720 755499008 4771277 4820632 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win97 : Holds (Cert 755499008 756023296 4820632 4870244 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win98 : Holds (Cert 756023296 756547584 4870244 4919838 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win99 : Holds (Cert 756547584 757071872 4919838 4969338 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win100 : Holds (Cert 757071872 757596160 4969338 5019051 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win101 : Holds (Cert 757596160 758120448 5019051 5068669 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win102 : Holds (Cert 758120448 758644736 5068669 5118281 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win103 : Holds (Cert 758644736 759169024 5118281 5167824 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win104 : Holds (Cert 759169024 759693312 5167824 5217669 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win105 : Holds (Cert 759693312 760217600 5217669 5267200 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win106 : Holds (Cert 760217600 760741888 5267200 5316670 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win107 : Holds (Cert 760741888 761266176 5316670 5366405 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win108 : Holds (Cert 761266176 761790464 5366405 5415973 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win109 : Holds (Cert 761790464 762314752 5415973 5465610 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win110 : Holds (Cert 762314752 762839040 5465610 5515106 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win111 : Holds (Cert 762839040 763363328 5515106 5564743 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win112 : Holds (Cert 763363328 763887616 5564743 5614362 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win113 : Holds (Cert 763887616 764411904 5614362 5664030 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win114 : Holds (Cert 764411904 764936192 5664030 5713935 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win115 : Holds (Cert 764936192 765460480 5713935 5763467 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win116 : Holds (Cert 765460480 765984768 5763467 5812823 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win117 : Holds (Cert 765984768 766509056 5812823 5862405 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win118 : Holds (Cert 766509056 767033344 5862405 5911973 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win119 : Holds (Cert 767033344 767557632 5911973 5961529 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win120 : Holds (Cert 767557632 768081920 5961529 6011034 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win121 : Holds (Cert 768081920 768606208 6011034 6060644 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win122 : Holds (Cert 768606208 769130496 6060644 6110116 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win123 : Holds (Cert 769130496 769654784 6110116 6159582 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win124 : Holds (Cert 769654784 770179072 6159582 6209197 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win125 : Holds (Cert 770179072 770703360 6209197 6258716 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win126 : Holds (Cert 770703360 771227648 6258716 6308362 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win127 : Holds (Cert 771227648 771751936 6308362 6357783 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win128 : Holds (Cert 771751936 772276224 6357783 6407350 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win129 : Holds (Cert 772276224 772800512 6407350 6456924 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win130 : Holds (Cert 772800512 773324800 6456924 6506766 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win131 : Holds (Cert 773324800 773849088 6506766 6556308 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win132 : Holds (Cert 773849088 774373376 6556308 6605840 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win133 : Holds (Cert 774373376 774897664 6605840 6655318 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win134 : Holds (Cert 774897664 775421952 6655318 6705072 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win135 : Holds (Cert 775421952 775946240 6705072 6754691 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win136 : Holds (Cert 775946240 776470528 6754691 6804213 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win137 : Holds (Cert 776470528 776994816 6804213 6853711 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win138 : Holds (Cert 776994816 777519104 6853711 6903265 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win139 : Holds (Cert 777519104 778043392 6903265 6952704 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win140 : Holds (Cert 778043392 778567680 6952704 7002303 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win141 : Holds (Cert 778567680 779091968 7002303 7051783 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win142 : Holds (Cert 779091968 779616256 7051783 7101451 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win143 : Holds (Cert 779616256 780140544 7101451 7150956 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win144 : Holds (Cert 780140544 780664832 7150956 7200268 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win145 : Holds (Cert 780664832 781189120 7200268 7249594 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win146 : Holds (Cert 781189120 781713408 7249594 7298989 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win147 : Holds (Cert 781713408 782237696 7298989 7348630 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win148 : Holds (Cert 782237696 782761984 7348630 7397975 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win149 : Holds (Cert 782761984 783286272 7397975 7447454 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win150 : Holds (Cert 783286272 783810560 7447454 7497225 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win151 : Holds (Cert 783810560 784334848 7497225 7546594 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win152 : Holds (Cert 784334848 784859136 7546594 7596139 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win153 : Holds (Cert 784859136 785383424 7596139 7645659 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win154 : Holds (Cert 785383424 785907712 7645659 7694938 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win155 : Holds (Cert 785907712 786432000 7694938 7744441 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win156 : Holds (Cert 786432000 786956288 7744441 7793962 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win157 : Holds (Cert 786956288 787480576 7793962 7843589 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win158 : Holds (Cert 787480576 788004864 7843589 7893091 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win159 : Holds (Cert 788004864 788529152 7893091 7942759 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win160 : Holds (Cert 788529152 789053440 7942759 7992390 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win161 : Holds (Cert 789053440 789577728 7992390 8041898 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win162 : Holds (Cert 789577728 790102016 8041898 8091517 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win163 : Holds (Cert 790102016 790626304 8091517 8141013 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win164 : Holds (Cert 790626304 791150592 8141013 8190443 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win165 : Holds (Cert 791150592 791674880 8190443 8240091 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win166 : Holds (Cert 791674880 792199168 8240091 8289701 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win167 : Holds (Cert 792199168 792723456 8289701 8338985 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win168 : Holds (Cert 792723456 793247744 8338985 8388500 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win169 : Holds (Cert 793247744 793772032 8388500 8437935 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win170 : Holds (Cert 793772032 794296320 8437935 8487610 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win171 : Holds (Cert 794296320 794820608 8487610 8537000 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win172 : Holds (Cert 794820608 795344896 8537000 8586442 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win173 : Holds (Cert 795344896 795869184 8586442 8636006 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win174 : Holds (Cert 795869184 796393472 8636006 8685546 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win175 : Holds (Cert 796393472 796917760 8685546 8734880 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win176 : Holds (Cert 796917760 797442048 8734880 8784265 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win177 : Holds (Cert 797442048 797966336 8784265 8833988 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win178 : Holds (Cert 797966336 798490624 8833988 8883351 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win179 : Holds (Cert 798490624 799014912 8883351 8932902 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win180 : Holds (Cert 799014912 799539200 8932902 8982241 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win181 : Holds (Cert 799539200 800063488 8982241 9031754 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win182 : Holds (Cert 800063488 800587776 9031754 9081263 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win183 : Holds (Cert 800587776 801112064 9081263 9130615 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win184 : Holds (Cert 801112064 801636352 9130615 9180198 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win185 : Holds (Cert 801636352 802160640 9180198 9229785 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win186 : Holds (Cert 802160640 802684928 9229785 9279256 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win187 : Holds (Cert 802684928 803209216 9279256 9328647 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win188 : Holds (Cert 803209216 803733504 9328647 9378306 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win189 : Holds (Cert 803733504 804257792 9378306 9427618 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win190 : Holds (Cert 804257792 804782080 9427618 9477027 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win191 : Holds (Cert 804782080 805306368 9477027 9526377 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win192 : Holds (Cert 805306368 805830656 9526377 9575672 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win193 : Holds (Cert 805830656 806354944 9575672 9625322 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win194 : Holds (Cert 806354944 806879232 9625322 9674682 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win195 : Holds (Cert 806879232 807403520 9674682 9724079 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win196 : Holds (Cert 807403520 807927808 9724079 9773617 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win197 : Holds (Cert 807927808 808452096 9773617 9823038 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win198 : Holds (Cert 808452096 808976384 9823038 9872370 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win199 : Holds (Cert 808976384 809500672 9872370 9921850 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win200 : Holds (Cert 809500672 810024960 9921850 9971143 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win201 : Holds (Cert 810024960 810549248 9971143 10020776 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win202 : Holds (Cert 810549248 811073536 10020776 10070336 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win203 : Holds (Cert 811073536 811597824 10070336 10119746 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win204 : Holds (Cert 811597824 812122112 10119746 10169105 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win205 : Holds (Cert 812122112 812646400 10169105 10218534 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win206 : Holds (Cert 812646400 813170688 10218534 10268002 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win207 : Holds (Cert 813170688 813694976 10268002 10317304 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win208 : Holds (Cert 813694976 814219264 10317304 10366826 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win209 : Holds (Cert 814219264 814743552 10366826 10416295 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win210 : Holds (Cert 814743552 815267840 10416295 10465879 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win211 : Holds (Cert 815267840 815792128 10465879 10515266 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win212 : Holds (Cert 815792128 816316416 10515266 10564639 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win213 : Holds (Cert 816316416 816840704 10564639 10614367 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win214 : Holds (Cert 816840704 817364992 10614367 10663849 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win215 : Holds (Cert 817364992 817889280 10663849 10713282 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win216 : Holds (Cert 817889280 818413568 10713282 10762808 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win217 : Holds (Cert 818413568 818937856 10762808 10812332 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win218 : Holds (Cert 818937856 819462144 10812332 10861519 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win219 : Holds (Cert 819462144 819986432 10861519 10911026 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win220 : Holds (Cert 819986432 820510720 10911026 10960565 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win221 : Holds (Cert 820510720 821035008 10960565 11009924 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win222 : Holds (Cert 821035008 821559296 11009924 11059303 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win223 : Holds (Cert 821559296 822083584 11059303 11108578 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win224 : Holds (Cert 822083584 822607872 11108578 11157833 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win225 : Holds (Cert 822607872 823132160 11157833 11207296 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win226 : Holds (Cert 823132160 823656448 11207296 11256611 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win227 : Holds (Cert 823656448 824180736 11256611 11306076 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win228 : Holds (Cert 824180736 824705024 11306076 11355458 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win229 : Holds (Cert 824705024 825229312 11355458 11404856 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win230 : Holds (Cert 825229312 825753600 11404856 11454278 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win231 : Holds (Cert 825753600 826277888 11454278 11503536 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win232 : Holds (Cert 826277888 826802176 11503536 11552817 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win233 : Holds (Cert 826802176 827326464 11552817 11602117 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win234 : Holds (Cert 827326464 827850752 11602117 11651498 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win235 : Holds (Cert 827850752 828375040 11651498 11700862 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win236 : Holds (Cert 828375040 828899328 11700862 11750285 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win237 : Holds (Cert 828899328 829423616 11750285 11799767 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win238 : Holds (Cert 829423616 829947904 11799767 11849016 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win239 : Holds (Cert 829947904 830472192 11849016 11898346 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win240 : Holds (Cert 830472192 830996480 11898346 11947674 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win241 : Holds (Cert 830996480 831520768 11947674 11997238 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win242 : Holds (Cert 831520768 832045056 11997238 12046573 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win243 : Holds (Cert 832045056 832569344 12046573 12095845 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win244 : Holds (Cert 832569344 833093632 12095845 12145363 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win245 : Holds (Cert 833093632 833617920 12145363 12194813 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win246 : Holds (Cert 833617920 834142208 12194813 12244219 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win247 : Holds (Cert 834142208 834666496 12244219 12293492 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win248 : Holds (Cert 834666496 835190784 12293492 12342840 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win249 : Holds (Cert 835190784 835715072 12342840 12392202 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win250 : Holds (Cert 835715072 836239360 12392202 12441759 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win251 : Holds (Cert 836239360 836763648 12441759 12490934 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win252 : Holds (Cert 836763648 837287936 12490934 12540231 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win253 : Holds (Cert 837287936 837812224 12540231 12589561 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win254 : Holds (Cert 837812224 838336512 12589561 12638954 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win255 : Holds (Cert 838336512 838860800 12638954 12688400 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win256 : Holds (Cert 838860800 839385088 12688400 12737940 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win257 : Holds (Cert 839385088 839909376 12737940 12787257 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win258 : Holds (Cert 839909376 840433664 12787257 12836470 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win259 : Holds (Cert 840433664 840957952 12836470 12885930 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win260 : Holds (Cert 840957952 841482240 12885930 12935258 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win261 : Holds (Cert 841482240 842006528 12935258 12984725 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win262 : Holds (Cert 842006528 842530816 12984725 13034140 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win263 : Holds (Cert 842530816 843055104 13034140 13083291 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win264 : Holds (Cert 843055104 843579392 13083291 13132703 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win265 : Holds (Cert 843579392 844103680 13132703 13182247 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win266 : Holds (Cert 844103680 844627968 13182247 13231669 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win267 : Holds (Cert 844627968 845152256 13231669 13281052 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win268 : Holds (Cert 845152256 845676544 13281052 13330510 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win269 : Holds (Cert 845676544 846200832 13330510 13379725 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win270 : Holds (Cert 846200832 846725120 13379725 13429124 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win271 : Holds (Cert 846725120 847249408 13429124 13478409 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win272 : Holds (Cert 847249408 847773696 13478409 13527612 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win273 : Holds (Cert 847773696 848297984 13527612 13577138 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win274 : Holds (Cert 848297984 848822272 13577138 13626343 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win275 : Holds (Cert 848822272 849346560 13626343 13675697 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win276 : Holds (Cert 849346560 849870848 13675697 13724821 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win277 : Holds (Cert 849870848 850395136 13724821 13774220 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win278 : Holds (Cert 850395136 850919424 13774220 13823579 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win279 : Holds (Cert 850919424 851443712 13823579 13872817 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win280 : Holds (Cert 851443712 851968000 13872817 13922131 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win281 : Holds (Cert 851968000 852492288 13922131 13971564 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win282 : Holds (Cert 852492288 853016576 13971564 14020990 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win283 : Holds (Cert 853016576 853540864 14020990 14070400 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win284 : Holds (Cert 853540864 854065152 14070400 14119782 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win285 : Holds (Cert 854065152 854589440 14119782 14169018 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win286 : Holds (Cert 854589440 855113728 14169018 14218604 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win287 : Holds (Cert 855113728 855638016 14218604 14267972 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win288 : Holds (Cert 855638016 856162304 14267972 14317085 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win289 : Holds (Cert 856162304 856686592 14317085 14366528 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win290 : Holds (Cert 856686592 857210880 14366528 14415621 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win291 : Holds (Cert 857210880 857735168 14415621 14464973 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win292 : Holds (Cert 857735168 858259456 14464973 14514533 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win293 : Holds (Cert 858259456 858783744 14514533 14563815 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win294 : Holds (Cert 858783744 859308032 14563815 14613071 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win295 : Holds (Cert 859308032 859832320 14613071 14662491 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win296 : Holds (Cert 859832320 860356608 14662491 14711882 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win297 : Holds (Cert 860356608 860880896 14711882 14761115 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win298 : Holds (Cert 860880896 861405184 14761115 14810615 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win299 : Holds (Cert 861405184 861929472 14810615 14859744 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win300 : Holds (Cert 861929472 862453760 14859744 14909111 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win301 : Holds (Cert 862453760 862978048 14909111 14958217 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win302 : Holds (Cert 862978048 863502336 14958217 15007755 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win303 : Holds (Cert 863502336 864026624 15007755 15056831 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win304 : Holds (Cert 864026624 864550912 15056831 15106177 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win305 : Holds (Cert 864550912 865075200 15106177 15155364 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win306 : Holds (Cert 865075200 865599488 15155364 15204700 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win307 : Holds (Cert 865599488 866123776 15204700 15253784 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win308 : Holds (Cert 866123776 866648064 15253784 15303150 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win309 : Holds (Cert 866648064 867172352 15303150 15352317 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win310 : Holds (Cert 867172352 867696640 15352317 15401434 [47129, 47123, 47119, 47111] 61495807) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win311 : Holds (Cert 867696640 868220928 15401434 15450701 [47093, 47087] 30853323) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win312 : Holds (Cert 868220928 868745216 15450701 15500051 [47059, 47057, 47051] 46458414) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win313 : Holds (Cert 868745216 869269504 15500051 15549399 [47041] 15511627) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win314 : Holds (Cert 869269504 869793792 15549399 15598650 [47017, 46997, 46993] 46736693) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win315 : Holds (Cert 869793792 870318080 15598650 15647950 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win316 : Holds (Cert 870318080 870842368 15647950 15697137 [46957] 15657767) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win317 : Holds (Cert 870842368 871366656 15697137 15746526 [46933, 46919] 31423694) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win318 : Holds (Cert 871366656 871890944 15746526 15795751 [46901, 46889] 31532004) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win319 : Holds (Cert 871890944 872415232 15795751 15845127 [46877, 46867, 46861, 46853] 63277404) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win320 : Holds (Cert 872415232 872939520 15845127 15894487 [46831, 46829] 31759650) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win321 : Holds (Cert 872939520 873463808 15894487 15943786 [46819, 46817, 46811, 46807] 63634824) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win322 : Holds (Cert 873463808 873988096 15943786 15992896 [46771, 46769] 31969810) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win323 : Holds (Cert 873988096 874512384 15992896 16041989 [46757, 46751, 46747] 48050957) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win324 : Holds (Cert 874512384 875036672 16041989 16091397 [46727, 46723] 32127935) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win325 : Holds (Cert 875036672 875560960 16091397 16140668 [46703, 46691, 46687] 48357494) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win326 : Holds (Cert 875560960 876085248 16140668 16190016 [46681, 46679, 46663] 48459795) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win327 : Holds (Cert 876085248 876609536 16190016 16239269 [46649, 46643, 46639, 46633] 64848495) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win328 : Holds (Cert 876609536 877133824 16239269 16288441 [46619, 46601] 32533654) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win329 : Holds (Cert 877133824 877658112 16288441 16337894 [46591, 46589, 46573] 48936873) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win330 : Holds (Cert 877658112 878182400 16337894 16387073 [46567, 46559, 46549] 49075305) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win331 : Holds (Cert 878182400 878706688 16387073 16436213 [46523] 16420899) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win332 : Holds (Cert 878706688 879230976 16436213 16485560 [46511, 46507, 46499, 46489] 65836266) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win333 : Holds (Cert 879230976 879755264 16485560 16534882 [46477, 46471] 33015980) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win334 : Holds (Cert 879755264 880279552 16534882 16584089 [46457, 46451, 46447, 46441, 46439] 82780793) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win335 : Holds (Cert 880279552 880803840 16584089 16633363 [46411] 16620228) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win336 : Holds (Cert 880803840 881328128 16633363 16682538 [46399, 46381] 33315064) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win337 : Holds (Cert 881328128 881852416 16682538 16731859 [46351, 46349] 33458055) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win338 : Holds (Cert 881852416 882376704 16731859 16781138 [46337, 46327] 33522290) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win339 : Holds (Cert 882376704 882900992 16781138 16830535 [46309, 46307, 46301] 50425174) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win340 : Holds (Cert 882900992 883425280 16830535 16879682 [46279, 46273, 46271] 50593790) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win341 : Holds (Cert 883425280 883949568 16879682 16928901 [46261] 16888443) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win342 : Holds (Cert 883949568 884473856 16928901 16978181 [46237, 46229, 46219] 50841468) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win343 : Holds (Cert 884473856 884998144 16978181 17027358 [46199, 46187] 34021078) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win344 : Holds (Cert 884998144 885522432 17027358 17076559 [46183, 46181, 46171] 51110572) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win345 : Holds (Cert 885522432 886046720 17076559 17125794 [46153, 46147, 46141, 46133] 68398712) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win346 : Holds (Cert 886046720 886571008 17125794 17175073 [46103] 17172773) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win347 : Holds (Cert 886571008 887095296 17175073 17224093 [46099, 46093, 46091] 51564950) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win348 : Holds (Cert 887095296 887619584 17224093 17273268 [46073, 46061, 46051, 46049] 69012095) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win349 : Holds (Cert 887619584 888143872 17273268 17322640 [46027, 46021] 34631034) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win350 : Holds (Cert 888143872 888668160 17322640 17371914 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win351 : Holds (Cert 888668160 889192448 17371914 17421157 [45989, 45979, 45971] 52187790) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win352 : Holds (Cert 889192448 889716736 17421157 17470383 [45959, 45953, 45949, 45943] 69792409) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win353 : Holds (Cert 889716736 890241024 17470383 17519832 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win354 : Holds (Cert 890241024 890765312 17519832 17569003 [45893, 45887] 35118490) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win355 : Holds (Cert 890765312 891289600 17569003 17618083 [45869, 45863] 35205750) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win356 : Holds (Cert 891289600 891813888 17618083 17667396 [45853, 45841, 45833] 52938464) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win357 : Holds (Cert 891813888 892338176 17667396 17716564 [45827, 45823, 45821, 45817] 70733223) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win358 : Holds (Cert 892338176 892862464 17716564 17765918 [45779] 17762112) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win359 : Holds (Cert 892862464 893386752 17765918 17815036 [45767, 45763, 45757, 45751] 71190632) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win360 : Holds (Cert 893386752 893911040 17815036 17864264 [45737] 17838972) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win361 : Holds (Cert 893911040 894435328 17864264 17913390 [45707, 45697] 35806249) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win362 : Holds (Cert 894435328 894959616 17913390 17962716 [45691, 45677, 45673] 53828728) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win363 : Holds (Cert 894959616 895483904 17962716 18011960 [45667, 45659] 35949734) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win364 : Holds (Cert 895483904 896008192 18011960 18061146 [45641, 45631] 36049141) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win365 : Holds (Cert 896008192 896532480 18061146 18110537 [45613, 45599] 36159956) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win366 : Holds (Cert 896532480 897056768 18110537 18159709 [45589, 45587, 45569] 54374879) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win367 : Holds (Cert 897056768 897581056 18159709 18209027 [45557, 45553, 45541] 54548618) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win368 : Holds (Cert 897581056 898105344 18209027 18258322 [45533, 45523] 36448530) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win369 : Holds (Cert 898105344 898629632 18258322 18307688 [45503, 45497, 45491] 54845409) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win370 : Holds (Cert 898629632 899153920 18307688 18356863 [45481] 18311615) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win371 : Holds (Cert 899153920 899678208 18356863 18406198 [45439, 45433] 36790501) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win372 : Holds (Cert 899678208 900202496 18406198 18455408 [45427, 45413] 36849915) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win373 : Holds (Cert 900202496 900726784 18455408 18504572 [45403, 45389] 36939244) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win374 : Holds (Cert 900726784 901251072 18504572 18553751 [45377, 45361] 37039755) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win375 : Holds (Cert 901251072 901775360 18553751 18602895 [45343, 45341, 45337, 45329] 74314174) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win376 : Holds (Cert 901775360 902299648 18602895 18652100 [45319, 45317, 45307] 55865292) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win377 : Holds (Cert 902299648 902823936 18652100 18701176 [45293, 45289, 45281] 56014663) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win378 : Holds (Cert 902823936 903348224 18701176 18750454 [45263, 45259, 45247] 56190572) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win379 : Holds (Cert 903348224 903872512 18750454 18799652 [45233] 18773854) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win380 : Holds (Cert 903872512 904396800 18799652 18848810 [45197] 18841384) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win381 : Holds (Cert 904396800 904921088 18848810 18898059 [45191, 45181, 45179] 56599677) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win382 : Holds (Cert 904921088 905445376 18898059 18947234 [45161] 18909141) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win383 : Holds (Cert 905445376 905969664 18947234 18996299 [45139, 45137, 45131, 45127, 45121, 45119] 113815486) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win384 : Holds (Cert 905969664 906493952 18996299 19045629 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win385 : Holds (Cert 906493952 907018240 19045629 19094650 [45083, 45077] 38123244) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win386 : Holds (Cert 907018240 907542528 19094650 19143780 [45061, 45053] 38209900) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win387 : Holds (Cert 907542528 908066816 19143780 19193129 [45013] 19188140) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win388 : Holds (Cert 908066816 908591104 19193129 19242133 [45007, 44987] 38436839) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win389 : Holds (Cert 908591104 909115392 19242133 19291301 [44983, 44971, 44963, 44959] 77085763) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win390 : Holds (Cert 909115392 909639680 19291301 19340344 [44953, 44939] 38629955) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win391 : Holds (Cert 909639680 910163968 19340344 19389507 [44927, 44917, 44909] 58106143) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win392 : Holds (Cert 910163968 910688256 19389507 19438613 [44893, 44887] 38842444) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win393 : Holds (Cert 910688256 911212544 19438613 19487827 [44879, 44867] 38907157) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win394 : Holds (Cert 911212544 911736832 19487827 19536813 [44851, 44843, 44839] 58524358) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win395 : Holds (Cert 911736832 912261120 19536813 19586227 [44819, 44809] 39132076) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win396 : Holds (Cert 912261120 912785408 19586227 19635406 [44797, 44789] 39212377) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win397 : Holds (Cert 912785408 913309696 19635406 19684368 [44777, 44773, 44771, 44753] 78611944) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win398 : Holds (Cert 913309696 913833984 19684368 19733629 [44741, 44729] 39434139) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win399 : Holds (Cert 913833984 914358272 19733629 19782863 [44711, 44701] 39545542) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win400 : Holds (Cert 914358272 914882560 19782863 19832114 [44699, 44687, 44683] 59412243) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win401 : Holds (Cert 914882560 915406848 19832114 19881123 [44657, 44651] 39745053) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win402 : Holds (Cert 915406848 915931136 19881123 19930309 [44647, 44641, 44633] 59696316) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win403 : Holds (Cert 915931136 916455424 19930309 19979314 [44623, 44621, 44617] 59811765) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win404 : Holds (Cert 916455424 916979712 19979314 20028806 [44587, 44579] 40018436) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win405 : Holds (Cert 916979712 917504000 20028806 20077923 [44563, 44549] 40122789) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win406 : Holds (Cert 917504000 918028288 20077923 20127078 [44543, 44537, 44533, 44531] 80400268) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win407 : Holds (Cert 918028288 918552576 20127078 20176272 [44519, 44507, 44501, 44497] 80632185) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win408 : Holds (Cert 918552576 919076864 20176272 20225424 [44491, 44483] 40389775) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win409 : Holds (Cert 919076864 919601152 20225424 20274483 [44453, 44449] 40529033) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win410 : Holds (Cert 919601152 920125440 20274483 20323579 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win411 : Holds (Cert 920125440 920649728 20323579 20372812 [44417] 20330421) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win412 : Holds (Cert 920649728 921174016 20372812 20421896 [44389, 44383, 44381, 44371] 81601716) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win413 : Holds (Cert 921174016 921698304 20421896 20471130 [44357, 44351] 40906053) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win414 : Holds (Cert 921698304 922222592 20471130 20520329 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win415 : Holds (Cert 922222592 922746880 20520329 20569519 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win416 : Holds (Cert 922746880 923271168 20569519 20618532 [44293, 44281, 44279, 44273] 82378054) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win417 : Holds (Cert 923271168 923795456 20618532 20667612 [44269, 44267, 44263, 44257, 44249] 103172647) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win418 : Holds (Cert 923795456 924319744 20667612 20716759 [44221] 20712759) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win419 : Holds (Cert 924319744 924844032 20716759 20765681 [44207, 44203, 44201] 62239881) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win420 : Holds (Cert 924844032 925368320 20765681 20814788 [44189, 44179, 44171] 62380685) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win421 : Holds (Cert 925368320 925892608 20814788 20863924 [44159] 20834189) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win422 : Holds (Cert 925892608 926416896 20863924 20913081 [44131, 44129, 44123, 44119] 83600350) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win423 : Holds (Cert 926416896 926941184 20913081 20962035 [44111, 44101] 41876849) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win424 : Holds (Cert 926941184 927465472 20962035 21011281 [44089, 44087, 44071] 62954864) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win425 : Holds (Cert 927465472 927989760 21011281 21060588 [44059, 44053] 42073793) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win426 : Holds (Cert 927989760 928514048 21060588 21109839 [44041, 44029, 44027, 44021] 84357771) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win427 : Holds (Cert 928514048 929038336 21109839 21158951 [44017, 43997] 42267983) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win428 : Holds (Cert 929038336 929562624 21158951 21208024 [43991, 43987, 43973] 63540364) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win429 : Holds (Cert 929562624 930086912 21208024 21256990 [43969, 43963, 43961, 43951] 84899795) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win430 : Holds (Cert 930086912 930611200 21256990 21306125 [43943, 43933] 42540926) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win431 : Holds (Cert 930611200 931135488 21306125 21355158 [43913] 21320102) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win432 : Holds (Cert 931135488 931659776 21355158 21404348 [43891, 43889] 42731471) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win433 : Holds (Cert 931659776 932184064 21404348 21453605 [43867, 43853] 42851108) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win434 : Holds (Cert 932184064 932708352 21453605 21502572 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win435 : Holds (Cert 932708352 933232640 21502572 21551527 [43801] 21542840) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win436 : Holds (Cert 933232640 933756928 21551527 21600676 [43793, 43789, 43787, 43783, 43781, 43777] 129449455) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win437 : Holds (Cert 933756928 934281216 21600676 21649755 [43759, 43753] 43265425) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win438 : Holds (Cert 934281216 934805504 21649755 21698815 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win439 : Holds (Cert 934805504 935329792 21698815 21747911 [43721, 43717, 43711] 65136473) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win440 : Holds (Cert 935329792 935854080 21747911 21797036 [43691] 21762936) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win441 : Holds (Cert 935854080 936378368 21797036 21846070 [43669, 43661, 43651] 65473116) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win442 : Holds (Cert 936378368 936902656 21846070 21895277 [43649, 43633, 43627] 65617896) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win443 : Holds (Cert 936902656 937426944 21895277 21944439 [43613, 43609, 43607] 65779082) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win444 : Holds (Cert 937426944 937951232 21944439 21993435 [43597, 43591, 43579, 43577] 87896021) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win445 : Holds (Cert 937951232 938475520 21993435 22042661 [43573] 22000108) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win446 : Holds (Cert 938475520 938999808 22042661 22091772 [43543, 43541] 44125726) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win447 : Holds (Cert 938999808 939524096 22091772 22140940 [43517] 22113315) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win448 : Holds (Cert 939524096 940048384 22140940 22189989 [43499, 43487, 43481] 66510092) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win449 : Holds (Cert 940048384 940572672 22189989 22239037 [43457] 22234668) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win450 : Holds (Cert 940572672 941096960 22239037 22287992 [43451, 43441] 44513994) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win451 : Holds (Cert 941096960 941621248 22287992 22337181 [43427, 43411] 44623271) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win452 : Holds (Cert 941621248 941752320 22337181 22349431 [43403] 22344254) := ⟨by decide +kernel⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private def allPrimes : List Nat :=
  (((((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))))) ++ ((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ ((([] ++ []) ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))))) ++ (((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))))) ++ ((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ ((([] ++ []) ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))))))) ++ ((((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))))) ++ ((((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ []) ++ ([] ++ []))))) ++ (((([47129, 47123, 47119, 47111] ++ ([47093, 47087] ++ [47059, 47057, 47051])) ++ (([47041] ++ [47017, 46997, 46993]) ++ ([] ++ [46957]))) ++ (([46933, 46919] ++ ([46901, 46889] ++ [46877, 46867, 46861, 46853])) ++ (([46831, 46829] ++ [46819, 46817, 46811, 46807]) ++ ([46771, 46769] ++ [46757, 46751, 46747])))) ++ ((([46727, 46723] ++ ([46703, 46691, 46687] ++ [46681, 46679, 46663])) ++ (([46649, 46643, 46639, 46633] ++ [46619, 46601]) ++ ([46591, 46589, 46573] ++ [46567, 46559, 46549]))) ++ ((([46523] ++ [46511, 46507, 46499, 46489]) ++ ([46477, 46471] ++ [46457, 46451, 46447, 46441, 46439])) ++ (([46411] ++ [46399, 46381]) ++ ([46351, 46349] ++ [46337, 46327]))))))) ++ (((((([46309, 46307, 46301] ++ ([46279, 46273, 46271] ++ [46261])) ++ (([46237, 46229, 46219] ++ [46199, 46187]) ++ ([46183, 46181, 46171] ++ [46153, 46147, 46141, 46133]))) ++ (([46103] ++ ([46099, 46093, 46091] ++ [46073, 46061, 46051, 46049])) ++ (([46027, 46021] ++ []) ++ ([45989, 45979, 45971] ++ [45959, 45953, 45949, 45943])))) ++ ((([] ++ ([45893, 45887] ++ [45869, 45863])) ++ (([45853, 45841, 45833] ++ [45827, 45823, 45821, 45817]) ++ ([45779] ++ [45767, 45763, 45757, 45751]))) ++ (([45737] ++ ([45707, 45697] ++ [45691, 45677, 45673])) ++ (([45667, 45659] ++ [45641, 45631]) ++ ([45613, 45599] ++ [45589, 45587, 45569]))))) ++ (((([45557, 45553, 45541] ++ ([45533, 45523] ++ [45503, 45497, 45491])) ++ (([45481] ++ [45439, 45433]) ++ ([45427, 45413] ++ [45403, 45389]))) ++ (([45377, 45361] ++ ([45343, 45341, 45337, 45329] ++ [45319, 45317, 45307])) ++ (([45293, 45289, 45281] ++ [45263, 45259, 45247]) ++ ([45233] ++ [45197])))) ++ ((([45191, 45181, 45179] ++ ([45161] ++ [45139, 45137, 45131, 45127, 45121, 45119])) ++ (([] ++ [45083, 45077]) ++ ([45061, 45053] ++ [45013]))) ++ ((([45007, 44987] ++ [44983, 44971, 44963, 44959]) ++ ([44953, 44939] ++ [44927, 44917, 44909])) ++ (([44893, 44887] ++ [44879, 44867]) ++ ([44851, 44843, 44839] ++ [44819, 44809])))))) ++ ((((([44797, 44789] ++ ([44777, 44773, 44771, 44753] ++ [44741, 44729])) ++ (([44711, 44701] ++ [44699, 44687, 44683]) ++ ([44657, 44651] ++ [44647, 44641, 44633]))) ++ (([44623, 44621, 44617] ++ ([44587, 44579] ++ [44563, 44549])) ++ (([44543, 44537, 44533, 44531] ++ [44519, 44507, 44501, 44497]) ++ ([44491, 44483] ++ [44453, 44449])))) ++ ((([] ++ ([44417] ++ [44389, 44383, 44381, 44371])) ++ (([44357, 44351] ++ []) ++ ([] ++ [44293, 44281, 44279, 44273]))) ++ (([44269, 44267, 44263, 44257, 44249] ++ ([44221] ++ [44207, 44203, 44201])) ++ (([44189, 44179, 44171] ++ [44159]) ++ ([44131, 44129, 44123, 44119] ++ [44111, 44101]))))) ++ (((([44089, 44087, 44071] ++ ([44059, 44053] ++ [44041, 44029, 44027, 44021])) ++ (([44017, 43997] ++ [43991, 43987, 43973]) ++ ([43969, 43963, 43961, 43951] ++ [43943, 43933]))) ++ (([43913] ++ ([43891, 43889] ++ [43867, 43853])) ++ (([] ++ [43801]) ++ ([43793, 43789, 43787, 43783, 43781, 43777] ++ [43759, 43753])))) ++ ((([] ++ ([43721, 43717, 43711] ++ [43691])) ++ (([43669, 43661, 43651] ++ [43649, 43633, 43627]) ++ ([43613, 43609, 43607] ++ [43597, 43591, 43579, 43577]))) ++ ((([43573] ++ [43543, 43541]) ++ ([43517] ++ [43499, 43487, 43481])) ++ (([43457] ++ [43451, 43441]) ++ ([43427, 43411] ++ [43403])))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private def primes_ok : Holds (primes 43399 (47129-43399) = allPrimes) := ⟨by decide +kernel⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem whole : Segment 704643072 941752320 0 22349431 allPrimes 6333073885 :=
  (merge (merge (merge (merge (merge (merge (merge (merge (checked win0) (merge (checked win1) (checked win2))) (merge (merge (checked win3) (checked win4)) (merge (checked win5) (checked win6)))) (merge (merge (checked win7) (merge (checked win8) (checked win9))) (merge (merge (checked win10) (checked win11)) (merge (checked win12) (checked win13))))) (merge (merge (merge (checked win14) (merge (checked win15) (checked win16))) (merge (merge (checked win17) (checked win18)) (merge (checked win19) (checked win20)))) (merge (merge (checked win21) (merge (checked win22) (checked win23))) (merge (merge (checked win24) (checked win25)) (merge (checked win26) (checked win27)))))) (merge (merge (merge (merge (checked win28) (merge (checked win29) (checked win30))) (merge (merge (checked win31) (checked win32)) (merge (checked win33) (checked win34)))) (merge (merge (checked win35) (merge (checked win36) (checked win37))) (merge (merge (checked win38) (checked win39)) (merge (checked win40) (checked win41))))) (merge (merge (merge (checked win42) (merge (checked win43) (checked win44))) (merge (merge (checked win45) (checked win46)) (merge (checked win47) (checked win48)))) (merge (merge (checked win49) (merge (checked win50) (checked win51))) (merge (merge (checked win52) (checked win53)) (merge (checked win54) (checked win55))))))) (merge (merge (merge (merge (merge (checked win56) (merge (checked win57) (checked win58))) (merge (merge (checked win59) (checked win60)) (merge (checked win61) (checked win62)))) (merge (merge (checked win63) (merge (checked win64) (checked win65))) (merge (merge (checked win66) (checked win67)) (merge (checked win68) (checked win69))))) (merge (merge (merge (checked win70) (merge (checked win71) (checked win72))) (merge (merge (checked win73) (checked win74)) (merge (checked win75) (checked win76)))) (merge (merge (checked win77) (merge (checked win78) (checked win79))) (merge (merge (checked win80) (checked win81)) (merge (checked win82) (checked win83)))))) (merge (merge (merge (merge (checked win84) (merge (checked win85) (checked win86))) (merge (merge (checked win87) (checked win88)) (merge (checked win89) (checked win90)))) (merge (merge (checked win91) (merge (checked win92) (checked win93))) (merge (merge (checked win94) (checked win95)) (merge (checked win96) (checked win97))))) (merge (merge (merge (checked win98) (merge (checked win99) (checked win100))) (merge (merge (checked win101) (checked win102)) (merge (checked win103) (checked win104)))) (merge (merge (merge (checked win105) (checked win106)) (merge (checked win107) (checked win108))) (merge (merge (checked win109) (checked win110)) (merge (checked win111) (checked win112)))))))) (merge (merge (merge (merge (merge (merge (checked win113) (merge (checked win114) (checked win115))) (merge (merge (checked win116) (checked win117)) (merge (checked win118) (checked win119)))) (merge (merge (checked win120) (merge (checked win121) (checked win122))) (merge (merge (checked win123) (checked win124)) (merge (checked win125) (checked win126))))) (merge (merge (merge (checked win127) (merge (checked win128) (checked win129))) (merge (merge (checked win130) (checked win131)) (merge (checked win132) (checked win133)))) (merge (merge (checked win134) (merge (checked win135) (checked win136))) (merge (merge (checked win137) (checked win138)) (merge (checked win139) (checked win140)))))) (merge (merge (merge (merge (checked win141) (merge (checked win142) (checked win143))) (merge (merge (checked win144) (checked win145)) (merge (checked win146) (checked win147)))) (merge (merge (checked win148) (merge (checked win149) (checked win150))) (merge (merge (checked win151) (checked win152)) (merge (checked win153) (checked win154))))) (merge (merge (merge (checked win155) (merge (checked win156) (checked win157))) (merge (merge (checked win158) (checked win159)) (merge (checked win160) (checked win161)))) (merge (merge (checked win162) (merge (checked win163) (checked win164))) (merge (merge (checked win165) (checked win166)) (merge (checked win167) (checked win168))))))) (merge (merge (merge (merge (merge (checked win169) (merge (checked win170) (checked win171))) (merge (merge (checked win172) (checked win173)) (merge (checked win174) (checked win175)))) (merge (merge (checked win176) (merge (checked win177) (checked win178))) (merge (merge (checked win179) (checked win180)) (merge (checked win181) (checked win182))))) (merge (merge (merge (checked win183) (merge (checked win184) (checked win185))) (merge (merge (checked win186) (checked win187)) (merge (checked win188) (checked win189)))) (merge (merge (checked win190) (merge (checked win191) (checked win192))) (merge (merge (checked win193) (checked win194)) (merge (checked win195) (checked win196)))))) (merge (merge (merge (merge (checked win197) (merge (checked win198) (checked win199))) (merge (merge (checked win200) (checked win201)) (merge (checked win202) (checked win203)))) (merge (merge (checked win204) (merge (checked win205) (checked win206))) (merge (merge (checked win207) (checked win208)) (merge (checked win209) (checked win210))))) (merge (merge (merge (checked win211) (merge (checked win212) (checked win213))) (merge (merge (checked win214) (checked win215)) (merge (checked win216) (checked win217)))) (merge (merge (merge (checked win218) (checked win219)) (merge (checked win220) (checked win221))) (merge (merge (checked win222) (checked win223)) (merge (checked win224) (checked win225))))))))) (merge (merge (merge (merge (merge (merge (merge (checked win226) (merge (checked win227) (checked win228))) (merge (merge (checked win229) (checked win230)) (merge (checked win231) (checked win232)))) (merge (merge (checked win233) (merge (checked win234) (checked win235))) (merge (merge (checked win236) (checked win237)) (merge (checked win238) (checked win239))))) (merge (merge (merge (checked win240) (merge (checked win241) (checked win242))) (merge (merge (checked win243) (checked win244)) (merge (checked win245) (checked win246)))) (merge (merge (checked win247) (merge (checked win248) (checked win249))) (merge (merge (checked win250) (checked win251)) (merge (checked win252) (checked win253)))))) (merge (merge (merge (merge (checked win254) (merge (checked win255) (checked win256))) (merge (merge (checked win257) (checked win258)) (merge (checked win259) (checked win260)))) (merge (merge (checked win261) (merge (checked win262) (checked win263))) (merge (merge (checked win264) (checked win265)) (merge (checked win266) (checked win267))))) (merge (merge (merge (checked win268) (merge (checked win269) (checked win270))) (merge (merge (checked win271) (checked win272)) (merge (checked win273) (checked win274)))) (merge (merge (checked win275) (merge (checked win276) (checked win277))) (merge (merge (checked win278) (checked win279)) (merge (checked win280) (checked win281))))))) (merge (merge (merge (merge (merge (checked win282) (merge (checked win283) (checked win284))) (merge (merge (checked win285) (checked win286)) (merge (checked win287) (checked win288)))) (merge (merge (checked win289) (merge (checked win290) (checked win291))) (merge (merge (checked win292) (checked win293)) (merge (checked win294) (checked win295))))) (merge (merge (merge (checked win296) (merge (checked win297) (checked win298))) (merge (merge (checked win299) (checked win300)) (merge (checked win301) (checked win302)))) (merge (merge (checked win303) (merge (checked win304) (checked win305))) (merge (merge (checked win306) (checked win307)) (merge (checked win308) (checked win309)))))) (merge (merge (merge (merge (checked win310) (merge (checked win311) (checked win312))) (merge (merge (checked win313) (checked win314)) (merge (checked win315) (checked win316)))) (merge (merge (checked win317) (merge (checked win318) (checked win319))) (merge (merge (checked win320) (checked win321)) (merge (checked win322) (checked win323))))) (merge (merge (merge (checked win324) (merge (checked win325) (checked win326))) (merge (merge (checked win327) (checked win328)) (merge (checked win329) (checked win330)))) (merge (merge (merge (checked win331) (checked win332)) (merge (checked win333) (checked win334))) (merge (merge (checked win335) (checked win336)) (merge (checked win337) (checked win338)))))))) (merge (merge (merge (merge (merge (merge (checked win339) (merge (checked win340) (checked win341))) (merge (merge (checked win342) (checked win343)) (merge (checked win344) (checked win345)))) (merge (merge (checked win346) (merge (checked win347) (checked win348))) (merge (merge (checked win349) (checked win350)) (merge (checked win351) (checked win352))))) (merge (merge (merge (checked win353) (merge (checked win354) (checked win355))) (merge (merge (checked win356) (checked win357)) (merge (checked win358) (checked win359)))) (merge (merge (checked win360) (merge (checked win361) (checked win362))) (merge (merge (checked win363) (checked win364)) (merge (checked win365) (checked win366)))))) (merge (merge (merge (merge (checked win367) (merge (checked win368) (checked win369))) (merge (merge (checked win370) (checked win371)) (merge (checked win372) (checked win373)))) (merge (merge (checked win374) (merge (checked win375) (checked win376))) (merge (merge (checked win377) (checked win378)) (merge (checked win379) (checked win380))))) (merge (merge (merge (checked win381) (merge (checked win382) (checked win383))) (merge (merge (checked win384) (checked win385)) (merge (checked win386) (checked win387)))) (merge (merge (merge (checked win388) (checked win389)) (merge (checked win390) (checked win391))) (merge (merge (checked win392) (checked win393)) (merge (checked win394) (checked win395))))))) (merge (merge (merge (merge (merge (checked win396) (merge (checked win397) (checked win398))) (merge (merge (checked win399) (checked win400)) (merge (checked win401) (checked win402)))) (merge (merge (checked win403) (merge (checked win404) (checked win405))) (merge (merge (checked win406) (checked win407)) (merge (checked win408) (checked win409))))) (merge (merge (merge (checked win410) (merge (checked win411) (checked win412))) (merge (merge (checked win413) (checked win414)) (merge (checked win415) (checked win416)))) (merge (merge (checked win417) (merge (checked win418) (checked win419))) (merge (merge (checked win420) (checked win421)) (merge (checked win422) (checked win423)))))) (merge (merge (merge (merge (checked win424) (merge (checked win425) (checked win426))) (merge (merge (checked win427) (checked win428)) (merge (checked win429) (checked win430)))) (merge (merge (checked win431) (merge (checked win432) (checked win433))) (merge (merge (checked win434) (checked win435)) (merge (checked win436) (checked win437))))) (merge (merge (merge (checked win438) (merge (checked win439) (checked win440))) (merge (merge (checked win441) (checked win442)) (merge (checked win443) (checked win444)))) (merge (merge (merge (checked win445) (checked win446)) (merge (checked win447) (checked win448))) (merge (merge (checked win449) (checked win450)) (merge (checked win451) (checked win452))))))))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem result :
    ∑ p ∈ (Nat.primesLE 47129).filter (43399 < ·),
      (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 6333073885 :=
  finish 43399 47129 704643072 1409286144 (by decide) (by decide) (by decide) whole primes_ok

end OMA.RankBand

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  OMA.RankBand.result
