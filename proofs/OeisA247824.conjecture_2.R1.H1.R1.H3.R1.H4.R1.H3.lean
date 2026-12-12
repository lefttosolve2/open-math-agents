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
private def win88 : Holds (Cert 750780416 751304704 4374371 4423824 [54413, 54409, 54403] 13246547) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win89 : Holds (Cert 751304704 751828992 4423824 4473348 [54401, 54377, 54371, 54367] 17815330) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win90 : Holds (Cert 751828992 752353280 4473348 4523120 [54361, 54347, 54331] 13489912) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win91 : Holds (Cert 752353280 752877568 4523120 4572949 [54323, 54319, 54311, 54293] 18169645) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win92 : Holds (Cert 752877568 753401856 4572949 4622542 [54287, 54277, 54269, 54251] 18382827) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win93 : Holds (Cert 753401856 753926144 4622542 4672154 [54217] 4666589) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win94 : Holds (Cert 753926144 754450432 4672154 4721982 [54193, 54181] 9412554) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win95 : Holds (Cert 754450432 754974720 4721982 4771277 [54167, 54163, 54151, 54139] 18993331) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win96 : Holds (Cert 754974720 755499008 4771277 4820632 [54133, 54121, 54101] 14389476) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win97 : Holds (Cert 755499008 756023296 4820632 4870244 [54091, 54083] 9675536) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win98 : Holds (Cert 756023296 756547584 4870244 4919838 [54059, 54049, 54037] 14666629) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win99 : Holds (Cert 756547584 757071872 4919838 4969338 [54013, 54011, 54001, 53993] 19787600) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win100 : Holds (Cert 757071872 757596160 4969338 5019051 [53987, 53959, 53951] 14995489) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win101 : Holds (Cert 757596160 758120448 5019051 5068669 [53939, 53927, 53923, 53917] 20202223) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win102 : Holds (Cert 758120448 758644736 5068669 5118281 [53899, 53897, 53891, 53887, 53881] 25489689) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win103 : Holds (Cert 758644736 759169024 5118281 5167824 [53861, 53857, 53849] 15434703) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win104 : Holds (Cert 759169024 759693312 5167824 5217669 [53831, 53819, 53813] 15573595) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win105 : Holds (Cert 759693312 760217600 5217669 5267200 [53791, 53783, 53777, 53773] 20979109) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win106 : Holds (Cert 760217600 760741888 5267200 5316670 [53759, 53731] 10585651) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win107 : Holds (Cert 760741888 761266176 5316670 5366405 [53719, 53717, 53699, 53693] 21375018) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win108 : Holds (Cert 761266176 761790464 5366405 5415973 [53681, 53657] 10789461) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win109 : Holds (Cert 761790464 762314752 5415973 5465610 [53653, 53639, 53633, 53629, 53623, 53617] 32663904) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win110 : Holds (Cert 762314752 762839040 5465610 5515106 [53611, 53609, 53597, 53593, 53591] 27435793) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win111 : Holds (Cert 762839040 763363328 5515106 5564743 [53569, 53551, 53549] 16638631) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win112 : Holds (Cert 763363328 763887616 5564743 5614362 [53527, 53507] 11198690) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win113 : Holds (Cert 763887616 764411904 5614362 5664030 [53503, 53479] 11269195) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win114 : Holds (Cert 764411904 764936192 5664030 5713935 [53453, 53441, 53437] 17096177) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win115 : Holds (Cert 764936192 765460480 5713935 5763467 [53419, 53411, 53407, 53401] 22980502) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win116 : Holds (Cert 765460480 765984768 5763467 5812823 [53381, 53377] 11572515) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win117 : Holds (Cert 765984768 766509056 5812823 5862405 [53359, 53353, 53327, 53323] 23353831) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win118 : Holds (Cert 766509056 767033344 5862405 5911973 [53309, 53299] 11776051) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win119 : Holds (Cert 767033344 767557632 5911973 5961529 [53281, 53279, 53269, 53267] 23715369) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win120 : Holds (Cert 767557632 768081920 5961529 6011034 [53239, 53233, 53231] 17948621) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win121 : Holds (Cert 768081920 768606208 6011034 6060644 [53201, 53197, 53189] 18106730) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win122 : Holds (Cert 768606208 769130496 6060644 6110116 [53173, 53171, 53161, 53149, 53147] 30420650) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win123 : Holds (Cert 769130496 769654784 6110116 6159582 [53129, 53117, 53113] 18418331) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win124 : Holds (Cert 769654784 770179072 6159582 6209197 [53101, 53093, 53089, 53087, 53077, 53069] 37113552) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win125 : Holds (Cert 770179072 770703360 6209197 6258716 [53051, 53047] 12472721) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win126 : Holds (Cert 770703360 771227648 6258716 6308362 [53017, 53003, 52999] 18885070) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win127 : Holds (Cert 771227648 771751936 6308362 6357783 [52981, 52973, 52967, 52963] 25374362) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win128 : Holds (Cert 771751936 772276224 6357783 6407350 [52957, 52951, 52937] 19124149) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win129 : Holds (Cert 772276224 772800512 6407350 6456924 [52919, 52903, 52901, 52889] 25749147) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win130 : Holds (Cert 772800512 773324800 6456924 6506766 [52883, 52879, 52861, 52859] 25929309) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win131 : Holds (Cert 773324800 773849088 6506766 6556308 [52837] 6528741) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win132 : Holds (Cert 773849088 774373376 6556308 6605840 [52817, 52813, 52807, 52783] 26292168) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win133 : Holds (Cert 774373376 774897664 6605840 6655318 [52769, 52757, 52747] 19915734) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win134 : Holds (Cert 774897664 775421952 6655318 6705072 [52733, 52727, 52721, 52711] 26747413) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win135 : Holds (Cert 775421952 775946240 6705072 6754691 [52709, 52697, 52691] 20161147) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win136 : Holds (Cert 775946240 776470528 6754691 6804213 [52673, 52667, 52639] 20325299) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win137 : Holds (Cert 776470528 776994816 6804213 6853711 [52631, 52627, 52609] 20481177) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win138 : Holds (Cert 776994816 777519104 6853711 6903265 [52583, 52579, 52571] 20668311) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win139 : Holds (Cert 777519104 778043392 6903265 6952704 [52567, 52561, 52553, 52543, 52541] 34619602) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win140 : Holds (Cert 778043392 778567680 6952704 7002303 [52529, 52517, 52511, 52501] 27911093) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win141 : Holds (Cert 778567680 779091968 7002303 7051783 [52489] 7013464) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win142 : Holds (Cert 779091968 779616256 7051783 7101451 [52457, 52453, 52433] 21214376) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win143 : Holds (Cert 779616256 780140544 7101451 7150956 [] 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win144 : Holds (Cert 780140544 780664832 7150956 7200268 [52391, 52387, 52379, 52369, 52363, 52361] 43041416) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win145 : Holds (Cert 780664832 781189120 7200268 7249594 [52321] 7249352) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win146 : Holds (Cert 781189120 781713408 7249594 7298989 [52313, 52301, 52291, 52289] 29124042) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win147 : Holds (Cert 781713408 782237696 7298989 7348630 [52267, 52259, 52253] 22007828) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win148 : Holds (Cert 782237696 782761984 7348630 7397975 [52249, 52237, 52223] 22106441) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win149 : Holds (Cert 782761984 783286272 7397975 7447454 [52201, 52189, 52183, 52181] 29745942) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win150 : Holds (Cert 783286272 783810560 7447454 7497225 [52177, 52163, 52153, 52147] 29908117) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win151 : Holds (Cert 783810560 784334848 7497225 7546594 [52127, 52121] 15056194) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win152 : Holds (Cert 784334848 784859136 7546594 7596139 [52103, 52081] 15147206) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win153 : Holds (Cert 784859136 785383424 7596139 7645659 [52069, 52067, 52057, 52051] 30471044) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win154 : Holds (Cert 785383424 785907712 7645659 7694938 [52027, 52021, 52009] 23032483) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win155 : Holds (Cert 785907712 786432000 7694938 7744441 [51991, 51977, 51973] 23197929) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win156 : Holds (Cert 786432000 786956288 7744441 7793962 [51971, 51949, 51941] 23312142) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win157 : Holds (Cert 786956288 787480576 7793962 7843589 [51929, 51913, 51907] 23472394) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win158 : Holds (Cert 787480576 788004864 7843589 7893091 [51899, 51893, 51871, 51869] 31487961) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win159 : Holds (Cert 788004864 788529152 7893091 7942759 [51859, 51853, 51839] 23756607) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win160 : Holds (Cert 788529152 789053440 7942759 7992390 [51829, 51827, 51817, 51803] 31855957) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win161 : Holds (Cert 789053440 789577728 7992390 8041898 [51797, 51787, 51769, 51767] 32081172) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win162 : Holds (Cert 789577728 790102016 8041898 8091517 [51749] 8064863) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win163 : Holds (Cert 790102016 790626304 8091517 8141013 [51721, 51719, 51713] 24330335) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win164 : Holds (Cert 790626304 791150592 8141013 8190443 [51691, 51683, 51679, 51673] 32649776) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win165 : Holds (Cert 791150592 791674880 8190443 8240091 [51659, 51647, 51637, 51631] 32869370) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win166 : Holds (Cert 791674880 792199168 8240091 8289701 [51613, 51607, 51599] 24814040) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win167 : Holds (Cert 792199168 792723456 8289701 8338985 [51593, 51581, 51577, 51563] 33246380) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win168 : Holds (Cert 792723456 793247744 8338985 8388500 [51551, 51539] 16720238) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win169 : Holds (Cert 793247744 793772032 8388500 8437935 [51521, 51517, 51511, 51503] 33626766) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win170 : Holds (Cert 793772032 794296320 8437935 8487610 [51487, 51481, 51479, 51473, 51461] 42300881) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win171 : Holds (Cert 794296320 794820608 8487610 8537000 [51449, 51439, 51437, 51431, 51427] 42589624) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win172 : Holds (Cert 794820608 795344896 8537000 8586442 [51421, 51419, 51413, 51407] 34197662) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win173 : Holds (Cert 795344896 795869184 8586442 8636006 [51383, 51361] 17224353) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win174 : Holds (Cert 795869184 796393472 8636006 8685546 [51349, 51347, 51343, 51341, 51329] 43282726) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win175 : Holds (Cert 796393472 796917760 8685546 8734880 [51307] 8707431) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win176 : Holds (Cert 796917760 797442048 8734880 8784265 [51287, 51283, 51263, 51257] 35031342) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win177 : Holds (Cert 797442048 797966336 8784265 8833988 [51241, 51239, 51229] 26433067) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win178 : Holds (Cert 797966336 798490624 8833988 8883351 [51217, 51203, 51199, 51197, 51193] 44308929) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win179 : Holds (Cert 798490624 799014912 8883351 8932902 [51169, 51157] 17837904) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win180 : Holds (Cert 799014912 799539200 8932902 8982241 [51151, 51137, 51133, 51131] 35822953) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win181 : Holds (Cert 799539200 800063488 8982241 9031754 [51109] 8998583) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win182 : Holds (Cert 800063488 800587776 9031754 9081263 [51071, 51061, 51059] 27196777) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win183 : Holds (Cert 800587776 801112064 9081263 9130615 [51047, 51043, 51031] 27300194) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win184 : Holds (Cert 801112064 801636352 9130615 9180198 [51001, 50993, 50989] 27504612) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win185 : Holds (Cert 801636352 802160640 9180198 9229785 [50971, 50969, 50957] 27632957) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win186 : Holds (Cert 802160640 802684928 9229785 9279256 [50951, 50929, 50923] 27772397) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win187 : Holds (Cert 802684928 803209216 9279256 9328647 [50909, 50893, 50891] 27935970) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win188 : Holds (Cert 803209216 803733504 9328647 9378306 [50873, 50867, 50857] 28079198) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win189 : Holds (Cert 803733504 804257792 9378306 9427618 [50849, 50839, 50833, 50821] 37618673) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win190 : Holds (Cert 804257792 804782080 9427618 9477027 [50789] 9473978) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win191 : Holds (Cert 804782080 805306368 9477027 9526377 [50777, 50773, 50767] 28496790) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def win192 : Holds (Cert 805306368 805371904 9526377 9532460 [50753] 9527719) := ⟨by decide +kernel⟩

private def allPrimes : List Nat :=
  ((((((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))))) ++ ((((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))))) ++ (((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ ([] ++ ([54413, 54409, 54403] ++ [54401, 54377, 54371, 54367]))) ++ (([54361, 54347, 54331] ++ ([54323, 54319, 54311, 54293] ++ [54287, 54277, 54269, 54251])) ++ ([54217] ++ ([54193, 54181] ++ [54167, 54163, 54151, 54139]))))))) ++ (((((([54133, 54121, 54101] ++ ([54091, 54083] ++ [54059, 54049, 54037])) ++ ([54013, 54011, 54001, 53993] ++ ([53987, 53959, 53951] ++ [53939, 53927, 53923, 53917]))) ++ (([53899, 53897, 53891, 53887, 53881] ++ ([53861, 53857, 53849] ++ [53831, 53819, 53813])) ++ ([53791, 53783, 53777, 53773] ++ ([53759, 53731] ++ [53719, 53717, 53699, 53693])))) ++ ((([53681, 53657] ++ ([53653, 53639, 53633, 53629, 53623, 53617] ++ [53611, 53609, 53597, 53593, 53591])) ++ ([53569, 53551, 53549] ++ ([53527, 53507] ++ [53503, 53479]))) ++ (([53453, 53441, 53437] ++ ([53419, 53411, 53407, 53401] ++ [53381, 53377])) ++ ([53359, 53353, 53327, 53323] ++ ([53309, 53299] ++ [53281, 53279, 53269, 53267]))))) ++ (((([53239, 53233, 53231] ++ ([53201, 53197, 53189] ++ [53173, 53171, 53161, 53149, 53147])) ++ ([53129, 53117, 53113] ++ ([53101, 53093, 53089, 53087, 53077, 53069] ++ [53051, 53047]))) ++ (([53017, 53003, 52999] ++ ([52981, 52973, 52967, 52963] ++ [52957, 52951, 52937])) ++ ([52919, 52903, 52901, 52889] ++ ([52883, 52879, 52861, 52859] ++ [52837])))) ++ ((([52817, 52813, 52807, 52783] ++ ([52769, 52757, 52747] ++ [52733, 52727, 52721, 52711])) ++ ([52709, 52697, 52691] ++ ([52673, 52667, 52639] ++ [52631, 52627, 52609]))) ++ (([52583, 52579, 52571] ++ ([52567, 52561, 52553, 52543, 52541] ++ [52529, 52517, 52511, 52501])) ++ ([52489] ++ ([52457, 52453, 52433] ++ [])))))) ++ ((((([52391, 52387, 52379, 52369, 52363, 52361] ++ ([52321] ++ [52313, 52301, 52291, 52289])) ++ ([52267, 52259, 52253] ++ ([52249, 52237, 52223] ++ [52201, 52189, 52183, 52181]))) ++ (([52177, 52163, 52153, 52147] ++ ([52127, 52121] ++ [52103, 52081])) ++ ([52069, 52067, 52057, 52051] ++ ([52027, 52021, 52009] ++ [51991, 51977, 51973])))) ++ ((([51971, 51949, 51941] ++ ([51929, 51913, 51907] ++ [51899, 51893, 51871, 51869])) ++ ([51859, 51853, 51839] ++ ([51829, 51827, 51817, 51803] ++ [51797, 51787, 51769, 51767]))) ++ (([51749] ++ ([51721, 51719, 51713] ++ [51691, 51683, 51679, 51673])) ++ ([51659, 51647, 51637, 51631] ++ ([51613, 51607, 51599] ++ [51593, 51581, 51577, 51563]))))) ++ (((([51551, 51539] ++ ([51521, 51517, 51511, 51503] ++ [51487, 51481, 51479, 51473, 51461])) ++ ([51449, 51439, 51437, 51431, 51427] ++ ([51421, 51419, 51413, 51407] ++ [51383, 51361]))) ++ (([51349, 51347, 51343, 51341, 51329] ++ ([51307] ++ [51287, 51283, 51263, 51257])) ++ ([51241, 51239, 51229] ++ ([51217, 51203, 51199, 51197, 51193] ++ [51169, 51157])))) ++ ((([51151, 51137, 51133, 51131] ++ ([51109] ++ [51071, 51061, 51059])) ++ ([51047, 51043, 51031] ++ ([51001, 50993, 50989] ++ [50971, 50969, 50957]))) ++ (([50951, 50929, 50923] ++ ([50909, 50893, 50891] ++ [50873, 50867, 50857])) ++ (([50849, 50839, 50833, 50821] ++ [50789]) ++ ([50777, 50773, 50767] ++ [50753]))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private def primes_ok : Holds (primes 50741 (54413-50741) = allPrimes) := ⟨by decide +kernel⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private theorem whole : Segment 704643072 805371904 0 9532460 allPrimes 2336893454 :=
  (merge (merge (merge (merge (merge (merge (merge (checked win0) (merge (checked win1) (checked win2))) (merge (checked win3) (merge (checked win4) (checked win5)))) (merge (merge (checked win6) (merge (checked win7) (checked win8))) (merge (checked win9) (merge (checked win10) (checked win11))))) (merge (merge (merge (checked win12) (merge (checked win13) (checked win14))) (merge (checked win15) (merge (checked win16) (checked win17)))) (merge (merge (checked win18) (merge (checked win19) (checked win20))) (merge (checked win21) (merge (checked win22) (checked win23)))))) (merge (merge (merge (merge (checked win24) (merge (checked win25) (checked win26))) (merge (checked win27) (merge (checked win28) (checked win29)))) (merge (merge (checked win30) (merge (checked win31) (checked win32))) (merge (checked win33) (merge (checked win34) (checked win35))))) (merge (merge (merge (checked win36) (merge (checked win37) (checked win38))) (merge (checked win39) (merge (checked win40) (checked win41)))) (merge (merge (checked win42) (merge (checked win43) (checked win44))) (merge (checked win45) (merge (checked win46) (checked win47))))))) (merge (merge (merge (merge (merge (checked win48) (merge (checked win49) (checked win50))) (merge (checked win51) (merge (checked win52) (checked win53)))) (merge (merge (checked win54) (merge (checked win55) (checked win56))) (merge (checked win57) (merge (checked win58) (checked win59))))) (merge (merge (merge (checked win60) (merge (checked win61) (checked win62))) (merge (checked win63) (merge (checked win64) (checked win65)))) (merge (merge (checked win66) (merge (checked win67) (checked win68))) (merge (checked win69) (merge (checked win70) (checked win71)))))) (merge (merge (merge (merge (checked win72) (merge (checked win73) (checked win74))) (merge (checked win75) (merge (checked win76) (checked win77)))) (merge (merge (checked win78) (merge (checked win79) (checked win80))) (merge (checked win81) (merge (checked win82) (checked win83))))) (merge (merge (merge (checked win84) (merge (checked win85) (checked win86))) (merge (checked win87) (merge (checked win88) (checked win89)))) (merge (merge (checked win90) (merge (checked win91) (checked win92))) (merge (checked win93) (merge (checked win94) (checked win95)))))))) (merge (merge (merge (merge (merge (merge (checked win96) (merge (checked win97) (checked win98))) (merge (checked win99) (merge (checked win100) (checked win101)))) (merge (merge (checked win102) (merge (checked win103) (checked win104))) (merge (checked win105) (merge (checked win106) (checked win107))))) (merge (merge (merge (checked win108) (merge (checked win109) (checked win110))) (merge (checked win111) (merge (checked win112) (checked win113)))) (merge (merge (checked win114) (merge (checked win115) (checked win116))) (merge (checked win117) (merge (checked win118) (checked win119)))))) (merge (merge (merge (merge (checked win120) (merge (checked win121) (checked win122))) (merge (checked win123) (merge (checked win124) (checked win125)))) (merge (merge (checked win126) (merge (checked win127) (checked win128))) (merge (checked win129) (merge (checked win130) (checked win131))))) (merge (merge (merge (checked win132) (merge (checked win133) (checked win134))) (merge (checked win135) (merge (checked win136) (checked win137)))) (merge (merge (checked win138) (merge (checked win139) (checked win140))) (merge (checked win141) (merge (checked win142) (checked win143))))))) (merge (merge (merge (merge (merge (checked win144) (merge (checked win145) (checked win146))) (merge (checked win147) (merge (checked win148) (checked win149)))) (merge (merge (checked win150) (merge (checked win151) (checked win152))) (merge (checked win153) (merge (checked win154) (checked win155))))) (merge (merge (merge (checked win156) (merge (checked win157) (checked win158))) (merge (checked win159) (merge (checked win160) (checked win161)))) (merge (merge (checked win162) (merge (checked win163) (checked win164))) (merge (checked win165) (merge (checked win166) (checked win167)))))) (merge (merge (merge (merge (checked win168) (merge (checked win169) (checked win170))) (merge (checked win171) (merge (checked win172) (checked win173)))) (merge (merge (checked win174) (merge (checked win175) (checked win176))) (merge (checked win177) (merge (checked win178) (checked win179))))) (merge (merge (merge (checked win180) (merge (checked win181) (checked win182))) (merge (checked win183) (merge (checked win184) (checked win185)))) (merge (merge (checked win186) (merge (checked win187) (checked win188))) (merge (merge (checked win189) (checked win190)) (merge (checked win191) (checked win192)))))))))

private theorem result :
    ∑ p ∈ (Nat.primesLE 54413).filter (50741 < ·),
      (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 2336893454 :=
  finish 50741 54413 704643072 1409286144 (by decide) (by decide) (by decide) whole primes_ok

end OMA.RankBand

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H3 :=
  OMA.RankBand.result
