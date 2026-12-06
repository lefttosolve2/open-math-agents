import OMAReductions.R_oeis_a401609_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace A401609Exceptional

open OMA.S_oeis_a401609

/- The modular-power certificate uses the helper from A201828. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private def residueNeOne (a e p : ℕ) : Bool :=
  (chunkExponent 0 (powerBits e) == e) &&
    decide (chunkRemainder a p (1 % p) (powerBits e) ≠ 1)

private theorem residueNeOne_sound {a e p : ℕ} (h : residueNeOne a e p = true) :
    a ^ e % p ≠ 1 := by
  simp only [residueNeOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [certifyPower a e p _ h.1 rfl]
  exact h.2

private theorem primePowMod {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    a ^ (p - 1) % p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ≠ 0 := by
    intro he
    have hmod : a % p = 0 := by
      simpa using (ZMod.natCast_eq_natCast_iff' a 0 p).mp (by simpa using he)
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  have hf := FiniteField.pow_card_sub_one_eq_one (a : ZMod p) hz
  rw [ZMod.card] at hf
  have hm := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).mp
    (by simpa only [Nat.cast_pow, Nat.cast_one] using hf)
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hm

private theorem composite (m : ℕ) (h : 2 < m) (hw : residueNeOne 2 (m - 1) m = true) :
    ¬ m.Prime := by
  intro hp
  exact residueNeOne_sound hw (primePowMod hp (by decide) h)

private theorem indexedPrime (i p : ℕ) (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hi ▸ Nat.nth_count hp

private theorem extendPrimorial {n v p : ℕ} (h : P n = v) (hp : Nat.nth Nat.Prime n = p) :
    P (n + 1) = v * p := by
  unfold P at *
  rw [Finset.prod_range_succ, h, hp]

private theorem value0 : P 0 = 1 := by simp [P]

set_option maxRecDepth 8192 in
private theorem prime0 : Nat.nth Nat.Prime 0 = 2 :=
  indexedPrime 0 2 (by decide) (by decide +kernel)
private theorem value1 : P 1 = 2 :=
  extendPrimorial value0 prime0

set_option maxRecDepth 8192 in
private theorem prime1 : Nat.nth Nat.Prime 1 = 3 :=
  indexedPrime 1 3 (by decide) (by decide +kernel)
private theorem value2 : P 2 = 6 :=
  extendPrimorial value1 prime1

set_option maxRecDepth 8192 in
private theorem prime2 : Nat.nth Nat.Prime 2 = 5 :=
  indexedPrime 2 5 (by decide) (by decide +kernel)
private theorem value3 : P 3 = 30 :=
  extendPrimorial value2 prime2

set_option maxRecDepth 8192 in
private theorem prime3 : Nat.nth Nat.Prime 3 = 7 :=
  indexedPrime 3 7 (by decide) (by decide +kernel)
private theorem value4 : P 4 = 210 :=
  extendPrimorial value3 prime3

set_option maxRecDepth 8192 in
private theorem prime4 : Nat.nth Nat.Prime 4 = 11 :=
  indexedPrime 4 11 (by decide) (by decide +kernel)
private theorem value5 : P 5 = 2310 :=
  extendPrimorial value4 prime4

set_option maxRecDepth 8192 in
private theorem prime5 : Nat.nth Nat.Prime 5 = 13 :=
  indexedPrime 5 13 (by decide) (by decide +kernel)
private theorem value6 : P 6 = 30030 :=
  extendPrimorial value5 prime5

set_option maxRecDepth 8192 in
private theorem prime6 : Nat.nth Nat.Prime 6 = 17 :=
  indexedPrime 6 17 (by decide) (by decide +kernel)
private theorem value7 : P 7 = 510510 :=
  extendPrimorial value6 prime6

set_option maxRecDepth 8192 in
private theorem prime7 : Nat.nth Nat.Prime 7 = 19 :=
  indexedPrime 7 19 (by decide) (by decide +kernel)
private theorem value8 : P 8 = 9699690 :=
  extendPrimorial value7 prime7

set_option maxRecDepth 8192 in
private theorem prime8 : Nat.nth Nat.Prime 8 = 23 :=
  indexedPrime 8 23 (by decide) (by decide +kernel)
private theorem value9 : P 9 = 223092870 :=
  extendPrimorial value8 prime8

set_option maxRecDepth 8192 in
private theorem prime9 : Nat.nth Nat.Prime 9 = 29 :=
  indexedPrime 9 29 (by decide) (by decide +kernel)
private theorem value10 : P 10 = 6469693230 :=
  extendPrimorial value9 prime9

set_option maxRecDepth 8192 in
private theorem prime10 : Nat.nth Nat.Prime 10 = 31 :=
  indexedPrime 10 31 (by decide) (by decide +kernel)
private theorem value11 : P 11 = 200560490130 :=
  extendPrimorial value10 prime10

set_option maxRecDepth 8192 in
private theorem prime11 : Nat.nth Nat.Prime 11 = 37 :=
  indexedPrime 11 37 (by decide) (by decide +kernel)
private theorem value12 : P 12 = 7420738134810 :=
  extendPrimorial value11 prime11

set_option maxRecDepth 8192 in
private theorem prime12 : Nat.nth Nat.Prime 12 = 41 :=
  indexedPrime 12 41 (by decide) (by decide +kernel)
private theorem value13 : P 13 = 304250263527210 :=
  extendPrimorial value12 prime12

set_option maxRecDepth 8192 in
private theorem prime13 : Nat.nth Nat.Prime 13 = 43 :=
  indexedPrime 13 43 (by decide) (by decide +kernel)
private theorem value14 : P 14 = 13082761331670030 :=
  extendPrimorial value13 prime13

set_option maxRecDepth 8192 in
private theorem prime14 : Nat.nth Nat.Prime 14 = 47 :=
  indexedPrime 14 47 (by decide) (by decide +kernel)
private theorem value15 : P 15 = 614889782588491410 :=
  extendPrimorial value14 prime14

set_option maxRecDepth 8192 in
private theorem prime15 : Nat.nth Nat.Prime 15 = 53 :=
  indexedPrime 15 53 (by decide) (by decide +kernel)
private theorem value16 : P 16 = 32589158477190044730 :=
  extendPrimorial value15 prime15

set_option maxRecDepth 8192 in
private theorem prime16 : Nat.nth Nat.Prime 16 = 59 :=
  indexedPrime 16 59 (by decide) (by decide +kernel)
private theorem value17 : P 17 = 1922760350154212639070 :=
  extendPrimorial value16 prime16

set_option maxRecDepth 8192 in
private theorem prime17 : Nat.nth Nat.Prime 17 = 61 :=
  indexedPrime 17 61 (by decide) (by decide +kernel)
private theorem value18 : P 18 = 117288381359406970983270 :=
  extendPrimorial value17 prime17

set_option maxRecDepth 8192 in
private theorem prime18 : Nat.nth Nat.Prime 18 = 67 :=
  indexedPrime 18 67 (by decide) (by decide +kernel)
private theorem value19 : P 19 = 7858321551080267055879090 :=
  extendPrimorial value18 prime18

set_option maxRecDepth 8192 in
private theorem prime19 : Nat.nth Nat.Prime 19 = 71 :=
  indexedPrime 19 71 (by decide) (by decide +kernel)
private theorem value20 : P 20 = 557940830126698960967415390 :=
  extendPrimorial value19 prime19

set_option maxRecDepth 8192 in
private theorem prime20 : Nat.nth Nat.Prime 20 = 73 :=
  indexedPrime 20 73 (by decide) (by decide +kernel)
private theorem value21 : P 21 = 40729680599249024150621323470 :=
  extendPrimorial value20 prime20

set_option maxRecDepth 8192 in
private theorem prime21 : Nat.nth Nat.Prime 21 = 79 :=
  indexedPrime 21 79 (by decide) (by decide +kernel)
private theorem value22 : P 22 = 3217644767340672907899084554130 :=
  extendPrimorial value21 prime21

set_option maxRecDepth 8192 in
private theorem prime22 : Nat.nth Nat.Prime 22 = 83 :=
  indexedPrime 22 83 (by decide) (by decide +kernel)
private theorem value23 : P 23 = 267064515689275851355624017992790 :=
  extendPrimorial value22 prime22

set_option maxRecDepth 8192 in
private theorem prime23 : Nat.nth Nat.Prime 23 = 89 :=
  indexedPrime 23 89 (by decide) (by decide +kernel)
private theorem value24 : P 24 = 23768741896345550770650537601358310 :=
  extendPrimorial value23 prime23

set_option maxRecDepth 8192 in
private theorem prime24 : Nat.nth Nat.Prime 24 = 97 :=
  indexedPrime 24 97 (by decide) (by decide +kernel)
private theorem value25 : P 25 = 2305567963945518424753102147331756070 :=
  extendPrimorial value24 prime24

set_option maxRecDepth 8192 in
private theorem prime25 : Nat.nth Nat.Prime 25 = 101 :=
  indexedPrime 25 101 (by decide) (by decide +kernel)
private theorem value26 : P 26 = 232862364358497360900063316880507363070 :=
  extendPrimorial value25 prime25

set_option maxRecDepth 8192 in
private theorem prime26 : Nat.nth Nat.Prime 26 = 103 :=
  indexedPrime 26 103 (by decide) (by decide +kernel)
private theorem value27 : P 27 = 23984823528925228172706521638692258396210 :=
  extendPrimorial value26 prime26

set_option maxRecDepth 8192 in
private theorem prime27 : Nat.nth Nat.Prime 27 = 107 :=
  indexedPrime 27 107 (by decide) (by decide +kernel)
private theorem value28 : P 28 = 2566376117594999414479597815340071648394470 :=
  extendPrimorial value27 prime27

set_option maxRecDepth 8192 in
private theorem prime28 : Nat.nth Nat.Prime 28 = 109 :=
  indexedPrime 28 109 (by decide) (by decide +kernel)
private theorem value29 : P 29 = 279734996817854936178276161872067809674997230 :=
  extendPrimorial value28 prime28

set_option maxRecDepth 8192 in
private theorem prime29 : Nat.nth Nat.Prime 29 = 113 :=
  indexedPrime 29 113 (by decide) (by decide +kernel)
private theorem value30 : P 30 = 31610054640417607788145206291543662493274686990 :=
  extendPrimorial value29 prime29

set_option maxRecDepth 8192 in
private theorem prime30 : Nat.nth Nat.Prime 30 = 127 :=
  indexedPrime 30 127 (by decide) (by decide +kernel)
private theorem value31 : P 31 = 4014476939333036189094441199026045136645885247730 :=
  extendPrimorial value30 prime30

set_option maxRecDepth 8192 in
private theorem prime31 : Nat.nth Nat.Prime 31 = 131 :=
  indexedPrime 31 131 (by decide) (by decide +kernel)
private theorem value32 : P 32 = 525896479052627740771371797072411912900610967452630 :=
  extendPrimorial value31 prime31

set_option maxRecDepth 8192 in
private theorem fail1 : ¬ (525896479052627740771371797072411912900610967452629 : ℕ).Prime :=
  composite 525896479052627740771371797072411912900610967452629 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail2 : ¬ (262948239526313870385685898536205956450305483726313 : ℕ).Prime :=
  composite 262948239526313870385685898536205956450305483726313 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail3 : ¬ (175298826350875913590457265690803970966870322484207 : ℕ).Prime :=
  composite 175298826350875913590457265690803970966870322484207 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail5 : ¬ (105179295810525548154274359414482382580122193490521 : ℕ).Prime :=
  composite 105179295810525548154274359414482382580122193490521 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail6 : ¬ (87649413175437956795228632845401985483435161242099 : ℕ).Prime :=
  composite 87649413175437956795228632845401985483435161242099 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail7 : ¬ (75128068436089677253053113867487416128658709636083 : ℕ).Prime :=
  composite 75128068436089677253053113867487416128658709636083 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail10 : ¬ (52589647905262774077137179707241191290061096745253 : ℕ).Prime :=
  composite 52589647905262774077137179707241191290061096745253 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail11 : ¬ (47808770822966158251942890642946537536419178859319 : ℕ).Prime :=
  composite 47808770822966158251942890642946537536419178859319 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail13 : ¬ (40453575311740595443951676697877839453893151342497 : ℕ).Prime :=
  composite 40453575311740595443951676697877839453893151342497 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail14 : ¬ (37564034218044838626526556933743708064329354818031 : ℕ).Prime :=
  composite 37564034218044838626526556933743708064329354818031 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail15 : ¬ (35059765270175182718091453138160794193374064496827 : ℕ).Prime :=
  composite 35059765270175182718091453138160794193374064496827 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail17 : ¬ (30935087003095749457139517474847759582388880438373 : ℕ).Prime :=
  composite 30935087003095749457139517474847759582388880438373 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail19 : ¬ (27678762055401460040598515635390100678979524602751 : ℕ).Prime :=
  composite 27678762055401460040598515635390100678979524602751 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail21 : ¬ (25042689478696559084351037955829138709552903212009 : ℕ).Prime :=
  composite 25042689478696559084351037955829138709552903212009 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail22 : ¬ (23904385411483079125971445321473268768209589429643 : ℕ).Prime :=
  composite 23904385411483079125971445321473268768209589429643 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail23 : ¬ (22865064306635988729190078133583126647852650758787 : ℕ).Prime :=
  composite 22865064306635988729190078133583126647852650758787 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail26 : ¬ (20226787655870297721975838348938919726946575671229 : ℕ).Prime :=
  composite 20226787655870297721975838348938919726946575671229 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail29 : ¬ (18134361346642335888667993002496962513814171291441 : ℕ).Prime :=
  composite 18134361346642335888667993002496962513814171291441 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail30 : ¬ (17529882635087591359045726569080397096687032248391 : ℕ).Prime :=
  composite 17529882635087591359045726569080397096687032248391 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail31 : ¬ (16964402550084765831334574099110061706471321530699 : ℕ).Prime :=
  composite 16964402550084765831334574099110061706471321530699 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail33 : ¬ (15936256940988719417314296880982179178806392953077 : ℕ).Prime :=
  composite 15936256940988719417314296880982179178806392953077 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail34 : ¬ (15467543501547874728569758737423879791194440219161 : ℕ).Prime :=
  composite 15467543501547874728569758737423879791194440219161 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail35 : ¬ (15025613687217935450610622773497483225731741927183 : ℕ).Prime :=
  composite 15025613687217935450610622773497483225731741927183 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail37 : ¬ (14213418352773722723550589110065186835151647768953 : ℕ).Prime :=
  composite 14213418352773722723550589110065186835151647768953 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail38 : ¬ (13839381027700730020299257817695050339489762301347 : ℕ).Prime :=
  composite 13839381027700730020299257817695050339489762301347 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail39 : ¬ (13484525103913531814650558899292613151297717114131 : ℕ).Prime :=
  composite 13484525103913531814650558899292613151297717114131 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail41 : ¬ (12826743391527505872472482855424680802453926035389 : ℕ).Prime :=
  composite 12826743391527505872472482855424680802453926035389 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail42 : ¬ (12521344739348279542175518977914569354776451605973 : ℕ).Prime :=
  composite 12521344739348279542175518977914569354776451605973 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail43 : ¬ (12230150675642505599334227838893300300014208545367 : ℕ).Prime :=
  composite 12230150675642505599334227838893300300014208545367 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail46 : ¬ (11432532153317994364595039066791563323926325379359 : ℕ).Prime :=
  composite 11432532153317994364595039066791563323926325379359 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail47 : ¬ (11189286788353781718539825469625785380864063137243 : ℕ).Prime :=
  composite 11189286788353781718539825469625785380864063137243 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail51 : ¬ (10311695667698583152379839158282586527462960146079 : ℕ).Prime :=
  composite 10311695667698583152379839158282586527462960146079 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail53 : ¬ (9922575076464674354176826359856828545294546555657 : ℕ).Prime :=
  composite 9922575076464674354176826359856828545294546555657 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail55 : ¬ (9561754164593231650388578128589307507283835771811 : ℕ).Prime :=
  composite 9561754164593231650388578128589307507283835771811 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail57 : ¬ (9226254018467153346866171878463366892993174867533 : ℕ).Prime :=
  composite 9226254018467153346866171878463366892993174867533 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail58 : ¬ (9067180673321167944333996501248481256907085645677 : ℕ).Prime :=
  composite 9067180673321167944333996501248481256907085645677 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail59 : ¬ (8913499644959792216463928763939184964417135041511 : ℕ).Prime :=
  composite 8913499644959792216463928763939184964417135041511 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail61 : ¬ (8621253754961110504448717984793637916403458482769 : ℕ).Prime :=
  composite 8621253754961110504448717984793637916403458482769 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail62 : ¬ (8482201275042382915667287049555030853235660765303 : ℕ).Prime :=
  composite 8482201275042382915667287049555030853235660765303 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail65 : ¬ (8090715062348119088790335339575567890778630268437 : ℕ).Prime :=
  composite 8090715062348119088790335339575567890778630268437 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail66 : ¬ (7968128470494359708657148440491089589403196476489 : ℕ).Prime :=
  composite 7968128470494359708657148440491089589403196476489 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail67 : ¬ (7849201179889966280169728314513610640307626379823 : ℕ).Prime :=
  composite 7849201179889966280169728314513610640307626379823 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail69 : ¬ (7621688102211996243063359377861042215950883586201 : ℕ).Prime :=
  composite 7621688102211996243063359377861042215950883586201 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail70 : ¬ (7512806843608967725305311386748741612865870963539 : ℕ).Prime :=
  composite 7512806843608967725305311386748741612865870963539 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail71 : ¬ (7406992662713066771427771789752280463388886865459 : ℕ).Prime :=
  composite 7406992662713066771427771789752280463388886865459 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail73 : ¬ (7204061356885311517416052014690574149323437910237 : ℕ).Prime :=
  composite 7204061356885311517416052014690574149323437910237 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail74 : ¬ (7106709176386861361775294555032593417575823884421 : ℕ).Prime :=
  composite 7106709176386861361775294555032593417575823884421 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail77 : ¬ (6829824403280879750277555806135219648059882694113 : ℕ).Prime :=
  composite 6829824403280879750277555806135219648059882694113 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail78 : ¬ (6742262551956765907325279449646306575648858557007 : ℕ).Prime :=
  composite 6742262551956765907325279449646306575648858557007 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail79 : ¬ (6656917456362376465460402494587492568362164144891 : ℕ).Prime :=
  composite 6656917456362376465460402494587492568362164144891 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail82 : ¬ (6413371695763752936236241427712340401226963017633 : ℕ).Prime :=
  composite 6413371695763752936236241427712340401226963017633 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail83 : ¬ (6336102157260575190016527675571227866272421294527 : ℕ).Prime :=
  composite 6336102157260575190016527675571227866272421294527 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail85 : ¬ (6187017400619149891427903494969551916477776087593 : ℕ).Prime :=
  composite 6187017400619149891427903494969551916477776087593 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail86 : ¬ (6115075337821252799667113919446650150007104272619 : ℕ).Prime :=
  composite 6115075337821252799667113919446650150007104272619 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail87 : ¬ (6044787115547445296222664334165654171271390430403 : ℕ).Prime :=
  composite 6044787115547445296222664334165654171271390430403 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail89 : ¬ (5908949202838513941251368506431594526973156937581 : ℕ).Prime :=
  composite 5908949202838513941251368506431594526973156937581 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail91 : ¬ (5779082187391513634850239528268262779127593048839 : ℕ).Prime :=
  composite 5779082187391513634850239528268262779127593048839 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail93 : ¬ (5654800850028255277111524699703353902157107176817 : ℕ).Prime :=
  composite 5654800850028255277111524699703353902157107176817 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail94 : ¬ (5594643394176890859269912734812892690432031568551 : ℕ).Prime :=
  composite 5594643394176890859269912734812892690432031568551 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail95 : ¬ (5535752411080292008119703127078020135795904920459 : ℕ).Prime :=
  composite 5535752411080292008119703127078020135795904920459 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail97 : ¬ (5421613186109564337849193784251669205160937808693 : ℕ).Prime :=
  composite 5421613186109564337849193784251669205160937808693 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail101 : ¬ (5206895832204235057142295020518929830699118489529 : ℕ).Prime :=
  composite 5206895832204235057142295020518929830699118489529 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail102 : ¬ (5155847833849291576189919579141293263731480072963 : ℕ).Prime :=
  composite 5155847833849291576189919579141293263731480072963 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail103 : ¬ (5105791058763376123993900942450601096122436577107 : ℕ).Prime :=
  composite 5105791058763376123993900942450601096122436577107 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail105 : ¬ (5008537895739311816870207591165827741910580642301 : ℕ).Prime :=
  composite 5008537895739311816870207591165827741910580642301 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail106 : ¬ (4961287538232337177088413179928414272647273277749 : ℕ).Prime :=
  composite 4961287538232337177088413179928414272647273277749 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail107 : ¬ (4914920364977829353003474738994503858884214648983 : ℕ).Prime :=
  composite 4914920364977829353003474738994503858884214648983 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail109 : ¬ (4824738339932364594232768780480843237620284104961 : ℕ).Prime :=
  composite 4824738339932364594232768780480843237620284104961 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail110 : ¬ (4780877082296615825194289064294653753641917885823 : ℕ).Prime :=
  composite 4780877082296615825194289064294653753641917885823 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail111 : ¬ (4737806117591240907850196370021728945050549256219 : ℕ).Prime :=
  composite 4737806117591240907850196370021728945050549256219 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail113 : ¬ (4653951142058652573197980505065592149562928915397 : ℕ).Prime :=
  composite 4653951142058652573197980505065592149562928915397 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail114 : ¬ (4613127009233576673433085939231683446496587433681 : ℕ).Prime :=
  composite 4613127009233576673433085939231683446496587433681 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail115 : ¬ (4573012861327197745838015626716625329570530151647 : ℕ).Prime :=
  composite 4573012861327197745838015626716625329570530151647 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail118 : ¬ (4456749822479896108231964381969592482208567520667 : ℕ).Prime :=
  composite 4456749822479896108231964381969592482208567520667 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail119 : ¬ (4419298143299392779591359639263965654626982919651 : ℕ).Prime :=
  composite 4419298143299392779591359639263965654626982919651 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail122 : ¬ (4310626877480555252224358992396818958201729241293 : ℕ).Prime :=
  composite 4310626877480555252224358992396818958201729241293 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail123 : ¬ (4275581130509168624157494285141560267484642011687 : ℕ).Prime :=
  composite 4275581130509168624157494285141560267484642011687 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail127 : ¬ (4140917157894706620247022024192219786618983995563 : ℕ).Prime :=
  composite 4140917157894706620247022024192219786618983995563 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail129 : ¬ (4076716891880835199778075946297766766671402848341 : ℕ).Prime :=
  composite 4076716891880835199778075946297766766671402848341 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem fail130 : ¬ (4045357531174059544395167669787783945389315134121 : ℕ).Prime :=
  composite 4045357531174059544395167669787783945389315134121 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem noDivisorPrime32 (d : ℕ) (hd : d ∣ 525896479052627740771371797072411912900610967452630) (hdlt : d < 131) :
    d ≤ 525896479052627740771371797072411912900610967452630 / d ∧ ¬ (525896479052627740771371797072411912900610967452630 / d - d).Prime := by
  interval_cases d
  · exact False.elim ((by decide : ¬ (0 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail1⟩
  · exact ⟨by decide, fail2⟩
  · exact ⟨by decide, fail3⟩
  · exact False.elim ((by decide : ¬ (4 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail5⟩
  · exact ⟨by decide, fail6⟩
  · exact ⟨by decide, fail7⟩
  · exact False.elim ((by decide : ¬ (8 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (9 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail10⟩
  · exact ⟨by decide, fail11⟩
  · exact False.elim ((by decide : ¬ (12 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail13⟩
  · exact ⟨by decide, fail14⟩
  · exact ⟨by decide, fail15⟩
  · exact False.elim ((by decide : ¬ (16 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail17⟩
  · exact False.elim ((by decide : ¬ (18 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail19⟩
  · exact False.elim ((by decide : ¬ (20 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail21⟩
  · exact ⟨by decide, fail22⟩
  · exact ⟨by decide, fail23⟩
  · exact False.elim ((by decide : ¬ (24 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (25 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail26⟩
  · exact False.elim ((by decide : ¬ (27 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (28 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail29⟩
  · exact ⟨by decide, fail30⟩
  · exact ⟨by decide, fail31⟩
  · exact False.elim ((by decide : ¬ (32 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail33⟩
  · exact ⟨by decide, fail34⟩
  · exact ⟨by decide, fail35⟩
  · exact False.elim ((by decide : ¬ (36 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail37⟩
  · exact ⟨by decide, fail38⟩
  · exact ⟨by decide, fail39⟩
  · exact False.elim ((by decide : ¬ (40 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail41⟩
  · exact ⟨by decide, fail42⟩
  · exact ⟨by decide, fail43⟩
  · exact False.elim ((by decide : ¬ (44 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (45 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail46⟩
  · exact ⟨by decide, fail47⟩
  · exact False.elim ((by decide : ¬ (48 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (49 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (50 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail51⟩
  · exact False.elim ((by decide : ¬ (52 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail53⟩
  · exact False.elim ((by decide : ¬ (54 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail55⟩
  · exact False.elim ((by decide : ¬ (56 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail57⟩
  · exact ⟨by decide, fail58⟩
  · exact ⟨by decide, fail59⟩
  · exact False.elim ((by decide : ¬ (60 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail61⟩
  · exact ⟨by decide, fail62⟩
  · exact False.elim ((by decide : ¬ (63 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (64 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail65⟩
  · exact ⟨by decide, fail66⟩
  · exact ⟨by decide, fail67⟩
  · exact False.elim ((by decide : ¬ (68 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail69⟩
  · exact ⟨by decide, fail70⟩
  · exact ⟨by decide, fail71⟩
  · exact False.elim ((by decide : ¬ (72 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail73⟩
  · exact ⟨by decide, fail74⟩
  · exact False.elim ((by decide : ¬ (75 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (76 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail77⟩
  · exact ⟨by decide, fail78⟩
  · exact ⟨by decide, fail79⟩
  · exact False.elim ((by decide : ¬ (80 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (81 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail82⟩
  · exact ⟨by decide, fail83⟩
  · exact False.elim ((by decide : ¬ (84 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail85⟩
  · exact ⟨by decide, fail86⟩
  · exact ⟨by decide, fail87⟩
  · exact False.elim ((by decide : ¬ (88 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail89⟩
  · exact False.elim ((by decide : ¬ (90 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail91⟩
  · exact False.elim ((by decide : ¬ (92 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail93⟩
  · exact ⟨by decide, fail94⟩
  · exact ⟨by decide, fail95⟩
  · exact False.elim ((by decide : ¬ (96 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail97⟩
  · exact False.elim ((by decide : ¬ (98 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (99 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (100 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail101⟩
  · exact ⟨by decide, fail102⟩
  · exact ⟨by decide, fail103⟩
  · exact False.elim ((by decide : ¬ (104 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail105⟩
  · exact ⟨by decide, fail106⟩
  · exact ⟨by decide, fail107⟩
  · exact False.elim ((by decide : ¬ (108 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail109⟩
  · exact ⟨by decide, fail110⟩
  · exact ⟨by decide, fail111⟩
  · exact False.elim ((by decide : ¬ (112 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail113⟩
  · exact ⟨by decide, fail114⟩
  · exact ⟨by decide, fail115⟩
  · exact False.elim ((by decide : ¬ (116 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (117 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail118⟩
  · exact ⟨by decide, fail119⟩
  · exact False.elim ((by decide : ¬ (120 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (121 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail122⟩
  · exact ⟨by decide, fail123⟩
  · exact False.elim ((by decide : ¬ (124 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (125 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact False.elim ((by decide : ¬ (126 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail127⟩
  · exact False.elim ((by decide : ¬ (128 : ℕ) ∣ 525896479052627740771371797072411912900610967452630) hd)
  · exact ⟨by decide, fail129⟩
  · exact ⟨by decide, fail130⟩

private theorem impossible {v d r : ℕ} (hp : r.Prime)
    (he : (r : ℤ) = ((v / d : ℕ) : ℤ) - (d : ℤ))
    (hh : d ≤ v / d ∧ ¬ (v / d - d).Prime) : False := by
  have hr : r = v / d - d := Int.ofNat.inj (he.trans (Int.ofNat_sub hh.1).symm)
  exact hh.2 (hr ▸ hp)

end A401609Exceptional

open OMA.S_oeis_a401609 A401609Exceptional in
theorem OMA.solution : OMA.R_oeis_a401609_R1.H1 := by
  intro n _ ha
  obtain ⟨r, hr, d, hd, hlt, he⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ha)
  constructor
  · intro hn
    subst n
    rw [value1] at hd he
    have htwo : prime 1 = 2 := prime0
    rw [htwo] at hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hd1 : d = 1 := by omega
    subst d
    exact impossible hr he ⟨by decide, by decide⟩
  · intro hn
    subst n
    rw [value32] at hd he
    have h131 : prime 32 = 131 := prime31
    rw [h131] at hlt
    exact impossible hr he (noDivisorPrime32 d hd hlt)
