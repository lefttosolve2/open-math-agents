import OMAReductions.R_oeis_a052999_R1_H3_R1

/-!
Every prime with exactly five nonzero decimal digits has a different prime
with the same multiset of nonzero digits. There are 770 feasible multisets.
The verified witness table gives two primes per multiset; the input can
have any number of zeros at any positions.

Source: Sean A. Irvine's conjecture in OEIS A052999 (2021).
Formal statement: @cjchaffin. Parent digit-count reduction: @hafidh561.
-/

namespace A052999Five

open OMA.S_oeis_a052999 (nonzeroDigits sameNonzeroDigits)

private def sorted (l : List ℕ) : List ℕ :=
  l.insertionSort (· ≤ ·)

private def unitDigit (a : ℕ) : Bool :=
  a == 1 || a == 3 || a == 7 || a == 9

private def allowed (l : List ℕ) : Bool :=
  (l.sum % 3 != 0) && l.any unitDigit && (l != [7, 7, 7, 7, 7])


private def trialBound (p : ℕ) : ℕ :=
  if p ≤ 1024 then 32
  else if p ≤ 4096 then 64
  else if p ≤ 16384 then 128
  else if p ≤ 65536 then 256
  else if p ≤ 262144 then 512
  else if p ≤ 1048576 then 1024
  else if p ≤ 4194304 then 2048
  else 4096

private def fastPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ (trialBound p)^2 ∧ Nat.gcd p (trialBound p).factorial = 1

private instance (p : ℕ) : Decidable (fastPrime p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem fastPrime_sound {p : ℕ} : fastPrime p → p.Prime := by
  rintro ⟨hp, hB, hg⟩
  by_contra hn
  have hm : (p.minFac)^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have hle : p.minFac ≤ trialBound p := by
    by_contra! hlt
    have hpow := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos _) hle)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.dvd_one.mp hd)


private abbrev Row := List ℕ × ℕ × ℕ

private def validRow (r : Row) : Bool :=
  let (ds, p, q) := r
  decide (fastPrime p ∧ fastPrime q ∧ p ≠ q ∧
    sorted (nonzeroDigits p) = ds ∧ sorted (nonzeroDigits q) = ds)

private structure CheckedBlock where
  rows : List Row
  ok : rows.all validRow = true

private def emptyBlock : CheckedBlock := ⟨[], rfl⟩

/- Decimal digit lists are ascending. The table stores two verified primes per
eligible list. The equality witnesses are checked in groups of at most eight. -/


private def block11_0 : List Row := [
  ([1, 1, 1, 1, 1], 101111, 11000111),
  ([1, 1, 1, 1, 3], 11113, 11131),
  ([1, 1, 1, 1, 4], 11411, 101141),
  ([1, 1, 1, 1, 6], 11161, 16111),
  ([1, 1, 1, 1, 7], 11117, 11171),
  ([1, 1, 1, 1, 9], 11119, 101119),
  ([1, 1, 1, 2, 2], 12211, 21121),
  ([1, 1, 1, 2, 3], 11213, 11321)]

set_option maxRecDepth 32768 in
private theorem block11_0_ok : block11_0.all validRow = true := rfl

private def block11_1 : List Row := [
  ([1, 1, 1, 2, 5], 11251, 12511),
  ([1, 1, 1, 2, 6], 11261, 11621),
  ([1, 1, 1, 2, 8], 11821, 18121),
  ([1, 1, 1, 2, 9], 12119, 12911),
  ([1, 1, 1, 3, 4], 13411, 41113),
  ([1, 1, 1, 3, 5], 11351, 13151),
  ([1, 1, 1, 3, 7], 11173, 11317),
  ([1, 1, 1, 3, 8], 11813, 11831)]

set_option maxRecDepth 32768 in
private theorem block11_1_ok : block11_1.all validRow = true := rfl

private def block11_2 : List Row := [
  ([1, 1, 1, 4, 4], 14411, 41141),
  ([1, 1, 1, 4, 6], 16141, 16411),
  ([1, 1, 1, 4, 7], 11471, 41117),
  ([1, 1, 1, 4, 9], 11149, 11491),
  ([1, 1, 1, 5, 5], 11551, 15511),
  ([1, 1, 1, 5, 6], 15161, 61151),
  ([1, 1, 1, 5, 8], 58111, 101581),
  ([1, 1, 1, 5, 9], 11159, 11519)]

set_option maxRecDepth 32768 in
private theorem block11_2_ok : block11_2.all validRow = true := rfl

private def block11_3 : List Row := [
  ([1, 1, 1, 6, 7], 11617, 71161),
  ([1, 1, 1, 6, 8], 11681, 16811),
  ([1, 1, 1, 7, 7], 11177, 11717),
  ([1, 1, 1, 7, 9], 11197, 11719),
  ([1, 1, 1, 8, 8], 18181, 81181),
  ([1, 1, 1, 8, 9], 11981, 18119),
  ([1, 1, 2, 2, 2], 21221, 122021),
  ([1, 1, 2, 2, 4], 12241, 12421)]

set_option maxRecDepth 32768 in
private theorem block11_3_ok : block11_3.all validRow = true := rfl

private def block11_4 : List Row := [
  ([1, 1, 2, 2, 5], 12251, 21521),
  ([1, 1, 2, 2, 7], 12721, 22171),
  ([1, 1, 2, 2, 8], 12281, 12821),
  ([1, 1, 2, 3, 3], 21313, 23131),
  ([1, 1, 2, 3, 4], 11243, 11423),
  ([1, 1, 2, 3, 6], 12163, 12613),
  ([1, 1, 2, 3, 7], 11273, 12713),
  ([1, 1, 2, 3, 9], 11239, 11329)]

set_option maxRecDepth 32768 in
private theorem block11_4_ok : block11_4.all validRow = true := rfl

private def block11_5 : List Row := [
  ([1, 1, 2, 4, 5], 12451, 12541),
  ([1, 1, 2, 4, 6], 12641, 14621),
  ([1, 1, 2, 4, 8], 12841, 14281),
  ([1, 1, 2, 4, 9], 12149, 12491),
  ([1, 1, 2, 5, 5], 51521, 52511),
  ([1, 1, 2, 5, 7], 11257, 11527),
  ([1, 1, 2, 5, 8], 18251, 18521),
  ([1, 1, 2, 6, 6], 21661, 26161)]

set_option maxRecDepth 32768 in
private theorem block11_5_ok : block11_5.all validRow = true := rfl

private def block11_6 : List Row := [
  ([1, 1, 2, 6, 7], 12671, 16127),
  ([1, 1, 2, 6, 9], 12619, 16921),
  ([1, 1, 2, 7, 8], 11287, 11827),
  ([1, 1, 2, 7, 9], 11279, 11927),
  ([1, 1, 2, 8, 8], 21881, 28181),
  ([1, 1, 2, 9, 9], 11299, 12919),
  ([1, 1, 3, 3, 3], 13313, 13331),
  ([1, 1, 3, 3, 5], 11353, 13513)]

set_option maxRecDepth 32768 in
private theorem block11_6_ok : block11_6.all validRow = true := rfl

private def block11_7 : List Row := [
  ([1, 1, 3, 3, 6], 11633, 13163),
  ([1, 1, 3, 3, 8], 11383, 11833),
  ([1, 1, 3, 3, 9], 11393, 11933),
  ([1, 1, 3, 4, 4], 11443, 13441),
  ([1, 1, 3, 4, 5], 13451, 14153),
  ([1, 1, 3, 4, 7], 11437, 11743),
  ([1, 1, 3, 4, 8], 11483, 13841),
  ([1, 1, 3, 5, 6], 15361, 36151)]

set_option maxRecDepth 32768 in
private theorem block11_7_ok : block11_7.all validRow = true := rfl

private def block11_8 : List Row := [
  ([1, 1, 3, 5, 7], 13751, 15137),
  ([1, 1, 3, 5, 9], 11593, 11953),
  ([1, 1, 3, 6, 6], 16361, 16631),
  ([1, 1, 3, 6, 8], 11863, 13681),
  ([1, 1, 3, 6, 9], 11369, 13619),
  ([1, 1, 3, 7, 7], 13177, 17137),
  ([1, 1, 3, 7, 8], 11783, 13187),
  ([1, 1, 3, 8, 9], 11839, 18913)]

set_option maxRecDepth 32768 in
private theorem block11_8_ok : block11_8.all validRow = true := rfl

private def block11_9 : List Row := [
  ([1, 1, 3, 9, 9], 11399, 11939),
  ([1, 1, 4, 4, 4], 441041, 1004441),
  ([1, 1, 4, 4, 6], 14461, 41641),
  ([1, 1, 4, 4, 7], 11447, 14741),
  ([1, 1, 4, 4, 9], 14149, 14419),
  ([1, 1, 4, 5, 5], 14551, 15451),
  ([1, 1, 4, 5, 6], 14561, 15461),
  ([1, 1, 4, 5, 8], 14851, 18451)]

set_option maxRecDepth 32768 in
private theorem block11_9_ok : block11_9.all validRow = true := rfl

private def block11_10 : List Row := [
  ([1, 1, 4, 5, 9], 11549, 14159),
  ([1, 1, 4, 6, 7], 11467, 16417),
  ([1, 1, 4, 6, 8], 16481, 18461),
  ([1, 1, 4, 7, 7], 14177, 14717),
  ([1, 1, 4, 7, 9], 11497, 14197),
  ([1, 1, 4, 8, 8], 18481, 84181),
  ([1, 1, 4, 8, 9], 11489, 14891),
  ([1, 1, 5, 5, 5], 15551, 51551)]

set_option maxRecDepth 32768 in
private theorem block11_10_ok : block11_10.all validRow = true := rfl

private def block11_11 : List Row := [
  ([1, 1, 5, 5, 7], 17551, 51157),
  ([1, 1, 5, 5, 8], 15581, 51581),
  ([1, 1, 5, 6, 6], 15661, 16561),
  ([1, 1, 5, 6, 7], 11657, 15671),
  ([1, 1, 5, 6, 9], 15619, 16519),
  ([1, 1, 5, 7, 8], 11587, 15187),
  ([1, 1, 5, 7, 9], 11579, 11597),
  ([1, 1, 5, 8, 8], 15881, 150881)]

set_option maxRecDepth 32768 in
private theorem block11_11_ok : block11_11.all validRow = true := rfl

private def block11_12 : List Row := [
  ([1, 1, 5, 9, 9], 11959, 15199),
  ([1, 1, 6, 6, 6], 16661, 66161),
  ([1, 1, 6, 6, 8], 18661, 61681),
  ([1, 1, 6, 6, 9], 16619, 16691),
  ([1, 1, 6, 7, 7], 11677, 17167),
  ([1, 1, 6, 7, 8], 11867, 16187),
  ([1, 1, 6, 8, 9], 11689, 16189),
  ([1, 1, 6, 9, 9], 11699, 11969)]

set_option maxRecDepth 32768 in
private theorem block11_12_ok : block11_12.all validRow = true := rfl

private def block11_13 : List Row := [
  ([1, 1, 7, 7, 7], 11777, 77171),
  ([1, 1, 7, 7, 9], 11779, 17791),
  ([1, 1, 7, 8, 8], 11887, 17881),
  ([1, 1, 7, 8, 9], 11789, 11897),
  ([1, 1, 8, 8, 8], 88811, 108881),
  ([1, 1, 8, 9, 9], 18199, 18919),
  ([1, 1, 9, 9, 9], 19919, 19991)]

set_option maxRecDepth 32768 in
private theorem block11_13_ok : block11_13.all validRow = true := rfl

private def block11 : CheckedBlock :=
  ⟨block11_0 ++ block11_1 ++ block11_2 ++ block11_3 ++ block11_4 ++ block11_5 ++ block11_6 ++ block11_7 ++ block11_8 ++ block11_9 ++ block11_10 ++ block11_11 ++ block11_12 ++ block11_13, by simp only [List.all_append, block11_0_ok, block11_1_ok, block11_2_ok, block11_3_ok, block11_4_ok, block11_5_ok, block11_6_ok, block11_7_ok, block11_8_ok, block11_9_ok, block11_10_ok, block11_11_ok, block11_12_ok, block11_13_ok, Bool.and_self]⟩

private def block12_0 : List Row := [
  ([1, 2, 2, 2, 3], 22123, 120223),
  ([1, 2, 2, 2, 4], 42221, 220421),
  ([1, 2, 2, 2, 6], 22621, 202621),
  ([1, 2, 2, 2, 7], 12227, 21227),
  ([1, 2, 2, 2, 9], 22129, 22291),
  ([1, 2, 2, 3, 3], 12323, 21323),
  ([1, 2, 2, 3, 5], 12253, 21523),
  ([1, 2, 2, 3, 6], 12263, 16223)]

set_option maxRecDepth 32768 in
private theorem block12_0_ok : block12_0.all validRow = true := rfl

private def block12_1 : List Row := [
  ([1, 2, 2, 3, 8], 12823, 18223),
  ([1, 2, 2, 3, 9], 12239, 12329),
  ([1, 2, 2, 4, 4], 22441, 24421),
  ([1, 2, 2, 4, 5], 22541, 24251),
  ([1, 2, 2, 4, 7], 21247, 22147),
  ([1, 2, 2, 4, 8], 22481, 24281),
  ([1, 2, 2, 5, 6], 22651, 25261),
  ([1, 2, 2, 5, 7], 12527, 15227)]

set_option maxRecDepth 32768 in
private theorem block12_1_ok : block12_1.all validRow = true := rfl

private def block12_2 : List Row := [
  ([1, 2, 2, 5, 9], 21529, 22159),
  ([1, 2, 2, 6, 6], 26261, 66221),
  ([1, 2, 2, 6, 8], 22861, 26821),
  ([1, 2, 2, 6, 9], 12269, 16229),
  ([1, 2, 2, 7, 7], 12277, 21277),
  ([1, 2, 2, 7, 8], 22817, 22871),
  ([1, 2, 2, 8, 9], 12289, 12829),
  ([1, 2, 2, 9, 9], 21929, 29129)]

set_option maxRecDepth 32768 in
private theorem block12_2_ok : block12_2.all validRow = true := rfl

private def block12_3 : List Row := [
  ([1, 2, 3, 3, 4], 12343, 12433),
  ([1, 2, 3, 3, 5], 13523, 15233),
  ([1, 2, 3, 3, 7], 12373, 13327),
  ([1, 2, 3, 3, 8], 18233, 21383),
  ([1, 2, 3, 4, 4], 14243, 14423),
  ([1, 2, 3, 4, 6], 24631, 26431),
  ([1, 2, 3, 4, 7], 12347, 12437),
  ([1, 2, 3, 4, 9], 13249, 14293)]

set_option maxRecDepth 32768 in
private theorem block12_3_ok : block12_3.all validRow = true := rfl

private def block12_4 : List Row := [
  ([1, 2, 3, 5, 5], 12553, 25153),
  ([1, 2, 3, 5, 6], 12653, 15263),
  ([1, 2, 3, 5, 8], 12583, 12853),
  ([1, 2, 3, 5, 9], 12539, 12953),
  ([1, 2, 3, 6, 7], 12637, 12763),
  ([1, 2, 3, 6, 8], 16823, 21683),
  ([1, 2, 3, 7, 7], 12377, 17327),
  ([1, 2, 3, 7, 9], 12379, 12739)]

set_option maxRecDepth 32768 in
private theorem block12_4_ok : block12_4.all validRow = true := rfl

private def block12_5 : List Row := [
  ([1, 2, 3, 8, 8], 28183, 28813),
  ([1, 2, 3, 8, 9], 12893, 12983),
  ([1, 2, 4, 4, 5], 42451, 54421),
  ([1, 2, 4, 4, 6], 42461, 42641),
  ([1, 2, 4, 4, 8], 24481, 24841),
  ([1, 2, 4, 4, 9], 14249, 24419),
  ([1, 2, 4, 5, 5], 24551, 25541),
  ([1, 2, 4, 5, 7], 12457, 12547)]

set_option maxRecDepth 32768 in
private theorem block12_5_ok : block12_5.all validRow = true := rfl

private def block12_6 : List Row := [
  ([1, 2, 4, 5, 8], 24851, 25841),
  ([1, 2, 4, 6, 6], 26641, 46261),
  ([1, 2, 4, 6, 7], 12647, 14627),
  ([1, 2, 4, 6, 9], 14629, 16249),
  ([1, 2, 4, 7, 8], 12487, 14827),
  ([1, 2, 4, 7, 9], 12479, 12497),
  ([1, 2, 4, 8, 8], 48281, 48821),
  ([1, 2, 4, 9, 9], 14929, 19249)]

set_option maxRecDepth 32768 in
private theorem block12_6_ok : block12_6.all validRow = true := rfl

private def block12_7 : List Row := [
  ([1, 2, 5, 5, 6], 25561, 52561),
  ([1, 2, 5, 5, 7], 15527, 21557),
  ([1, 2, 5, 5, 9], 15259, 21559),
  ([1, 2, 5, 6, 6], 26561, 205661),
  ([1, 2, 5, 6, 8], 52861, 56821),
  ([1, 2, 5, 6, 9], 12569, 12659),
  ([1, 2, 5, 7, 7], 12577, 12757),
  ([1, 2, 5, 7, 8], 15287, 18257)]

set_option maxRecDepth 32768 in
private theorem block12_7_ok : block12_7.all validRow = true := rfl

private def block12_8 : List Row := [
  ([1, 2, 5, 8, 9], 12589, 15289),
  ([1, 2, 5, 9, 9], 12959, 15299),
  ([1, 2, 6, 6, 7], 16267, 61627),
  ([1, 2, 6, 6, 8], 26681, 26861),
  ([1, 2, 6, 7, 7], 17627, 21767),
  ([1, 2, 6, 7, 9], 12697, 12967),
  ([1, 2, 6, 8, 8], 26881, 68281),
  ([1, 2, 6, 8, 9], 12689, 16829)]

set_option maxRecDepth 32768 in
private theorem block12_8_ok : block12_8.all validRow = true := rfl

private def block12_9 : List Row := [
  ([1, 2, 7, 7, 8], 17827, 21787),
  ([1, 2, 7, 7, 9], 17729, 19727),
  ([1, 2, 7, 8, 8], 18287, 28817),
  ([1, 2, 7, 9, 9], 12799, 12979),
  ([1, 2, 8, 8, 9], 12889, 18289),
  ([1, 2, 8, 9, 9], 12899, 19289)]

set_option maxRecDepth 32768 in
private theorem block12_9_ok : block12_9.all validRow = true := rfl

private def block12 : CheckedBlock :=
  ⟨block12_0 ++ block12_1 ++ block12_2 ++ block12_3 ++ block12_4 ++ block12_5 ++ block12_6 ++ block12_7 ++ block12_8 ++ block12_9, by simp only [List.all_append, block12_0_ok, block12_1_ok, block12_2_ok, block12_3_ok, block12_4_ok, block12_5_ok, block12_6_ok, block12_7_ok, block12_8_ok, block12_9_ok, Bool.and_self]⟩

private def block13_0 : List Row := [
  ([1, 3, 3, 3, 3], 31333, 33331),
  ([1, 3, 3, 3, 4], 33413, 34313),
  ([1, 3, 3, 3, 6], 13633, 16333),
  ([1, 3, 3, 3, 7], 13337, 17333),
  ([1, 3, 3, 3, 9], 13339, 13933),
  ([1, 3, 3, 4, 5], 14533, 31543),
  ([1, 3, 3, 4, 6], 13463, 14633),
  ([1, 3, 3, 4, 8], 18433, 34183)]

set_option maxRecDepth 32768 in
private theorem block13_0_ok : block13_0.all validRow = true := rfl

private def block13_1 : List Row := [
  ([1, 3, 3, 4, 9], 19433, 33149),
  ([1, 3, 3, 5, 5], 13553, 35153),
  ([1, 3, 3, 5, 7], 13537, 15373),
  ([1, 3, 3, 5, 8], 15383, 18353),
  ([1, 3, 3, 6, 6], 16363, 16633),
  ([1, 3, 3, 6, 7], 13367, 13763),
  ([1, 3, 3, 6, 9], 13693, 13963),
  ([1, 3, 3, 7, 8], 13873, 17383)]

set_option maxRecDepth 32768 in
private theorem block13_1_ok : block13_1.all validRow = true := rfl

private def block13_2 : List Row := [
  ([1, 3, 3, 7, 9], 13397, 17393),
  ([1, 3, 3, 8, 8], 13883, 31883),
  ([1, 3, 3, 9, 9], 13399, 33199),
  ([1, 3, 4, 4, 4], 41443, 43441),
  ([1, 3, 4, 4, 5], 14543, 15443),
  ([1, 3, 4, 4, 7], 14347, 14437),
  ([1, 3, 4, 4, 8], 14843, 18443),
  ([1, 3, 4, 5, 6], 14563, 14653)]

set_option maxRecDepth 32768 in
private theorem block13_2_ok : block13_2.all validRow = true := rfl

private def block13_3 : List Row := [
  ([1, 3, 4, 5, 7], 13457, 14537),
  ([1, 3, 4, 5, 9], 14593, 15349),
  ([1, 3, 4, 6, 6], 43661, 61463),
  ([1, 3, 4, 6, 8], 14683, 16843),
  ([1, 3, 4, 6, 9], 13469, 13649),
  ([1, 3, 4, 7, 7], 13477, 14737),
  ([1, 3, 4, 7, 8], 13487, 14387),
  ([1, 3, 4, 8, 9], 14389, 14983)]

set_option maxRecDepth 32768 in
private theorem block13_3_ok : block13_3.all validRow = true := rfl

private def block13_4 : List Row := [
  ([1, 3, 4, 9, 9], 13499, 14939),
  ([1, 3, 5, 5, 5], 53551, 55351),
  ([1, 3, 5, 5, 6], 16553, 36551),
  ([1, 3, 5, 5, 8], 15583, 18553),
  ([1, 3, 5, 5, 9], 15359, 19553),
  ([1, 3, 5, 6, 7], 13567, 16573),
  ([1, 3, 5, 6, 8], 15683, 38561),
  ([1, 3, 5, 7, 7], 13577, 13757)]

set_option maxRecDepth 32768 in
private theorem block13_4_ok : block13_4.all validRow = true := rfl

private def block13_5 : List Row := [
  ([1, 3, 5, 7, 9], 13597, 13759),
  ([1, 3, 5, 8, 8], 18583, 38851),
  ([1, 3, 5, 8, 9], 13859, 18539),
  ([1, 3, 6, 6, 6], 66361, 106663),
  ([1, 3, 6, 6, 7], 16673, 16763),
  ([1, 3, 6, 6, 9], 13669, 16369),
  ([1, 3, 6, 7, 8], 13687, 17683),
  ([1, 3, 6, 7, 9], 13679, 13697)]

set_option maxRecDepth 32768 in
private theorem block13_5_ok : block13_5.all validRow = true := rfl

private def block13_6 : List Row := [
  ([1, 3, 6, 8, 8], 16883, 38861),
  ([1, 3, 6, 9, 9], 16993, 19963),
  ([1, 3, 7, 7, 7], 17377, 17737),
  ([1, 3, 7, 7, 8], 13877, 17387),
  ([1, 3, 7, 8, 9], 13789, 13879),
  ([1, 3, 7, 9, 9], 13799, 13997),
  ([1, 3, 8, 8, 8], 81883, 88813),
  ([1, 3, 8, 8, 9], 18839, 38189)]

set_option maxRecDepth 32768 in
private theorem block13_6_ok : block13_6.all validRow = true := rfl

private def block13_7 : List Row := [
  ([1, 3, 9, 9, 9], 13999, 19993)]

set_option maxRecDepth 32768 in
private theorem block13_7_ok : block13_7.all validRow = true := rfl

private def block13 : CheckedBlock :=
  ⟨block13_0 ++ block13_1 ++ block13_2 ++ block13_3 ++ block13_4 ++ block13_5 ++ block13_6 ++ block13_7, by simp only [List.all_append, block13_0_ok, block13_1_ok, block13_2_ok, block13_3_ok, block13_4_ok, block13_5_ok, block13_6_ok, block13_7_ok, Bool.and_self]⟩

private def block14_0 : List Row := [
  ([1, 4, 4, 4, 4], 440441, 444401),
  ([1, 4, 4, 4, 6], 44641, 46441),
  ([1, 4, 4, 4, 7], 14447, 44417),
  ([1, 4, 4, 4, 9], 14449, 44491),
  ([1, 4, 4, 5, 5], 45541, 54541),
  ([1, 4, 4, 5, 6], 44651, 45641),
  ([1, 4, 4, 5, 8], 44851, 45481),
  ([1, 4, 4, 5, 9], 14549, 41549)]

set_option maxRecDepth 32768 in
private theorem block14_0_ok : block14_0.all validRow = true := rfl

private def block14_1 : List Row := [
  ([1, 4, 4, 6, 7], 16447, 41467),
  ([1, 4, 4, 6, 8], 86441, 406481),
  ([1, 4, 4, 7, 7], 14747, 44771),
  ([1, 4, 4, 7, 9], 14479, 14947),
  ([1, 4, 4, 8, 8], 48481, 84481),
  ([1, 4, 4, 8, 9], 14489, 41849),
  ([1, 4, 5, 5, 5], 55541, 550541),
  ([1, 4, 5, 5, 7], 14557, 45751)]

set_option maxRecDepth 32768 in
private theorem block14_1_ok : block14_1.all validRow = true := rfl

private def block14_2 : List Row := [
  ([1, 4, 5, 5, 8], 54581, 54851),
  ([1, 4, 5, 6, 6], 66541, 406561),
  ([1, 4, 5, 6, 7], 14657, 15467),
  ([1, 4, 5, 6, 9], 15649, 41659),
  ([1, 4, 5, 7, 8], 18457, 45817),
  ([1, 4, 5, 7, 9], 14759, 14957),
  ([1, 4, 5, 8, 8], 54881, 58481),
  ([1, 4, 5, 9, 9], 41959, 51949)]

set_option maxRecDepth 32768 in
private theorem block14_2_ok : block14_2.all validRow = true := rfl

private def block14_3 : List Row := [
  ([1, 4, 6, 6, 6], 64661, 406661),
  ([1, 4, 6, 6, 8], 46681, 46861),
  ([1, 4, 6, 6, 9], 14669, 16649),
  ([1, 4, 6, 7, 7], 14767, 16477),
  ([1, 4, 6, 7, 8], 14867, 16487),
  ([1, 4, 6, 8, 9], 14869, 46819),
  ([1, 4, 6, 9, 9], 14699, 14969),
  ([1, 4, 7, 7, 7], 17477, 17747)]

set_option maxRecDepth 32768 in
private theorem block14_3_ok : block14_3.all validRow = true := rfl

private def block14_4 : List Row := [
  ([1, 4, 7, 7, 9], 14779, 14797),
  ([1, 4, 7, 8, 8], 14887, 41887),
  ([1, 4, 7, 8, 9], 14879, 14897),
  ([1, 4, 8, 8, 8], 480881, 808481),
  ([1, 4, 8, 9, 9], 19489, 48991),
  ([1, 4, 9, 9, 9], 19949, 41999)]

set_option maxRecDepth 32768 in
private theorem block14_4_ok : block14_4.all validRow = true := rfl

private def block14 : CheckedBlock :=
  ⟨block14_0 ++ block14_1 ++ block14_2 ++ block14_3 ++ block14_4, by simp only [List.all_append, block14_0_ok, block14_1_ok, block14_2_ok, block14_3_ok, block14_4_ok, Bool.and_self]⟩

private def block15_0 : List Row := [
  ([1, 5, 5, 5, 6], 65551, 506551),
  ([1, 5, 5, 5, 7], 105557, 505157),
  ([1, 5, 5, 5, 9], 15559, 150559),
  ([1, 5, 5, 6, 6], 55661, 65651),
  ([1, 5, 5, 6, 8], 55681, 65581),
  ([1, 5, 5, 6, 9], 15569, 51659),
  ([1, 5, 5, 7, 7], 51577, 55717),
  ([1, 5, 5, 7, 8], 55817, 55871)]

set_option maxRecDepth 32768 in
private theorem block15_0_ok : block15_0.all validRow = true := rfl

private def block15_1 : List Row := [
  ([1, 5, 5, 8, 9], 15859, 51859),
  ([1, 5, 5, 9, 9], 15959, 19559),
  ([1, 5, 6, 6, 7], 15667, 16567),
  ([1, 5, 6, 6, 8], 56681, 58661),
  ([1, 5, 6, 7, 7], 15767, 17657),
  ([1, 5, 6, 7, 9], 15679, 16759),
  ([1, 5, 6, 8, 8], 65881, 68581),
  ([1, 5, 6, 8, 9], 51869, 56891)]

set_option maxRecDepth 32768 in
private theorem block15_1_ok : block15_1.all validRow = true := rfl

private def block15_2 : List Row := [
  ([1, 5, 7, 7, 8], 15787, 15877),
  ([1, 5, 7, 7, 9], 15797, 17579),
  ([1, 5, 7, 8, 8], 15887, 18587),
  ([1, 5, 7, 9, 9], 17599, 17959),
  ([1, 5, 8, 8, 9], 15889, 18859),
  ([1, 5, 8, 9, 9], 18959, 51899)]

set_option maxRecDepth 32768 in
private theorem block15_2_ok : block15_2.all validRow = true := rfl

private def block15 : CheckedBlock :=
  ⟨block15_0 ++ block15_1 ++ block15_2, by simp only [List.all_append, block15_0_ok, block15_1_ok, block15_2_ok, Bool.and_self]⟩

private def block16_0 : List Row := [
  ([1, 6, 6, 6, 6], 660661, 6066061),
  ([1, 6, 6, 6, 7], 61667, 66617),
  ([1, 6, 6, 6, 9], 66169, 69661),
  ([1, 6, 6, 7, 8], 61687, 81667),
  ([1, 6, 6, 7, 9], 17669, 61967),
  ([1, 6, 6, 8, 8], 86861, 88661),
  ([1, 6, 6, 9, 9], 16699, 66919),
  ([1, 6, 7, 7, 7], 76717, 76771)]

set_option maxRecDepth 32768 in
private theorem block16_0_ok : block16_0.all validRow = true := rfl

private def block16_1 : List Row := [
  ([1, 6, 7, 7, 8], 16787, 67187),
  ([1, 6, 7, 8, 9], 16879, 16987),
  ([1, 6, 7, 9, 9], 16979, 19697),
  ([1, 6, 8, 8, 8], 68881, 88681),
  ([1, 6, 8, 8, 9], 16889, 18869),
  ([1, 6, 9, 9, 9], 19699, 69991)]

set_option maxRecDepth 32768 in
private theorem block16_1_ok : block16_1.all validRow = true := rfl

private def block16 : CheckedBlock :=
  ⟨block16_0 ++ block16_1, by simp only [List.all_append, block16_0_ok, block16_1_ok, Bool.and_self]⟩

private def block17_0 : List Row := [
  ([1, 7, 7, 7, 7], 71777, 107777),
  ([1, 7, 7, 7, 9], 17977, 19777),
  ([1, 7, 7, 8, 8], 18787, 71887),
  ([1, 7, 7, 8, 9], 17789, 17987),
  ([1, 7, 8, 8, 8], 87881, 88817),
  ([1, 7, 8, 9, 9], 17989, 18979),
  ([1, 7, 9, 9, 9], 19979, 19997)]

set_option maxRecDepth 32768 in
private theorem block17_0_ok : block17_0.all validRow = true := rfl

private def block17 : CheckedBlock := ⟨block17_0, block17_0_ok⟩

private def block18_0 : List Row := [
  ([1, 8, 8, 8, 9], 88819, 808981),
  ([1, 8, 8, 9, 9], 18899, 19889)]

set_option maxRecDepth 32768 in
private theorem block18_0_ok : block18_0.all validRow = true := rfl

private def block18 : CheckedBlock := ⟨block18_0, block18_0_ok⟩

private def block19_0 : List Row := [
  ([1, 9, 9, 9, 9], 99991, 199909)]

set_option maxRecDepth 32768 in
private theorem block19_0_ok : block19_0.all validRow = true := rfl

private def block19 : CheckedBlock := ⟨block19_0, block19_0_ok⟩

private def block22_0 : List Row := [
  ([2, 2, 2, 2, 3], 222023, 2002223),
  ([2, 2, 2, 2, 9], 22229, 222029),
  ([2, 2, 2, 3, 4], 24223, 42223),
  ([2, 2, 2, 3, 5], 52223, 205223),
  ([2, 2, 2, 3, 7], 22273, 23227),
  ([2, 2, 2, 3, 8], 22283, 82223),
  ([2, 2, 2, 4, 7], 22247, 42227),
  ([2, 2, 2, 4, 9], 24229, 224209)]

set_option maxRecDepth 32768 in
private theorem block22_0_ok : block22_0.all validRow = true := rfl

private def block22_1 : List Row := [
  ([2, 2, 2, 5, 9], 22259, 25229),
  ([2, 2, 2, 6, 7], 26227, 202627),
  ([2, 2, 2, 7, 7], 22277, 22727),
  ([2, 2, 2, 7, 9], 22279, 72229),
  ([2, 2, 2, 8, 9], 28229, 202289),
  ([2, 2, 3, 3, 3], 32233, 32323),
  ([2, 2, 3, 3, 4], 22343, 22433),
  ([2, 2, 3, 3, 6], 23623, 62233)]

set_option maxRecDepth 32768 in
private theorem block22_1_ok : block22_1.all validRow = true := rfl

private def block22_2 : List Row := [
  ([2, 2, 3, 3, 7], 23327, 32237),
  ([2, 2, 3, 3, 9], 23293, 92233),
  ([2, 2, 3, 4, 5], 22453, 22543),
  ([2, 2, 3, 4, 6], 22643, 24623),
  ([2, 2, 3, 4, 8], 22483, 42283),
  ([2, 2, 3, 4, 9], 22349, 22943),
  ([2, 2, 3, 5, 5], 25253, 25523),
  ([2, 2, 3, 5, 7], 22573, 25237)]

set_option maxRecDepth 32768 in
private theorem block22_2_ok : block22_2.all validRow = true := rfl

private def block22_3 : List Row := [
  ([2, 2, 3, 5, 8], 22853, 85223),
  ([2, 2, 3, 6, 6], 26263, 206263),
  ([2, 2, 3, 6, 7], 22367, 22637),
  ([2, 2, 3, 6, 9], 22369, 22639),
  ([2, 2, 3, 7, 8], 22783, 23827),
  ([2, 2, 3, 7, 9], 22397, 22739),
  ([2, 2, 3, 8, 8], 28283, 88223),
  ([2, 2, 3, 9, 9], 22993, 23929)]

set_option maxRecDepth 32768 in
private theorem block22_3_ok : block22_3.all validRow = true := rfl

private def block22_4 : List Row := [
  ([2, 2, 4, 4, 7], 22447, 24247),
  ([2, 2, 4, 5, 7], 24527, 25247),
  ([2, 2, 4, 5, 9], 22549, 52249),
  ([2, 2, 4, 6, 9], 22469, 26249),
  ([2, 2, 4, 7, 7], 27427, 42727),
  ([2, 2, 4, 7, 8], 240287, 242807),
  ([2, 2, 4, 8, 9], 28429, 42829),
  ([2, 2, 4, 9, 9], 29429, 42299)]

set_option maxRecDepth 32768 in
private theorem block22_4_ok : block22_4.all validRow = true := rfl

private def block22_5 : List Row := [
  ([2, 2, 5, 5, 9], 52259, 52529),
  ([2, 2, 5, 6, 7], 22567, 52267),
  ([2, 2, 5, 7, 7], 27527, 52727),
  ([2, 2, 5, 7, 9], 27259, 27529),
  ([2, 2, 5, 8, 9], 22859, 52289),
  ([2, 2, 6, 6, 7], 26267, 26627),
  ([2, 2, 6, 6, 9], 22669, 226609),
  ([2, 2, 6, 7, 8], 28627, 62827)]

set_option maxRecDepth 32768 in
private theorem block22_5_ok : block22_5.all validRow = true := rfl

private def block22_6 : List Row := [
  ([2, 2, 6, 7, 9], 22679, 22697),
  ([2, 2, 6, 9, 9], 22699, 29269),
  ([2, 2, 7, 7, 7], 22777, 27277),
  ([2, 2, 7, 7, 8], 22787, 22877),
  ([2, 2, 7, 8, 9], 28279, 28297),
  ([2, 2, 7, 9, 9], 27299, 29297),
  ([2, 2, 8, 8, 9], 28289, 202889),
  ([2, 2, 9, 9, 9], 202999, 209299)]

set_option maxRecDepth 32768 in
private theorem block22_6_ok : block22_6.all validRow = true := rfl

private def block22 : CheckedBlock :=
  ⟨block22_0 ++ block22_1 ++ block22_2 ++ block22_3 ++ block22_4 ++ block22_5 ++ block22_6, by simp only [List.all_append, block22_0_ok, block22_1_ok, block22_2_ok, block22_3_ok, block22_4_ok, block22_5_ok, block22_6_ok, Bool.and_self]⟩

private def block23_0 : List Row := [
  ([2, 3, 3, 3, 3], 23333, 303323),
  ([2, 3, 3, 3, 5], 32353, 32533),
  ([2, 3, 3, 3, 6], 23633, 32363),
  ([2, 3, 3, 3, 8], 23833, 32833),
  ([2, 3, 3, 3, 9], 23339, 29333),
  ([2, 3, 3, 4, 4], 32443, 42433),
  ([2, 3, 3, 4, 5], 24533, 25343),
  ([2, 3, 3, 4, 7], 23473, 23743)]

set_option maxRecDepth 32768 in
private theorem block23_0_ok : block23_0.all validRow = true := rfl

private def block23_1 : List Row := [
  ([2, 3, 3, 4, 8], 28433, 32843),
  ([2, 3, 3, 5, 6], 23563, 25633),
  ([2, 3, 3, 5, 7], 23357, 23537),
  ([2, 3, 3, 5, 9], 23539, 23593),
  ([2, 3, 3, 6, 6], 23663, 26633),
  ([2, 3, 3, 6, 8], 26833, 62383),
  ([2, 3, 3, 6, 9], 23369, 26339),
  ([2, 3, 3, 7, 7], 23773, 27337)]

set_option maxRecDepth 32768 in
private theorem block23_1_ok : block23_1.all validRow = true := rfl

private def block23_2 : List Row := [
  ([2, 3, 3, 7, 8], 23873, 32783),
  ([2, 3, 3, 8, 9], 23893, 28393),
  ([2, 3, 3, 9, 9], 23399, 23993),
  ([2, 3, 4, 4, 4], 24443, 42443),
  ([2, 3, 4, 4, 6], 42463, 42643),
  ([2, 3, 4, 4, 7], 23447, 24473),
  ([2, 3, 4, 4, 9], 24439, 24943),
  ([2, 3, 4, 5, 5], 25453, 45523)]

set_option maxRecDepth 32768 in
private theorem block23_2_ok : block23_2.all validRow = true := rfl

private def block23_3 : List Row := [
  ([2, 3, 4, 5, 6], 25463, 25643),
  ([2, 3, 4, 5, 8], 42853, 45823),
  ([2, 3, 4, 5, 9], 23459, 23549),
  ([2, 3, 4, 6, 7], 24763, 26347),
  ([2, 3, 4, 6, 8], 24683, 28463),
  ([2, 3, 4, 7, 7], 23747, 27437),
  ([2, 3, 4, 7, 9], 23497, 24379),
  ([2, 3, 4, 8, 8], 28843, 48823)]

set_option maxRecDepth 32768 in
private theorem block23_3_ok : block23_3.all validRow = true := rfl

private def block23_4 : List Row := [
  ([2, 3, 4, 8, 9], 28349, 28439),
  ([2, 3, 5, 5, 5], 52553, 205553),
  ([2, 3, 5, 5, 7], 23557, 25357),
  ([2, 3, 5, 5, 8], 25583, 52583),
  ([2, 3, 5, 6, 6], 56263, 62563),
  ([2, 3, 5, 6, 7], 23567, 25367),
  ([2, 3, 5, 6, 9], 25639, 25693),
  ([2, 3, 5, 7, 8], 23857, 25873)]

set_option maxRecDepth 32768 in
private theorem block23_4_ok : block23_4.all validRow = true := rfl

private def block23_5 : List Row := [
  ([2, 3, 5, 7, 9], 23957, 25793),
  ([2, 3, 5, 8, 8], 52883, 88523),
  ([2, 3, 5, 9, 9], 23599, 25939),
  ([2, 3, 6, 6, 6], 266603, 620663),
  ([2, 3, 6, 6, 8], 26683, 26863),
  ([2, 3, 6, 6, 9], 23669, 26693),
  ([2, 3, 6, 7, 7], 23677, 23767),
  ([2, 3, 6, 7, 8], 23687, 26387)]

set_option maxRecDepth 32768 in
private theorem block23_5_ok : block23_5.all validRow = true := rfl

private def block23_6 : List Row := [
  ([2, 3, 6, 8, 9], 23689, 23869),
  ([2, 3, 6, 9, 9], 26399, 26993),
  ([2, 3, 7, 7, 7], 27737, 27773),
  ([2, 3, 7, 7, 9], 23977, 27397),
  ([2, 3, 7, 8, 8], 23887, 27883),
  ([2, 3, 7, 8, 9], 23789, 23879),
  ([2, 3, 8, 8, 8], 82883, 280883),
  ([2, 3, 8, 9, 9], 23899, 29389)]

set_option maxRecDepth 32768 in
private theorem block23_6_ok : block23_6.all validRow = true := rfl

private def block23_7 : List Row := [
  ([2, 3, 9, 9, 9], 29399, 32999)]

set_option maxRecDepth 32768 in
private theorem block23_7_ok : block23_7.all validRow = true := rfl

private def block23 : CheckedBlock :=
  ⟨block23_0 ++ block23_1 ++ block23_2 ++ block23_3 ++ block23_4 ++ block23_5 ++ block23_6 ++ block23_7, by simp only [List.all_append, block23_0_ok, block23_1_ok, block23_2_ok, block23_3_ok, block23_4_ok, block23_5_ok, block23_6_ok, block23_7_ok, Bool.and_self]⟩

private def block24_0 : List Row := [
  ([2, 4, 4, 4, 9], 44249, 404249),
  ([2, 4, 4, 5, 7], 24547, 25447),
  ([2, 4, 4, 6, 7], 42467, 44267),
  ([2, 4, 4, 6, 9], 24469, 26449),
  ([2, 4, 4, 7, 8], 24847, 28447),
  ([2, 4, 4, 7, 9], 24749, 27449),
  ([2, 4, 4, 9, 9], 24499, 42499),
  ([2, 4, 5, 5, 7], 25457, 42557)]

set_option maxRecDepth 32768 in
private theorem block24_0_ok : block24_0.all validRow = true := rfl

private def block24_1 : List Row := [
  ([2, 4, 5, 5, 9], 45259, 55249),
  ([2, 4, 5, 6, 9], 24659, 25469),
  ([2, 4, 5, 7, 7], 25747, 27457),
  ([2, 4, 5, 7, 8], 25847, 28547),
  ([2, 4, 5, 8, 9], 24859, 25849),
  ([2, 4, 5, 9, 9], 49529, 92459),
  ([2, 4, 6, 6, 7], 26647, 42667),
  ([2, 4, 6, 7, 7], 24677, 24767)]

set_option maxRecDepth 32768 in
private theorem block24_1_ok : block24_1.all validRow = true := rfl

private def block24_2 : List Row := [
  ([2, 4, 6, 7, 9], 24697, 24967),
  ([2, 4, 6, 8, 9], 26489, 26849),
  ([2, 4, 7, 7, 8], 24877, 27487),
  ([2, 4, 7, 7, 9], 24977, 27479),
  ([2, 4, 7, 8, 8], 82487, 82847),
  ([2, 4, 7, 9, 9], 24799, 24979),
  ([2, 4, 8, 8, 9], 24889, 208489),
  ([2, 4, 8, 9, 9], 24989, 28499)]

set_option maxRecDepth 32768 in
private theorem block24_2_ok : block24_2.all validRow = true := rfl

private def block24 : CheckedBlock :=
  ⟨block24_0 ++ block24_1 ++ block24_2, by simp only [List.all_append, block24_0_ok, block24_1_ok, block24_2_ok, Bool.and_self]⟩

private def block25_0 : List Row := [
  ([2, 5, 5, 5, 9], 55259, 55529),
  ([2, 5, 5, 6, 7], 25657, 26557),
  ([2, 5, 5, 7, 7], 25577, 52757),
  ([2, 5, 5, 7, 9], 25579, 25759),
  ([2, 5, 5, 8, 9], 25589, 28559),
  ([2, 5, 6, 6, 7], 25667, 52667),
  ([2, 5, 6, 6, 9], 56269, 56629),
  ([2, 5, 6, 7, 8], 25867, 28657)]

set_option maxRecDepth 32768 in
private theorem block25_0_ok : block25_0.all validRow = true := rfl

private def block25_1 : List Row := [
  ([2, 5, 6, 7, 9], 25679, 26597),
  ([2, 5, 6, 9, 9], 25969, 26959),
  ([2, 5, 7, 7, 7], 57727, 72577),
  ([2, 5, 7, 7, 8], 57287, 58727),
  ([2, 5, 7, 8, 9], 28579, 28597),
  ([2, 5, 7, 9, 9], 25799, 25997),
  ([2, 5, 8, 8, 9], 25889, 28859),
  ([2, 5, 9, 9, 9], 25999, 29599)]

set_option maxRecDepth 32768 in
private theorem block25_1_ok : block25_1.all validRow = true := rfl

private def block25 : CheckedBlock :=
  ⟨block25_0 ++ block25_1, by simp only [List.all_append, block25_0_ok, block25_1_ok, Bool.and_self]⟩

private def block26_0 : List Row := [
  ([2, 6, 6, 6, 9], 26669, 66629),
  ([2, 6, 6, 7, 7], 260677, 270667),
  ([2, 6, 6, 7, 8], 26687, 62687),
  ([2, 6, 6, 8, 9], 28669, 62869),
  ([2, 6, 6, 9, 9], 26699, 29669),
  ([2, 6, 7, 7, 7], 26777, 27767),
  ([2, 6, 7, 7, 9], 27697, 27967),
  ([2, 6, 7, 8, 8], 28687, 28867)]

set_option maxRecDepth 32768 in
private theorem block26_0_ok : block26_0.all validRow = true := rfl

private def block26_1 : List Row := [
  ([2, 6, 7, 8, 9], 26879, 26987),
  ([2, 6, 8, 9, 9], 62989, 69829),
  ([2, 6, 9, 9, 9], 69929, 92699)]

set_option maxRecDepth 32768 in
private theorem block26_1_ok : block26_1.all validRow = true := rfl

private def block26 : CheckedBlock :=
  ⟨block26_0 ++ block26_1, by simp only [List.all_append, block26_0_ok, block26_1_ok, Bool.and_self]⟩

private def block27_0 : List Row := [
  ([2, 7, 7, 7, 8], 78277, 87277),
  ([2, 7, 7, 7, 9], 27779, 72797),
  ([2, 7, 7, 8, 8], 82787, 208787),
  ([2, 7, 7, 9, 9], 27799, 27997),
  ([2, 7, 8, 8, 9], 28789, 28879),
  ([2, 7, 8, 9, 9], 28979, 29789)]

set_option maxRecDepth 32768 in
private theorem block27_0_ok : block27_0.all validRow = true := rfl

private def block27 : CheckedBlock := ⟨block27_0, block27_0_ok⟩

private def block28_0 : List Row := [
  ([2, 8, 8, 8, 9], 82889, 88289),
  ([2, 8, 9, 9, 9], 29989, 92899)]

set_option maxRecDepth 32768 in
private theorem block28_0_ok : block28_0.all validRow = true := rfl

private def block28 : CheckedBlock := ⟨block28_0, block28_0_ok⟩

private def block29_0 : List Row := [
  ([2, 9, 9, 9, 9], 99929, 290999)]

set_option maxRecDepth 32768 in
private theorem block29_0_ok : block29_0.all validRow = true := rfl

private def block29 : CheckedBlock := ⟨block29_0, block29_0_ok⟩

private def block33_0 : List Row := [
  ([3, 3, 3, 3, 4], 33343, 330433),
  ([3, 3, 3, 3, 5], 33353, 33533),
  ([3, 3, 3, 3, 7], 303337, 3003337),
  ([3, 3, 3, 3, 8], 38333, 308333),
  ([3, 3, 3, 4, 4], 304433, 334043),
  ([3, 3, 3, 4, 6], 36343, 36433),
  ([3, 3, 3, 4, 7], 33347, 34337),
  ([3, 3, 3, 4, 9], 33349, 33493)]

set_option maxRecDepth 32768 in
private theorem block33_0_ok : block33_0.all validRow = true := rfl

private def block33_1 : List Row := [
  ([3, 3, 3, 5, 5], 35353, 35533),
  ([3, 3, 3, 5, 6], 33563, 35363),
  ([3, 3, 3, 5, 8], 85333, 330853),
  ([3, 3, 3, 5, 9], 33359, 35339),
  ([3, 3, 3, 6, 7], 33637, 36373),
  ([3, 3, 3, 6, 8], 33863, 36383),
  ([3, 3, 3, 7, 7], 33377, 33773),
  ([3, 3, 3, 7, 9], 33739, 33937)]

set_option maxRecDepth 32768 in
private theorem block33_1_ok : block33_1.all validRow = true := rfl

private def block33_2 : List Row := [
  ([3, 3, 3, 8, 8], 38833, 83383),
  ([3, 3, 3, 8, 9], 33893, 38393),
  ([3, 3, 4, 4, 5], 34543, 43543),
  ([3, 3, 4, 4, 6], 44633, 63443),
  ([3, 3, 4, 4, 8], 34483, 34843),
  ([3, 3, 4, 4, 9], 34439, 39443),
  ([3, 3, 4, 5, 5], 35543, 45533),
  ([3, 3, 4, 5, 7], 33457, 33547)]

set_option maxRecDepth 32768 in
private theorem block33_2_ok : block33_2.all validRow = true := rfl

private def block33_3 : List Row := [
  ([3, 3, 4, 5, 8], 34583, 38453),
  ([3, 3, 4, 6, 6], 36643, 46633),
  ([3, 3, 4, 6, 7], 33647, 34367),
  ([3, 3, 4, 6, 9], 33469, 34369),
  ([3, 3, 4, 7, 8], 33487, 37483),
  ([3, 3, 4, 7, 9], 33479, 33749),
  ([3, 3, 4, 8, 8], 34883, 48383),
  ([3, 3, 4, 9, 9], 34939, 39439)]

set_option maxRecDepth 32768 in
private theorem block33_3_ok : block33_3.all validRow = true := rfl

private def block33_4 : List Row := [
  ([3, 3, 5, 5, 6], 53653, 55633),
  ([3, 3, 5, 5, 7], 35537, 35573),
  ([3, 3, 5, 5, 9], 35593, 53359),
  ([3, 3, 5, 6, 6], 36563, 36653),
  ([3, 3, 5, 6, 8], 35863, 36583),
  ([3, 3, 5, 6, 9], 33569, 35963),
  ([3, 3, 5, 7, 7], 33577, 33757),
  ([3, 3, 5, 7, 8], 33587, 33857)]

set_option maxRecDepth 32768 in
private theorem block33_4_ok : block33_4.all validRow = true := rfl

private def block33_5 : List Row := [
  ([3, 3, 5, 8, 9], 33589, 35839),
  ([3, 3, 5, 9, 9], 33599, 35993),
  ([3, 3, 6, 6, 7], 36637, 37663),
  ([3, 3, 6, 6, 8], 36683, 63863),
  ([3, 3, 6, 7, 7], 33767, 63377),
  ([3, 3, 6, 7, 9], 33679, 33769),
  ([3, 3, 6, 8, 8], 306883, 368083),
  ([3, 3, 6, 8, 9], 36389, 38639)]

set_option maxRecDepth 32768 in
private theorem block33_5_ok : block33_5.all validRow = true := rfl

private def block33_6 : List Row := [
  ([3, 3, 7, 7, 8], 37783, 38377),
  ([3, 3, 7, 7, 9], 33797, 37379),
  ([3, 3, 7, 8, 8], 38783, 38873),
  ([3, 3, 7, 9, 9], 33997, 37993),
  ([3, 3, 8, 8, 9], 33889, 38839),
  ([3, 3, 8, 9, 9], 38993, 39839)]

set_option maxRecDepth 32768 in
private theorem block33_6_ok : block33_6.all validRow = true := rfl

private def block33 : CheckedBlock :=
  ⟨block33_0 ++ block33_1 ++ block33_2 ++ block33_3 ++ block33_4 ++ block33_5 ++ block33_6, by simp only [List.all_append, block33_0_ok, block33_1_ok, block33_2_ok, block33_3_ok, block33_4_ok, block33_5_ok, block33_6_ok, Bool.and_self]⟩

private def block34_0 : List Row := [
  ([3, 4, 4, 4, 4], 440443, 444043),
  ([3, 4, 4, 4, 5], 44453, 44543),
  ([3, 4, 4, 4, 7], 340447, 434407),
  ([3, 4, 4, 4, 8], 44483, 44843),
  ([3, 4, 4, 5, 6], 44563, 56443),
  ([3, 4, 4, 5, 7], 34457, 35447),
  ([3, 4, 4, 5, 9], 34549, 35449),
  ([3, 4, 4, 6, 6], 46643, 446603)]

set_option maxRecDepth 32768 in
private theorem block34_0_ok : block34_0.all validRow = true := rfl

private def block34_1 : List Row := [
  ([3, 4, 4, 6, 8], 44683, 48463),
  ([3, 4, 4, 6, 9], 34469, 34649),
  ([3, 4, 4, 7, 7], 34747, 37447),
  ([3, 4, 4, 7, 8], 34487, 34847),
  ([3, 4, 4, 8, 9], 34849, 38449),
  ([3, 4, 4, 9, 9], 34499, 34949),
  ([3, 4, 5, 5, 5], 45553, 405553),
  ([3, 4, 5, 5, 6], 54563, 56453)]

set_option maxRecDepth 32768 in
private theorem block34_1_ok : block34_1.all validRow = true := rfl

private def block34_2 : List Row := [
  ([3, 4, 5, 5, 8], 45853, 54583),
  ([3, 4, 5, 5, 9], 45953, 53549),
  ([3, 4, 5, 6, 7], 36457, 45673),
  ([3, 4, 5, 6, 8], 45863, 46853),
  ([3, 4, 5, 7, 7], 34757, 35747),
  ([3, 4, 5, 7, 9], 34759, 37549),
  ([3, 4, 5, 8, 8], 85843, 450883),
  ([3, 4, 5, 8, 9], 34589, 38459)]

set_option maxRecDepth 32768 in
private theorem block34_2_ok : block34_2.all validRow = true := rfl

private def block34_3 : List Row := [
  ([3, 4, 6, 6, 6], 46663, 64663),
  ([3, 4, 6, 6, 7], 34667, 36467),
  ([3, 4, 6, 6, 9], 36469, 43669),
  ([3, 4, 6, 7, 8], 34687, 36847),
  ([3, 4, 6, 7, 9], 34679, 36479),
  ([3, 4, 6, 8, 8], 68483, 86843),
  ([3, 4, 6, 9, 9], 43969, 46399),
  ([3, 4, 7, 7, 7], 37747, 43777)]

set_option maxRecDepth 32768 in
private theorem block34_3_ok : block34_3.all validRow = true := rfl

private def block34_4 : List Row := [
  ([3, 4, 7, 7, 8], 34877, 37847),
  ([3, 4, 7, 8, 9], 34897, 37489),
  ([3, 4, 7, 9, 9], 39749, 43997),
  ([3, 4, 8, 8, 8], 48883, 88843),
  ([3, 4, 8, 8, 9], 43889, 84389),
  ([3, 4, 9, 9, 9], 39499, 49939)]

set_option maxRecDepth 32768 in
private theorem block34_4_ok : block34_4.all validRow = true := rfl

private def block34 : CheckedBlock :=
  ⟨block34_0 ++ block34_1 ++ block34_2 ++ block34_3 ++ block34_4, by simp only [List.all_append, block34_0_ok, block34_1_ok, block34_2_ok, block34_3_ok, block34_4_ok, Bool.and_self]⟩

private def block35_0 : List Row := [
  ([3, 5, 5, 5, 5], 550553, 555053),
  ([3, 5, 5, 5, 7], 75553, 355057),
  ([3, 5, 5, 5, 8], 555083, 558053),
  ([3, 5, 5, 6, 6], 55663, 65563),
  ([3, 5, 5, 6, 7], 53657, 55673),
  ([3, 5, 5, 6, 9], 35569, 36559),
  ([3, 5, 5, 7, 8], 38557, 53857),
  ([3, 5, 5, 7, 9], 35597, 35759)]

set_option maxRecDepth 32768 in
private theorem block35_0_ok : block35_0.all validRow = true := rfl

private def block35_1 : List Row := [
  ([3, 5, 5, 8, 8], 85853, 508583),
  ([3, 5, 5, 9, 9], 53959, 55399),
  ([3, 5, 6, 6, 6], 56663, 66653),
  ([3, 5, 6, 6, 8], 66853, 506683),
  ([3, 5, 6, 6, 9], 56369, 56963),
  ([3, 5, 6, 7, 7], 35677, 37567),
  ([3, 5, 6, 7, 8], 36587, 36857),
  ([3, 5, 6, 8, 9], 35869, 38569)]

set_option maxRecDepth 32768 in
private theorem block35_1_ok : block35_1.all validRow = true := rfl

private def block35_2 : List Row := [
  ([3, 5, 6, 9, 9], 35969, 36599),
  ([3, 5, 7, 7, 7], 53777, 57737),
  ([3, 5, 7, 7, 9], 35797, 35977),
  ([3, 5, 7, 8, 8], 53887, 75883),
  ([3, 5, 7, 8, 9], 35879, 35897),
  ([3, 5, 8, 8, 8], 88853, 588083),
  ([3, 5, 8, 9, 9], 35899, 38959),
  ([3, 5, 9, 9, 9], 35999, 59399)]

set_option maxRecDepth 32768 in
private theorem block35_2_ok : block35_2.all validRow = true := rfl

private def block35 : CheckedBlock :=
  ⟨block35_0 ++ block35_1 ++ block35_2, by simp only [List.all_append, block35_0_ok, block35_1_ok, block35_2_ok, Bool.and_self]⟩

private def block36_0 : List Row := [
  ([3, 6, 6, 6, 7], 63667, 66763),
  ([3, 6, 6, 6, 8], 66683, 66863),
  ([3, 6, 6, 7, 7], 36677, 36767),
  ([3, 6, 6, 7, 9], 36697, 39667),
  ([3, 6, 6, 8, 8], 66883, 68683),
  ([3, 6, 6, 8, 9], 38669, 63689),
  ([3, 6, 7, 7, 8], 36787, 36877),
  ([3, 6, 7, 7, 9], 36779, 37967)]

set_option maxRecDepth 32768 in
private theorem block36_0_ok : block36_0.all validRow = true := rfl

private def block36_1 : List Row := [
  ([3, 6, 7, 8, 8], 36887, 38867),
  ([3, 6, 7, 9, 9], 36979, 36997),
  ([3, 6, 8, 8, 9], 68389, 83689),
  ([3, 6, 8, 9, 9], 36899, 38699)]

set_option maxRecDepth 32768 in
private theorem block36_1_ok : block36_1.all validRow = true := rfl

private def block36 : CheckedBlock :=
  ⟨block36_0 ++ block36_1, by simp only [List.all_append, block36_0_ok, block36_1_ok, Bool.and_self]⟩

private def block37_0 : List Row := [
  ([3, 7, 7, 7, 7], 77377, 77773),
  ([3, 7, 7, 7, 8], 73877, 77783),
  ([3, 7, 7, 8, 9], 37879, 37897),
  ([3, 7, 7, 9, 9], 37799, 37997),
  ([3, 7, 8, 8, 8], 88873, 308887),
  ([3, 7, 8, 8, 9], 37889, 39887),
  ([3, 7, 9, 9, 9], 39799, 39979)]

set_option maxRecDepth 32768 in
private theorem block37_0_ok : block37_0.all validRow = true := rfl

private def block37 : CheckedBlock := ⟨block37_0, block37_0_ok⟩

private def block38_0 : List Row := [
  ([3, 8, 8, 8, 8], 88883, 880883),
  ([3, 8, 8, 9, 9], 88993, 89839),
  ([3, 8, 9, 9, 9], 39989, 89399)]

set_option maxRecDepth 32768 in
private theorem block38_0_ok : block38_0.all validRow = true := rfl

private def block38 : CheckedBlock := ⟨block38_0, block38_0_ok⟩

private def block44_0 : List Row := [
  ([4, 4, 4, 4, 7], 444047, 4044407),
  ([4, 4, 4, 4, 9], 44449, 404449),
  ([4, 4, 4, 5, 9], 44549, 54449),
  ([4, 4, 4, 6, 7], 44647, 46447),
  ([4, 4, 4, 7, 7], 470447, 704447),
  ([4, 4, 4, 7, 9], 44497, 74449),
  ([4, 4, 4, 8, 9], 48449, 84449),
  ([4, 4, 5, 5, 7], 54547, 404557)]

set_option maxRecDepth 32768 in
private theorem block44_0_ok : block44_0.all validRow = true := rfl

private def block44_1 : List Row := [
  ([4, 4, 5, 6, 7], 44657, 46457),
  ([4, 4, 5, 6, 9], 46549, 54469),
  ([4, 4, 5, 7, 8], 44587, 84457),
  ([4, 4, 5, 7, 9], 44579, 45497),
  ([4, 4, 5, 9, 9], 44959, 45949),
  ([4, 4, 6, 6, 9], 46649, 66449),
  ([4, 4, 6, 7, 7], 46477, 46747),
  ([4, 4, 6, 7, 8], 44687, 44867)]

set_option maxRecDepth 32768 in
private theorem block44_1_ok : block44_1.all validRow = true := rfl

private def block44_2 : List Row := [
  ([4, 4, 6, 8, 9], 46489, 48649),
  ([4, 4, 6, 9, 9], 44699, 46499),
  ([4, 4, 7, 7, 7], 44777, 74747),
  ([4, 4, 7, 7, 9], 44797, 47497),
  ([4, 4, 7, 8, 8], 44887, 48487),
  ([4, 4, 7, 8, 9], 44789, 44879),
  ([4, 4, 8, 9, 9], 84499, 89449),
  ([4, 4, 9, 9, 9], 49499, 94949)]

set_option maxRecDepth 32768 in
private theorem block44_2_ok : block44_2.all validRow = true := rfl

private def block44 : CheckedBlock :=
  ⟨block44_0 ++ block44_1 ++ block44_2, by simp only [List.all_append, block44_0_ok, block44_1_ok, block44_2_ok, Bool.and_self]⟩

private def block45_0 : List Row := [
  ([4, 5, 5, 5, 7], 45557, 55457),
  ([4, 5, 5, 5, 9], 54559, 505459),
  ([4, 5, 5, 6, 9], 45569, 45659),
  ([4, 5, 5, 7, 7], 45757, 54577),
  ([4, 5, 5, 7, 8], 45587, 55487),
  ([4, 5, 5, 8, 9], 45589, 55849),
  ([4, 5, 5, 9, 9], 45599, 45959),
  ([4, 5, 6, 6, 7], 45667, 46567)]

set_option maxRecDepth 32768 in
private theorem block45_0_ok : block45_0.all validRow = true := rfl

private def block45_1 : List Row := [
  ([4, 5, 6, 7, 7], 45677, 45767),
  ([4, 5, 6, 7, 9], 45697, 46957),
  ([4, 5, 6, 8, 9], 45869, 46589),
  ([4, 5, 7, 7, 8], 47857, 48757),
  ([4, 5, 7, 7, 9], 45779, 49757),
  ([4, 5, 7, 8, 8], 45887, 48857),
  ([4, 5, 7, 9, 9], 45979, 47599),
  ([4, 5, 8, 8, 9], 48589, 48859)]

set_option maxRecDepth 32768 in
private theorem block45_1_ok : block45_1.all validRow = true := rfl

private def block45_2 : List Row := [
  ([4, 5, 8, 9, 9], 45989, 89459)]

set_option maxRecDepth 32768 in
private theorem block45_2_ok : block45_2.all validRow = true := rfl

private def block45 : CheckedBlock :=
  ⟨block45_0 ++ block45_1 ++ block45_2, by simp only [List.all_append, block45_0_ok, block45_1_ok, block45_2_ok, Bool.and_self]⟩

private def block46_0 : List Row := [
  ([4, 6, 6, 6, 7], 64667, 66467),
  ([4, 6, 6, 6, 9], 466069, 606649),
  ([4, 6, 6, 7, 8], 46687, 46867),
  ([4, 6, 6, 7, 9], 46679, 46769),
  ([4, 6, 6, 9, 9], 49669, 64969),
  ([4, 6, 7, 7, 7], 67477, 77647),
  ([4, 6, 7, 7, 8], 46877, 48677),
  ([4, 6, 7, 8, 9], 47869, 48679)]

set_option maxRecDepth 32768 in
private theorem block46_0_ok : block46_0.all validRow = true := rfl

private def block46_1 : List Row := [
  ([4, 6, 7, 9, 9], 46997, 47699),
  ([4, 6, 8, 8, 9], 46889, 48869),
  ([4, 6, 9, 9, 9], 69499, 99469)]

set_option maxRecDepth 32768 in
private theorem block46_1_ok : block46_1.all validRow = true := rfl

private def block46 : CheckedBlock :=
  ⟨block46_0 ++ block46_1, by simp only [List.all_append, block46_0_ok, block46_1_ok, Bool.and_self]⟩

private def block47_0 : List Row := [
  ([4, 7, 7, 7, 7], 47777, 77477),
  ([4, 7, 7, 7, 9], 47779, 47797),
  ([4, 7, 7, 8, 8], 48787, 74887),
  ([4, 7, 7, 8, 9], 48779, 49787),
  ([4, 7, 8, 8, 8], 848087, 848807),
  ([4, 7, 8, 9, 9], 48799, 49789),
  ([4, 7, 9, 9, 9], 97499, 99497)]

set_option maxRecDepth 32768 in
private theorem block47_0_ok : block47_0.all validRow = true := rfl

private def block47 : CheckedBlock := ⟨block47_0, block47_0_ok⟩

private def block48_0 : List Row := [
  ([4, 8, 8, 8, 9], 48889, 804889),
  ([4, 8, 8, 9, 9], 48989, 88499)]

set_option maxRecDepth 32768 in
private theorem block48_0_ok : block48_0.all validRow = true := rfl

private def block48 : CheckedBlock := ⟨block48_0, block48_0_ok⟩

private def block49_0 : List Row := [
  ([4, 9, 9, 9, 9], 49999, 94999)]

set_option maxRecDepth 32768 in
private theorem block49_0_ok : block49_0.all validRow = true := rfl

private def block49 : CheckedBlock := ⟨block49_0, block49_0_ok⟩

private def block55_0 : List Row := [
  ([5, 5, 5, 5, 9], 505559, 5050559),
  ([5, 5, 5, 6, 7], 65557, 505657),
  ([5, 5, 5, 7, 7], 57557, 75557),
  ([5, 5, 5, 7, 9], 55579, 57559),
  ([5, 5, 5, 8, 9], 55589, 508559),
  ([5, 5, 6, 6, 7], 55667, 65657),
  ([5, 5, 6, 6, 9], 56569, 56659),
  ([5, 5, 6, 7, 8], 56857, 58567)]

set_option maxRecDepth 32768 in
private theorem block55_0_ok : block55_0.all validRow = true := rfl

private def block55_1 : List Row := [
  ([5, 5, 6, 7, 9], 55697, 55967),
  ([5, 5, 6, 9, 9], 56599, 59659),
  ([5, 5, 7, 7, 7], 75577, 77557),
  ([5, 5, 7, 7, 8], 55787, 57587),
  ([5, 5, 7, 8, 9], 55897, 55987),
  ([5, 5, 7, 9, 9], 55799, 55997),
  ([5, 5, 8, 8, 9], 55889, 580859),
  ([5, 5, 9, 9, 9], 95959, 99559)]

set_option maxRecDepth 32768 in
private theorem block55_1_ok : block55_1.all validRow = true := rfl

private def block55 : CheckedBlock :=
  ⟨block55_0 ++ block55_1, by simp only [List.all_append, block55_0_ok, block55_1_ok, Bool.and_self]⟩

private def block56_0 : List Row := [
  ([5, 6, 6, 6, 9], 66569, 560669),
  ([5, 6, 6, 7, 7], 56767, 57667),
  ([5, 6, 6, 7, 8], 56687, 65687),
  ([5, 6, 6, 8, 9], 68659, 85669),
  ([5, 6, 6, 9, 9], 59669, 65699),
  ([5, 6, 7, 7, 7], 65777, 67577),
  ([5, 6, 7, 7, 9], 56779, 57679),
  ([5, 6, 7, 8, 8], 58687, 86587)]

set_option maxRecDepth 32768 in
private theorem block56_0_ok : block56_0.all validRow = true := rfl

private def block56_1 : List Row := [
  ([5, 6, 7, 8, 9], 56897, 57689),
  ([5, 6, 8, 9, 9], 56989, 58699),
  ([5, 6, 9, 9, 9], 56999, 59699)]

set_option maxRecDepth 32768 in
private theorem block56_1_ok : block56_1.all validRow = true := rfl

private def block56 : CheckedBlock :=
  ⟨block56_0 ++ block56_1, by simp only [List.all_append, block56_0_ok, block56_1_ok, Bool.and_self]⟩

private def block57_0 : List Row := [
  ([5, 7, 7, 7, 8], 57787, 75787),
  ([5, 7, 7, 7, 9], 57977, 75797),
  ([5, 7, 7, 8, 8], 58787, 78857),
  ([5, 7, 7, 9, 9], 59779, 59797),
  ([5, 7, 8, 8, 9], 58789, 58897),
  ([5, 7, 8, 9, 9], 57899, 58979)]

set_option maxRecDepth 32768 in
private theorem block57_0_ok : block57_0.all validRow = true := rfl

private def block57 : CheckedBlock := ⟨block57_0, block57_0_ok⟩

private def block58_0 : List Row := [
  ([5, 8, 8, 8, 9], 58889, 85889),
  ([5, 8, 9, 9, 9], 85999, 89599)]

set_option maxRecDepth 32768 in
private theorem block58_0_ok : block58_0.all validRow = true := rfl

private def block58 : CheckedBlock := ⟨block58_0, block58_0_ok⟩

private def block59_0 : List Row := [
  ([5, 9, 9, 9, 9], 59999, 905999)]

set_option maxRecDepth 32768 in
private theorem block59_0_ok : block59_0.all validRow = true := rfl

private def block59 : CheckedBlock := ⟨block59_0, block59_0_ok⟩

private def block66_0 : List Row := [
  ([6, 6, 6, 6, 7], 666067, 666607),
  ([6, 6, 6, 7, 7], 76667, 607667),
  ([6, 6, 6, 7, 9], 66697, 96667),
  ([6, 6, 6, 8, 9], 68669, 608669),
  ([6, 6, 7, 7, 8], 66877, 67867),
  ([6, 6, 7, 7, 9], 66797, 66977),
  ([6, 6, 7, 8, 8], 68687, 88667),
  ([6, 6, 7, 9, 9], 67699, 69697)]

set_option maxRecDepth 32768 in
private theorem block66_0_ok : block66_0.all validRow = true := rfl

private def block66_1 : List Row := [
  ([6, 6, 8, 8, 9], 66889, 86689),
  ([6, 6, 8, 9, 9], 68699, 86969)]

set_option maxRecDepth 32768 in
private theorem block66_1_ok : block66_1.all validRow = true := rfl

private def block66 : CheckedBlock :=
  ⟨block66_0 ++ block66_1, by simp only [List.all_append, block66_0_ok, block66_1_ok, Bool.and_self]⟩

private def block67_0 : List Row := [
  ([6, 7, 7, 7, 7], 67777, 76777),
  ([6, 7, 7, 7, 8], 68777, 77687),
  ([6, 7, 7, 8, 9], 67789, 67987),
  ([6, 7, 7, 9, 9], 67979, 69779),
  ([6, 7, 8, 8, 8], 88867, 608887),
  ([6, 7, 8, 8, 9], 68879, 68897),
  ([6, 7, 9, 9, 9], 69997, 79699)]

set_option maxRecDepth 32768 in
private theorem block67_0_ok : block67_0.all validRow = true := rfl

private def block67 : CheckedBlock := ⟨block67_0, block67_0_ok⟩

private def block68_0 : List Row := [
  ([6, 8, 8, 9, 9], 68899, 88969),
  ([6, 8, 9, 9, 9], 69899, 96989)]

set_option maxRecDepth 32768 in
private theorem block68_0_ok : block68_0.all validRow = true := rfl

private def block68 : CheckedBlock := ⟨block68_0, block68_0_ok⟩

private def block77_0 : List Row := [
  ([7, 7, 7, 7, 9], 77797, 77977),
  ([7, 7, 7, 8, 8], 78787, 78877),
  ([7, 7, 7, 8, 9], 78779, 78797),
  ([7, 7, 8, 8, 8], 78887, 87887),
  ([7, 7, 8, 9, 9], 77899, 78979),
  ([7, 7, 9, 9, 9], 77999, 79979)]

set_option maxRecDepth 32768 in
private theorem block77_0_ok : block77_0.all validRow = true := rfl

private def block77 : CheckedBlock := ⟨block77_0, block77_0_ok⟩

private def block78_0 : List Row := [
  ([7, 8, 8, 8, 9], 78889, 88789),
  ([7, 8, 8, 9, 9], 78989, 79889)]

set_option maxRecDepth 32768 in
private theorem block78_0_ok : block78_0.all validRow = true := rfl

private def block78 : CheckedBlock := ⟨block78_0, block78_0_ok⟩

private def block79_0 : List Row := [
  ([7, 9, 9, 9, 9], 79999, 907999)]

set_option maxRecDepth 32768 in
private theorem block79_0_ok : block79_0.all validRow = true := rfl

private def block79 : CheckedBlock := ⟨block79_0, block79_0_ok⟩

private def block88_0 : List Row := [
  ([8, 8, 8, 8, 9], 888809, 8088809),
  ([8, 8, 9, 9, 9], 89899, 89989)]

set_option maxRecDepth 32768 in
private theorem block88_0_ok : block88_0.all validRow = true := rfl

private def block88 : CheckedBlock := ⟨block88_0, block88_0_ok⟩

private def block89_0 : List Row := [
  ([8, 9, 9, 9, 9], 98999, 99989)]

set_option maxRecDepth 32768 in
private theorem block89_0_ok : block89_0.all validRow = true := rfl

private def block89 : CheckedBlock := ⟨block89_0, block89_0_ok⟩
private def table : Array CheckedBlock := #[
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock,
  emptyBlock, block11, block12, block13, block14, block15, block16, block17, block18, block19,
  emptyBlock, emptyBlock, block22, block23, block24, block25, block26, block27, block28, block29,
  emptyBlock, emptyBlock, emptyBlock, block33, block34, block35, block36, block37, block38, emptyBlock,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, block44, block45, block46, block47, block48, block49,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, block55, block56, block57, block58, block59,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, block66, block67, block68, emptyBlock,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, block77, block78, block79,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, block88, block89,
  emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock, emptyBlock]
private def lookup (a b : Fin 10) : CheckedBlock :=
  table[a.val * 10 + b.val]'(by
    change a.val * 10 + b.val < 100
    have ha := a.isLt
    have hb := b.isLt
    omega)

private def keyIn (r : List Row) (l : List ℕ) : Bool :=
  r.any (fun row => row.1 == l)

private def coveredTail (a b : Fin 10) (c : ℕ) : Bool :=
  if c < b.val then true else
  (List.range 10).all fun d =>
    if d < c then true else
    (List.range 10).all fun e =>
      if e < d then true else
      let l := [a.val, b.val, c, d, e]
      !allowed l || keyIn (lookup a b).rows l

private def covers (a b : Fin 10) : Bool :=
  if a.val = 0 ∨ b.val < a.val then true else
    (List.range 10).all (coveredTail a b)


private theorem tail11_1 : coveredTail 1 1 1 = true := rfl
private theorem tail11_2 : coveredTail 1 1 2 = true := rfl
private theorem tail11_3 : coveredTail 1 1 3 = true := rfl
private theorem tail11_4 : coveredTail 1 1 4 = true := rfl
private theorem tail11_5 : coveredTail 1 1 5 = true := rfl
private theorem tail11_6 : coveredTail 1 1 6 = true := rfl
private theorem tail11_7 : coveredTail 1 1 7 = true := rfl
private theorem tail11_8 : coveredTail 1 1 8 = true := rfl
private theorem tail11_9 : coveredTail 1 1 9 = true := rfl
private theorem covers11 : covers 1 1 = true := by
  unfold covers
  rw [if_neg (by decide)]
  apply List.all_eq_true.mpr
  intro c hc
  have hcBound : c < 10 := List.mem_range.mp hc
  interval_cases c
  · rfl
  · exact tail11_1
  · exact tail11_2
  · exact tail11_3
  · exact tail11_4
  · exact tail11_5
  · exact tail11_6
  · exact tail11_7
  · exact tail11_8
  · exact tail11_9
private theorem tail12_2 : coveredTail 1 2 2 = true := rfl
private theorem tail12_3 : coveredTail 1 2 3 = true := rfl
private theorem tail12_4 : coveredTail 1 2 4 = true := rfl
private theorem tail12_5 : coveredTail 1 2 5 = true := rfl
private theorem tail12_6 : coveredTail 1 2 6 = true := rfl
private theorem tail12_7 : coveredTail 1 2 7 = true := rfl
private theorem tail12_8 : coveredTail 1 2 8 = true := rfl
private theorem tail12_9 : coveredTail 1 2 9 = true := rfl
private theorem covers12 : covers 1 2 = true := by
  unfold covers
  rw [if_neg (by decide)]
  apply List.all_eq_true.mpr
  intro c hc
  have hcBound : c < 10 := List.mem_range.mp hc
  interval_cases c
  · rfl
  · rfl
  · exact tail12_2
  · exact tail12_3
  · exact tail12_4
  · exact tail12_5
  · exact tail12_6
  · exact tail12_7
  · exact tail12_8
  · exact tail12_9
private theorem covers13 : covers 1 3 = true := rfl
private theorem covers14 : covers 1 4 = true := rfl
private theorem covers15 : covers 1 5 = true := rfl
private theorem covers16 : covers 1 6 = true := rfl
private theorem covers17 : covers 1 7 = true := rfl
private theorem covers18 : covers 1 8 = true := rfl
private theorem covers19 : covers 1 9 = true := rfl
private theorem covers22 : covers 2 2 = true := rfl
private theorem covers23 : covers 2 3 = true := rfl
private theorem covers24 : covers 2 4 = true := rfl
private theorem covers25 : covers 2 5 = true := rfl
private theorem covers26 : covers 2 6 = true := rfl
private theorem covers27 : covers 2 7 = true := rfl
private theorem covers28 : covers 2 8 = true := rfl
private theorem covers29 : covers 2 9 = true := rfl
private theorem covers33 : covers 3 3 = true := rfl
private theorem covers34 : covers 3 4 = true := rfl
private theorem covers35 : covers 3 5 = true := rfl
private theorem covers36 : covers 3 6 = true := rfl
private theorem covers37 : covers 3 7 = true := rfl
private theorem covers38 : covers 3 8 = true := rfl
private theorem covers39 : covers 3 9 = true := rfl
private theorem covers44 : covers 4 4 = true := rfl
private theorem covers45 : covers 4 5 = true := rfl
private theorem covers46 : covers 4 6 = true := rfl
private theorem covers47 : covers 4 7 = true := rfl
private theorem covers48 : covers 4 8 = true := rfl
private theorem covers49 : covers 4 9 = true := rfl
private theorem covers55 : covers 5 5 = true := rfl
private theorem covers56 : covers 5 6 = true := rfl
private theorem covers57 : covers 5 7 = true := rfl
private theorem covers58 : covers 5 8 = true := rfl
private theorem covers59 : covers 5 9 = true := rfl
private theorem covers66 : covers 6 6 = true := rfl
private theorem covers67 : covers 6 7 = true := rfl
private theorem covers68 : covers 6 8 = true := rfl
private theorem covers69 : covers 6 9 = true := rfl
private theorem covers77 : covers 7 7 = true := rfl
private theorem covers78 : covers 7 8 = true := rfl
private theorem covers79 : covers 7 9 = true := rfl
private theorem covers88 : covers 8 8 = true := rfl
private theorem covers89 : covers 8 9 = true := rfl
private theorem covers99 : covers 9 9 = true := rfl
private theorem rowCovers0 (b : Fin 10) : covers 0 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
private theorem rowCovers1 (b : Fin 10) : covers 1 b = true := by
  fin_cases b
  · rfl
  · exact covers11
  · exact covers12
  · exact covers13
  · exact covers14
  · exact covers15
  · exact covers16
  · exact covers17
  · exact covers18
  · exact covers19
private theorem rowCovers2 (b : Fin 10) : covers 2 b = true := by
  fin_cases b
  · rfl
  · rfl
  · exact covers22
  · exact covers23
  · exact covers24
  · exact covers25
  · exact covers26
  · exact covers27
  · exact covers28
  · exact covers29
private theorem rowCovers3 (b : Fin 10) : covers 3 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · exact covers33
  · exact covers34
  · exact covers35
  · exact covers36
  · exact covers37
  · exact covers38
  · exact covers39
private theorem rowCovers4 (b : Fin 10) : covers 4 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers44
  · exact covers45
  · exact covers46
  · exact covers47
  · exact covers48
  · exact covers49
private theorem rowCovers5 (b : Fin 10) : covers 5 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers55
  · exact covers56
  · exact covers57
  · exact covers58
  · exact covers59
private theorem rowCovers6 (b : Fin 10) : covers 6 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers66
  · exact covers67
  · exact covers68
  · exact covers69
private theorem rowCovers7 (b : Fin 10) : covers 7 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers77
  · exact covers78
  · exact covers79
private theorem rowCovers8 (b : Fin 10) : covers 8 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers88
  · exact covers89
private theorem rowCovers9 (b : Fin 10) : covers 9 b = true := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact covers99
private theorem covers_all (a b : Fin 10) : covers a b = true := by
  fin_cases a
  · exact rowCovers0 b
  · exact rowCovers1 b
  · exact rowCovers2 b
  · exact rowCovers3 b
  · exact rowCovers4 b
  · exact rowCovers5 b
  · exact rowCovers6 b
  · exact rowCovers7 b
  · exact rowCovers8 b
  · exact rowCovers9 b
private theorem sum_filter_nonzero (l : List ℕ) :
    (l.filter (fun d => d ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      simpa using ih
    · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]

private theorem seven_dvd_ofDigits (l : List ℕ) (h : ∀ d ∈ l, 7 ∣ d) :
    7 ∣ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons]
    exact dvd_add (h a (by simp))
      (dvd_mul_of_dvd_right (ih (fun d hd => h d (by simp [hd]))) _)

private theorem digits_allowed {p : ℕ} (hp : p.Prime)
    (hlen : 3 ≤ (nonzeroDigits p).length) :
    allowed (sorted (nonzeroDigits p)) = true := by
  let l := nonzeroDigits p
  have hperm : (sorted l).Perm l := List.perm_insertionSort _ _
  have hlarge : 10 < p := by
    by_contra! h
    have hd := (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) p).mpr (by omega)
    have hf := List.length_filter_le (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)
    change 3 ≤ (List.filter (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)).length at hlen
    omega
  have no_small_divisor (d : ℕ) (a : 1 < d) (b : d ≤ 10) : ¬ d ∣ p := by
    rw [hp.dvd_iff_eq (by omega)]
    omega
  have hsum : l.sum % 3 ≠ 0 := by
    intro hz
    apply no_small_divisor 3 (by decide) (by decide)
    apply (Nat.three_dvd_iff p).mpr
    rw [← sum_filter_nonzero (Nat.digits 10 p)]
    exact Nat.dvd_of_mod_eq_zero hz
  have h2 : p % 10 % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)]
    exact fun h => no_small_divisor 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have h5 : p % 10 % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
    exact fun h => no_small_divisor 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have hs : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  have hm : p % 10 ∈ l := by
    unfold l nonzeroDigits
    rw [Nat.digits_eq_cons_digits_div (by decide) hp.ne_zero]
    have hpos : p % 10 ≠ 0 := by omega
    simp [hpos]
  have hnot : sorted l ≠ [7, 7, 7, 7, 7] := by
    intro he
    apply no_small_divisor 7 (by decide) (by decide)
    rw [← Nat.ofDigits_digits 10 p]
    apply seven_dvd_ofDigits
    intro d hd
    by_cases hz : d = 0
    · simp [hz]
    · have hd' : d ∈ l := List.mem_filter.mpr ⟨hd, by simpa using hz⟩
      have hg := hperm.mem_iff.mpr hd'
      simp [he] at hg
      simp [hg]
  change allowed (sorted l) = true
  have hu : unitDigit (p % 10) = true := by
    rcases hs with h|h|h|h <;> simp [unitDigit, h]
  simp only [allowed, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  rw [hperm.sum_eq]
  exact ⟨⟨hsum, ⟨p % 10, hperm.mem_iff.mpr hm, hu⟩⟩, hnot⟩



private theorem row_exists (a b c d e : Fin 10) (ha : 0 < a.val)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hl : allowed [a.val,b.val,c.val,d.val,e.val] = true) :
    ∃ r ∈ (lookup a b).rows, r.1 = [a.val,b.val,c.val,d.val,e.val] := by
  have h := covers_all a b
  have hab' : ¬ b.val < a.val := Nat.not_lt.mpr hab
  simp only [covers, Nat.ne_of_gt ha, hab', or_self, if_false] at h
  have hc := List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
  simp only [coveredTail, if_neg (Nat.not_lt.mpr hbc)] at hc
  have hd := List.all_eq_true.mp hc d.val (List.mem_range.mpr d.isLt)
  simp only [if_neg (Nat.not_lt.mpr hcd)] at hd
  have he := List.all_eq_true.mp hd e.val (List.mem_range.mpr e.isLt)
  simp only [if_neg (Nat.not_lt.mpr hde), hl, Bool.not_true, Bool.false_or, keyIn,
    List.any_eq_true, beq_iff_eq] at he
  exact he

theorem companion {p : ℕ} (hp : p.Prime) (hp_len : (nonzeroDigits p).length = 5) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ sameNonzeroDigits p q := by
  let l := sorted (nonzeroDigits p)
  have hperm : l.Perm (nonzeroDigits p) := List.perm_insertionSort _ _
  have hsort : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hok : allowed l = true := digits_allowed hp (by omega)
  have hlen : l.length = 5 := hperm.length_eq.trans hp_len
  have hmem (d : ℕ) (hd : d ∈ l) : 0 < d ∧ d < 10 := by
    obtain ⟨hd', hnz⟩ := List.mem_filter.mp (hperm.mem_iff.mp hd)
    refine ⟨?_, Nat.digits_lt_base (by decide) hd'⟩
    simpa [Nat.pos_iff_ne_zero] using hnz
  have hshape : ∃ a b c d e, l = [a,b,c,d,e] := by
    cases h : l with
    | nil => simp [h] at hlen
    | cons a tail =>
      have ht : tail.length = 4 := by simpa [h] using hlen
      obtain ⟨b,c,d,e,he⟩ := List.length_eq_four.mp ht
      exact ⟨a,b,c,d,e, by simp [he]⟩
  obtain ⟨a,b,c,d,e,hl⟩ := hshape
  have ba := hmem a (by simp [hl])
  have bb := hmem b (by simp [hl])
  have bc := hmem c (by simp [hl])
  have bd := hmem d (by simp [hl])
  have be := hmem e (by simp [hl])
  have hsort' := hsort
  rw [hl] at hsort' hok
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hsort'
  have hab : a ≤ b := by tauto
  have hbc : b ≤ c := by tauto
  have hcd : c ≤ d := by tauto
  have hde : d ≤ e := by tauto
  obtain ⟨r,hr,he⟩ := row_exists ⟨a,ba.2⟩ ⟨b,bb.2⟩ ⟨c,bc.2⟩ ⟨d,bd.2⟩ ⟨e,be.2⟩
    ba.1 hab hbc hcd hde hok
  have hgood := List.all_eq_true.mp (lookup ⟨a,ba.2⟩ ⟨b,bb.2⟩).ok r hr
  obtain ⟨sig,u,v⟩ := r
  simp only [validRow, decide_eq_true_eq] at hgood
  obtain ⟨hu,hv,hdiff,hu₀,hv₀⟩ := hgood
  have eqSig : sig = l := he.trans hl.symm
  have cert_perm (q : ℕ) (eq : sorted (nonzeroDigits q) = sig) : sameNonzeroDigits p q := by
    have hs : (sorted (nonzeroDigits q)).Perm (nonzeroDigits q) := List.perm_insertionSort _ _
    rw [eq, eqSig] at hs
    exact hperm.symm.trans hs
  by_cases e₁ : u = p
  · exact ⟨v, fastPrime_sound hv, fun x => hdiff (e₁.trans x.symm), cert_perm _ hv₀⟩
  · exact ⟨u, fastPrime_sound hu, e₁, cert_perm _ hu₀⟩



end A052999Five


open OMA.S_oeis_a052999

theorem OMA.solution : OMA.R_oeis_a052999_R1_H3_R1.H1 := by
  intro n _hn hlen
  exact A052999Five.companion (Nat.prime_nth_prime _) hlen
