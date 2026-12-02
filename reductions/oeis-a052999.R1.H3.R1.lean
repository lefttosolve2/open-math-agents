import OMAReductions.R_oeis_a052999_R1

/-!
# Prime digit companions and the density of the remaining exceptions

Every prime with exactly three or exactly four nonzero decimal digits has a
different prime with the same nonzero digit multiset, with no bound on the
size of the input prime or on its zero digits. The digit sum, the last digit
and the excluded all-sevens case constrain the sorted digit list to 88
three-digit keys or 280 four-digit keys. Two prime representatives for each
key let us choose one other than the input prime.

Conjecture: Sean A. Irvine, OEIS A052999 (2021).
Formal statement: @cjchaffin.
The parent reduction by @hafidh561 verifies the short index prefix and
separates the two digit-count tails. This reduction also bounds the relative
density of exceptions and restricts the search to least prime representatives.
The earlier sparse two-digit work at
oeis-a052999.R1.H2 does not address the present digit counts.
-/

namespace A052999Digits

open OMA.S_oeis_a052999 (nonzeroDigits sameNonzeroDigits)

private def sorted (l : List ℕ) : List ℕ :=
  l.insertionSort (· ≤ ·)

private def unitDigit (a : ℕ) : Bool :=
  a == 1 || a == 3 || a == 7 || a == 9

private def allowed (l : List ℕ) : Bool :=
  (l.sum % 3 != 0) && l.any unitDigit && (l != [7, 7, 7, 7])

private abbrev Row := List ℕ × ℕ × ℕ

/- A table row contains the digit multiset and two different prime witnesses.
   Blocks share the first two sorted digits for bounded-size kernel checks. -/
private def block11 : List Row := [
      ([1, 1, 2], 211, 1021),
      ([1, 1, 3], 113, 131),
      ([1, 1, 5], 151, 1051),
      ([1, 1, 6], 1061, 1601),
      ([1, 1, 8], 181, 811),
      ([1, 1, 9], 191, 911),
      ([1, 1, 1, 1], 10111, 1011001),
      ([1, 1, 1, 2], 2111, 10211),
      ([1, 1, 1, 4], 4111, 10141),
      ([1, 1, 1, 5], 1151, 1511),
      ([1, 1, 1, 7], 1117, 1171),
      ([1, 1, 1, 8], 1181, 1811),
      ([1, 1, 2, 3], 1123, 1213),
      ([1, 1, 2, 4], 2141, 2411),
      ([1, 1, 2, 6], 1621, 2161),
      ([1, 1, 2, 7], 1217, 1721),
      ([1, 1, 2, 9], 1129, 1291),
      ([1, 1, 3, 3], 10133, 10313),
      ([1, 1, 3, 5], 1153, 1531),
      ([1, 1, 3, 6], 1163, 1361),
      ([1, 1, 3, 8], 1381, 1831),
      ([1, 1, 3, 9], 1193, 1319),
      ([1, 1, 4, 4], 14401, 44101),
      ([1, 1, 4, 5], 1451, 14051),
      ([1, 1, 4, 7], 1471, 1741),
      ([1, 1, 4, 8], 1481, 14081),
      ([1, 1, 5, 6], 6151, 10651),
      ([1, 1, 5, 7], 1571, 5171),
      ([1, 1, 5, 9], 1951, 5119),
      ([1, 1, 6, 6], 16061, 60161),
      ([1, 1, 6, 8], 1861, 8161),
      ([1, 1, 6, 9], 1619, 6911),
      ([1, 1, 7, 7], 10177, 10771),
      ([1, 1, 7, 8], 1187, 1871),
      ([1, 1, 8, 9], 8191, 9181),
      ([1, 1, 9, 9], 11909, 90191)]

private def block12 : List Row := [
      ([1, 2, 2], 20021, 20201),
      ([1, 2, 4], 241, 421),
      ([1, 2, 5], 251, 521),
      ([1, 2, 7], 127, 271),
      ([1, 2, 8], 281, 821),
      ([1, 2, 2, 2], 2221, 202021),
      ([1, 2, 2, 3], 1223, 2213),
      ([1, 2, 2, 5], 2251, 2521),
      ([1, 2, 2, 6], 2621, 6221),
      ([1, 2, 2, 8], 2281, 8221),
      ([1, 2, 2, 9], 1229, 2129),
      ([1, 2, 3, 4], 1423, 2143),
      ([1, 2, 3, 5], 1523, 2153),
      ([1, 2, 3, 7], 1237, 1327),
      ([1, 2, 3, 8], 1283, 1823),
      ([1, 2, 4, 4], 2441, 4241),
      ([1, 2, 4, 6], 4261, 4621),
      ([1, 2, 4, 7], 1427, 2417),
      ([1, 2, 4, 9], 1249, 1429),
      ([1, 2, 5, 5], 2551, 5521),
      ([1, 2, 5, 6], 5261, 6521),
      ([1, 2, 5, 8], 2851, 5281),
      ([1, 2, 5, 9], 1259, 2591),
      ([1, 2, 6, 7], 1627, 2617),
      ([1, 2, 6, 8], 2861, 20681),
      ([1, 2, 7, 7], 1277, 7127),
      ([1, 2, 7, 9], 1279, 1297),
      ([1, 2, 8, 8], 8821, 28081),
      ([1, 2, 8, 9], 1289, 2819)]

private def block13 : List Row := [
      ([1, 3, 3], 313, 331),
      ([1, 3, 4], 431, 3041),
      ([1, 3, 6], 163, 613),
      ([1, 3, 7], 137, 173),
      ([1, 3, 9], 139, 193),
      ([1, 3, 3, 3], 3313, 3331),
      ([1, 3, 3, 4], 1433, 3413),
      ([1, 3, 3, 6], 3163, 3361),
      ([1, 3, 3, 7], 1373, 1733),
      ([1, 3, 3, 9], 1933, 3319),
      ([1, 3, 4, 5], 1453, 1543),
      ([1, 3, 4, 6], 3461, 6143),
      ([1, 3, 4, 8], 1483, 4813),
      ([1, 3, 4, 9], 1439, 1493),
      ([1, 3, 5, 5], 1553, 5153),
      ([1, 3, 5, 7], 1753, 3517),
      ([1, 3, 5, 8], 1583, 3581),
      ([1, 3, 6, 6], 1663, 6163),
      ([1, 3, 6, 7], 1367, 1637),
      ([1, 3, 6, 9], 1693, 3169),
      ([1, 3, 7, 8], 1783, 1873),
      ([1, 3, 7, 9], 1973, 3719),
      ([1, 3, 8, 8], 3881, 8831),
      ([1, 3, 9, 9], 1399, 1993)]

private def block14 : List Row := [
      ([1, 4, 5], 541, 4051),
      ([1, 4, 6], 461, 641),
      ([1, 4, 8], 4801, 40801),
      ([1, 4, 9], 149, 419),
      ([1, 4, 4, 4], 4441, 44041),
      ([1, 4, 4, 5], 4451, 5441),
      ([1, 4, 4, 7], 1447, 14407),
      ([1, 4, 4, 8], 4481, 40841),
      ([1, 4, 5, 6], 4561, 4651),
      ([1, 4, 5, 7], 4157, 4517),
      ([1, 4, 5, 9], 1459, 1549),
      ([1, 4, 6, 6], 46061, 46601),
      ([1, 4, 6, 8], 4861, 6481),
      ([1, 4, 6, 9], 4691, 6491),
      ([1, 4, 7, 7], 1747, 4177),
      ([1, 4, 7, 8], 1487, 1847),
      ([1, 4, 8, 9], 1489, 8419),
      ([1, 4, 9, 9], 1499, 1949)]

private def block15 : List Row := [
      ([1, 5, 5], 5051, 5501),
      ([1, 5, 7], 157, 571),
      ([1, 5, 8], 5081, 5801),
      ([1, 5, 5, 5], 50551, 55051),
      ([1, 5, 5, 6], 5651, 6551),
      ([1, 5, 5, 8], 5581, 5851),
      ([1, 5, 5, 9], 1559, 5519),
      ([1, 5, 6, 7], 1567, 1657),
      ([1, 5, 6, 8], 5861, 6581),
      ([1, 5, 7, 7], 5717, 7517),
      ([1, 5, 7, 9], 1579, 1597),
      ([1, 5, 8, 8], 5881, 8581),
      ([1, 5, 8, 9], 5189, 5981)]

private def block16 : List Row := [
      ([1, 6, 6], 661, 60601),
      ([1, 6, 7], 167, 617),
      ([1, 6, 9], 619, 691),
      ([1, 6, 6, 6], 6661, 60661),
      ([1, 6, 6, 7], 1667, 6761),
      ([1, 6, 6, 9], 1669, 6619),
      ([1, 6, 7, 8], 1867, 6781),
      ([1, 6, 7, 9], 1697, 6197),
      ([1, 6, 8, 8], 8681, 8861),
      ([1, 6, 9, 9], 1699, 6199)]

private def block17 : List Row := [
      ([1, 7, 8], 1087, 8017),
      ([1, 7, 9], 179, 197),
      ([1, 7, 7, 7], 1777, 7177),
      ([1, 7, 7, 8], 1787, 1877),
      ([1, 7, 8, 9], 1789, 1879),
      ([1, 7, 9, 9], 1979, 1997)]

private def block18 : List Row := [
      ([1, 8, 8], 881, 8081),
      ([1, 8, 8, 8], 88801, 808081),
      ([1, 8, 8, 9], 1889, 8819)]

private def block19 : List Row := [
      ([1, 9, 9], 199, 919),
      ([1, 9, 9, 9], 1999, 9199)]

private def block22 : List Row := [
      ([2, 2, 3], 223, 2203),
      ([2, 2, 7], 227, 2027),
      ([2, 2, 9], 229, 2029),
      ([2, 2, 2, 7], 22027, 200227),
      ([2, 2, 3, 3], 20233, 20323),
      ([2, 2, 3, 4], 2243, 2423),
      ([2, 2, 3, 6], 22063, 26203),
      ([2, 2, 3, 7], 2237, 2273),
      ([2, 2, 3, 9], 2239, 2293),
      ([2, 2, 4, 9], 4229, 20249),
      ([2, 2, 5, 7], 5227, 50227),
      ([2, 2, 6, 7], 2267, 20627),
      ([2, 2, 6, 9], 2269, 6229),
      ([2, 2, 7, 8], 2287, 20287),
      ([2, 2, 7, 9], 2297, 2729),
      ([2, 2, 9, 9], 20929, 29209)]

private def block23 : List Row := [
      ([2, 3, 3], 233, 3023),
      ([2, 3, 5], 523, 2053),
      ([2, 3, 6], 263, 2063),
      ([2, 3, 8], 283, 823),
      ([2, 3, 9], 239, 293),
      ([2, 3, 3, 3], 2333, 3323),
      ([2, 3, 3, 5], 3253, 5233),
      ([2, 3, 3, 6], 2633, 3623),
      ([2, 3, 3, 8], 2383, 2833),
      ([2, 3, 3, 9], 2339, 2393),
      ([2, 3, 4, 4], 4243, 4423),
      ([2, 3, 4, 5], 2543, 4253),
      ([2, 3, 4, 7], 2347, 2437),
      ([2, 3, 4, 8], 2843, 4283),
      ([2, 3, 5, 6], 5623, 20563),
      ([2, 3, 5, 7], 2357, 2753),
      ([2, 3, 5, 9], 2539, 2593),
      ([2, 3, 6, 6], 2663, 6263),
      ([2, 3, 6, 8], 2683, 6823),
      ([2, 3, 6, 9], 2693, 2963),
      ([2, 3, 7, 7], 2377, 3727),
      ([2, 3, 7, 8], 2837, 7283),
      ([2, 3, 8, 9], 2389, 8293),
      ([2, 3, 9, 9], 2399, 2939)]

private def block24 : List Row := [
      ([2, 4, 7], 4027, 20047),
      ([2, 4, 4, 7], 2447, 24407),
      ([2, 4, 4, 9], 24049, 40429),
      ([2, 4, 5, 9], 2459, 2549),
      ([2, 4, 6, 7], 2467, 2647),
      ([2, 4, 7, 7], 2477, 7247),
      ([2, 4, 7, 9], 2749, 4297),
      ([2, 4, 8, 9], 4289, 8429)]

private def block25 : List Row := [
      ([2, 5, 7], 257, 20507),
      ([2, 5, 9], 5209, 20509),
      ([2, 5, 5, 7], 2557, 5527),
      ([2, 5, 6, 7], 2657, 6257),
      ([2, 5, 6, 9], 2659, 6529),
      ([2, 5, 7, 8], 2857, 5827),
      ([2, 5, 7, 9], 2579, 2957),
      ([2, 5, 9, 9], 20599, 20959)]

private def block26 : List Row := [
      ([2, 6, 9], 269, 2069),
      ([2, 6, 6, 9], 6269, 66029),
      ([2, 6, 7, 7], 2677, 2767),
      ([2, 6, 7, 8], 2687, 6287),
      ([2, 6, 8, 9], 2689, 6829),
      ([2, 6, 9, 9], 2699, 2969)]

private def block27 : List Row := [
      ([2, 7, 7], 277, 727),
      ([2, 7, 8], 827, 2087),
      ([2, 7, 7, 7], 2777, 7727),
      ([2, 7, 7, 9], 2797, 7297),
      ([2, 7, 8, 8], 2887, 8287),
      ([2, 7, 8, 9], 2789, 2879)]

private def block28 : List Row := [
      ([2, 8, 9], 829, 2089),
      ([2, 8, 9, 9], 8929, 9829)]

private def block29 : List Row := [
      ([2, 9, 9], 929, 2099),
      ([2, 9, 9, 9], 2999, 9929)]

private def block33 : List Row := [
      ([3, 3, 4], 433, 30403),
      ([3, 3, 5], 353, 5303),
      ([3, 3, 7], 337, 373),
      ([3, 3, 8], 383, 3083),
      ([3, 3, 3, 4], 3343, 3433),
      ([3, 3, 3, 5], 3533, 5333),
      ([3, 3, 3, 7], 3373, 3733),
      ([3, 3, 3, 8], 3833, 33083),
      ([3, 3, 4, 4], 34403, 40343),
      ([3, 3, 4, 6], 3463, 3643),
      ([3, 3, 4, 7], 3347, 4337),
      ([3, 3, 4, 9], 3943, 4339),
      ([3, 3, 5, 5], 30553, 35053),
      ([3, 3, 5, 6], 6353, 35603),
      ([3, 3, 5, 8], 3583, 3853),
      ([3, 3, 5, 9], 3359, 3539),
      ([3, 3, 6, 7], 3637, 3673),
      ([3, 3, 6, 8], 3863, 6833),
      ([3, 3, 7, 7], 30773, 37307),
      ([3, 3, 7, 9], 3739, 3793),
      ([3, 3, 8, 8], 38083, 38803),
      ([3, 3, 8, 9], 3389, 8933)]

private def block34 : List Row := [
      ([3, 4, 4], 443, 4000043),
      ([3, 4, 6], 463, 643),
      ([3, 4, 7], 347, 743),
      ([3, 4, 9], 349, 439),
      ([3, 4, 4, 5], 5443, 40543),
      ([3, 4, 4, 6], 4463, 4643),
      ([3, 4, 4, 8], 4483, 8443),
      ([3, 4, 4, 9], 3449, 4349),
      ([3, 4, 5, 5], 45053, 45503),
      ([3, 4, 5, 7], 3457, 3547),
      ([3, 4, 5, 8], 4583, 5483),
      ([3, 4, 6, 6], 4663, 64063),
      ([3, 4, 6, 7], 3467, 4637),
      ([3, 4, 6, 9], 3469, 4639),
      ([3, 4, 7, 8], 3847, 4783),
      ([3, 4, 7, 9], 3947, 4397),
      ([3, 4, 8, 8], 40883, 408803),
      ([3, 4, 9, 9], 3499, 4993)]

private def block35 : List Row := [
      ([3, 5, 5], 5503, 50053),
      ([3, 5, 6], 563, 653),
      ([3, 5, 8], 853, 8053),
      ([3, 5, 9], 359, 593),
      ([3, 5, 5, 6], 5563, 5653),
      ([3, 5, 5, 7], 3557, 5573),
      ([3, 5, 5, 9], 3559, 5953),
      ([3, 5, 6, 6], 6563, 6653),
      ([3, 5, 6, 8], 5683, 8563),
      ([3, 5, 6, 9], 3659, 5639),
      ([3, 5, 7, 7], 5737, 7537),
      ([3, 5, 7, 8], 5387, 5783),
      ([3, 5, 8, 9], 5839, 8539),
      ([3, 5, 9, 9], 5399, 5939)]

private def block36 : List Row := [
      ([3, 6, 7], 367, 673),
      ([3, 6, 8], 683, 863),
      ([3, 6, 6, 7], 6367, 6637),
      ([3, 6, 6, 8], 6863, 8663),
      ([3, 6, 7, 7], 3677, 3767),
      ([3, 6, 7, 9], 3697, 3769),
      ([3, 6, 8, 8], 6883, 8863),
      ([3, 6, 8, 9], 6389, 6983)]

private def block37 : List Row := [
      ([3, 7, 7], 773, 7307),
      ([3, 7, 9], 379, 397),
      ([3, 7, 7, 8], 3877, 7873),
      ([3, 7, 7, 9], 3779, 3797),
      ([3, 7, 8, 8], 7883, 8387),
      ([3, 7, 9, 9], 7993, 9397)]

private def block38 : List Row := [
      ([3, 8, 8], 883, 8803),
      ([3, 8, 9], 389, 839),
      ([3, 8, 8, 9], 3889, 8389),
      ([3, 8, 9, 9], 3989, 9839)]

private def block44 : List Row := [
      ([4, 4, 9], 449, 4049),
      ([4, 4, 4, 7], 4447, 440047),
      ([4, 4, 5, 7], 4457, 4547),
      ([4, 4, 5, 9], 4549, 5449),
      ([4, 4, 6, 9], 4649, 6449),
      ([4, 4, 7, 7], 47407, 74047),
      ([4, 4, 7, 8], 8447, 40487),
      ([4, 4, 8, 9], 40849, 44089),
      ([4, 4, 9, 9], 40499, 40949)]

private def block45 : List Row := [
      ([4, 5, 7], 457, 547),
      ([4, 5, 5, 9], 40559, 50459),
      ([4, 5, 6, 7], 4567, 4657),
      ([4, 5, 7, 7], 5477, 7457),
      ([4, 5, 7, 9], 4597, 4759),
      ([4, 5, 8, 9], 5849, 50849)]

private def block46 : List Row := [
      ([4, 6, 7], 467, 647),
      ([4, 6, 9], 40609, 400069),
      ([4, 6, 6, 7], 60647, 64067),
      ([4, 6, 6, 9], 6469, 60649),
      ([4, 6, 7, 8], 8467, 8647),
      ([4, 6, 7, 9], 4679, 4967),
      ([4, 6, 9, 9], 4969, 6949)]

private def block47 : List Row := [
      ([4, 7, 8], 487, 40087),
      ([4, 7, 9], 479, 947),
      ([4, 7, 7, 7], 7477, 74077),
      ([4, 7, 7, 8], 4787, 4877),
      ([4, 7, 8, 9], 4789, 4987),
      ([4, 7, 9, 9], 4799, 7499)]

private def block49 : List Row := [
      ([4, 9, 9], 499, 4099),
      ([4, 9, 9, 9], 4999, 9949)]

private def block55 : List Row := [
      ([5, 5, 7], 557, 5507),
      ([5, 5, 9], 5059, 55009),
      ([5, 5, 5, 7], 5557, 55057),
      ([5, 5, 6, 7], 5657, 500567),
      ([5, 5, 6, 9], 5569, 5659),
      ([5, 5, 7, 8], 5857, 50587),
      ([5, 5, 7, 9], 7559, 50957),
      ([5, 5, 9, 9], 50599, 59509)]

private def block56 : List Row := [
      ([5, 6, 9], 569, 659),
      ([5, 6, 6, 9], 5669, 6569),
      ([5, 6, 7, 7], 6577, 50767),
      ([5, 6, 7, 8], 5867, 6857),
      ([5, 6, 8, 9], 5689, 5869),
      ([5, 6, 9, 9], 6599, 6959)]

private def block57 : List Row := [
      ([5, 7, 7], 577, 757),
      ([5, 7, 8], 587, 857),
      ([5, 7, 7, 7], 7577, 7757),
      ([5, 7, 7, 9], 5779, 7759),
      ([5, 7, 8, 8], 85087, 500887),
      ([5, 7, 8, 9], 5879, 5897)]

private def block58 : List Row := [
      ([5, 8, 9], 859, 8059),
      ([5, 8, 9, 9], 8599, 9859)]

private def block59 : List Row := [
      ([5, 9, 9], 599, 5099),
      ([5, 9, 9, 9], 90599, 509909)]

private def block66 : List Row := [
      ([6, 6, 7], 6067, 6607),
      ([6, 6, 6, 7], 66067, 606607),
      ([6, 6, 7, 7], 67607, 70667),
      ([6, 6, 7, 9], 6679, 6967),
      ([6, 6, 8, 9], 6689, 6869)]

private def block67 : List Row := [
      ([6, 7, 7], 677, 7607),
      ([6, 7, 9], 769, 967),
      ([6, 7, 7, 8], 7687, 7867),
      ([6, 7, 7, 9], 6779, 6977),
      ([6, 7, 8, 8], 8867, 60887),
      ([6, 7, 9, 9], 6997, 7699)]

private def block68 : List Row := [
      ([6, 8, 9], 6089, 8069),
      ([6, 8, 8, 9], 8689, 60889),
      ([6, 8, 9, 9], 6899, 8699)]

private def block77 : List Row := [
      ([7, 7, 8], 787, 877),
      ([7, 7, 9], 797, 977),
      ([7, 7, 7, 8], 7877, 70877),
      ([7, 7, 8, 9], 7789, 7879),
      ([7, 7, 9, 9], 70979, 70997)]

private def block78 : List Row := [
      ([7, 8, 8], 887, 8087),
      ([7, 8, 8, 8], 8887, 88807),
      ([7, 8, 8, 9], 9887, 78809)]

private def block79 : List Row := [
      ([7, 9, 9], 997, 9907),
      ([7, 9, 9, 9], 70999, 90997)]

private def block88 : List Row := [
      ([8, 8, 9], 8089, 80809),
      ([8, 8, 9, 9], 80989, 89809)]

private def block89 : List Row := [
      ([8, 9, 9], 80909, 89009),
      ([8, 9, 9, 9], 8999, 89909)]

private def block48 : List Row := [
      ([4, 8, 8, 9], 4889, 8849)]

private def witnessBlocks : Array (List Row) := #[
  [], [], [], [], [], [], [], [], [], [],
  [], block11, block12, block13, block14, block15, block16, block17, block18, block19,
  [], [], block22, block23, block24, block25, block26, block27, block28, block29,
  [], [], [], block33, block34, block35, block36, block37, block38, [],
  [], [], [], [], block44, block45, block46, block47, block48, block49,
  [], [], [], [], [], block55, block56, block57, block58, block59,
  [], [], [], [], [], [], block66, block67, block68, [],
  [], [], [], [], [], [], [], block77, block78, block79,
  [], [], [], [], [], [], [], [], block88, block89,
  [], [], [], [], [], [], [], [], [], [] ]

private def witnessBlock (a b : Fin 10) : List Row :=
  witnessBlocks[a.val * 10 + b.val]'(by
    change a.val * 10 + b.val < 100
    have ha := a.isLt
    have hb := b.isLt
    omega)

private def trialBound (p : ℕ) : ℕ :=
  if p ≤ 1024 then 32
  else if p ≤ 4096 then 64
  else if p ≤ 16384 then 128
  else if p ≤ 65536 then 256
  else if p ≤ 262144 then 512
  else if p ≤ 1048576 then 1024
  else 2048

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

private def validRow (r : Row) : Prop :=
  let (ds, p, q) := r
  fastPrime p ∧ fastPrime q ∧ p ≠ q ∧
    sorted (nonzeroDigits p) = ds ∧ sorted (nonzeroDigits q) = ds

private def hasKey (l : List ℕ) (a b : Fin 10) : Prop :=
  (witnessBlock a b).any (fun row => row.1 == l) = true

private instance (l : List ℕ) (a b : Fin 10) : Decidable (hasKey l a b) :=
  inferInstanceAs (Decidable (_ = _))

private theorem block11_valid (r : Row) (h : r ∈ block11) : validRow r := by
  simp only [block11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block12_valid (r : Row) (h : r ∈ block12) : validRow r := by
  simp only [block12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block13_valid (r : Row) (h : r ∈ block13) : validRow r := by
  simp only [block13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block14_valid (r : Row) (h : r ∈ block14) : validRow r := by
  simp only [block14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block15_valid (r : Row) (h : r ∈ block15) : validRow r := by
  simp only [block15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block16_valid (r : Row) (h : r ∈ block16) : validRow r := by
  simp only [block16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block17_valid (r : Row) (h : r ∈ block17) : validRow r := by
  simp only [block17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block18_valid (r : Row) (h : r ∈ block18) : validRow r := by
  simp only [block18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block19_valid (r : Row) (h : r ∈ block19) : validRow r := by
  simp only [block19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block22_valid (r : Row) (h : r ∈ block22) : validRow r := by
  simp only [block22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block23_valid (r : Row) (h : r ∈ block23) : validRow r := by
  simp only [block23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block24_valid (r : Row) (h : r ∈ block24) : validRow r := by
  simp only [block24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block25_valid (r : Row) (h : r ∈ block25) : validRow r := by
  simp only [block25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block26_valid (r : Row) (h : r ∈ block26) : validRow r := by
  simp only [block26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block27_valid (r : Row) (h : r ∈ block27) : validRow r := by
  simp only [block27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block28_valid (r : Row) (h : r ∈ block28) : validRow r := by
  simp only [block28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block29_valid (r : Row) (h : r ∈ block29) : validRow r := by
  simp only [block29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block33_valid (r : Row) (h : r ∈ block33) : validRow r := by
  simp only [block33, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block34_valid (r : Row) (h : r ∈ block34) : validRow r := by
  simp only [block34, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block35_valid (r : Row) (h : r ∈ block35) : validRow r := by
  simp only [block35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block36_valid (r : Row) (h : r ∈ block36) : validRow r := by
  simp only [block36, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block37_valid (r : Row) (h : r ∈ block37) : validRow r := by
  simp only [block37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block38_valid (r : Row) (h : r ∈ block38) : validRow r := by
  simp only [block38, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block44_valid (r : Row) (h : r ∈ block44) : validRow r := by
  simp only [block44, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block45_valid (r : Row) (h : r ∈ block45) : validRow r := by
  simp only [block45, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block46_valid (r : Row) (h : r ∈ block46) : validRow r := by
  simp only [block46, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block47_valid (r : Row) (h : r ∈ block47) : validRow r := by
  simp only [block47, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block49_valid (r : Row) (h : r ∈ block49) : validRow r := by
  simp only [block49, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block55_valid (r : Row) (h : r ∈ block55) : validRow r := by
  simp only [block55, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block56_valid (r : Row) (h : r ∈ block56) : validRow r := by
  simp only [block56, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block57_valid (r : Row) (h : r ∈ block57) : validRow r := by
  simp only [block57, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block58_valid (r : Row) (h : r ∈ block58) : validRow r := by
  simp only [block58, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block59_valid (r : Row) (h : r ∈ block59) : validRow r := by
  simp only [block59, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block66_valid (r : Row) (h : r ∈ block66) : validRow r := by
  simp only [block66, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block67_valid (r : Row) (h : r ∈ block67) : validRow r := by
  simp only [block67, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block68_valid (r : Row) (h : r ∈ block68) : validRow r := by
  simp only [block68, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block77_valid (r : Row) (h : r ∈ block77) : validRow r := by
  simp only [block77, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block78_valid (r : Row) (h : r ∈ block78) : validRow r := by
  simp only [block78, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block79_valid (r : Row) (h : r ∈ block79) : validRow r := by
  simp only [block79, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block88_valid (r : Row) (h : r ∈ block88) : validRow r := by
  simp only [block88, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block89_valid (r : Row) (h : r ∈ block89) : validRow r := by
  simp only [block89, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem block48_valid (r : Row) (h : r ∈ block48) : validRow r := by
  simp only [block48, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  all_goals
    unfold validRow
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem verified_blocks (L : List Row) (h : L ∈ witnessBlocks.toList)
    (r : Row) (hr : r ∈ L) : validRow r := by
  simp only [witnessBlocks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block11_valid r hr
  · exact block12_valid r hr
  · exact block13_valid r hr
  · exact block14_valid r hr
  · exact block15_valid r hr
  · exact block16_valid r hr
  · exact block17_valid r hr
  · exact block18_valid r hr
  · exact block19_valid r hr
  · simp at hr
  · simp at hr
  · exact block22_valid r hr
  · exact block23_valid r hr
  · exact block24_valid r hr
  · exact block25_valid r hr
  · exact block26_valid r hr
  · exact block27_valid r hr
  · exact block28_valid r hr
  · exact block29_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block33_valid r hr
  · exact block34_valid r hr
  · exact block35_valid r hr
  · exact block36_valid r hr
  · exact block37_valid r hr
  · exact block38_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block44_valid r hr
  · exact block45_valid r hr
  · exact block46_valid r hr
  · exact block47_valid r hr
  · exact block48_valid r hr
  · exact block49_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block55_valid r hr
  · exact block56_valid r hr
  · exact block57_valid r hr
  · exact block58_valid r hr
  · exact block59_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block66_valid r hr
  · exact block67_valid r hr
  · exact block68_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block77_valid r hr
  · exact block78_valid r hr
  · exact block79_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · exact block88_valid r hr
  · exact block89_valid r hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr
  · simp at hr

private theorem verified_block (a b : Fin 10) (r : Row)
    (hr : r ∈ witnessBlock a b) : validRow r := by
  apply verified_blocks (witnessBlock a b) _ r hr
  unfold witnessBlock
  exact Array.getElem_mem_toList _

private def keyIn (r : List Row) (l : List ℕ) : Bool :=
  r.any (fun row => row.1 == l)

private def covers (a b : Fin 10) : Bool :=
  if a.val = 0 ∨ b.val < a.val then true else
  let rs := witnessBlock a b
  (List.range 10).all fun c =>
    if c < b.val then true else
    let l := [a.val, b.val, c]
    (!allowed l || keyIn rs l) &&
      (List.range 10).all fun d =>
        if d < c then true else
        let l := [a.val, b.val, c, d]
        !allowed l || keyIn rs l

private theorem covered11 : covers 1 1 = true := by rfl
private theorem covered12 : covers 1 2 = true := by rfl
private theorem covered13 : covers 1 3 = true := by rfl
private theorem covered14 : covers 1 4 = true := by rfl
private theorem covered15 : covers 1 5 = true := by rfl
private theorem covered16 : covers 1 6 = true := by rfl
private theorem covered17 : covers 1 7 = true := by rfl
private theorem covered18 : covers 1 8 = true := by rfl
private theorem covered19 : covers 1 9 = true := by rfl
private theorem covered22 : covers 2 2 = true := by rfl
private theorem covered23 : covers 2 3 = true := by rfl
private theorem covered24 : covers 2 4 = true := by rfl
private theorem covered25 : covers 2 5 = true := by rfl
private theorem covered26 : covers 2 6 = true := by rfl
private theorem covered27 : covers 2 7 = true := by rfl
private theorem covered28 : covers 2 8 = true := by rfl
private theorem covered29 : covers 2 9 = true := by rfl
private theorem covered33 : covers 3 3 = true := by rfl
private theorem covered34 : covers 3 4 = true := by rfl
private theorem covered35 : covers 3 5 = true := by rfl
private theorem covered36 : covers 3 6 = true := by rfl
private theorem covered37 : covers 3 7 = true := by rfl
private theorem covered38 : covers 3 8 = true := by rfl
private theorem covered39 : covers 3 9 = true := by rfl
private theorem covered44 : covers 4 4 = true := by rfl
private theorem covered45 : covers 4 5 = true := by rfl
private theorem covered46 : covers 4 6 = true := by rfl
private theorem covered47 : covers 4 7 = true := by rfl
private theorem covered48 : covers 4 8 = true := by rfl
private theorem covered49 : covers 4 9 = true := by rfl
private theorem covered55 : covers 5 5 = true := by rfl
private theorem covered56 : covers 5 6 = true := by rfl
private theorem covered57 : covers 5 7 = true := by rfl
private theorem covered58 : covers 5 8 = true := by rfl
private theorem covered59 : covers 5 9 = true := by rfl
private theorem covered66 : covers 6 6 = true := by rfl
private theorem covered67 : covers 6 7 = true := by rfl
private theorem covered68 : covers 6 8 = true := by rfl
private theorem covered69 : covers 6 9 = true := by rfl
private theorem covered77 : covers 7 7 = true := by rfl
private theorem covered78 : covers 7 8 = true := by rfl
private theorem covered79 : covers 7 9 = true := by rfl
private theorem covered88 : covers 8 8 = true := by rfl
private theorem covered89 : covers 8 9 = true := by rfl
private theorem covered99 : covers 9 9 = true := by rfl
private theorem covers_all (a b : Fin 10) : covers a b = true := by
  fin_cases a <;> fin_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered11
  · exact covered12
  · exact covered13
  · exact covered14
  · exact covered15
  · exact covered16
  · exact covered17
  · exact covered18
  · exact covered19
  · decide +kernel
  · decide +kernel
  · exact covered22
  · exact covered23
  · exact covered24
  · exact covered25
  · exact covered26
  · exact covered27
  · exact covered28
  · exact covered29
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered33
  · exact covered34
  · exact covered35
  · exact covered36
  · exact covered37
  · exact covered38
  · exact covered39
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered44
  · exact covered45
  · exact covered46
  · exact covered47
  · exact covered48
  · exact covered49
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered55
  · exact covered56
  · exact covered57
  · exact covered58
  · exact covered59
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered66
  · exact covered67
  · exact covered68
  · exact covered69
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered77
  · exact covered78
  · exact covered79
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered88
  · exact covered89
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact covered99

private theorem checked_three (a b c : Fin 10) (ha : 0 < a.val)
    (hab : a ≤ b) (hbc : b ≤ c) (hl : allowed [a.val,b.val,c.val] = true) :
    hasKey [a.val,b.val,c.val] a b := by
  have h := covers_all a b
  have hab' : ¬ b.val < a.val := Nat.not_lt.mpr hab
  simp only [covers, Nat.ne_of_gt ha, hab', or_self, if_false] at h
  have e := List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
  simp only [if_neg (Nat.not_lt.mpr hbc), hl, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at e
  exact e.1

private theorem checked_four (a b c d : Fin 10) (ha : 0 < a.val)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hl : allowed [a.val,b.val,c.val,d.val] = true) :
    hasKey [a.val,b.val,c.val,d.val] a b := by
  have h := covers_all a b
  have hab' : ¬ b.val < a.val := Nat.not_lt.mpr hab
  simp only [covers, Nat.ne_of_gt ha, hab', or_self, if_false] at h
  have e := List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
  simp only [if_neg (Nat.not_lt.mpr hbc), Bool.and_eq_true] at e
  have h4 := List.all_eq_true.mp e.2 d.val (List.mem_range.mpr d.isLt)
  simp only [if_neg (Nat.not_lt.mpr hcd), hl, Bool.not_true, Bool.false_or] at h4
  exact h4


private theorem certified_of_block {l : List ℕ} {a b : Fin 10}
    (hc : hasKey l a b) :
    ∃ pq : ℕ × ℕ, pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 ∧
      sorted (nonzeroDigits pq.1) = l ∧ sorted (nonzeroDigits pq.2) = l := by
  obtain ⟨⟨ds,p,q⟩,hm,he⟩ := List.any_eq_true.mp hc
  change (ds == l) = true at he
  have hgood := verified_block a b (ds,p,q) hm
  obtain ⟨hp,hq,hn,ep,eq⟩ := hgood
  exact ⟨(p,q), fastPrime_sound hp, fastPrime_sound hq, hn, ep.trans (beq_iff_eq.mp he), eq.trans (beq_iff_eq.mp he)⟩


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
  have hnot : sorted l ≠ [7, 7, 7, 7] := by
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


theorem companion {p : ℕ} (hp : p.Prime) (hlo : 3 ≤ (nonzeroDigits p).length)
    (hhi : (nonzeroDigits p).length ≤ 4) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ sameNonzeroDigits p q := by
  let l := sorted (nonzeroDigits p)
  have hperm : l.Perm (nonzeroDigits p) := List.perm_insertionSort _ _
  have hsort : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hok : allowed l = true := digits_allowed hp hlo
  have hlen : l.length = 3 ∨ l.length = 4 := by
    rw [hperm.length_eq]
    omega
  have hmem (d : ℕ) (hd : d ∈ l) : 0 < d ∧ d < 10 := by
    obtain ⟨hd', hnz⟩ := List.mem_filter.mp (hperm.mem_iff.mp hd)
    refine ⟨?_, Nat.digits_lt_base (by decide) hd'⟩
    simpa [Nat.pos_iff_ne_zero] using hnz
  have hcert : ∃ pq : ℕ × ℕ, pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 ∧
      sorted (nonzeroDigits pq.1) = l ∧ sorted (nonzeroDigits pq.2) = l := by
    rcases hlen with h|h
    · obtain ⟨a,b,c,hr⟩ := List.length_eq_three.mp h
      have a_mem := hmem a (by simp [hr])
      have b_mem := hmem b (by simp [hr])
      have c_mem := hmem c (by simp [hr])
      rw [hr] at hsort hok ⊢
      have hs : (a ≤ b ∧ a ≤ c) ∧ b ≤ c := by simpa using hsort
      exact certified_of_block (checked_three ⟨a,a_mem.2⟩ ⟨b,b_mem.2⟩ ⟨c,c_mem.2⟩
        a_mem.1 hs.1.1 hs.2 hok)
    · obtain ⟨a,b,c,d,hr⟩ := List.length_eq_four.mp h
      have a_mem := hmem a (by simp [hr])
      have b_mem := hmem b (by simp [hr])
      have c_mem := hmem c (by simp [hr])
      have d_mem := hmem d (by simp [hr])
      rw [hr] at hsort hok ⊢
      have hs : (a ≤ b ∧ a ≤ c ∧ a ≤ d) ∧ (b ≤ c ∧ b ≤ d) ∧ c ≤ d := by
        simpa [and_assoc] using hsort
      exact certified_of_block (checked_four ⟨a,a_mem.2⟩ ⟨b,b_mem.2⟩ ⟨c,c_mem.2⟩ ⟨d,d_mem.2⟩
        a_mem.1 hs.1.1 hs.2.1.1 hs.2.2 hok)
  obtain ⟨u,hp₁,hp₂,hu,eq₁,eq₂⟩ := hcert
  have cert_perm (q : ℕ) (eq : sorted (nonzeroDigits q) = l) : sameNonzeroDigits p q := by
    have h := List.perm_insertionSort (· ≤ ·) (nonzeroDigits q)
    change (sorted (nonzeroDigits q)).Perm (nonzeroDigits q) at h
    rw [eq] at h
    exact hperm.symm.trans h
  by_cases h₁ : u.1 = p
  · exact ⟨u.2, hp₂, fun e => hu (h₁.trans e.symm), cert_perm _ eq₂⟩
  · exact ⟨u.1, hp₁, h₁, cert_perm _ eq₁⟩

end A052999Digits

/-!
# Reducing decimal prime companions to the least prime in each digit class

The reduction treats six and seven nonzero digits together. For larger digit
counts, it suffices to find a partner for the least prime in each multiset.
A digit-frequency vector bounds how many of these representatives can be
at most X. Combined with an elementary dyadic lower bound for the number
of primes, this shows that the exceptional primes have relative density zero.
The remaining existence problem for every exceptional candidate is open.

The conjecture was proposed by Sean A. Irvine in OEIS A052999 (2021).
The formal prime-count estimate below is shared with our A214926.R1.H1 proof.
Prepared with AI assistance using Codex for @thesky1231.
-/




/-!
# A square-root lower bound on the number of primes between n and 2n

Ramanujan established the divergence of π(x) − π(x/2) in *A proof of Bertrand's
postulate*, Journal of the Indian Mathematical Society 11 (1919), 181–182.
Here we keep the contribution of primes above n in the Erdős central-binomial
argument to get an explicit square-root bound. The small-prime estimate adapts
Mathlib.NumberTheory.Bertrand, copyright 2020 Patrick Stevens, licensed under
Apache 2.0, by Patrick Stevens and Bolton Bailey. The explicit fourth-root
estimates below use only integer inequalities. The final theorem gives the
Ramanujan-prime thresholds needed by @perturbedmuffin's reduction.
-/

namespace DyadicPrimeCount
open Nat Finset

private theorem binomial_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt + ((2*n).primeCounting - n.primeCounting)) *
      4^(2*n/3) := by
  let small := (Finset.range (2*n/3+1)).filter Nat.Prime
  let large := primesLE (2*n) \ primesLE n
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hdis : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro p h hl
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp h
    have hp₀ := Finset.mem_range.mp hp
    have hg := (Finset.mem_sdiff.mp hl).2
    exact hg (mem_primesLE.mpr ⟨by omega,hp'⟩)
  have hsub : small ∪ large ⊆ Finset.range (2*n+1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hs | hl
    · have h := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      exact Finset.mem_range.mpr (by omega)
    · have h := (mem_primesLE.mp (Finset.mem_sdiff.mp hl).1).1
      exact Finset.mem_range.mpr (by omega)
  have hdec : n.centralBinom = (∏ p ∈ small, f p) * ∏ p ∈ large, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    apply (Finset.prod_subset hsub ?_).symm
    intro p hp hnot
    change p ^ n.centralBinom.factorization p = 1
    by_cases hprime : p.Prime
    · have hp₂ := Finset.mem_range.mp hp
      have hlnot := Finset.notMem_union.mp hnot
      have hleft : 2*n/3 < p := by
        by_contra! h
        exact hlnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩)
      have hright : p ≤ n := by
        by_contra! hg
        apply hlnot.2
        refine Finset.mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨by omega,hprime⟩,?_⟩
        exact fun z => hg.not_ge (mem_primesLE.mp z).1
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hright (by omega),
        pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hpos : 1 ≤ 2*n := by omega
  have hlo : ∏ p ∈ small, f p ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not small (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      have hc : (Finset.Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by simp
      apply le_trans _ hc.le
      apply Finset.card_le_card
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le,h2⟩
    · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi : ∏ p ∈ large, f p ≤ (2*n)^large.card := by
    exact (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*n from
      Nat.pow_factorization_choose_le (by omega))).trans_eq (Finset.prod_const _)
  have hc : large.card = (2*n).primeCounting - n.primeCounting := by
    rw [Finset.card_sdiff_of_subset, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
    intro p hp
    obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨by omega,hp⟩
  rw [hdec, ← hc, pow_add]
  calc
    _ ≤ ((2*n)^(2*n).sqrt * 4^(2*n/3)) * (2*n)^large.card := Nat.mul_le_mul hlo hhi
    _ = _ := by ac_rfl

/-- Each dyadic interval (n,2n] contains more than floor(sqrt(2n)) primes at and above 2^27. -/
theorem sqrt_lt_primeCount (n : ℕ) (hn : 2^27 ≤ n) :
    (2*n).sqrt < (2*n).primeCounting - n.primeCounting := by
  by_contra! hbad
  let s := (2*n).sqrt
  let u := s.sqrt
  have hu : 128 ≤ u := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num at hn ⊢
    omega
  have hsu : s < (u+1)^2 := Nat.lt_succ_sqrt' _
  have hns : 2*n < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hu4 : u^4 ≤ 2*n := calc
    _ = (u^2)^2 := by ring
    _ ≤ s^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ 2*n := Nat.sqrt_le' _
  have hn4 : 2*n ≤ 2^(4*u) := calc
    _ ≤ (s+1)^2 := hns.le
    _ ≤ ((u+1)^2)^2 := Nat.pow_le_pow_left hsu _
    _ = (u+1)^4 := by ring
    _ ≤ (2^u)^4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := u)) _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hsmax : s ≤ 4*(u^2) := by nlinarith [Nat.mul_self_le_mul_self (show u+1 ≤ 2*u by omega)]
  have hbudget : 4*u*(1+s+((2*n).primeCounting-n.primeCounting)) ≤ 2*(n-2*n/3) := by
    change (2*n).primeCounting-n.primeCounting ≤ s at hbad
    have h₁ : 1+s+((2*n).primeCounting-n.primeCounting) ≤ 9*u^2 := by
      nlinarith [Nat.le_mul_of_pos_left u (by omega : 0<u)]
    have h₂ : 108*u^3 ≤ u^4 := by
      simpa only [show u^4 = u^3*u by ring, mul_comm (u^3) u, mul_comm (u^3) 108] using
        Nat.mul_le_mul_right (u^3) (show 108 ≤ u by omega)
    have h₃ := Nat.mul_le_mul_left (4*u) h₁
    have h₄ : 3*(4*u*(1+s+((2*n).primeCounting-n.primeCounting))) ≤ 2*n := by
      nlinarith only [h₃,h₂,hu4]
    omega
  have hpow : (2*n)^(1+s+((2*n).primeCounting-n.primeCounting)) ≤ 2^(2*(n-2*n/3)) :=
    (Nat.pow_le_pow_left hn4 _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hbudget)
  have hn₂ : 2 ≤ n := by norm_num at hn; omega
  have hup := binomial_bound n (by norm_num at hn; omega)
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hprod : n*n.centralBinom ≤ 4^n := calc
    _ ≤ (2*n) * ((2*n)^(s+((2*n).primeCounting-n.primeCounting))*4^(2*n/3)) :=
      Nat.mul_le_mul (by omega) hup
    _ = (2*n)^(1+s+((2*n).primeCounting-n.primeCounting))*4^(2*n/3) := by
      rw [show 1+s+((2*n).primeCounting-n.primeCounting) =
              (s+((2*n).primeCounting-n.primeCounting))+1 by omega, pow_succ]; ac_rfl
    _ ≤ 2^(2*(n-2*n/3))*4^(2*n/3) := Nat.mul_le_mul_right _ hpow
    _ = 4^n := by
      rw [pow_mul, show (2:ℕ)^2=4 by decide, ← pow_add]
      congr 1; omega
  omega

end DyadicPrimeCount

namespace PrimeDigitDensity

/-- A numerical polynomial bound dominates the number of possible digit signatures. -/
theorem polynomial_below_two_pow (d : ℕ) (hd : 128 ≤ d) : (d+2)^10 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have ratios : 32*(d+3) ≤ 33*(d+2) := by omega
    have raised := Nat.pow_le_pow_left ratios 10
    rw [Nat.mul_pow,Nat.mul_pow] at raised
    have coeff : (33:ℕ)^10 ≤ 2*32^10 := by decide
    have bound : 32^10*(d+3)^10 ≤ 32^10*(2*(d+2)^10) := calc
      _ ≤ 33^10*(d+2)^10 := raised
      _ ≤ (2*32^10)*(d+2)^10 := Nat.mul_le_mul_right _ coeff
      _ = _ := by ring
    have growth : (d+3)^10 ≤ 2*(d+2)^10 :=
      Nat.le_of_mul_le_mul_left bound (by decide)
    calc
      (d+1+2)^10 = (d+3)^10 := rfl
      _ ≤ 2*(d+2)^10 := growth
      _ ≤ 2*(2^d) := Nat.mul_le_mul_left _ ih
      _ = 2^(d+1) := by rw [pow_succ,Nat.mul_comm]

/-- For decimal scale d, the proof of Ramanujan-prime growth gives at least 2^d primes. -/
theorem many_primes (x d : ℕ) (hd : 128 ≤ d) (hx : 10^d ≤ x) : 2^d ≤ x.primeCounting := by
  have nlarge : 2^27 ≤ 4^d := (by decide : 2^27 ≤ 4^14).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ d))
  have dy := DyadicPrimeCount.sqrt_lt_primeCount (4^d) nlarge
  have square : (2^d)^2 ≤ 2*(4^d) := calc
    _ = 4^d := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul]; rfl
    _ ≤ _ := by omega
  have hroot := Nat.le_sqrt'.mpr square
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ d)
  have xbig : 2*(4^d) ≤ x := by
    apply le_trans _ hx
    have h4 := Nat.pow_le_pow_left (by decide : 4 ≤ 10) e
    rw [he, Nat.add_comm 1 e, pow_succ, pow_succ]
    omega
  have count := Nat.monotone_primeCounting xbig
  omega

/-- At every scale after 10^128 the exceptional fraction is at most 1/(d+2). -/
theorem relative_bound {E x d : ℕ} (hd : 128 ≤ d) (hx : 10^d ≤ x)
    (signatures : E ≤ (d+2)^9) : (d+2)*E ≤ x.primeCounting :=
  calc
    _ ≤ (d+2)*(d+2)^9 := Nat.mul_le_mul_left _ signatures
    _ = (d+2)^10 := by ring
    _ ≤ 2^d := polynomial_below_two_pow d hd
    _ ≤ _ := many_primes x d hd hx

/-- The epsilon formulation of relative density zero, stated using integer counts. -/
theorem relative_density_zero {E : ℕ → ℕ}
    (signatures : ∀ d x : ℕ, x < 10^(d+1) → E x ≤ (d+2)^9) :
    ∀ m : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → m * E x ≤ x.primeCounting := by
  intro m
  refine ⟨10^(max 128 m),?_⟩
  intro x hx
  have hx0 : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^(max 128 m)) hx)
  let d := Nat.log 10 x
  have hd : max 128 m ≤ d := (Nat.le_log_iff_pow_le (by decide) hx0).mpr hx
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  have bot := Nat.pow_log_le_self 10 hx0
  have hc := relative_bound (show 128 ≤ d by have := le_max_left 128 m; omega)
      (show 10^d ≤ x from bot) (signatures d x top)
  exact (Nat.mul_le_mul_right _ (show m ≤ d+2 by have := le_max_right 128 m; omega)).trans hc

end PrimeDigitDensity



namespace ExceptionalDigitCounts
open OMA.S_oeis_a052999 (nonzeroDigits sameNonzeroDigits)


private theorem countBound {D p : ℕ} (hp : p < 10^D) (d : ℕ) :
    (nonzeroDigits p).count d < D+1 := by
  have hlen := (Nat.digits_length_le_iff (b := 10) (k := D) (by decide) p).mpr hp
  have hf := List.length_filter_le (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)
  have hc : (nonzeroDigits p).count d ≤ (nonzeroDigits p).length := List.count_le_length
  change (nonzeroDigits p).length ≤ (Nat.digits 10 p).length at hf
  omega

private theorem notMem_outside {p d : ℕ} (hd : d = 0 ∨ 10 ≤ d) :
    d ∉ nonzeroDigits p := by
  intro h
  obtain ⟨hm,hn⟩ := List.mem_filter.mp h
  have hp : d < 10 := Nat.digits_lt_base (by decide) hm
  have hn' : d ≠ 0 := of_decide_eq_true hn
  omega



/-- At most one least-prime representative is possible per digit signature. -/
theorem representatives_le {X D : ℕ} (hX : X < 10^D) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → p ≤ q) :
    S.card ≤ (D+1)^9 := by
  classical
  let key (p : {p // p ∈ S}) (i : Fin 9) : Fin (D+1) :=
    ⟨(nonzeroDigits p.val).count (i.val+1),
      countBound ((members p.val p.property).1.trans_lt hX) _⟩
  have inj : Function.Injective key := by
    intro p q h
    apply Subtype.ext
    have hp := (members p.val p.property).2
    have hq := (members q.val q.property).2
    have hs : sameNonzeroDigits p.val q.val := by
      apply List.perm_iff_count.mpr
      intro d
      by_cases hd : d = 0 ∨ 10 ≤ d
      · rw [List.count_eq_zero_of_not_mem (notMem_outside hd : d ∉ nonzeroDigits p.val),
            List.count_eq_zero_of_not_mem (notMem_outside hd : d ∉ nonzeroDigits q.val)]
      · let i : Fin 9 := ⟨d-1, by omega⟩
        have hEq := congrArg Fin.val (congrFun h i)
        change (nonzeroDigits p.val).count (d-1+1) =
          (nonzeroDigits q.val).count (d-1+1) at hEq
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hEq
    exact (hp.2 q.val hq.1 hs).antisymm (hq.2 p.val hp.1 hs.symm)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_le_of_injective key inj)



/-- Any collection of primes without companions obeys the same signature bound. -/
theorem exceptions_le {X D : ℕ} (hX : X < 10^D) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    S.card ≤ (D+1)^9 := by
  apply representatives_le hX S
  intro p hp
  obtain ⟨hle, hprime,unique⟩ := members p hp
  exact ⟨hle,hprime,fun q hq hs => (unique q hq hs).symm.le⟩

/-- At every large decimal scale the possible exceptional fraction is at most 1/(d+2). -/
theorem exception_fraction_bound {d X : ℕ} (lo : 10^d ≤ X) (up : X < 10^(d+1))
    (hd : 128 ≤ d) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    (d+2)*S.card ≤ X.primeCounting :=
  PrimeDigitDensity.relative_bound hd lo (exceptions_le up S members)

/-- For each positive precision m, every sufficiently long initial interval
contains at most one exceptional prime per m primes. -/
theorem exception_relative_density_zero (S : ℕ → Finset ℕ)
    (members : ∀ X p, p ∈ S X → p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → m*(S X).card ≤ X.primeCounting := by
  apply PrimeDigitDensity.relative_density_zero
  intro d x hx
  exact exceptions_le hx (S x) (members x)

end ExceptionalDigitCounts


namespace ExceptionalDigitCounts
open OMA.S_oeis_a052999 (sameNonzeroDigits)

/-- Convert an integer-count density estimate into the ordinary relative-density limit. -/
theorem limit_of_count_estimate {E : ℕ → ℕ}
    (bound : ∀ m : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → m * E x ≤ x.primeCounting) :
    Filter.Tendsto (fun x : ℕ => (E x : ℝ) / (x.primeCounting : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have mpos : (0:ℝ) < m := lt_trans (one_div_pos.mpr he) hm
  obtain ⟨X,hX⟩ := bound m
  refine ⟨max X 2,?_⟩
  intro n hn
  have n2 : 2 ≤ n := (le_max_right X 2).trans hn
  have countPos : 0 < n.primeCounting := lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2)
      (Nat.monotone_primeCounting n2)
  have cpos : 0 < (n.primeCounting : ℝ) := by exact_mod_cast countPos
  have count := hX n ((le_max_left X 2).trans hn)
  have casted : (m:ℝ)*(E n : ℝ) ≤ n.primeCounting := by exact_mod_cast count
  have small : (E n : ℝ)/(n.primeCounting : ℝ) ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ cpos mpos).2
    simpa [mul_comm] using casted
  have eps : 1/(m:ℝ) < ε := by
    apply (div_lt_iff₀ mpos).2
    simpa only [mul_comm] using (div_lt_iff₀ he).mp hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt small eps

open Classical in
/-- The set of all exceptional primes, divided by the number of primes up to X,
has limit zero. There is no digit-count bound in this statement. -/
theorem all_exceptional_primes_relative_density_zero :
    Filter.Tendsto (fun X : ℕ =>
      ((((Finset.range (X+1)).filter (fun p : ℕ =>
        p.Prime ∧ ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p)).card : ℕ) : ℝ)
        / (X.primeCounting : ℝ)) Filter.atTop (nhds 0) := by
  classical
  apply limit_of_count_estimate
  apply exception_relative_density_zero
  intro X p hp
  have h := Finset.mem_filter.mp hp
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h.1),h.2⟩

end ExceptionalDigitCounts

namespace OMA.R_oeis_a052999_R1_H3_R1

open OMA.S_oeis_a052999

/-- The remaining five-nonzero-digit case. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 < n → (nonzeroDigits (prime n)).length = 5 →
    ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q


/-- Complete both intermediate digit counts, allowing any number of zeros. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → 6 ≤ (nonzeroDigits (prime n)).length →
  (nonzeroDigits (prime n)).length ≤ 7 →
  ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

/-- Among primes with at least eight nonzero digits it suffices to find a
companion for the least prime of each nonzero-digit multiset. -/
def H3 : Prop := ∀ n : ℕ, 22 < n → 8 ≤ (nonzeroDigits (prime n)).length →
  (∀ q : ℕ, q.Prime → sameNonzeroDigits (prime n) q → prime n ≤ q) →
  ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a052999_R1.H3 := by
  intro five middle least n hn hlo
  by_cases hhi : (nonzeroDigits (prime n)).length ≤ 4
  · exact A052999Digits.companion (Nat.prime_nth_prime _) hlo hhi
  by_cases h5 : (nonzeroDigits (prime n)).length = 5
  · exact five n hn h5
  by_cases h7 : (nonzeroDigits (prime n)).length ≤ 7
  · exact middle n hn (by omega) h7
  by_cases representative : ∀ q : ℕ, q.Prime → sameNonzeroDigits (prime n) q → prime n ≤ q
  · exact least n hn (by omega) representative
  · push Not at representative
    obtain ⟨q, hq, hperm, hsmall⟩ := representative
    exact ⟨q, hq, hsmall.ne, hperm⟩

end OMA.R_oeis_a052999_R1_H3_R1
