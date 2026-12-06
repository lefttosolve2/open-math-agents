import OMAReductions.R_oeis_a005385_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Certified safe-prime chain (`1000 < n < 34128933993767853623`) and safe-prime doubling reduction (`2^64 < q`) for `oeis-a005385.R1.H2`

Strengthens `OMA.R_oeis_a005385_R1.H2` (`∀ n : ℕ, 1000 < n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p`):
1. **Unconditional elimination of all `1000 < n < 34128933993767853623` (beyond `2^64`)**:
   Certifies `56` safe primes `1019 = p₀ < p₁ < ... < pₘ = 34128933993767853623` (`pᵢ₊₁ < 2 * pᵢ`)
   via recursive Lucas primality certificates (`195` large-prime entries + `106` small primes).
   Every `n` in `(1000, 34128933993767853623)` falls in `(n, 2 * n)` containing some certified `pᵢ`.
2. **Reduction of all `n ≥ 34128933993767853623` strictly to safe-prime doubling**:
   For `n ≥ 34128933993767853623`, choosing `q` to be the maximal safe prime in `[34128933993767853623, n]` unconditionally
   reduces safe-prime Bertrand at `n` to finding a safe prime in `(q, 2 * q)`.
3. **Mod-24 splitting at safe primes `q > 2^64`**:
   Proves `q % 24 = 11 ∨ q % 24 = 23` for every safe prime `q > 7` and splits into `H1` (`q % 24 = 11`)
   and `H2` (`q % 24 = 23`).
-/

namespace OMA.R_oeis_a005385_R1_H2_R1

open OMA.S_oeis_a005385

-- 1. Fast modular exponentiation and recursive Lucas primality table

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

private def primesLt100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma tiny_primes_lt_10 : ∀ d : Fin 10, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7] : List ℕ) := by
  decide +kernel

private lemma primesLt100_ok : ∀ q ∈ primesLt100, Nat.Prime q := by
  intro q hq
  have hchk : primesLt100.all (fun n =>
      2 ≤ n && n < 100 && ([2, 3, 5, 7] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq100⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm10 : q.minFac < 10 := by nlinarith
  have hmm := tiny_primes_lt_10 ⟨q.minFac, hm10⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private def smallPrimesUsed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 151, 157, 163, 167, 173, 193, 229, 239, 241, 269, 293, 307, 311, 317, 337, 347, 353, 359, 389, 443, 487, 509, 541, 547, 569, 599, 601, 641, 643, 647, 653, 677, 739, 769, 853, 877, 1013, 1019, 1049, 1123, 1279, 1301, 1381, 1583, 1669, 1709, 1721, 1753, 1831, 1931, 2003, 2027, 2699, 3023, 3061, 3109, 3299, 3559, 3691, 3727, 3767, 3853, 3911, 4007, 4157, 5011, 5059, 5659, 5741, 5821, 6067, 6689, 6857, 7639, 7691, 7823, 8093]

private lemma smallPrimesUsed_ok : ∀ q ∈ smallPrimesUsed, Nat.Prime q := by
  intro q hq
  have hchk : smallPrimesUsed.all (fun n =>
      2 ≤ n && n < 10000 && (n ∈ primesLt100 || primesLt100.all (fun d => n % d != 0))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq10k⟩, hchoice⟩ := hok
  rcases hchoice with hmem | hdivs
  · exact primesLt100_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm100 : q.minFac < 100 := by nlinarith
    have hcomp : (List.range 100).all (fun d =>
        d < 2 || d ∈ primesLt100 || ([2, 3, 5, 7] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm100)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

private def lucasCerts : List (ℕ × ℕ × List ℕ) :=
  [
    (10039, 3, [2, 3, 7, 239]),
    (11257, 10, [2, 2, 2, 3, 7, 67]),
    (11587, 2, [2, 3, 1931]),
    (13681, 22, [2, 2, 2, 2, 3, 3, 5, 19]),
    (14033, 3, [2, 2, 2, 2, 877]),
    (14827, 2, [2, 3, 7, 353]),
    (15269, 2, [2, 2, 11, 347]),
    (15361, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]),
    (15383, 5, [2, 7691]),
    (16993, 10, [2, 2, 2, 2, 2, 3, 3, 59]),
    (17929, 11, [2, 2, 2, 3, 3, 3, 83]),
    (18307, 11, [2, 3, 3, 3, 3, 113]),
    (18367, 3, [2, 3, 3061]),
    (19231, 6, [2, 3, 5, 641]),
    (19937, 3, [2, 2, 2, 2, 2, 7, 89]),
    (22051, 3, [2, 3, 3, 5, 5, 7, 7]),
    (23509, 2, [2, 2, 3, 3, 653]),
    (26561, 3, [2, 2, 2, 2, 2, 2, 5, 83]),
    (30389, 2, [2, 2, 71, 107]),
    (30449, 3, [2, 2, 2, 2, 11, 173]),
    (30539, 2, [2, 15269]),
    (30697, 10, [2, 2, 2, 3, 1279]),
    (36277, 2, [2, 2, 3, 3023]),
    (37309, 7, [2, 2, 3, 3109]),
    (46349, 2, [2, 2, 11587]),
    (50111, 17, [2, 5, 5011]),
    (54001, 11, [2, 2, 2, 2, 3, 3, 3, 5, 5, 5]),
    (54949, 2, [2, 2, 3, 19, 241]),
    (56167, 3, [2, 3, 11, 23, 37]),
    (56489, 3, [2, 2, 2, 23, 307]),
    (60779, 2, [2, 30389]),
    (60899, 2, [2, 30449]),
    (90127, 3, [2, 3, 3, 3, 1669]),
    (92699, 2, [2, 46349]),
    (112571, 6, [2, 5, 11257]),
    (112979, 2, [2, 56489]),
    (121403, 2, [2, 101, 601]),
    (121559, 7, [2, 60779]),
    (122789, 2, [2, 2, 30697]),
    (135193, 10, [2, 2, 2, 3, 43, 131]),
    (173651, 2, [2, 5, 5, 23, 151]),
    (224669, 2, [2, 2, 56167]),
    (242681, 3, [2, 2, 2, 5, 6067]),
    (242807, 5, [2, 121403]),
    (388009, 7, [2, 2, 2, 3, 3, 17, 317]),
    (414559, 6, [2, 3, 3, 3, 3, 3, 853]),
    (451903, 7, [2, 3, 11, 41, 167]),
    (485123, 2, [2, 11, 22051]),
    (485363, 2, [2, 242681]),
    (523213, 7, [2, 2, 3, 59, 739]),
    (579427, 2, [2, 3, 269, 359]),
    (640621, 10, [2, 2, 3, 3, 5, 3559]),
    (686879, 7, [2, 59, 5821]),
    (741593, 3, [2, 2, 2, 92699]),
    (757607, 5, [2, 19, 19937]),
    (776003, 2, [2, 103, 3767]),
    (798773, 2, [2, 2, 13, 15361]),
    (950041, 31, [2, 2, 2, 3, 3, 5, 7, 13, 29]),
    (970061, 2, [2, 2, 5, 7, 13, 13, 41]),
    (970247, 5, [2, 485123]),
    (1355749, 2, [2, 2, 3, 112979]),
    (1396789, 2, [2, 2, 3, 17, 41, 167]),
    (1520543, 5, [2, 677, 1123]),
    (1940069, 2, [2, 2, 13, 37309]),
    (1940123, 2, [2, 970061]),
    (2215793, 3, [2, 2, 2, 2, 79, 1753]),
    (2276537, 3, [2, 2, 2, 37, 7691]),
    (2633131, 2, [2, 3, 3, 5, 17, 1721]),
    (3880057, 5, [2, 2, 2, 3, 269, 601]),
    (3880091, 2, [2, 5, 388009]),
    (3880139, 2, [2, 1940069]),
    (4896349, 2, [2, 2, 3, 61, 6689]),
    (4911551, 7, [2, 5, 5, 7, 14033]),
    (5041181, 2, [2, 2, 5, 17, 14827]),
    (6109031, 11, [2, 5, 23, 26561]),
    (6303977, 3, [2, 2, 2, 7, 112571]),
    (7760171, 2, [2, 5, 11, 19, 47, 79]),
    (7760183, 5, [2, 3880091]),
    (10082363, 2, [2, 5041181]),
    (10821389, 2, [2, 2, 1583, 1709]),
    (10870399, 6, [2, 3, 3, 7, 11, 11, 23, 31]),
    (11550169, 13, [2, 2, 2, 3, 3, 3, 7, 7639]),
    (13580183, 5, [2, 7, 11, 163, 541]),
    (15520061, 3, [2, 2, 5, 776003]),
    (15520229, 2, [2, 2, 3880057]),
    (15520343, 5, [2, 7760171]),
    (23099599, 3, [2, 3, 3, 389, 3299]),
    (31040231, 37, [2, 5, 13, 13, 18367]),
    (31040459, 2, [2, 15520229]),
    (38205569, 3, [2, 2, 2, 2, 2, 2, 2, 59, 5059]),
    (39141371, 2, [2, 5, 1931, 2027]),
    (44873681, 3, [2, 2, 2, 2, 5, 41, 13681]),
    (62080313, 3, [2, 2, 2, 7, 23, 157, 307]),
    (62080463, 5, [2, 31040231]),
    (117512377, 5, [2, 2, 2, 3, 4896349]),
    (124160489, 3, [2, 2, 2, 15520061]),
    (124160627, 2, [2, 62080313]),
    (128521103, 5, [2, 23, 31, 90127]),
    (166366309, 2, [2, 2, 3, 1381, 10039]),
    (177168001, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 3691]),
    (248320931, 6, [2, 5, 11, 13, 173651]),
    (248320979, 2, [2, 124160489]),
    (275048699, 2, [2, 8093, 16993]),
    (310618871, 31, [2, 5, 41, 757607]),
    (407405491, 2, [2, 3, 5, 13580183]),
    (450053759, 7, [2, 7, 11, 163, 17929]),
    (496641683, 2, [2, 599, 414559]),
    (496641863, 5, [2, 248320931]),
    (568756297, 10, [2, 2, 2, 3, 3, 3, 2633131]),
    (600386887, 3, [2, 3, 3, 11, 79, 131, 293]),
    (771126619, 2, [2, 3, 128521103]),
    (993283253, 2, [2, 2, 13, 61, 487, 643]),
    (993283367, 5, [2, 496641683]),
    (1413687619, 3, [2, 3, 3, 7, 2699, 4157]),
    (1863713227, 5, [2, 3, 310618871]),
    (1869708629, 2, [2, 2, 43, 10870399]),
    (1986565799, 7, [2, 7, 23, 337, 18307]),
    (1986566507, 2, [2, 993283253]),
    (2542803743, 5, [2, 5659, 224669]),
    (3973131443, 2, [2, 7, 443, 640621]),
    (3973131599, 13, [2, 1986565799]),
    (5524031533, 2, [2, 2, 3, 23, 163, 122789]),
    (6022925203, 2, [2, 3, 7, 59, 67, 36277]),
    (7946262353, 3, [2, 2, 2, 2, 7, 157, 451903]),
    (7946262887, 5, [2, 3973131443]),
    (15082431787, 5, [2, 3, 3, 1049, 798773]),
    (15892524113, 3, [2, 2, 2, 2, 43, 23099599]),
    (15892524707, 2, [2, 7946262353]),
    (31785047513, 3, [2, 2, 2, 6857, 579427]),
    (31785048227, 2, [2, 15892524113]),
    (63570094019, 2, [2, 19, 41, 97, 547, 769]),
    (63570095027, 2, [2, 31785047513]),
    (127140187151, 17, [2, 5, 5, 2542803743]),
    (127140188039, 7, [2, 63570094019]),
    (254280374213, 2, [2, 2, 23, 3727, 741593]),
    (254280374303, 5, [2, 127140187151]),
    (287249639717, 2, [2, 2, 13, 5524031533]),
    (508560747671, 7, [2, 5, 113, 450053759]),
    (508560748427, 2, [2, 254280374213]),
    (1017121494929, 3, [2, 2, 2, 2, 7, 11, 11, 79, 950041]),
    (1017121495343, 5, [2, 508560747671]),
    (1062788172937, 11, [2, 2, 2, 3, 7, 23, 275048699]),
    (2034242988353, 3, [2, 2, 2, 2, 2, 2, 17, 1869708629]),
    (2034242989859, 2, [2, 1017121494929]),
    (2503683676643, 2, [2, 83, 15082431787]),
    (2575659745231, 3, [2, 3, 5, 11, 13, 600386887]),
    (4068485975093, 3, [2, 2, 7, 11, 19231, 686879]),
    (4068485976707, 2, [2, 2034242988353]),
    (8136971949929, 3, [2, 2, 2, 5741, 177168001]),
    (8136971950187, 2, [2, 4068485975093]),
    (16273943898521, 15, [2, 2, 2, 5, 7, 11, 11, 11, 17, 19, 135193]),
    (16273943899859, 2, [2, 8136971949929]),
    (32547887797013, 2, [2, 2, 7, 193, 6022925203]),
    (32547887797043, 2, [2, 16273943898521]),
    (42866928750211, 2, [2, 3, 5, 17, 109, 771126619]),
    (65095775592719, 7, [2, 13, 2503683676643]),
    (65095775594027, 2, [2, 32547887797013]),
    (130191551185313, 3, [2, 2, 2, 2, 2, 37, 59, 1863713227]),
    (130191551185439, 7, [2, 65095775592719]),
    (145621134257953, 5, [2, 2, 2, 2, 2, 3, 29, 37, 1413687619]),
    (260383102370213, 2, [2, 2, 61, 307, 569, 6109031]),
    (260383102370627, 2, [2, 130191551185313]),
    (520766204739923, 2, [2, 2215793, 117512377]),
    (520766204740427, 2, [2, 260383102370213]),
    (1041532409478551, 7, [2, 5, 5, 11, 1355749, 1396789]),
    (1041532409479847, 5, [2, 520766204739923]),
    (2083064818956521, 6, [2, 2, 2, 5, 7, 7, 1062788172937]),
    (2083064818957103, 5, [2, 1041532409478551]),
    (4166129637911711, 7, [2, 5, 7, 1520543, 39141371]),
    (4166129637913043, 2, [2, 2083064818956521]),
    (8332259275823309, 2, [2, 2, 7, 523213, 568756297]),
    (8332259275823423, 5, [2, 4166129637911711]),
    (16664518551645053, 2, [2, 2, 11, 2276537, 166366309]),
    (16664518551646619, 2, [2, 8332259275823309]),
    (33329037103289699, 2, [2, 79, 389, 50111, 10821389]),
    (33329037103290107, 2, [2, 16664518551645053]),
    (66658074206579249, 3, [2, 2, 2, 2, 67, 229, 23509, 11550169]),
    (66658074206579399, 11, [2, 33329037103289699]),
    (133316148413156561, 3, [2, 2, 2, 2, 5, 647, 2575659745231]),
    (133316148413158499, 2, [2, 66658074206579249]),
    (266632296826312421, 2, [2, 2, 5, 311, 42866928750211]),
    (266632296826313123, 2, [2, 133316148413156561]),
    (533264593652624651, 2, [2, 5, 5, 107, 347, 287249639717]),
    (533264593652624843, 2, [2, 266632296826312421]),
    (1066529187305247773, 2, [2, 2, 1831, 145621134257953]),
    (1066529187305249303, 5, [2, 533264593652624651]),
    (2133058374610493831, 7, [2, 5, 19, 29, 157, 54949, 44873681]),
    (2133058374610495547, 2, [2, 1066529187305247773]),
    (4266116749220985413, 2, [2, 2, 13, 41, 4911551, 407405491]),
    (4266116749220987663, 5, [2, 2133058374610493831]),
    (8532233498441966051, 2, [2, 5, 5, 443, 10082363, 38205569]),
    (8532233498441970827, 2, [2, 4266116749220985413]),
    (17064466996883926811, 2, [2, 5, 1301, 3853, 54001, 6303977]),
    (17064466996883932103, 5, [2, 8532233498441966051]),
    (34128933993767853623, 5, [2, 17064466996883926811])
  ]

private def certPrimes : List ℕ := lucasCerts.map Prod.fst

private lemma lucasCerts_chk :
    lucasCerts.all (fun e =>
      1 < e.1 && e.1 - 1 == e.2.2.prod &&
      modPow e.2.1 (e.1 - 1) e.1 == 1 &&
      e.2.2.all (fun q => (q ∈ smallPrimesUsed || q ∈ certPrimes) && modPow e.2.1 ((e.1 - 1) / q) e.1 != 1)) = true := by
  decide +kernel

private lemma certs_all_prime : ∀ p : ℕ, p ∈ certPrimes → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    dsimp only [certPrimes] at hp
    rw [List.mem_map] at hp
    obtain ⟨e, he_mem, rfl⟩ := hp
    have hall := lucasCerts_chk
    rw [List.all_eq_true] at hall
    have he := hall e he_mem
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne] at he
    obtain ⟨⟨⟨hgt1, hfact⟩, hone⟩, hrest⟩ := he
    refine checked_lucas_fast e.1 e.2.1 e.2.2 hgt1 hfact (fun q hq => ?_) hone (fun q hq => (hrest q hq).2)
    rcases (hrest q hq).1 with hsm | hcert
    · exact smallPrimesUsed_ok q hsm
    · have hqdvd : q ∣ e.2.2.prod := List.dvd_prod hq
      rw [← hfact] at hqdvd
      have hqle : q ≤ e.1 - 1 := Nat.le_of_dvd (by omega) hqdvd
      exact ih q (by omega) hcert

private lemma prime_of_cert (p : ℕ) (h : (p ∈ smallPrimesUsed || p ∈ certPrimes) = true) :
    Nat.Prime p := by
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with hs | hc
  · exact smallPrimesUsed_ok p hs
  · exact certs_all_prime p hc

-- 2. Certified safe prime doubling chain from 1019 to 34128933993767853623 (> 2^64)

private def safeChainTail : List ℕ :=
  [
    2027,
    4007,
    7823,
    15383,
    30539,
    60899,
    121559,
    242807,
    485363,
    970247,
    1940123,
    3880139,
    7760183,
    15520343,
    31040459,
    62080463,
    124160627,
    248320979,
    496641863,
    993283367,
    1986566507,
    3973131599,
    7946262887,
    15892524707,
    31785048227,
    63570095027,
    127140188039,
    254280374303,
    508560748427,
    1017121495343,
    2034242989859,
    4068485976707,
    8136971950187,
    16273943899859,
    32547887797043,
    65095775594027,
    130191551185439,
    260383102370627,
    520766204740427,
    1041532409479847,
    2083064818957103,
    4166129637913043,
    8332259275823423,
    16664518551646619,
    33329037103290107,
    66658074206579399,
    133316148413158499,
    266632296826313123,
    533264593652624843,
    1066529187305249303,
    2133058374610495547,
    4266116749220987663,
    8532233498441970827,
    17064466996883932103,
    34128933993767853623
  ]

private def safeChain : List ℕ := 1019 :: safeChainTail

private lemma safeChain_isSafe : ∀ p ∈ safeChain, IsSafePrime p := by
  intro p hp
  have hchk : safeChain.all (fun x =>
      (x ∈ smallPrimesUsed || x ∈ certPrimes) &&
      (((x - 1) / 2) ∈ smallPrimesUsed || ((x - 1) / 2) ∈ certPrimes)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk p hp
  rw [Bool.and_eq_true] at hok
  exact ⟨prime_of_cert p hok.1, prime_of_cert ((p - 1) / 2) hok.2⟩

private def safeChainOk : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
      if a < b && b < 2 * a then safeChainOk b rest else false

private lemma safeChain_ok : safeChainOk 1019 safeChainTail = true := by
  decide +kernel

private lemma safeChain_last :
    (1019 :: safeChainTail).getLast (List.cons_ne_nil _ _) = 34128933993767853623 := by
  decide +kernel

private lemma exists_safe_of_chain (a0 : ℕ) (L : List ℕ)
    (hL : safeChainOk a0 L = true)
    (hlast : (a0 :: L).getLast (List.cons_ne_nil _ _) = 34128933993767853623)
    (hsafe : ∀ q ∈ a0 :: L, IsSafePrime q)
    (n : ℕ) (ha0 : a0 ≤ n) (hn : n < 34128933993767853623) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  induction L generalizing a0 with
  | nil =>
    simp at hlast
    omega
  | cons b rest ih =>
    dsimp only [safeChainOk] at hL
    split_ifs at hL with hab
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hab
    by_cases hnb : n < b
    · exact ⟨b, hnb, by omega, hsafe b (by simp)⟩
    · have ha_last : (b :: rest).getLast (List.cons_ne_nil _ _) = 34128933993767853623 := by
        simpa [List.getLast_cons] using hlast
      exact ih b hL ha_last (fun q hq => hsafe q (by simp [hq])) (by omega)

-- 3. Mod-24 congruence for safe primes > 7

private lemma safe_prime_mod_24 {q : ℕ} (hq7 : 7 < q) (hsafe : IsSafePrime q) :
    q % 24 = 11 ∨ q % 24 = 23 := by
  rcases hsafe with ⟨hq_prime, hr_prime⟩
  set r := (q - 1) / 2
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hqr : q = 2 * r + 1 := by omega
  have hr3 : 3 < r := by omega
  have hr_odd : r % 2 = 1 := by
    rcases hr_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hr_mod3_ne0 : r % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
    rcases hr_prime.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have hr_mod3_ne1 : r % 3 ≠ 1 := by
    intro h1
    have hq0 : q % 3 = 0 := by omega
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq0
    rcases hq_prime.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  omega

-- 4. Open frontier hypotheses: safe-prime doubling above 2^64 split mod 24

def H1 : Prop :=
  ∀ q : ℕ, 2 ^ 64 < q → IsSafePrime q → q % 24 = 11 →
    ∃ p : ℕ, q < p ∧ p < 2 * q ∧ IsSafePrime p

def H2 : Prop :=
  ∀ q : ℕ, 2 ^ 64 < q → IsSafePrime q → q % 24 = 23 →
    ∃ p : ℕ, q < p ∧ p < 2 * q ∧ IsSafePrime p

theorem main : H1 → H2 → OMA.R_oeis_a005385_R1.H2 := by
  classical
  intro h1 h2 n hn
  by_cases hlt : n < 34128933993767853623
  · by_cases h1019 : n < 1019
    · refine ⟨1019, h1019, by omega, safeChain_isSafe 1019 (by simp [safeChain])⟩
    · exact exists_safe_of_chain 1019 safeChainTail safeChain_ok safeChain_last safeChain_isSafe n
        (by omega) hlt
  · have hn_ge : 34128933993767853623 ≤ n := by omega
    set S := (Finset.Icc 34128933993767853623 n).filter IsSafePrime
    have htop_safe : IsSafePrime 34128933993767853623 := by
      rw [← safeChain_last]
      exact safeChain_isSafe _ (List.getLast_mem (List.cons_ne_nil _ _))
    have hne : S.Nonempty := ⟨34128933993767853623, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn_ge⟩, htop_safe⟩⟩
    set q := S.max' hne
    have hq_mem : q ∈ S := Finset.max'_mem S hne
    have hq_bounds : 34128933993767853623 ≤ q ∧ q ≤ n := Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1
    have hq_safe : IsSafePrime q := (Finset.mem_filter.mp hq_mem).2
    have hq_pow : 2 ^ 64 < q := by
      have : (2 ^ 64 : ℕ) < 34128933993767853623 := by decide
      omega
    have hq7 : 7 < q := by omega
    have hstep : ∃ p : ℕ, q < p ∧ p < 2 * q ∧ IsSafePrime p := by
      rcases safe_prime_mod_24 hq7 hq_safe with hm11 | hm23
      · exact h1 q hq_pow hq_safe hm11
      · exact h2 q hq_pow hq_safe hm23
    obtain ⟨p, hqp, hp2q, hpsafe⟩ := hstep
    have hnp : n < p := by
      by_contra hle
      have hp_mem : p ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpsafe⟩
      have := Finset.le_max' S p hp_mem
      omega
    exact ⟨p, hnp, by omega, hpsafe⟩

end OMA.R_oeis_a005385_R1_H2_R1
