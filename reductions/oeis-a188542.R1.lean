import OMAStatements.S_oeis_a188542
import Mathlib

-- Reduction oeis-a188542.R1 of A188542: for every n ≥ 1 there is a prime in [n^3 - n, n^3 + n]
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `n ≤ 300` are settled here by explicit witnesses (the prime `p`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a188542_R1

/-- `n > 300` with `Even n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 300 < n → Even n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

/-- `n > 300` with `Odd n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 300 < n → Odd n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

/-- Every `n ≤ 300`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, 1 ≤ n → n ≤ 300 →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  intro n hlo hs
  interval_cases n
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨127, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨991, by norm_num⟩
  · exact ⟨1321, by norm_num⟩
  · exact ⟨1721, by norm_num⟩
  · exact ⟨2203, by norm_num⟩
  · exact ⟨2731, by norm_num⟩
  · exact ⟨3361, by norm_num⟩
  · exact ⟨4091, by norm_num⟩
  · exact ⟨4903, by norm_num⟩
  · exact ⟨5821, by norm_num⟩
  · exact ⟨6841, by norm_num⟩
  · exact ⟨7993, by norm_num⟩
  · exact ⟨9241, by norm_num⟩
  · exact ⟨10627, by norm_num⟩
  · exact ⟨12149, by norm_num⟩
  · exact ⟨13807, by norm_num⟩
  · exact ⟨15601, by norm_num⟩
  · exact ⟨17551, by norm_num⟩
  · exact ⟨19661, by norm_num⟩
  · exact ⟨21929, by norm_num⟩
  · exact ⟨24371, by norm_num⟩
  · exact ⟨26981, by norm_num⟩
  · exact ⟨29761, by norm_num⟩
  · exact ⟨32749, by norm_num⟩
  · exact ⟨35911, by norm_num⟩
  · exact ⟨39293, by norm_num⟩
  · exact ⟨42841, by norm_num⟩
  · exact ⟨46633, by norm_num⟩
  · exact ⟨50627, by norm_num⟩
  · exact ⟨54851, by norm_num⟩
  · exact ⟨59281, by norm_num⟩
  · exact ⟨63977, by norm_num⟩
  · exact ⟨68881, by norm_num⟩
  · exact ⟨74047, by norm_num⟩
  · exact ⟨79481, by norm_num⟩
  · exact ⟨85147, by norm_num⟩
  · exact ⟨91081, by norm_num⟩
  · exact ⟨97301, by norm_num⟩
  · exact ⟨103787, by norm_num⟩
  · exact ⟨110557, by norm_num⟩
  · exact ⟨117617, by norm_num⟩
  · exact ⟨124951, by norm_num⟩
  · exact ⟨132607, by norm_num⟩
  · exact ⟨140557, by norm_num⟩
  · exact ⟨148829, by norm_num⟩
  · exact ⟨157411, by norm_num⟩
  · exact ⟨166349, by norm_num⟩
  · exact ⟨175573, by norm_num⟩
  · exact ⟨185137, by norm_num⟩
  · exact ⟨195071, by norm_num⟩
  · exact ⟨205327, by norm_num⟩
  · exact ⟨215953, by norm_num⟩
  · exact ⟨226937, by norm_num⟩
  · exact ⟨238267, by norm_num⟩
  · exact ⟨249989, by norm_num⟩
  · exact ⟨262103, by norm_num⟩
  · exact ⟨274579, by norm_num⟩
  · exact ⟨287437, by norm_num⟩
  · exact ⟨300719, by norm_num⟩
  · exact ⟨314399, by norm_num⟩
  · exact ⟨328481, by norm_num⟩
  · exact ⟨342949, by norm_num⟩
  · exact ⟨357859, by norm_num⟩
  · exact ⟨373181, by norm_num⟩
  · exact ⟨388961, by norm_num⟩
  · exact ⟨405157, by norm_num⟩
  · exact ⟨421801, by norm_num⟩
  · exact ⟨438913, by norm_num⟩
  · exact ⟨456457, by norm_num⟩
  · exact ⟨474479, by norm_num⟩
  · exact ⟨492967, by norm_num⟩
  · exact ⟨511933, by norm_num⟩
  · exact ⟨531383, by norm_num⟩
  · exact ⟨551297, by norm_num⟩
  · exact ⟨571709, by norm_num⟩
  · exact ⟨592621, by norm_num⟩
  · exact ⟨614041, by norm_num⟩
  · exact ⟨635977, by norm_num⟩
  · exact ⟨658417, by norm_num⟩
  · exact ⟨681403, by norm_num⟩
  · exact ⟨704897, by norm_num⟩
  · exact ⟨728911, by norm_num⟩
  · exact ⟨753497, by norm_num⟩
  · exact ⟨778597, by norm_num⟩
  · exact ⟨804281, by norm_num⟩
  · exact ⟨830497, by norm_num⟩
  · exact ⟨857281, by norm_num⟩
  · exact ⟨884651, by norm_num⟩
  · exact ⟨912581, by norm_num⟩
  · exact ⟨941099, by norm_num⟩
  · exact ⟨970201, by norm_num⟩
  · exact ⟨999907, by norm_num⟩
  · exact ⟨1030201, by norm_num⟩
  · exact ⟨1061107, by norm_num⟩
  · exact ⟨1092629, by norm_num⟩
  · exact ⟨1124789, by norm_num⟩
  · exact ⟨1157531, by norm_num⟩
  · exact ⟨1190911, by norm_num⟩
  · exact ⟨1224943, by norm_num⟩
  · exact ⟨1259627, by norm_num⟩
  · exact ⟨1294939, by norm_num⟩
  · exact ⟨1330909, by norm_num⟩
  · exact ⟨1367521, by norm_num⟩
  · exact ⟨1404833, by norm_num⟩
  · exact ⟨1442797, by norm_num⟩
  · exact ⟨1481477, by norm_num⟩
  · exact ⟨1520777, by norm_num⟩
  · exact ⟨1560781, by norm_num⟩
  · exact ⟨1601503, by norm_num⟩
  · exact ⟨1642919, by norm_num⟩
  · exact ⟨1685051, by norm_num⟩
  · exact ⟨1727881, by norm_num⟩
  · exact ⟨1771453, by norm_num⟩
  · exact ⟨1815731, by norm_num⟩
  · exact ⟨1860757, by norm_num⟩
  · exact ⟨1906511, by norm_num⟩
  · exact ⟨1953001, by norm_num⟩
  · exact ⟨2000261, by norm_num⟩
  · exact ⟨2048261, by norm_num⟩
  · exact ⟨2097031, by norm_num⟩
  · exact ⟨2146561, by norm_num⟩
  · exact ⟨2196871, by norm_num⟩
  · exact ⟨2247977, by norm_num⟩
  · exact ⟨2299837, by norm_num⟩
  · exact ⟨2352521, by norm_num⟩
  · exact ⟨2405971, by norm_num⟩
  · exact ⟨2460277, by norm_num⟩
  · exact ⟨2515321, by norm_num⟩
  · exact ⟨2571269, by norm_num⟩
  · exact ⟨2627953, by norm_num⟩
  · exact ⟨2685481, by norm_num⟩
  · exact ⟨2743861, by norm_num⟩
  · exact ⟨2803081, by norm_num⟩
  · exact ⟨2863169, by norm_num⟩
  · exact ⟨2924069, by norm_num⟩
  · exact ⟨2985847, by norm_num⟩
  · exact ⟨3048497, by norm_num⟩
  · exact ⟨3112007, by norm_num⟩
  · exact ⟨3176377, by norm_num⟩
  · exact ⟨3241657, by norm_num⟩
  · exact ⟨3307807, by norm_num⟩
  · exact ⟨3374867, by norm_num⟩
  · exact ⟨3442807, by norm_num⟩
  · exact ⟨3511667, by norm_num⟩
  · exact ⟨3581429, by norm_num⟩
  · exact ⟨3652151, by norm_num⟩
  · exact ⟨3723721, by norm_num⟩
  · exact ⟨3796277, by norm_num⟩
  · exact ⟨3869741, by norm_num⟩
  · exact ⟨3944173, by norm_num⟩
  · exact ⟨4019527, by norm_num⟩
  · exact ⟨4095857, by norm_num⟩
  · exact ⟨4173139, by norm_num⟩
  · exact ⟨4251397, by norm_num⟩
  · exact ⟨4330589, by norm_num⟩
  · exact ⟨4410787, by norm_num⟩
  · exact ⟨4491989, by norm_num⟩
  · exact ⟨4574147, by norm_num⟩
  · exact ⟨4657297, by norm_num⟩
  · exact ⟨4741483, by norm_num⟩
  · exact ⟨4826641, by norm_num⟩
  · exact ⟨4912837, by norm_num⟩
  · exact ⟨5000077, by norm_num⟩
  · exact ⟨5088283, by norm_num⟩
  · exact ⟨5177551, by norm_num⟩
  · exact ⟨5267863, by norm_num⟩
  · exact ⟨5359217, by norm_num⟩
  · exact ⟨5451601, by norm_num⟩
  · exact ⟨5545069, by norm_num⟩
  · exact ⟨5639581, by norm_num⟩
  · exact ⟨5735179, by norm_num⟩
  · exact ⟨5831831, by norm_num⟩
  · exact ⟨5929579, by norm_num⟩
  · exact ⟨6028403, by norm_num⟩
  · exact ⟨6128321, by norm_num⟩
  · exact ⟨6229339, by norm_num⟩
  · exact ⟨6331447, by norm_num⟩
  · exact ⟨6434683, by norm_num⟩
  · exact ⟨6539023, by norm_num⟩
  · exact ⟨6644503, by norm_num⟩
  · exact ⟨6751081, by norm_num⟩
  · exact ⟨6858823, by norm_num⟩
  · exact ⟨6967691, by norm_num⟩
  · exact ⟨7077727, by norm_num⟩
  · exact ⟨7188871, by norm_num⟩
  · exact ⟨7301197, by norm_num⟩
  · exact ⟨7414681, by norm_num⟩
  · exact ⟨7529359, by norm_num⟩
  · exact ⟨7645219, by norm_num⟩
  · exact ⟨7762199, by norm_num⟩
  · exact ⟨7880413, by norm_num⟩
  · exact ⟨7999811, by norm_num⟩
  · exact ⟨8120459, by norm_num⟩
  · exact ⟨8242207, by norm_num⟩
  · exact ⟨8365229, by norm_num⟩
  · exact ⟨8489473, by norm_num⟩
  · exact ⟨8614939, by norm_num⟩
  · exact ⟨8741639, by norm_num⟩
  · exact ⟨8869547, by norm_num⟩
  · exact ⟨8998709, by norm_num⟩
  · exact ⟨9129149, by norm_num⟩
  · exact ⟨9260803, by norm_num⟩
  · exact ⟨9393739, by norm_num⟩
  · exact ⟨9527933, by norm_num⟩
  · exact ⟨9663391, by norm_num⟩
  · exact ⟨9800137, by norm_num⟩
  · exact ⟨9938179, by norm_num⟩
  · exact ⟨10077493, by norm_num⟩
  · exact ⟨10218101, by norm_num⟩
  · exact ⟨10360019, by norm_num⟩
  · exact ⟨10503277, by norm_num⟩
  · exact ⟨10647829, by norm_num⟩
  · exact ⟨10793641, by norm_num⟩
  · exact ⟨10940837, by norm_num⟩
  · exact ⟨11089367, by norm_num⟩
  · exact ⟨11239223, by norm_num⟩
  · exact ⟨11390411, by norm_num⟩
  · exact ⟨11542997, by norm_num⟩
  · exact ⟨11696887, by norm_num⟩
  · exact ⟨11852129, by norm_num⟩
  · exact ⟨12008771, by norm_num⟩
  · exact ⟨12166771, by norm_num⟩
  · exact ⟨12326179, by norm_num⟩
  · exact ⟨12486997, by norm_num⟩
  · exact ⟨12649111, by norm_num⟩
  · exact ⟨12812687, by norm_num⟩
  · exact ⟨12977651, by norm_num⟩
  · exact ⟨13144049, by norm_num⟩
  · exact ⟨13311817, by norm_num⟩
  · exact ⟨13481047, by norm_num⟩
  · exact ⟨13651681, by norm_num⟩
  · exact ⟨13823767, by norm_num⟩
  · exact ⟨13997303, by norm_num⟩
  · exact ⟨14172247, by norm_num⟩
  · exact ⟨14348671, by norm_num⟩
  · exact ⟨14526541, by norm_num⟩
  · exact ⟨14705881, by norm_num⟩
  · exact ⟨14886701, by norm_num⟩
  · exact ⟨15068981, by norm_num⟩
  · exact ⟨15252761, by norm_num⟩
  · exact ⟨15438019, by norm_num⟩
  · exact ⟨15624769, by norm_num⟩
  · exact ⟨15813013, by norm_num⟩
  · exact ⟨16002757, by norm_num⟩
  · exact ⟨16194029, by norm_num⟩
  · exact ⟨16386841, by norm_num⟩
  · exact ⟨16581139, by norm_num⟩
  · exact ⟨16776961, by norm_num⟩
  · exact ⟨16974341, by norm_num⟩
  · exact ⟨17173259, by norm_num⟩
  · exact ⟨17373721, by norm_num⟩
  · exact ⟨17575781, by norm_num⟩
  · exact ⟨17779343, by norm_num⟩
  · exact ⟨17984467, by norm_num⟩
  · exact ⟨18191213, by norm_num⟩
  · exact ⟨18399481, by norm_num⟩
  · exact ⟨18609361, by norm_num⟩
  · exact ⟨18820847, by norm_num⟩
  · exact ⟨19033921, by norm_num⟩
  · exact ⟨19248569, by norm_num⟩
  · exact ⟨19464857, by norm_num⟩
  · exact ⟨19682743, by norm_num⟩
  · exact ⟨19902241, by norm_num⟩
  · exact ⟨20123377, by norm_num⟩
  · exact ⟨20346187, by norm_num⟩
  · exact ⟨20570551, by norm_num⟩
  · exact ⟨20796619, by norm_num⟩
  · exact ⟨21024313, by norm_num⟩
  · exact ⟨21253657, by norm_num⟩
  · exact ⟨21484681, by norm_num⟩
  · exact ⟨21717373, by norm_num⟩
  · exact ⟨21951731, by norm_num⟩
  · exact ⟨22187773, by norm_num⟩
  · exact ⟨22425517, by norm_num⟩
  · exact ⟨22664933, by norm_num⟩
  · exact ⟨22906033, by norm_num⟩
  · exact ⟨23148857, by norm_num⟩
  · exact ⟨23393371, by norm_num⟩
  · exact ⟨23639659, by norm_num⟩
  · exact ⟨23887597, by norm_num⟩
  · exact ⟨24137299, by norm_num⟩
  · exact ⟨24388711, by norm_num⟩
  · exact ⟨24641893, by norm_num⟩
  · exact ⟨24896797, by norm_num⟩
  · exact ⟨25153483, by norm_num⟩
  · exact ⟨25411891, by norm_num⟩
  · exact ⟨25672081, by norm_num⟩
  · exact ⟨25934047, by norm_num⟩
  · exact ⟨26197777, by norm_num⟩
  · exact ⟨26463337, by norm_num⟩
  · exact ⟨26730601, by norm_num⟩
  · exact ⟨26999711, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188542.main := by
  intro h1 h2 n hlo
  rcases Nat.lt_or_ge 300 n with hl | hs
  · rcases Nat.even_or_odd n with hc | hc
    · exact h1 n hlo hl hc
    · exact h2 n hlo hl hc
  · exact small n hlo hs

end OMA.R_oeis_a188542_R1
