import OMAReductions.R_oeis_a054925_R1
import Mathlib

/-! Step H1 of oeis-a054925.R1: for 11 < n ≤ 100 there is a prime p with a n < p ≤ a (n + 1),
where a n = (n * (n - 1) + 3) / 4. An explicit prime is given for each n. -/

theorem OMA.solution : OMA.R_oeis_a054925_R1.H1 := by
  intro n h1 h2
  unfold OMA.S_oeis_a054925.a
  interval_cases n
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, by norm_num, by norm_num, by norm_num⟩
