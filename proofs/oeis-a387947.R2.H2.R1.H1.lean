import OMAReductions.R_oeis_a387947_R2_H2_R1

-- Step oeis-a387947.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a387947.R2.H2.R1
-- Credit: @josusanmartin
-- Every even n from 102 to 3000 has n + 2 a sum of two distinct primes, so the hypothesis fails; explicit pairs are exhibited.

lemma oma_c101 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 400) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨101, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨103, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨107, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨109, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨109, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨113, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨113, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨113, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨109, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨113, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨109, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨127, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨127, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨131, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨131, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨131, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨137, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨139, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨139, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨139, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨137, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨139, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨149, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨151, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨151, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨151, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨157, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨157, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨163, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨167, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨167, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨167, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨173, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨173, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨173, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨179, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨181, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨181, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨181, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨179, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨181, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨191, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨193, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨197, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨199, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨199, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨199, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨197, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨199, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨199, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨211, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨211, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨211, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨197, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨211, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨211, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨223, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨227, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨229, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨229, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨233, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨233, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨233, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨239, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨241, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨241, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨241, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨239, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨241, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨251, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨251, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨251, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨257, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨257, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨257, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨263, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨263, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨263, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨269, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨271, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨271, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨271, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨277, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨281, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨283, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨283, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨283, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨281, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨283, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨293, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨293, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨293, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨283, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨293, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨293, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨277, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨307, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨311, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨313, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨313, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨313, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨331, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨331, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨331, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨337, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨337, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨337, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨317, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨337, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨347, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨349, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨349, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨353, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨353, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨353, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨359, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨359, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨359, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨349, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨367, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨367, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨367, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨373, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨373, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨373, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨379, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨379, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨383, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨383, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨389, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨389, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨389, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨379, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨397, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c401 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 700) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨401, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨401, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨401, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨397, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨409, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨409, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨409, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨401, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨409, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨419, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨421, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨421, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨421, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨419, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨421, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨431, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨433, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨433, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨433, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨439, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨439, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨443, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨443, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨443, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨449, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨449, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨449, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨439, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨457, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨457, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨461, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨463, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨463, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨467, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨467, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨467, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨463, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨467, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨467, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨479, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨479, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨479, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨457, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨487, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨487, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨491, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨491, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨491, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨487, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨499, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨499, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨503, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨503, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨503, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨499, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨521, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨521, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨521, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨523, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨541, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨541, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨541, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨547, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨547, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨547, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨509, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨547, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨557, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨557, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨557, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨563, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨563, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨563, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨569, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨571, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨571, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨571, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨577, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨577, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨577, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨569, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨577, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨587, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨587, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨587, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨593, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨593, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨593, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨599, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨601, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨601, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨601, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨607, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨607, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨607, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨613, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨613, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨617, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨619, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨619, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨619, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨617, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨619, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨619, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨631, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨631, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨631, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨617, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨631, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨641, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨643, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨643, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨647, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨647, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨647, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨653, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨653, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨653, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨659, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨661, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨661, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨661, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨659, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨661, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨661, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨673, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨673, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨677, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨677, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨677, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨683, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨683, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨683, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨673, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨691, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨691, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨691, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨683, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨691, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c701 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 1000) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨701, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨701, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨701, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨691, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨709, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨709, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨709, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨701, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨709, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨719, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨719, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨719, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨709, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨727, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨727, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨727, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨733, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨733, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨733, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨739, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨739, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨743, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨743, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨743, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨739, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨751, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨751, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨751, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨757, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨757, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨761, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨761, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨761, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨757, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨769, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨769, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨769, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨769, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨787, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨787, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨787, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨773, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨787, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨797, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨797, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨797, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨787, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨797, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨797, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨809, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨811, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨811, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨811, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨809, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨811, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨821, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨823, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨823, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨827, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨829, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨829, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨829, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨827, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨829, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨839, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨839, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨839, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨829, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨839, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨839, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨823, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨853, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨853, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨857, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨859, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨859, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨863, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨863, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨863, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨859, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨863, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨863, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨859, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨877, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨877, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨881, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨883, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨883, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨883, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨883, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨887, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨877, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨907, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨907, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨911, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨911, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨911, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨907, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨911, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨929, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨929, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨929, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨937, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨937, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨941, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨941, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨941, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨947, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨947, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨947, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨953, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨953, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨953, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨953, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨953, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨937, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨967, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨967, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨971, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨971, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨971, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨977, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨977, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨977, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨983, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨983, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨983, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨919, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨991, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨991, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨991, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨997, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨997, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1300) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨997, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨983, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨997, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨997, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1009, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1009, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1013, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1013, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1013, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1019, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1021, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1021, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1021, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1019, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1021, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1031, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1033, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1033, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1033, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1039, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1039, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1039, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1031, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1039, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1049, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1051, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1051, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1051, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1049, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1051, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1061, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1063, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1063, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1063, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1061, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1061, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1069, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1087, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1087, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1091, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1093, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1093, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1097, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1097, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1097, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1103, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1103, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1109, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1109, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1109, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1087, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1117, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1117, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1117, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1123, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1123, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1123, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1109, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1103, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1109, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1129, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1151, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1153, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1153, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1153, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1151, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1153, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1163, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1163, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1153, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1171, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1171, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1171, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1163, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1171, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1181, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1181, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1181, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1187, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1187, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1187, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1193, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1193, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1171, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1201, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1201, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1201, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1193, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1201, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1201, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1213, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1213, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1217, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1217, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1217, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1223, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1223, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1229, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1231, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1231, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1231, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1229, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1249, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1249, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1249, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1229, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1249, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1249, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1237, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1259, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1277, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1279, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1279, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1283, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1283, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1283, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1289, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1291, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1291, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1291, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1297, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1297, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c1301 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1600) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨1301, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1303, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1303, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1303, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1319, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1319, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1319, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1319, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1307, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1327, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1319, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1361, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1361, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1361, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1367, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1367, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1367, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1373, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1373, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1373, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1321, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1373, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1373, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1399, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1399, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1399, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1367, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1399, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1409, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1409, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1409, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1399, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1409, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1409, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1381, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1423, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1423, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1427, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1429, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1429, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1433, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1433, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1433, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1439, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1439, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1439, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1429, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1447, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1447, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1451, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1453, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1453, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1453, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1459, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1459, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1459, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1451, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1459, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1459, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1471, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1471, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1471, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1451, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1471, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1481, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1483, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1483, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1487, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1489, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1489, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1493, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1493, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1493, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1499, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1499, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1499, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1489, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1499, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1499, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1511, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1511, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1511, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1489, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1511, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1511, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1523, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1523, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1523, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1489, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1531, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1531, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1531, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1523, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1531, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1531, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1543, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1543, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1543, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1549, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1549, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1553, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1553, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1553, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1559, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1559, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1559, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1549, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1567, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1567, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1571, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1571, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1571, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1567, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1579, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1579, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1583, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1583, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1583, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1579, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1583, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1583, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1579, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1597, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1597, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c1601 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1900) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨1601, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1601, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1601, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1607, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1609, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1609, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1613, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1613, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1613, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1619, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1621, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1621, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1621, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1619, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1621, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1637, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1627, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1657, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1657, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1657, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1663, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1663, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1667, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1667, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1667, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1667, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1669, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1663, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1693, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1693, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1697, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1699, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1699, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1699, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1697, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1699, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1709, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1709, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1709, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1699, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1709, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1709, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1721, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1723, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1723, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1723, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1721, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1723, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1733, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1733, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1733, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1723, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1741, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1741, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1741, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1747, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1747, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1747, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1753, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1753, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1753, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1721, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1733, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1759, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1777, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1777, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1777, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1783, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1783, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1787, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1787, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1787, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1811, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1811, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1811, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1811, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1811, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1823, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1823, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1823, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1801, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1823, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1823, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1847, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1847, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1847, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1789, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1847, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1847, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1831, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1861, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1861, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1861, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1867, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1867, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1871, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1873, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1873, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1877, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1877, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1889, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1889, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1889, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1889, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1889, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c1901 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 2200) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨1901, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1901, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1901, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1907, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1907, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1907, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1879, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1867, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1913, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1931, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1931, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1931, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1933, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1949, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1949, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1949, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1949, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1973, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1973, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1973, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1979, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1979, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1979, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1951, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1987, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1987, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1987, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1993, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1993, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1997, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1999, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1999, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2003, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2003, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2003, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨1999, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2011, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2011, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2011, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2003, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2027, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2029, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2029, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2029, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2027, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2029, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2029, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2053, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2053, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2053, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2039, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2053, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2063, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2063, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2063, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2069, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2069, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2069, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2017, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2069, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2069, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2081, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2083, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2083, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2087, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2089, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2089, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2089, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2087, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2089, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2099, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2099, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2099, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2089, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2099, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2099, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2111, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2111, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2111, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2113, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2129, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2131, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2131, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2131, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2137, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2137, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2141, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2143, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2143, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2143, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2141, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2143, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2143, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2141, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2153, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2179, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c2201 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2500) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨2161, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2203, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2203, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2207, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2207, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2207, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2213, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2213, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2213, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2203, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2213, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2213, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2221, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2237, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2239, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2239, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2243, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2243, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2243, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2239, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2243, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2243, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2251, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2267, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2269, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2269, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2273, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2273, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2273, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2269, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2281, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2281, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2281, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2287, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2287, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2287, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2293, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2293, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2297, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2297, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2297, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2293, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2297, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2297, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2309, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2309, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2309, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2309, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2311, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2333, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2333, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2333, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2339, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2341, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2341, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2341, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2347, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2347, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2351, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2351, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2351, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2357, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2357, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2357, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2347, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2357, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2357, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2341, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2371, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2371, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2371, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2377, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2377, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2381, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2383, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2383, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2389, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2389, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2393, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2393, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2393, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2399, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2399, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2399, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2389, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2399, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2399, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2411, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2411, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2411, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2417, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2417, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2417, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2423, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2423, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2423, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2389, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2423, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2423, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2377, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2437, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2437, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2441, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2441, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2441, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2447, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2447, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2447, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2437, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2447, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2447, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2459, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2459, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2459, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2437, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2467, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2467, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2467, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2467, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c2501 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2800) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨2473, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2459, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2503, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2521, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2521, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2521, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2477, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2521, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2531, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2531, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2531, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2521, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2539, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2539, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2543, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2543, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2543, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2549, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2551, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2551, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2551, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2549, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2549, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2549, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2579, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2579, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2579, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2579, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2579, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2591, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2591, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2591, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2593, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2609, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2609, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2609, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2557, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2617, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2617, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2621, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2621, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2621, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2617, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2621, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2621, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2539, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2617, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2647, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2647, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2647, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2633, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2647, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2657, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2659, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2659, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2663, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2663, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2663, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2659, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2671, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2671, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2671, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2677, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2677, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2677, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2683, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2683, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2687, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2689, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2689, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2693, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2693, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2693, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2699, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2699, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2699, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2689, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2707, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2707, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2711, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2713, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2713, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2713, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2719, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2719, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2719, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2711, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2719, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2729, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2731, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2731, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2731, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2729, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2731, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2741, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2741, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2741, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2731, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2749, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2749, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2749, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2749, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2767, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2767, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2767, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2753, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2767, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2777, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2777, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2777, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2767, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2777, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2777, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2789, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2791, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2791, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2791, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2797, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2797, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg

lemma oma_c2801 (n : ℕ) (hlo : 2801 ≤ n) (hhi : n ≤ 3000) (he : Even n) (hg : ¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact absurd he (by decide)
  · exact absurd ⟨2801, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2801, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2801, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2819, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2819, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2819, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2797, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2819, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2819, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2803, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2833, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2833, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2837, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2837, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2837, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2843, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2843, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2843, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2833, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2851, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2851, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2851, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2857, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2857, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2857, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2857, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2861, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2879, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2879, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2879, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2857, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2887, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2887, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2887, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2879, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2887, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2897, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2897, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2897, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2903, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2903, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2903, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2909, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2909, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2909, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2887, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2909, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2927, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2927, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2927, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2927, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2927, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2939, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2939, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2939, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2939, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2939, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2917, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2953, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2953, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2957, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2957, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2957, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2963, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2963, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2963, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2969, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2969, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2969, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2969, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2953, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2969, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2971, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg
  · exact absurd he (by decide)
  · exact absurd ⟨2999, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hg


theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R1.H1 := by
  intro n h100 he hg h3000
  by_cases hc0 : n ≤ 400
  · exact oma_c101 n (by omega) hc0 he hg
  by_cases hc1 : n ≤ 700
  · exact oma_c401 n (by omega) hc1 he hg
  by_cases hc2 : n ≤ 1000
  · exact oma_c701 n (by omega) hc2 he hg
  by_cases hc3 : n ≤ 1300
  · exact oma_c1001 n (by omega) hc3 he hg
  by_cases hc4 : n ≤ 1600
  · exact oma_c1301 n (by omega) hc4 he hg
  by_cases hc5 : n ≤ 1900
  · exact oma_c1601 n (by omega) hc5 he hg
  by_cases hc6 : n ≤ 2200
  · exact oma_c1901 n (by omega) hc6 he hg
  by_cases hc7 : n ≤ 2500
  · exact oma_c2201 n (by omega) hc7 he hg
  by_cases hc8 : n ≤ 2800
  · exact oma_c2501 n (by omega) hc8 he hg
  exact oma_c2801 n (by omega) (by omega) he hg
