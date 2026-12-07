import OMAReductions.R_oeis_a218797_R1_H2_R1

-- Step oeis-a218797.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a218797.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 1715 ≤ n → 1828 < n → n ≤ 1978 →     ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧         Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

-- Fix the smallest prime at 3. The remaining two primes can be chosen
-- distinct and at least 997, through fifty inputs beyond the requested range.
private def paired (n : ℕ) : Prop :=
  ∃ q : ℕ, let r := 2*n-4-q
    997 ≤ q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ Nat.Prime (9 + q^2 + r^2)

private lemma segment1829 (n : ℕ) (lo : 1829 ≤ n) (hi : n ≤ 1838) : paired n := by
  interval_cases n
  · exact ⟨1823, by norm_num⟩
  · exact ⟨1723, by norm_num⟩
  · exact ⟨1787, by norm_num⟩
  · exact ⟨1759, by norm_num⟩
  · exact ⟨1291, by norm_num⟩
  · exact ⟨1733, by norm_num⟩
  · exact ⟨1669, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1697, by norm_num⟩
  · exact ⟨1669, by norm_num⟩

private lemma segment1839 (n : ℕ) (lo : 1839 ≤ n) (hi : n ≤ 1848) : paired n := by
  interval_cases n
  · exact ⟨1801, by norm_num⟩
  · exact ⟨1433, by norm_num⟩
  · exact ⟨1831, by norm_num⟩
  · exact ⟨1627, by norm_num⟩
  · exact ⟨1409, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨1607, by norm_num⟩
  · exact ⟨1811, by norm_num⟩
  · exact ⟨1831, by norm_num⟩

private lemma segment1849 (n : ℕ) (lo : 1849 ≤ n) (hi : n ≤ 1858) : paired n := by
  interval_cases n
  · exact ⟨1787, by norm_num⟩
  · exact ⟨1709, by norm_num⟩
  · exact ⟨1699, by norm_num⟩
  · exact ⟨1787, by norm_num⟩
  · exact ⟨1451, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨1433, by norm_num⟩
  · exact ⟨1801, by norm_num⟩
  · exact ⟨1693, by norm_num⟩
  · exact ⟨1613, by norm_num⟩

private lemma segment1859 (n : ℕ) (lo : 1859 ≤ n) (hi : n ≤ 1868) : paired n := by
  interval_cases n
  · exact ⟨1801, by norm_num⟩
  · exact ⟨1423, by norm_num⟩
  · exact ⟨1109, by norm_num⟩
  · exact ⟨1847, by norm_num⟩
  · exact ⟨1471, by norm_num⟩
  · exact ⟨1847, by norm_num⟩
  · exact ⟨1627, by norm_num⟩
  · exact ⟨1549, by norm_num⟩
  · exact ⟨1319, by norm_num⟩
  · exact ⟨1783, by norm_num⟩

private lemma segment1869 (n : ℕ) (lo : 1869 ≤ n) (hi : n ≤ 1878) : paired n := by
  interval_cases n
  · exact ⟨1783, by norm_num⟩
  · exact ⟨1823, by norm_num⟩
  · exact ⟨1831, by norm_num⟩
  · exact ⟨1657, by norm_num⟩
  · exact ⟨1499, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1663, by norm_num⟩
  · exact ⟨1847, by norm_num⟩
  · exact ⟨1777, by norm_num⟩
  · exact ⟨1753, by norm_num⟩

private lemma segment1879 (n : ℕ) (lo : 1879 ≤ n) (hi : n ≤ 1888) : paired n := by
  interval_cases n
  · exact ⟨1667, by norm_num⟩
  · exact ⟨1759, by norm_num⟩
  · exact ⟨1621, by norm_num⟩
  · exact ⟨1151, by norm_num⟩
  · exact ⟨1559, by norm_num⟩
  · exact ⟨1831, by norm_num⟩
  · exact ⟨1667, by norm_num⟩
  · exact ⟨1657, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨1871, by norm_num⟩

private lemma segment1889 (n : ℕ) (lo : 1889 ≤ n) (hi : n ≤ 1898) : paired n := by
  interval_cases n
  · exact ⟨997, by norm_num⟩
  · exact ⟨1783, by norm_num⟩
  · exact ⟨1319, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1831, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1873, by norm_num⟩
  · exact ⟨1321, by norm_num⟩
  · exact ⟨1553, by norm_num⟩
  · exact ⟨1879, by norm_num⟩

private lemma segment1899 (n : ℕ) (lo : 1899 ≤ n) (hi : n ≤ 1908) : paired n := by
  interval_cases n
  · exact ⟨1777, by norm_num⟩
  · exact ⟨1733, by norm_num⟩
  · exact ⟨1487, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1193, by norm_num⟩
  · exact ⟨1873, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1747, by norm_num⟩
  · exact ⟨1723, by norm_num⟩

private lemma segment1909 (n : ℕ) (lo : 1909 ≤ n) (hi : n ≤ 1918) : paired n := by
  interval_cases n
  · exact ⟨1901, by norm_num⟩
  · exact ⟨1747, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1889, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1831, by norm_num⟩
  · exact ⟨1787, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1747, by norm_num⟩
  · exact ⟨1433, by norm_num⟩

private lemma segment1919 (n : ℕ) (lo : 1919 ≤ n) (hi : n ≤ 1928) : paired n := by
  interval_cases n
  · exact ⟨1847, by norm_num⟩
  · exact ⟨1747, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1459, by norm_num⟩
  · exact ⟨1733, by norm_num⟩
  · exact ⟨1783, by norm_num⟩
  · exact ⟨1669, by norm_num⟩
  · exact ⟨1721, by norm_num⟩
  · exact ⟨1879, by norm_num⟩

private lemma segment1929 (n : ℕ) (lo : 1929 ≤ n) (hi : n ≤ 1938) : paired n := by
  interval_cases n
  · exact ⟨1801, by norm_num⟩
  · exact ⟨1619, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1777, by norm_num⟩
  · exact ⟨1913, by norm_num⟩
  · exact ⟨1913, by norm_num⟩
  · exact ⟨1777, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1621, by norm_num⟩

private lemma segment1939 (n : ℕ) (lo : 1939 ≤ n) (hi : n ≤ 1948) : paired n := by
  interval_cases n
  · exact ⟨1523, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1741, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1613, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨1823, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1861, by norm_num⟩
  · exact ⟨1619, by norm_num⟩

private lemma segment1949 (n : ℕ) (lo : 1949 ≤ n) (hi : n ≤ 1958) : paired n := by
  interval_cases n
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1627, by norm_num⟩
  · exact ⟨1481, by norm_num⟩
  · exact ⟨1949, by norm_num⟩
  · exact ⟨1741, by norm_num⟩
  · exact ⟨1901, by norm_num⟩
  · exact ⟨1867, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1913, by norm_num⟩
  · exact ⟨1913, by norm_num⟩

private lemma segment1959 (n : ℕ) (lo : 1959 ≤ n) (hi : n ≤ 1968) : paired n := by
  interval_cases n
  · exact ⟨1201, by norm_num⟩
  · exact ⟨1223, by norm_num⟩
  · exact ⟨1931, by norm_num⟩
  · exact ⟨1933, by norm_num⟩
  · exact ⟨1949, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1579, by norm_num⟩
  · exact ⟨1319, by norm_num⟩
  · exact ⟨1951, by norm_num⟩
  · exact ⟨1933, by norm_num⟩

private lemma segment1969 (n : ℕ) (lo : 1969 ≤ n) (hi : n ≤ 1978) : paired n := by
  interval_cases n
  · exact ⟨1931, by norm_num⟩
  · exact ⟨1949, by norm_num⟩
  · exact ⟨1381, by norm_num⟩
  · exact ⟨1733, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1741, by norm_num⟩
  · exact ⟨1949, by norm_num⟩
  · exact ⟨1667, by norm_num⟩
  · exact ⟨1933, by norm_num⟩
  · exact ⟨1949, by norm_num⟩

private lemma segment1979 (n : ℕ) (lo : 1979 ≤ n) (hi : n ≤ 1988) : paired n := by
  interval_cases n
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1489, by norm_num⟩
  · exact ⟨1721, by norm_num⟩
  · exact ⟨1931, by norm_num⟩
  · exact ⟨1723, by norm_num⟩
  · exact ⟨1901, by norm_num⟩
  · exact ⟨1913, by norm_num⟩
  · exact ⟨1621, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1979, by norm_num⟩

private lemma segment1989 (n : ℕ) (lo : 1989 ≤ n) (hi : n ≤ 1998) : paired n := by
  interval_cases n
  · exact ⟨1861, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1979, by norm_num⟩
  · exact ⟨1597, by norm_num⟩
  · exact ⟨1571, by norm_num⟩
  · exact ⟨1873, by norm_num⟩
  · exact ⟨1873, by norm_num⟩
  · exact ⟨1511, by norm_num⟩
  · exact ⟨1993, by norm_num⟩
  · exact ⟨1831, by norm_num⟩

private lemma segment1999 (n : ℕ) (lo : 1999 ≤ n) (hi : n ≤ 2008) : paired n := by
  interval_cases n
  · exact ⟨1613, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1657, by norm_num⟩
  · exact ⟨1901, by norm_num⟩
  · exact ⟨1973, by norm_num⟩
  · exact ⟨1987, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1319, by norm_num⟩

private lemma segment2009 (n : ℕ) (lo : 2009 ≤ n) (hi : n ≤ 2018) : paired n := by
  interval_cases n
  · exact ⟨1901, by norm_num⟩
  · exact ⟨1999, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1879, by norm_num⟩
  · exact ⟨1933, by norm_num⟩
  · exact ⟨1871, by norm_num⟩
  · exact ⟨1823, by norm_num⟩
  · exact ⟨1999, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1871, by norm_num⟩

private lemma segment2019 (n : ℕ) (lo : 2019 ≤ n) (hi : n ≤ 2028) : paired n := by
  interval_cases n
  · exact ⟨1951, by norm_num⟩
  · exact ⟨1697, by norm_num⟩
  · exact ⟨1627, by norm_num⟩
  · exact ⟨1669, by norm_num⟩
  · exact ⟨1979, by norm_num⟩
  · exact ⟨2017, by norm_num⟩
  · exact ⟨2017, by norm_num⟩
  · exact ⟨1601, by norm_num⟩
  · exact ⟨1907, by norm_num⟩
  · exact ⟨1999, by norm_num⟩

private lemma balanced (n : ℕ) (lo : 1829 ≤ n) (hi : n ≤ 2028) : paired n := by
  by_cases h1829 : n ≤ 1838
  · exact segment1829 n (by omega) h1829
  by_cases h1839 : n ≤ 1848
  · exact segment1839 n (by omega) h1839
  by_cases h1849 : n ≤ 1858
  · exact segment1849 n (by omega) h1849
  by_cases h1859 : n ≤ 1868
  · exact segment1859 n (by omega) h1859
  by_cases h1869 : n ≤ 1878
  · exact segment1869 n (by omega) h1869
  by_cases h1879 : n ≤ 1888
  · exact segment1879 n (by omega) h1879
  by_cases h1889 : n ≤ 1898
  · exact segment1889 n (by omega) h1889
  by_cases h1899 : n ≤ 1908
  · exact segment1899 n (by omega) h1899
  by_cases h1909 : n ≤ 1918
  · exact segment1909 n (by omega) h1909
  by_cases h1919 : n ≤ 1928
  · exact segment1919 n (by omega) h1919
  by_cases h1929 : n ≤ 1938
  · exact segment1929 n (by omega) h1929
  by_cases h1939 : n ≤ 1948
  · exact segment1939 n (by omega) h1939
  by_cases h1949 : n ≤ 1958
  · exact segment1949 n (by omega) h1949
  by_cases h1959 : n ≤ 1968
  · exact segment1959 n (by omega) h1959
  by_cases h1969 : n ≤ 1978
  · exact segment1969 n (by omega) h1969
  by_cases h1979 : n ≤ 1988
  · exact segment1979 n (by omega) h1979
  by_cases h1989 : n ≤ 1998
  · exact segment1989 n (by omega) h1989
  by_cases h1999 : n ≤ 2008
  · exact segment1999 n (by omega) h1999
  by_cases h2009 : n ≤ 2018
  · exact segment2009 n (by omega) h2009
  exact segment2019 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218797_R1_H2_R1.H1 := by
  intro n _ lo hi
  obtain ⟨q, hq⟩ := balanced n lo (by omega)
  dsimp only at hq
  obtain ⟨b, lt, h, h', hs⟩ := hq
  exact ⟨3, q, 2*n-4-q, by omega, lt.le, by omega, by norm_num, h, h', hs⟩
