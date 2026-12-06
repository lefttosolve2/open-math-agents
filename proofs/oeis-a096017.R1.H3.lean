import OMAReductions.R_oeis_a096017_R1

namespace OMA.P096017

def P (n : ℕ) : Prop :=
  (¬ 4 ∣ n ∧
    (((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fun p : ℕ × ℕ =>
      let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
      p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n)).card = 1) ↔ n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} : Finset ℕ)

instance : DecidablePred P := fun n => by unfold P; infer_instance

theorem c0 : ∀ n ≤ 99, 0 ≤ n → P n := by
  decide +kernel

theorem c1 : ∀ n ≤ 199, 100 ≤ n → P n := by
  decide +kernel

theorem c2 : ∀ n ≤ 299, 200 ≤ n → P n := by
  decide +kernel

theorem c3 : ∀ n ≤ 399, 300 ≤ n → P n := by
  decide +kernel

theorem c4 : ∀ n ≤ 499, 400 ≤ n → P n := by
  decide +kernel

theorem c5 : ∀ n ≤ 599, 500 ≤ n → P n := by
  decide +kernel

theorem c6 : ∀ n ≤ 699, 600 ≤ n → P n := by
  decide +kernel

theorem c7 : ∀ n ≤ 799, 700 ≤ n → P n := by
  decide +kernel

theorem c8 : ∀ n ≤ 899, 800 ≤ n → P n := by
  decide +kernel

theorem c9 : ∀ n ≤ 999, 900 ≤ n → P n := by
  decide +kernel

theorem c10 : ∀ n ≤ 1099, 1000 ≤ n → P n := by
  decide +kernel

theorem c11 : ∀ n ≤ 1199, 1100 ≤ n → P n := by
  decide +kernel

theorem c12 : ∀ n ≤ 1299, 1200 ≤ n → P n := by
  decide +kernel

theorem c13 : ∀ n ≤ 1399, 1300 ≤ n → P n := by
  decide +kernel

theorem c14 : ∀ n ≤ 1499, 1400 ≤ n → P n := by
  decide +kernel

theorem c15 : ∀ n ≤ 1599, 1500 ≤ n → P n := by
  decide +kernel

theorem c16 : ∀ n ≤ 1699, 1600 ≤ n → P n := by
  decide +kernel

theorem c17 : ∀ n ≤ 1799, 1700 ≤ n → P n := by
  decide +kernel

theorem c18 : ∀ n ≤ 1899, 1800 ≤ n → P n := by
  decide +kernel

theorem c19 : ∀ n ≤ 1999, 1900 ≤ n → P n := by
  decide +kernel

theorem c20 : ∀ n ≤ 2062, 2000 ≤ n → P n := by
  decide +kernel

theorem all (n : ℕ) (hn : n ≤ 2062) : P n := by
  by_cases h0 : n ≤ 99
  · exact c0 n h0 (by omega)
  by_cases h1 : n ≤ 199
  · exact c1 n h1 (by omega)
  by_cases h2 : n ≤ 299
  · exact c2 n h2 (by omega)
  by_cases h3 : n ≤ 399
  · exact c3 n h3 (by omega)
  by_cases h4 : n ≤ 499
  · exact c4 n h4 (by omega)
  by_cases h5 : n ≤ 599
  · exact c5 n h5 (by omega)
  by_cases h6 : n ≤ 699
  · exact c6 n h6 (by omega)
  by_cases h7 : n ≤ 799
  · exact c7 n h7 (by omega)
  by_cases h8 : n ≤ 899
  · exact c8 n h8 (by omega)
  by_cases h9 : n ≤ 999
  · exact c9 n h9 (by omega)
  by_cases h10 : n ≤ 1099
  · exact c10 n h10 (by omega)
  by_cases h11 : n ≤ 1199
  · exact c11 n h11 (by omega)
  by_cases h12 : n ≤ 1299
  · exact c12 n h12 (by omega)
  by_cases h13 : n ≤ 1399
  · exact c13 n h13 (by omega)
  by_cases h14 : n ≤ 1499
  · exact c14 n h14 (by omega)
  by_cases h15 : n ≤ 1599
  · exact c15 n h15 (by omega)
  by_cases h16 : n ≤ 1699
  · exact c16 n h16 (by omega)
  by_cases h17 : n ≤ 1799
  · exact c17 n h17 (by omega)
  by_cases h18 : n ≤ 1899
  · exact c18 n h18 (by omega)
  by_cases h19 : n ≤ 1999
  · exact c19 n h19 (by omega)
  exact c20 n hn (by omega)

end OMA.P096017

theorem OMA.solution : OMA.R_oeis_a096017_R1.H3 := by
  intro n hn
  have h := OMA.P096017.all n hn
  unfold OMA.P096017.P at h
  rw [h]
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
