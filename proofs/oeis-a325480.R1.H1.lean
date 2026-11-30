import OMAReductions.R_oeis_a325480_R1

namespace A5A325480

open OMA.S_oeis_a325480 OMA.R_oeis_a325480_R1

lemma mem_6 : 120 ∈ S 9 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 31, 41, 61, 127} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 14)
  decide +kernel

lemma mem_7 : 120 ∈ S 10 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 31, 41, 43, 61, 127} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 14)
  decide +kernel

lemma mem_8 : 125 ∈ S 11 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 19, 43, 67, 127, 131} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 12)
  decide +kernel

lemma mem_9 : 189 ∈ S 12 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 19, 97, 191, 193, 197, 199} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 14)
  decide +kernel

lemma mem_10 : 240 ∈ S 13 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 19, 31, 41, 61, 83, 241, 251} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 14)
  decide +kernel

lemma mem_11 : 240 ∈ S 14 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 19, 23, 31, 41, 61, 83, 241, 251} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 14)
  decide +kernel

lemma mem_12 : 350 ∈ S 15 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 59, 71, 89, 179, 181, 353, 359} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 16)
  decide +kernel

lemma mem_13 : 350 ∈ S 16 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 59, 71, 73, 89, 179, 181, 353, 359} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 16)
  decide +kernel

lemma mem_14 : 350 ∈ S 17 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 59, 61, 71, 73, 89, 179, 181, 353, 359} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 17)
  decide +kernel

lemma mem_15 : 350 ∈ S 18 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 59, 61, 71, 73, 89, 179, 181, 353, 359, 367} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 17)
  decide +kernel

lemma mem_16 : 374 ∈ S 19 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 47, 97, 127, 191, 193, 379, 383, 389} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 22)
  decide +kernel

lemma mem_17 : 494 ∈ S 20 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 71, 73, 83, 101, 127, 167, 251, 499, 503, 509} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 25)
  decide +kernel

lemma mem_18 : 494 ∈ S 21 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 71, 73, 83, 101, 127, 167, 251, 257, 499, 503, 509} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 26)
  decide +kernel

lemma mem_19 : 714 ∈ S 22 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 29, 43, 61, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 19)
  decide +kernel

lemma mem_20 : 714 ∈ S 23 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 61, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 24)
  decide +kernel

lemma mem_21 : 714 ∈ S 24 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 61, 67, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 24)
  decide +kernel

lemma mem_22 : 714 ∈ S 25 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 61, 67, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 25)
  decide +kernel

lemma mem_23 : 825 ∈ S 26 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 53, 59, 83, 139, 167, 211, 277, 281, 283, 419, 421, 827, 829, 839} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 26)
  decide +kernel

lemma mem_24 : 832 ∈ S 27 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 53, 61, 71, 107, 139, 167, 211, 281, 283, 419, 421, 839, 853, 857} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 29)
  decide +kernel

lemma mem_25 : 1078 ∈ S 28 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 61, 73, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 29)
  decide +kernel

lemma mem_26 : 1078 ∈ S 29 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 30)
  decide +kernel

lemma mem_27 : 1078 ∈ S 30 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 30)
  decide +kernel

lemma mem_28 : 1078 ∈ S 31 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 277, 367, 541, 547, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 32)
  decide +kernel

lemma mem_29 : 1425 ∈ S 32 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 97, 103, 131, 179, 181, 239, 241, 359, 479, 719, 727, 1427, 1429, 1433, 1439, 1447, 1451, 1453} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 31)
  decide +kernel

lemma mem_30 : 1440 ∈ S 33 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 61, 73, 97, 103, 113, 131, 163, 181, 241, 293, 367, 487, 727, 733, 1447, 1451, 1453, 1459, 1471} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 37)
  decide +kernel

lemma mem_31 : 1440 ∈ S 34 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 61, 73, 97, 103, 113, 131, 163, 181, 241, 293, 367, 487, 491, 727, 733, 1447, 1451, 1453, 1459, 1471} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 37)
  decide +kernel

lemma mem_32 : 1856 ∈ S 35 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 67, 89, 157, 233, 269, 311, 313, 373, 467, 619, 929, 937, 941, 1861, 1867, 1871, 1873, 1877, 1879, 1889} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 38)
  decide +kernel

lemma mem_33 : 2175 ∈ S 36 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 71, 73, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 39)
  decide +kernel

lemma mem_34 : 2175 ∈ S 37 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 39)
  decide +kernel

lemma mem_35 : 2175 ∈ S 38 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 79, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 41)
  decide +kernel

lemma mem_36 : 2175 ∈ S 39 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 79, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207, 2213} : Finset ℕ) (by decide)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun _ => 41)
  decide +kernel

end A5A325480

theorem OMA.solution : OMA.R_oeis_a325480_R1.H1 := by
  intro i hi6 hi
  have hlen : OMA.S_oeis_a325480.terms.length = 37 := rfl
  rw [hlen] at hi
  interval_cases i
  · exact A5A325480.mem_6
  · exact A5A325480.mem_7
  · exact A5A325480.mem_8
  · exact A5A325480.mem_9
  · exact A5A325480.mem_10
  · exact A5A325480.mem_11
  · exact A5A325480.mem_12
  · exact A5A325480.mem_13
  · exact A5A325480.mem_14
  · exact A5A325480.mem_15
  · exact A5A325480.mem_16
  · exact A5A325480.mem_17
  · exact A5A325480.mem_18
  · exact A5A325480.mem_19
  · exact A5A325480.mem_20
  · exact A5A325480.mem_21
  · exact A5A325480.mem_22
  · exact A5A325480.mem_23
  · exact A5A325480.mem_24
  · exact A5A325480.mem_25
  · exact A5A325480.mem_26
  · exact A5A325480.mem_27
  · exact A5A325480.mem_28
  · exact A5A325480.mem_29
  · exact A5A325480.mem_30
  · exact A5A325480.mem_31
  · exact A5A325480.mem_32
  · exact A5A325480.mem_33
  · exact A5A325480.mem_34
  · exact A5A325480.mem_35
  · exact A5A325480.mem_36
