import OMAReductions.R_oeis_a325480_R1

-- Credit: @eltociear
-- For each remaining index 6 ≤ i < 37 (n = i + 3 consecutive integers starting at the listed term m), the product m(m+1)…(m+n-1) divides (∏ q∈P q)^E for an explicit set P of at most n primes (the primes dividing the product) and a uniform exponent E; the reduction's certificate lemma mem_S_of_dvd_prod then gives m ∈ S n. Each divisibility is checked by decide +kernel.

namespace EltQ_oeis_a325480_R1

open OMA.S_oeis_a325480 OMA.R_oeis_a325480_R1

theorem keyA : ∀ i : ℕ, 6 ≤ i → i < terms.length → terms.getD i 0 ∈ S (i + 3) := by
  intro i h6 hlt
  have hlen : terms.length = 37 := rfl
  rw [hlen] at hlt
  interval_cases i
  · exact mem_S_of_dvd_prod (m := 120) (by norm_num) {2,3,5,7,11,31,41,61,127} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 14) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 120) (by norm_num) {2,3,5,7,11,31,41,43,61,127} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 14) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 125) (by norm_num) {2,3,5,7,11,13,19,43,67,127,131} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 12) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 189) (by norm_num) {2,3,5,7,11,13,19,97,191,193,197,199} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 14) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 240) (by norm_num) {2,3,5,7,11,13,19,31,41,61,83,241,251} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 14) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 240) (by norm_num) {2,3,5,7,11,13,19,23,31,41,61,83,241,251} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 14) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 350) (by norm_num) {2,3,5,7,11,13,17,19,59,71,89,179,181,353,359} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 16) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 350) (by norm_num) {2,3,5,7,11,13,17,19,59,71,73,89,179,181,353,359} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 16) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 350) (by norm_num) {2,3,5,7,11,13,17,19,59,61,71,73,89,179,181,353,359} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 17) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 350) (by norm_num) {2,3,5,7,11,13,17,19,59,61,71,73,89,179,181,353,359,367} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 17) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 374) (by norm_num) {2,3,5,7,11,13,17,19,23,29,43,47,97,127,191,193,379,383,389} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 22) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 494) (by norm_num) {2,3,5,7,11,13,17,19,23,31,71,73,83,101,127,167,251,499,503,509} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 25) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 494) (by norm_num) {2,3,5,7,11,13,17,19,23,31,71,73,83,101,127,167,251,257,499,503,509} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 26) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 714) (by norm_num) {2,3,5,7,11,13,17,19,29,43,61,73,103,179,181,239,241,359,367,719,727,733} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 19) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 714) (by norm_num) {2,3,5,7,11,13,17,19,23,29,43,61,73,103,179,181,239,241,359,367,719,727,733} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 24) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 714) (by norm_num) {2,3,5,7,11,13,17,19,23,29,43,61,67,73,103,179,181,239,241,359,367,719,727,733} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 24) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 714) (by norm_num) {2,3,5,7,11,13,17,19,23,29,41,43,61,67,73,103,179,181,239,241,359,367,719,727,733} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 25) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 825) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,47,53,59,83,139,167,211,277,281,283,419,421,827,829,839} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 26) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 832) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,47,53,61,71,107,139,167,211,281,283,419,421,839,853,857} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 29) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1078) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,47,61,73,83,109,137,157,181,271,367,541,547,1087,1091,1093,1097,1103} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 29) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1078) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,47,61,73,79,83,109,137,157,181,271,367,541,547,1087,1091,1093,1097,1103} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 30) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1078) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,41,47,61,73,79,83,109,137,157,181,271,367,541,547,1087,1091,1093,1097,1103} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 30) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1078) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,41,47,61,73,79,83,109,137,157,181,271,277,367,541,547,1087,1091,1093,1097,1103} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 32) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1425) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,41,53,97,103,131,179,181,239,241,359,479,719,727,1427,1429,1433,1439,1447,1451,1453} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 31) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1440) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,61,73,97,103,113,131,163,181,241,293,367,487,727,733,1447,1451,1453,1459,1471} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 37) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1440) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,61,73,97,103,113,131,163,181,241,293,367,487,491,727,733,1447,1451,1453,1459,1471} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 37) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 1856) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,41,47,59,67,89,157,233,269,311,313,373,467,619,929,937,941,1861,1867,1871,1873,1877,1879,1889} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 38) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 2175) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,59,61,71,73,109,137,157,199,311,313,367,439,547,727,733,1091,1093,1097,1103,2179,2203,2207} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 39) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 2175) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,59,61,67,71,73,109,137,157,199,311,313,367,439,547,727,733,1091,1093,1097,1103,2179,2203,2207} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 39) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 2175) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,59,61,67,71,73,79,109,137,157,199,311,313,367,439,547,727,733,1091,1093,1097,1103,2179,2203,2207} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 41) (by decide +kernel)
  · exact mem_S_of_dvd_prod (m := 2175) (by norm_num) {2,3,5,7,11,13,17,19,23,29,31,37,43,47,59,61,67,71,73,79,109,137,157,199,311,313,367,439,547,727,733,1091,1093,1097,1103,2179,2203,2207,2213} (by decide)
      (by intro q hq; fin_cases hq <;> norm_num) (fun _ => 41) (by decide +kernel)

end EltQ_oeis_a325480_R1

theorem OMA.solution : OMA.R_oeis_a325480_R1.H1 := EltQ_oeis_a325480_R1.keyA
