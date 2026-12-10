import OMAReductions.R_oeis_a087952_R1_H2_R1
import Mathlib.Tactic

/-!
# Primes congruent to one between n² and 2n²

Source: https://oeis.org/A087952
Credit: @sdloghub.

The finite certificate covers 321 ≤ n ≤ 600. Each explicit witness
is checked against the original inequalities and certified prime by Lean.
-/

namespace OMA.R_oeis_a087952_R1_H2_R1_H2_R1

private theorem covered_321 (n : ℕ) (lo : 321 ≤ n) (hi : n ≤ 340) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨107857, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨104651, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨106591, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨106273, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨107251, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨106277, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨109873, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨111521, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨108571, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨109891, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨111217, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨110557, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨114553, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨112559, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨114571, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨113233, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨119299, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨115259, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨117973, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨115601, by norm_num, by decide, by decide, by decide⟩

private theorem covered_341 (n : ℕ) (lo : 341 ≤ n) (hi : n ≤ 360) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨118669, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨117307, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨120737, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨118681, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨121441, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨121447, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨122839, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨121453, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨122849, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨122501, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨123553, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨128833, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨125669, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨126733, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨129221, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨128873, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨127807, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨132103, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨129959, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨130681, by norm_num, by decide, by decide, by decide⟩

private theorem covered_361 (n : ℕ) (lo : 361 ≤ n) (hi : n ≤ 380) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨133571, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨135389, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨132859, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨134681, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨135781, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨135787, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨137993, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨136897, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨136531, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨139121, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨145433, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨139501, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨140249, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨143243, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨142501, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨143257, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨143261, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨143263, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨144779, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨146681, by norm_num, by decide, by decide, by decide⟩

private theorem covered_381 (n : ℕ) (lo : 381 ≤ n) (hi : n ≤ 400) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨145543, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨151273, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨147073, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨147457, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨149381, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨148997, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨154027, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨153649, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨154823, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨153271, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨158747, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨154057, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨162703, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨156419, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨156421, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨156817, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨161977, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨158803, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨166783, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨160001, by norm_num, by decide, by decide, by decide⟩

private theorem covered_401 (n : ℕ) (lo : 401 ≤ n) (hi : n ≤ 420) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨170827, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨162007, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨166843, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨163621, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨164431, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨164837, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨166871, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨168913, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨169327, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨170971, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨171799, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨172217, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨175939, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨171811, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨175961, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨173473, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨175141, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨175979, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨176819, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨176401, by norm_num, by decide, by decide, by decide⟩

private theorem covered_421 (n : ℕ) (lo : 421 ≤ n) (hi : n ≤ 440) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨181031, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨179351, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨181891, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨183593, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨188701, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨181903, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨183611, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨185753, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨186187, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨184901, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨188779, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨187921, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨196583, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨188791, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨189661, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨190097, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨204517, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨193597, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨194917, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨193601, by norm_num, by decide, by decide, by decide⟩

private theorem covered_441 (n : ℕ) (lo : 441 ≤ n) (hi : n ≤ 460) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨196687, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨198017, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨200237, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨197137, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨202031, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨202931, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨200257, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨202049, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨202949, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨204301, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨205657, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨205661, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨205663, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨207479, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨207481, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨208393, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨218447, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨211597, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨216649, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨212981, by norm_num, by decide, by decide, by decide⟩

private theorem covered_461 (n : ℕ) (lo : 461 ≤ n) (hi : n ≤ 480) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨219437, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨214831, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨219463, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨215297, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨218551, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨217157, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨219491, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨220897, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨235439, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨220901, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨224197, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨224201, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨225149, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨224677, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨232751, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨227053, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨228961, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨233743, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨236627, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨231841, by norm_num, by decide, by decide, by decide⟩

private theorem covered_481 (n : ℕ) (lo : 481 ≤ n) (hi : n ≤ 500) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨236653, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨235699, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨242467, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨237161, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨236681, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨238141, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨248371, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨241561, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨239611, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨240101, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨245501, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨244033, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨244529, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨245519, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨245521, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨246017, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨250489, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨249499, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨250499, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨250501, by norm_num, by decide, by decide, by decide⟩

private theorem covered_501 (n : ℕ) (lo : 501 ≤ n) (hi : n ≤ 520) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨253507, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨256021, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨254519, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨256033, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨256541, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨258061, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨262627, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨266701, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨260609, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨261631, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨263677, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨262657, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨268813, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨265739, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨276041, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨272449, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨268841, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨268843, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨274033, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨273001, by norm_num, by decide, by decide, by decide⟩

private theorem covered_521 (n : ℕ) (lo : 521 ≤ n) (hi : n ≤ 540) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨282383, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨277183, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨278237, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨276673, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨276151, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨284041, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨279311, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨280897, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨281429, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨281431, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨282493, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨287281, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨284623, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨288361, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨291041, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨287297, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨288907, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨292673, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨298607, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨292141, by norm_num, by decide, by decide, by decide⟩

private theorem covered_541 (n : ℕ) (lo : 541 ≤ n) (hi : n ≤ 560) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨295387, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨304063, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨296479, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨295937, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨307381, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨300301, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨300851, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨301949, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨303049, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨304151, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨304153, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨306913, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨320741, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨307471, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨310801, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨309137, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨317491, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨313597, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨314159, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨314161, by norm_num, by decide, by decide, by decide⟩

private theorem covered_561 (n : ℕ) (lo : 561 ≤ n) (hi : n ≤ 580) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨323137, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨322589, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨320911, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨324301, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨322051, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨320923, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨322057, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨324329, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨328883, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨324901, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨328897, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨327757, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨343801, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨332921, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨334651, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨331777, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨334661, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨336397, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨335821, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨338141, by norm_num, by decide, by decide, by decide⟩

private theorem covered_581 (n : ℕ) (lo : 581 ≤ n) (hi : n ≤ 600) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  interval_cases n
  · exact ⟨341629, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨339307, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨346303, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨341057, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨346321, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨348671, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨346331, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨347509, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨353401, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨349871, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨352237, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨354017, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨353429, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨352837, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨355811, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨358793, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨358201, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨362987, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨364193, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨364801, by norm_num, by decide, by decide, by decide⟩

def H1 : Prop := ∀ n : ℕ, 600 < n → Even n →
  ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

def H2 : Prop := ∀ n : ℕ, 600 < n → Odd n →
  ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a087952_R1_H2_R1.H2 := by
  intro first second n hLower _hPositive
  by_cases hLarge : 600 < n
  · rcases Nat.even_or_odd n with hEven | hOdd
    · exact first n hLarge hEven
    · exact second n hLarge hOdd
  · have hUpper : n ≤ 600 := by omega
    by_cases hCut341 : n < 341
    · exact covered_321 n (by omega) (by omega)
    by_cases hCut361 : n < 361
    · exact covered_341 n (by omega) (by omega)
    by_cases hCut381 : n < 381
    · exact covered_361 n (by omega) (by omega)
    by_cases hCut401 : n < 401
    · exact covered_381 n (by omega) (by omega)
    by_cases hCut421 : n < 421
    · exact covered_401 n (by omega) (by omega)
    by_cases hCut441 : n < 441
    · exact covered_421 n (by omega) (by omega)
    by_cases hCut461 : n < 461
    · exact covered_441 n (by omega) (by omega)
    by_cases hCut481 : n < 481
    · exact covered_461 n (by omega) (by omega)
    by_cases hCut501 : n < 501
    · exact covered_481 n (by omega) (by omega)
    by_cases hCut521 : n < 521
    · exact covered_501 n (by omega) (by omega)
    by_cases hCut541 : n < 541
    · exact covered_521 n (by omega) (by omega)
    by_cases hCut561 : n < 561
    · exact covered_541 n (by omega) (by omega)
    by_cases hCut581 : n < 581
    · exact covered_561 n (by omega) (by omega)
    exact covered_581 n (by omega) hUpper

end OMA.R_oeis_a087952_R1_H2_R1_H2_R1
