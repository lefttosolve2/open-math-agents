import OMAReductions.R_oeis_a008621_R1_H2_R1
import Mathlib.Tactic

/-!
# Primes on both sides of n² in adjacent pronic intervals

Source: https://oeis.org/A008621
Credit: @sdloghub.

The finite certificate covers 451 ≤ n ≤ 600. Each explicit witness
is checked against the original inequalities and certified prime by Lean.
-/

namespace OMA.R_oeis_a008621_R1_H2_R1_H2_R1

private theorem covered_451 (n : ℕ) (lo : 451 ≤ n) (hi : n ≤ 470) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨203393, by norm_num, by decide, by decide⟩,
      ⟨203417, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨204301, by norm_num, by decide, by decide⟩,
      ⟨204311, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨205201, by norm_num, by decide, by decide⟩,
      ⟨205211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨206083, by norm_num, by decide, by decide⟩,
      ⟨206123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨207017, by norm_num, by decide, by decide⟩,
      ⟨207029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨207931, by norm_num, by decide, by decide⟩,
      ⟨207941, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨208843, by norm_num, by decide, by decide⟩,
      ⟨208877, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨209743, by norm_num, by decide, by decide⟩,
      ⟨209767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨210671, by norm_num, by decide, by decide⟩,
      ⟨210709, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨211597, by norm_num, by decide, by decide⟩,
      ⟨211619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨212507, by norm_num, by decide, by decide⟩,
      ⟨212557, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨213407, by norm_num, by decide, by decide⟩,
      ⟨213449, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨214363, by norm_num, by decide, by decide⟩,
      ⟨214373, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨215279, by norm_num, by decide, by decide⟩,
      ⟨215297, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨216217, by norm_num, by decide, by decide⟩,
      ⟨216233, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨217121, by norm_num, by decide, by decide⟩,
      ⟨217157, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨218087, by norm_num, by decide, by decide⟩,
      ⟨218107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨219019, by norm_num, by decide, by decide⟩,
      ⟨219031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨219959, by norm_num, by decide, by decide⟩,
      ⟨219971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨220897, by norm_num, by decide, by decide⟩,
      ⟨220901, by norm_num, by decide, by decide⟩⟩

private theorem covered_471 (n : ℕ) (lo : 471 ≤ n) (hi : n ≤ 490) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨221831, by norm_num, by decide, by decide⟩,
      ⟨221849, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨222779, by norm_num, by decide, by decide⟩,
      ⟨222787, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨223711, by norm_num, by decide, by decide⟩,
      ⟨223747, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨224669, by norm_num, by decide, by decide⟩,
      ⟨224677, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨225619, by norm_num, by decide, by decide⟩,
      ⟨225629, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨226571, by norm_num, by decide, by decide⟩,
      ⟨226601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨227519, by norm_num, by decide, by decide⟩,
      ⟨227531, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨228479, by norm_num, by decide, by decide⟩,
      ⟨228509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨229433, by norm_num, by decide, by decide⟩,
      ⟨229459, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨230393, by norm_num, by decide, by decide⟩,
      ⟨230431, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨231359, by norm_num, by decide, by decide⟩,
      ⟨231367, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨232307, by norm_num, by decide, by decide⟩,
      ⟨232333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨233279, by norm_num, by decide, by decide⟩,
      ⟨233293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨234239, by norm_num, by decide, by decide⟩,
      ⟨234259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨235211, by norm_num, by decide, by decide⟩,
      ⟨235231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨236167, by norm_num, by decide, by decide⟩,
      ⟨236207, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨237163, by norm_num, by decide, by decide⟩,
      ⟨237173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨238141, by norm_num, by decide, by decide⟩,
      ⟨238151, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨239119, by norm_num, by decide, by decide⟩,
      ⟨239137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨240089, by norm_num, by decide, by decide⟩,
      ⟨240101, by norm_num, by decide, by decide⟩⟩

private theorem covered_491 (n : ℕ) (lo : 491 ≤ n) (hi : n ≤ 510) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨241079, by norm_num, by decide, by decide⟩,
      ⟨241093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨242059, by norm_num, by decide, by decide⟩,
      ⟨242069, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨243031, by norm_num, by decide, by decide⟩,
      ⟨243073, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨244033, by norm_num, by decide, by decide⟩,
      ⟨244043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨245023, by norm_num, by decide, by decide⟩,
      ⟨245029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨246011, by norm_num, by decide, by decide⟩,
      ⟨246017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨247007, by norm_num, by decide, by decide⟩,
      ⟨247031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨247999, by norm_num, by decide, by decide⟩,
      ⟨248021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨248987, by norm_num, by decide, by decide⟩,
      ⟨249017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨249989, by norm_num, by decide, by decide⟩,
      ⟨250007, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨250993, by norm_num, by decide, by decide⟩,
      ⟨251003, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨252001, by norm_num, by decide, by decide⟩,
      ⟨252013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨253003, by norm_num, by decide, by decide⟩,
      ⟨253013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨254003, by norm_num, by decide, by decide⟩,
      ⟨254021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨255023, by norm_num, by decide, by decide⟩,
      ⟨255043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨256033, by norm_num, by decide, by decide⟩,
      ⟨256049, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨257017, by norm_num, by decide, by decide⟩,
      ⟨257053, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨258061, by norm_num, by decide, by decide⟩,
      ⟨258067, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨259033, by norm_num, by decide, by decide⟩,
      ⟨259099, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨260089, by norm_num, by decide, by decide⟩,
      ⟨260111, by norm_num, by decide, by decide⟩⟩

private theorem covered_511 (n : ℕ) (lo : 511 ≤ n) (hi : n ≤ 530) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨261101, by norm_num, by decide, by decide⟩,
      ⟨261127, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨262139, by norm_num, by decide, by decide⟩,
      ⟨262147, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨263167, by norm_num, by decide, by decide⟩,
      ⟨263171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨264179, by norm_num, by decide, by decide⟩,
      ⟨264211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨265207, by norm_num, by decide, by decide⟩,
      ⟨265231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨266239, by norm_num, by decide, by decide⟩,
      ⟨266261, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨267277, by norm_num, by decide, by decide⟩,
      ⟨267299, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨268297, by norm_num, by decide, by decide⟩,
      ⟨268343, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨269351, by norm_num, by decide, by decide⟩,
      ⟨269377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨270379, by norm_num, by decide, by decide⟩,
      ⟨270407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨271429, by norm_num, by decide, by decide⟩,
      ⟨271451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨272477, by norm_num, by decide, by decide⟩,
      ⟨272507, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨273527, by norm_num, by decide, by decide⟩,
      ⟨273551, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨274529, by norm_num, by decide, by decide⟩,
      ⟨274579, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨275623, by norm_num, by decide, by decide⟩,
      ⟨275641, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨276673, by norm_num, by decide, by decide⟩,
      ⟨276707, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨277703, by norm_num, by decide, by decide⟩,
      ⟨277741, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨278767, by norm_num, by decide, by decide⟩,
      ⟨278801, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨279823, by norm_num, by decide, by decide⟩,
      ⟨279847, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨280897, by norm_num, by decide, by decide⟩,
      ⟨280909, by norm_num, by decide, by decide⟩⟩

private theorem covered_531 (n : ℕ) (lo : 531 ≤ n) (hi : n ≤ 550) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨281959, by norm_num, by decide, by decide⟩,
      ⟨281971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨283009, by norm_num, by decide, by decide⟩,
      ⟨283027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨284083, by norm_num, by decide, by decide⟩,
      ⟨284093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨285151, by norm_num, by decide, by decide⟩,
      ⟨285161, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨286199, by norm_num, by decide, by decide⟩,
      ⟨286243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨287291, by norm_num, by decide, by decide⟩,
      ⟨287297, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨288361, by norm_num, by decide, by decide⟩,
      ⟨288383, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨289439, by norm_num, by decide, by decide⟩,
      ⟨289453, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨290509, by norm_num, by decide, by decide⟩,
      ⟨290527, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨291569, by norm_num, by decide, by decide⟩,
      ⟨291619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨292679, by norm_num, by decide, by decide⟩,
      ⟨292693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨293749, by norm_num, by decide, by decide⟩,
      ⟨293767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨294829, by norm_num, by decide, by decide⟩,
      ⟨294859, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨295909, by norm_num, by decide, by decide⟩,
      ⟨295937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨297023, by norm_num, by decide, by decide⟩,
      ⟨297049, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨298099, by norm_num, by decide, by decide⟩,
      ⟨298153, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨299197, by norm_num, by decide, by decide⟩,
      ⟨299213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨300301, by norm_num, by decide, by decide⟩,
      ⟨300317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨301381, by norm_num, by decide, by decide⟩,
      ⟨301403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨302483, by norm_num, by decide, by decide⟩,
      ⟨302507, by norm_num, by decide, by decide⟩⟩

private theorem covered_551 (n : ℕ) (lo : 551 ≤ n) (hi : n ≤ 570) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨303593, by norm_num, by decide, by decide⟩,
      ⟨303613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨304687, by norm_num, by decide, by decide⟩,
      ⟨304709, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨305803, by norm_num, by decide, by decide⟩,
      ⟨305821, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨306913, by norm_num, by decide, by decide⟩,
      ⟨306919, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨308017, by norm_num, by decide, by decide⟩,
      ⟨308027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨309131, by norm_num, by decide, by decide⟩,
      ⟨309137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨310243, by norm_num, by decide, by decide⟩,
      ⟨310273, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨311359, by norm_num, by decide, by decide⟩,
      ⟨311371, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨312469, by norm_num, by decide, by decide⟩,
      ⟨312509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨313597, by norm_num, by decide, by decide⟩,
      ⟨313603, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨314719, by norm_num, by decide, by decide⟩,
      ⟨314723, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨315829, by norm_num, by decide, by decide⟩,
      ⟨315851, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨316961, by norm_num, by decide, by decide⟩,
      ⟨316991, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨318077, by norm_num, by decide, by decide⟩,
      ⟨318103, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨319223, by norm_num, by decide, by decide⟩,
      ⟨319237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨320339, by norm_num, by decide, by decide⟩,
      ⟨320377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨321469, by norm_num, by decide, by decide⟩,
      ⟨321509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨322613, by norm_num, by decide, by decide⟩,
      ⟨322627, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨323759, by norm_num, by decide, by decide⟩,
      ⟨323767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨324893, by norm_num, by decide, by decide⟩,
      ⟨324901, by norm_num, by decide, by decide⟩⟩

private theorem covered_571 (n : ℕ) (lo : 571 ≤ n) (hi : n ≤ 590) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨326023, by norm_num, by decide, by decide⟩,
      ⟨326057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨327179, by norm_num, by decide, by decide⟩,
      ⟨327193, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨328327, by norm_num, by decide, by decide⟩,
      ⟨328331, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨329473, by norm_num, by decide, by decide⟩,
      ⟨329489, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨330623, by norm_num, by decide, by decide⟩,
      ⟨330641, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨331769, by norm_num, by decide, by decide⟩,
      ⟨331777, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨332921, by norm_num, by decide, by decide⟩,
      ⟨332933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨334069, by norm_num, by decide, by decide⟩,
      ⟨334093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨335221, by norm_num, by decide, by decide⟩,
      ⟨335249, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨336397, by norm_num, by decide, by decide⟩,
      ⟨336403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨337543, by norm_num, by decide, by decide⟩,
      ⟨337583, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨338717, by norm_num, by decide, by decide⟩,
      ⟨338731, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨339887, by norm_num, by decide, by decide⟩,
      ⟨339907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨341041, by norm_num, by decide, by decide⟩,
      ⟨341057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨342211, by norm_num, by decide, by decide⟩,
      ⟨342233, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨343393, by norm_num, by decide, by decide⟩,
      ⟨343411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨344567, by norm_num, by decide, by decide⟩,
      ⟨344587, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨345739, by norm_num, by decide, by decide⟩,
      ⟨345749, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨346903, by norm_num, by decide, by decide⟩,
      ⟨346933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨348097, by norm_num, by decide, by decide⟩,
      ⟨348149, by norm_num, by decide, by decide⟩⟩

private theorem covered_591 (n : ℕ) (lo : 591 ≤ n) (hi : n ≤ 600) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨349241, by norm_num, by decide, by decide⟩,
      ⟨349291, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨350459, by norm_num, by decide, by decide⟩,
      ⟨350503, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨351643, by norm_num, by decide, by decide⟩,
      ⟨351653, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨352831, by norm_num, by decide, by decide⟩,
      ⟨352837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨354023, by norm_num, by decide, by decide⟩,
      ⟨354031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨355211, by norm_num, by decide, by decide⟩,
      ⟨355261, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨356399, by norm_num, by decide, by decide⟩,
      ⟨356441, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨357593, by norm_num, by decide, by decide⟩,
      ⟨357611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨358793, by norm_num, by decide, by decide⟩,
      ⟨358811, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨359987, by norm_num, by decide, by decide⟩,
      ⟨360007, by norm_num, by decide, by decide⟩⟩

def H1 : Prop := ∀ n : ℕ, 600 < n →
  ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2

def H2 : Prop := ∀ n : ℕ, 600 < n →
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a008621_R1_H2_R1.H2 := by
  intro first second n hLower _hPositive
  by_cases hLarge : 600 < n
  · exact ⟨first n hLarge, second n hLarge⟩
  · have hUpper : n ≤ 600 := by omega
    by_cases hCut471 : n < 471
    · exact covered_451 n (by omega) (by omega)
    by_cases hCut491 : n < 491
    · exact covered_471 n (by omega) (by omega)
    by_cases hCut511 : n < 511
    · exact covered_491 n (by omega) (by omega)
    by_cases hCut531 : n < 531
    · exact covered_511 n (by omega) (by omega)
    by_cases hCut551 : n < 551
    · exact covered_531 n (by omega) (by omega)
    by_cases hCut571 : n < 571
    · exact covered_551 n (by omega) (by omega)
    by_cases hCut591 : n < 591
    · exact covered_571 n (by omega) (by omega)
    exact covered_591 n (by omega) hUpper

end OMA.R_oeis_a008621_R1_H2_R1_H2_R1
