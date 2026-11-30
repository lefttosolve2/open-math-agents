import OMAReductions.R_oeis_a285786_R1

namespace OMA.A285786Certificate

private def divisors : ℕ := 4733702182912325971198157282773458528972111665671644583063162654840567216299326200333597974632020795344694044141162288574741860330707871653991802372413420954892019572846468089404909755852192508097446724647826768577878987213960691804730882223315446309650598202756704313010742315578131345078364709758529795655446581758477730600169824143256656411069775872000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
private theorem factorial_eq : Nat.factorial 212 = divisors := by rfl

private theorem prime_of_check {p : ℕ} (hp : 1 < p) (hmax : p ≤ 45000)
    (h : Nat.gcd p divisors = 1) : p.Prime := by
  rw [← factorial_eq] at h
  by_contra hnp
  have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp h
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hlarge : 213 ^ 2 ≤ p.minFac ^ 2 :=
    Nat.pow_le_pow_left (show 213 ≤ p.minFac by omega) 2
  norm_num at hlarge
  omega

private def Claim (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2

set_option maxRecDepth 5000 in
private theorem block1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 16) : Claim n := by
  interval_cases n
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨19, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨73, by norm_num, by decide, by decide⟩
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨131, by norm_num, by decide, by decide⟩
  · exact ⟨163, by norm_num, by decide, by decide⟩
  · exact ⟨211, by norm_num, by decide, by decide⟩
  · exact ⟨251, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨293, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨347, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨397, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨457, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block17 (n : ℕ) (hl : 17 ≤ n) (hu : n ≤ 32) : Claim n := by
  interval_cases n
  · exact ⟨521, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨587, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨653, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨727, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨809, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨883, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨971, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1061, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1153, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1259, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1361, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1459, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1571, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1693, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1801, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨1931, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block33 (n : ℕ) (hl : 33 ≤ n) (hu : n ≤ 48) : Claim n := by
  interval_cases n
  · exact ⟨2053, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2179, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2333, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2459, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2593, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2741, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨2897, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3049, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3203, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3371, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3529, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3701, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨3877, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨4051, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨4241, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨4421, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block49 (n : ℕ) (hl : 49 ≤ n) (hu : n ≤ 64) : Claim n := by
  interval_cases n
  · exact ⟨4621, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨4813, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨5003, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨5209, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨5413, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨5623, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨5839, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨6053, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨6277, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨6521, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨6733, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨6967, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨7207, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨7451, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨7691, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨7949, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block65 (n : ℕ) (hl : 65 ≤ n) (hu : n ≤ 80) : Claim n := by
  interval_cases n
  · exact ⟨8209, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨8461, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨8713, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨8999, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨9257, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨9533, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨9803, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨10091, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨10369, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨10663, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨10957, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨11251, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨11579, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨11863, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨12197, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨12487, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block81 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 96) : Claim n := by
  interval_cases n
  · exact ⟨12809, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨13127, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨13451, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨13781, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨14143, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨14461, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨14797, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨15139, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨15493, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨15859, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨16217, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨16567, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨16931, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨17299, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨17681, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨18059, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block97 (n : ℕ) (hl : 97 ≤ n) (hu : n ≤ 112) : Claim n := by
  interval_cases n
  · exact ⟨18433, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨18839, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨19211, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨19603, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨20011, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨20407, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨20809, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨21221, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨21647, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨22051, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨22481, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨22901, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨23333, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨23767, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨24203, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨24659, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block113 (n : ℕ) (hl : 113 ≤ n) (hu : n ≤ 128) : Claim n := by
  interval_cases n
  · exact ⟨25097, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨25541, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨25997, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨26459, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨26921, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨27397, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨27851, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨28349, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨28807, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨29287, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨29789, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨30259, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨30757, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨31253, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨31769, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨32261, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block129 (n : ℕ) (hl : 129 ≤ n) (hu : n ≤ 144) : Claim n := by
  interval_cases n
  · exact ⟨32771, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨33287, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨33809, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨34327, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨34849, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨35381, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨35923, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨36451, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨36997, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨37547, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨38113, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨38651, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨39209, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨39769, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨40343, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨40903, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

set_option maxRecDepth 5000 in
private theorem block145 (n : ℕ) (hl : 145 ≤ n) (hu : n ≤ 150) : Claim n := by
  interval_cases n
  · exact ⟨41479, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨42061, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨42641, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨43223, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨43853, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨44417, prime_of_check (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

theorem bounded : OMA.R_oeis_a285786_R1.H1 := by
  intro n hi lo
  obtain h1 | h17 | h33 | h49 | h65 | h81 | h97 | h113 | h129 | h145 :
    (1 ≤ n ∧ n ≤ 16) ∨ (17 ≤ n ∧ n ≤ 32) ∨ (33 ≤ n ∧ n ≤ 48) ∨ (49 ≤ n ∧ n ≤ 64) ∨ (65 ≤ n ∧ n ≤ 80) ∨ (81 ≤ n ∧ n ≤ 96) ∨ (97 ≤ n ∧ n ≤ 112) ∨ (113 ≤ n ∧ n ≤ 128) ∨ (129 ≤ n ∧ n ≤ 144) ∨ (145 ≤ n ∧ n ≤ 150) := by omega
  · exact block1 n h1.1 h1.2
  · exact block17 n h17.1 h17.2
  · exact block33 n h33.1 h33.2
  · exact block49 n h49.1 h49.2
  · exact block65 n h65.1 h65.2
  · exact block81 n h81.1 h81.2
  · exact block97 n h97.1 h97.2
  · exact block113 n h113.1 h113.2
  · exact block129 n h129.1 h129.2
  · exact block145 n h145.1 h145.2

end OMA.A285786Certificate

theorem OMA.solution : OMA.R_oeis_a285786_R1.H1 := OMA.A285786Certificate.bounded
