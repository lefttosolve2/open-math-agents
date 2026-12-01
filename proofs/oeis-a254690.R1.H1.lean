import OMAReductions.R_oeis_a254690_R1

/-!
# Step oeis-a254690.R1.H1: the finite range `n ≤ 300`

A 20-bit certificate per value `n = 7..300` encodes the lower prime `p₁`
(10 bits) and the lower endpoint `r` of the sexy pair (10 bits); `p₂ = 2n - p₁`.
The range is checked in blocks of forty by `interval_cases` and the kernel.
-/

-- Credit: @hafidh561

namespace A254690H1

def cert : ℕ := 0x8ec0d92c0592c038b411874178cc0d8cc0b5bc6b8b40d8ec058ec038cc078cc058cc038cc038740d8b4058b4035bc616ec3b6c43d584657242f2fcb587405874030f4f17242b724297dc137dc117dc11724257dc0d584596ec2b6ec294cc6b184d37241f7241d25cb57241d7dc057dc03734170d4e35bc43584495fc3b5d43d72413724115bc3d7340d6ec17584436ec136c4176ec136ec116ec116c4137240772405734037240572403724036c40d6c40b5fc254cc496ec056ec036c4076c4055bc256c4056c4035d41f58429404594cc3d5fc175bc1d3a4615bc1d5d41752c2b5d4175fc115d4135fc0d5841d5fc0d5fc0b5bc11404495d40d5d40b52c1f5bc0d5fc055fc035d4075d4055bc075d4055d4035840d5bc055bc033ec3d52c1356c0b2b46156c07584055840352c0d56c0556c034cc173a43b4cc134dc1129c594541f52c0552c0343c1f4541d3ec290d48b3ec253a42f20c614cc074cc054dc034cc054cc034cc0343c1343c113a4254540d4540b41c1341c1141c114041343c0b3a41d43c0745405454034540343c0543c0341c0741c0541c0341c033ec0740405404033a40d3ec053ec0337c113041d37c0d38c0b37c0b3a4073a4053a4033a40337c0737c0538c0337c0537c0337c032fc1129c1d3040d2b4172b41714c432b41329c172b4132b4112b4112fc072fc052fc032fc03274132741129c0d29c0b29c0b2b4072b4052b4032b40325c0d29c0529c03274072740525c0727405274030943d25c0525c0307c3d1841d19c170f42b1ac130f42920c0720c0520c0320c031241f1241d10c1f14c1714c170f41f1840d1840b14c131940719c051ac031940519403194031840518403184031240d1240b07c1f10c0d14c0514c03124071240510c0712405124030f40710c0510c0310c030f4050f4030d4070d4050d4030d4030a4070bc050bc0309407094050a40309405094030940307c0507c0305c0705c0505c0305c0302c07034050440302c0502c0302c03014050140301403

/-- For `n`, the encoded pair `(p₁, r)`. -/
def pairAt (n : ℕ) : ℕ × ℕ :=
  let bits := cert >>> (20 * (n - 7))
  (bits % 1024, (bits >>> 10) % 1024)

def valid (n : ℕ) : Prop :=
  let (p, r) := pairAt n
  let q := 2 * n - p
  p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
    r.Prime ∧ (r + 6).Prime ∧ r < q - p ∧ q - p < r + 6

instance (n : ℕ) : Decidable (valid n) := by
  unfold valid
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block0 : ∀ n : ℕ, n ≤ 46 → 7 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block1 : ∀ n : ℕ, n ≤ 86 → 47 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block2 : ∀ n : ℕ, n ≤ 126 → 87 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block3 : ∀ n : ℕ, n ≤ 166 → 127 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block4 : ∀ n : ℕ, n ≤ 206 → 167 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block5 : ∀ n : ℕ, n ≤ 246 → 207 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block6 : ∀ n : ℕ, n ≤ 286 → 247 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block7 : ∀ n : ℕ, n ≤ 300 → 287 ≤ n → valid n := by
  intro n hn hlo
  interval_cases n <;> decide +kernel

end A254690H1

theorem OMA.solution : OMA.R_oeis_a254690_R1.H1 := by
  intro n hn h7
  by_cases hb0 : n ≤ 46
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block0 n hb0 h7⟩
  by_cases hb1 : n ≤ 86
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block1 n hb1 (by omega)⟩
  by_cases hb2 : n ≤ 126
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block2 n hb2 (by omega)⟩
  by_cases hb3 : n ≤ 166
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block3 n hb3 (by omega)⟩
  by_cases hb4 : n ≤ 206
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block4 n hb4 (by omega)⟩
  by_cases hb5 : n ≤ 246
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block5 n hb5 (by omega)⟩
  by_cases hb6 : n ≤ 286
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block6 n hb6 (by omega)⟩
  · exact ⟨(A254690H1.pairAt n).1, 2 * n - (A254690H1.pairAt n).1, (A254690H1.pairAt n).2, A254690H1.block7 n hn (by omega)⟩
