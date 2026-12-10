import OMAReductions.R_oeis_a182049_R1_H2_R1_H2_R1

-- Credit: @para1lel
-- Source: https://oeis.org/A182049 (decimal factorial conjecture)

namespace OMA.R_oeis_a182049_R1_H2_R1_H2_R1_H2_R1

private def Base : ℕ := 10^144

private structure Signature where
  twos : ℕ
  fives : ℕ
  residue : ℕ
  deriving DecidableEq

/-- The residue belongs to the product after removing the tracked powers of two and five. -/
private def State (n : ℕ) (s : Signature) : Prop :=
  ∃ core : ℕ, n.factorial = 2^s.twos * 5^s.fives * core ∧ core % Base = s.residue

private def advance (s : Signature) (f : ℕ × ℕ × ℕ) : Signature :=
  ⟨s.twos+f.1, s.fives+f.2.1, s.residue*f.2.2 % Base⟩

private theorem state_step {n u v coreStep : ℕ} {s : Signature} (state : State n s)
    (step : n+1 = 2^u * 5^v * coreStep) : State (n+1) (advance s (u, v, coreStep)) := by
  obtain ⟨core, hf, hr⟩ := state
  refine ⟨core*coreStep, ?_, ?_⟩
  · calc
      (n+1).factorial = (n+1) * n.factorial := Nat.factorial_succ n
      _ = (2^u * 5^v * coreStep) * (2^s.twos * 5^s.fives * core) := by rw [step, hf]
      _ = 2^(s.twos+u) * 5^(s.fives+v) * (core*coreStep) := by
        simp only [pow_add]
        ac_rfl
  · change core*coreStep % Base = s.residue*coreStep % Base
    have hbound : s.residue < Base := hr ▸ Nat.mod_lt _ (by decide)
    rw [Nat.mul_mod core coreStep Base, Nat.mul_mod s.residue coreStep Base, hr,
      Nat.mod_eq_of_lt hbound]

private theorem normalizedPart {n : ℕ} {s : Signature} (state : State n s)
    (hbalance : s.fives ≤ s.twos) :
    ∃ part : ℕ, n.factorial = 10^s.fives * part ∧
      part % Base = (2^(s.twos-s.fives) * s.residue) % Base := by
  obtain ⟨core, hf, hr⟩ := state
  refine ⟨2^(s.twos-s.fives)*core, ?_, ?_⟩
  · calc
      n.factorial = 2^s.twos * 5^s.fives * core := hf
      _ = (2^(s.twos-s.fives) * 2^s.fives) * 5^s.fives * core := by
        rw [Nat.pow_sub_mul_pow 2 hbalance]
      _ = (2^s.fives * 5^s.fives) * (2^(s.twos-s.fives)*core) := by ac_rfl
      _ = 10^s.fives * (2^(s.twos-s.fives)*core) := by rw [← mul_pow]; rfl
  · have hbound : s.residue < Base := hr ▸ Nat.mod_lt _ (by decide)
    rw [Nat.mul_mod (2^(s.twos-s.fives)) core Base,
      Nat.mul_mod (2^(s.twos-s.fives)) s.residue Base, hr, Nat.mod_eq_of_lt hbound]

private theorem digit_mem_of_getD {m i d : ℕ} (hd : d ≠ 0)
    (h : (Nat.digits 10 m).getD i 0 = d) : d ∈ Nat.digits 10 m := by
  by_cases hi : i < (Nat.digits 10 m).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact (hd h.symm).elim

private theorem extractedDigit {m zeros part i width d : ℕ}
    (hfactor : m = 10^zeros * part) (hi : i < width) (hd : d ≠ 0)
    (hchecked : (part % 10^width) / 10^i % 10 = d) : d ∈ Nat.digits 10 m := by
  apply digit_mem_of_getD (i := zeros+i) hd
  rw [Nat.getD_digits _ _ (by decide), hfactor, pow_add,
    Nat.mul_div_mul_left _ _ (by positivity)]
  have hdiv : (part % 10^width) / 10^i = (part / 10^i) % 10^(width-i) := by
    conv in 10^width => rw [show width = i+(width-i) by omega, pow_add]
    rw [Nat.mod_mul_right_div_self]
  have hpow : 10 ∣ 10^(width-i) := by
    have h : 1 ≤ width-i := by omega
    exact pow_dvd_pow 10 h
  rw [hdiv, Nat.mod_mod_of_dvd _ hpow] at hchecked
  exact hchecked

private theorem zero_mem_factorial {n : ℕ} (hn : 10 ≤ n) : 0 ∈ Nat.digits 10 n.factorial := by
  rw [Nat.digits_eq_cons_digits_div (by decide) (Nat.factorial_pos n).ne']
  exact List.mem_cons.mpr (Or.inl (Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide) hn)).symm)

/-- Stop scanning as soon as all ten digit bits are set. -/
private def observe : ℕ → ℕ → ℕ → ℕ
  | 0, _, seen => seen
  | fuel+1, x, seen =>
    if seen == 1023 then seen else observe fuel (x/10) (seen ||| 2^(x%10))

private theorem observe_sound {width x seen d : ℕ}
    (h : (observe width x seen).testBit d = true) :
    seen.testBit d = true ∨ ∃ i, i < width ∧ x / 10^i % 10 = d := by
  induction width generalizing x seen with
  | zero => exact Or.inl h
  | succ width ih =>
    simp only [observe] at h
    split at h
    · exact Or.inl h
    · rcases ih h with hs | ⟨i, hi, hd⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hs
        rcases hs with hs | hd
        · exact Or.inl hs
        · exact Or.inr ⟨0, by omega, by simpa using hd⟩
      · refine Or.inr ⟨i+1, by omega, ?_⟩
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd

private def checkDigits (s : Signature) : Bool :=
  observe 144 ((2^(s.twos-s.fives)*s.residue) % Base) 1 == 1023

private theorem checkDigits_sound {n : ℕ} {s : Signature} (state : State n s)
    (hbalance : s.fives ≤ s.twos) (checked : checkDigits s = true)
    (d : ℕ) (hdpos : 0 < d) (hdhi : d < 10) : d ∈ Nat.digits 10 n.factorial := by
  obtain ⟨part, hf, hr⟩ := normalizedPart state hbalance
  have hbits : (observe 144 (part % Base) 1).testBit d = true := by
    rw [hr, beq_iff_eq.mp checked]
    interval_cases d <;> decide
  rcases observe_sound hbits with hzero | ⟨i, hi, hd⟩
  · change (2^0 : ℕ).testBit d = true at hzero
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hzero
    omega
  · exact extractedDigit hf hi (by omega) hd

private def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | fuel+1, x => if x % p == 0 then
      let result := strip p fuel (x/p)
      (result.1+1, result.2)
    else (0, x)

private def factorStep (n : ℕ) : ℕ × ℕ × ℕ :=
  let t := strip 2 20 n
  let f := strip 5 20 t.2
  (t.1, f.1, f.2)

private def checkRun (final : Signature) : ℕ → ℕ → Signature → Bool
  | 0, _, current => decide (current = final)
  | count+1, n, current =>
    let f := factorStep (n+1)
    let next := advance current f
    decide (n+1 = 2^f.1 * 5^f.2.1 * f.2.2) &&
      decide (next.fives ≤ next.twos) && checkDigits next &&
      checkRun final count (n+1) next

private def Segment (a : ℕ) (first : Signature) (b : ℕ) (final : Signature) : Prop :=
  State a first → State b final ∧
    ∀ n, a < n → n ≤ b → ∀ d, 0 < d → d < 10 → d ∈ Nat.digits 10 n.factorial

private theorem checkRun_sound {count n : ℕ} {current final : Signature}
    (checked : checkRun final count n current = true) : Segment n current (n+count) final := by
  induction count generalizing n current with
  | zero =>
    intro state
    simp only [checkRun, decide_eq_true_eq] at checked
    subst current
    refine ⟨state, ?_⟩
    simp only [Nat.add_zero]
    omega
  | succ count ih =>
    intro state
    simp only [checkRun, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨hf, hb⟩, hd⟩, hrest⟩ := checked
    have hnext := state_step state hf
    have hfirst := checkDigits_sound hnext hb hd
    obtain ⟨hend, hall⟩ := ih hrest hnext
    rw [show n+(count+1) = (n+1)+count by omega]
    refine ⟨hend, fun m hlo hhi => ?_⟩
    by_cases hm : m = n+1
    · subst m
      exact hfirst
    · exact hall m (by omega) hhi

private theorem joinSegments {a b c : ℕ} {sa sb sc : Signature}
    (left : Segment a sa b sb) (right : Segment b sb c sc) : Segment a sa c sc := by
  intro state
  obtain ⟨hmid, hleft⟩ := left state
  obtain ⟨hend, hright⟩ := right hmid
  refine ⟨hend, fun n hlow hhi => ?_⟩
  by_cases h : n ≤ b
  · exact hleft n hlow h
  · exact hright n (by omega) hhi

private theorem initialState : State 100 ⟨97, 24, 0x106f6ab089092f6ffdeef50307fb93eef65fd2d3347353bed1865184c6545980aa75211064b1d88f5a96871346c5ed⟩ :=
  ⟨0x106f6ab089092f6ffdeef50307fb93eef65fd2d3347353bed1865184c6545980aa75211064b1d88f5a96871346c5ed, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_100 : Segment 100 ⟨97, 24, 0x106f6ab089092f6ffdeef50307fb93eef65fd2d3347353bed1865184c6545980aa75211064b1d88f5a96871346c5ed⟩
    356 ⟨352, 87, 0x18a28e93976722fbd649a5c2b5831fa2fe3ffae6fcf1f67b47e11883ff28ebedaeeaed85fb4fd5ca60581340fddf879666b4712cd674744424bcdca7⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_356 : Segment 356 ⟨352, 87, 0x18a28e93976722fbd649a5c2b5831fa2fe3ffae6fcf1f67b47e11883ff28ebedaeeaed85fb4fd5ca60581340fddf879666b4712cd674744424bcdca7⟩
    612 ⟨608, 150, 0x2deb0aa40c7d5874056375218cfbb3defe24a7e5440a1755826e1fb562461663c540ca362ad3807ec57318209dfc89899b24ef926df2fdd663f0b56f⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_612 : Segment 612 ⟨608, 150, 0x2deb0aa40c7d5874056375218cfbb3defe24a7e5440a1755826e1fb562461663c540ca362ad3807ec57318209dfc89899b24ef926df2fdd663f0b56f⟩
    868 ⟨863, 214, 0x1d022f144630b5ae03312e0a4d86e4e204d24b8f2c8203a01cc4d3a3f4743ad9fda88f03535f961d47de3600584f24d021b45fcd5e49d75086b6c647⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_868 : Segment 868 ⟨863, 214, 0x1d022f144630b5ae03312e0a4d86e4e204d24b8f2c8203a01cc4d3a3f4743ad9fda88f03535f961d47de3600584f24d021b45fcd5e49d75086b6c647⟩
    1124 ⟨1120, 277, 0xd66e1f390d7374a0d662f649cc3615aa964a23d151306dc81a66e45512f243e208a499e333046f3269a554fb466a92afface04644e863e1e017fbe3⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_1124 : Segment 1124 ⟨1120, 277, 0xd66e1f390d7374a0d662f649cc3615aa964a23d151306dc81a66e45512f243e208a499e333046f3269a554fb466a92afface04644e863e1e017fbe3⟩
    1380 ⟨1375, 344, 0x937a0cce527fb6c385c0965e87a1630dd74e0bb77d38b1e8c1f3eed5dfb1bca88320b5a96e2fa93724cb422a26998186e94097ca470c36e6375cfa5⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_1380 : Segment 1380 ⟨1375, 344, 0x937a0cce527fb6c385c0965e87a1630dd74e0bb77d38b1e8c1f3eed5dfb1bca88320b5a96e2fa93724cb422a26998186e94097ca470c36e6375cfa5⟩
    1636 ⟨1631, 407, 0x4cdf0e80cef38096129e67e082ff7692b88afbe084c7e9f20b0ddca9f54e62eef6943edb7f53ce791bced798633628ebfa69e91162dcd08af718575f⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_1636 : Segment 1636 ⟨1631, 407, 0x4cdf0e80cef38096129e67e082ff7692b88afbe084c7e9f20b0ddca9f54e62eef6943edb7f53ce791bced798633628ebfa69e91162dcd08af718575f⟩
    1892 ⟨1886, 471, 0x2bcfffc518034ce389627cb4e00657b6f8089041c4c03517360af617aa3b8d47b9ad38b15840e8149e3bee5771531e8be5ab05a41627239a0069d2a3⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_1892 : Segment 1892 ⟨1886, 471, 0x2bcfffc518034ce389627cb4e00657b6f8089041c4c03517360af617aa3b8d47b9ad38b15840e8149e3bee5771531e8be5ab05a41627239a0069d2a3⟩
    2148 ⟨2144, 534, 0x3537f9fb552c6fc4676c8f7d03d43ea4ce355d1c89f3ebdf3fb4b1190eee0fc7eb2120d627c99d63a940e45d830131699ef1b4ed2086695dba584377⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_2148 : Segment 2148 ⟨2144, 534, 0x3537f9fb552c6fc4676c8f7d03d43ea4ce355d1c89f3ebdf3fb4b1190eee0fc7eb2120d627c99d63a940e45d830131699ef1b4ed2086695dba584377⟩
    2404 ⟨2399, 598, 0x2b87225d4edad1a4640453be7313f6a7e625210dfb4f0324d76a14270aac1e6da2562e6f239b3eab3cbbbb50596c756bdf3443370c356e28321d5499⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_2404 : Segment 2404 ⟨2399, 598, 0x2b87225d4edad1a4640453be7313f6a7e625210dfb4f0324d76a14270aac1e6da2562e6f239b3eab3cbbbb50596c756bdf3443370c356e28321d5499⟩
    2660 ⟨2655, 663, 0x3cf065d9afba024b36135379732e70f1d7105027b543363e9d62c4296da684ab37efc297a4632d6e9139eecf267fec10cc2e780face2927d984d5c4d⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_2660 : Segment 2660 ⟨2655, 663, 0x3cf065d9afba024b36135379732e70f1d7105027b543363e9d62c4296da684ab37efc297a4632d6e9139eecf267fec10cc2e780face2927d984d5c4d⟩
    2916 ⟨2910, 726, 0xde184e62843a12bafa0f2c0de6e17aefcbf65a22ec9c28103fc57d57fbaf88276cc2e3224ab647fdd05dff3e0f21c4a18b92db6661da2bd24d31f11⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_2916 : Segment 2916 ⟨2910, 726, 0xde184e62843a12bafa0f2c0de6e17aefcbf65a22ec9c28103fc57d57fbaf88276cc2e3224ab647fdd05dff3e0f21c4a18b92db6661da2bd24d31f11⟩
    3172 ⟨3167, 791, 0x1cc4aed9985f775a703d967e54337e3dce76c0ec061f3e3f54cbfc4ad6b9567863b192e155dbe7eee360ee787c01e505914b931b0bb15053654e0367⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_3172 : Segment 3172 ⟨3167, 791, 0x1cc4aed9985f775a703d967e54337e3dce76c0ec061f3e3f54cbfc4ad6b9567863b192e155dbe7eee360ee787c01e505914b931b0bb15053654e0367⟩
    3428 ⟨3422, 855, 0x2b7b1dc4eae6c0dff6d5b028205507d54517b2c5b0392708fe9a0b64a344743a73574f6d31c55c0cce63246778ce31df88e8e0e5f69dffa54b5fbf95⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_3428 : Segment 3428 ⟨3422, 855, 0x2b7b1dc4eae6c0dff6d5b028205507d54517b2c5b0392708fe9a0b64a344743a73574f6d31c55c0cce63246778ce31df88e8e0e5f69dffa54b5fbf95⟩
    3684 ⟨3678, 918, 0x3f93b16b531344e024dad6effc9959cb38a70bc67db6cc5d907d73aa5dd9fbb0f20bb85f425e75775240206d5ff8304205dfc0295e5e3b82ea98be53⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_3684 : Segment 3684 ⟨3678, 918, 0x3f93b16b531344e024dad6effc9959cb38a70bc67db6cc5d907d73aa5dd9fbb0f20bb85f425e75775240206d5ff8304205dfc0295e5e3b82ea98be53⟩
    3940 ⟨3933, 983, 0x3b32239bd0950f54f7ebce2a66228f3d042123addf1064abcd9185d0d11687f325a2759d113f237f9f482a691bdd54e1f0d1ea9244bd212bed3959b3⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_3940 : Segment 3940 ⟨3933, 983, 0x3b32239bd0950f54f7ebce2a66228f3d042123addf1064abcd9185d0d11687f325a2759d113f237f9f482a691bdd54e1f0d1ea9244bd212bed3959b3⟩
    4196 ⟨4192, 1046, 0x284f38080648d632a4af0f8647b20692281d819879cd97474057dee67fee4c0156b365aebf7c5f316a20549ce1a5d4953fd1eab62e01f9de04968d7⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_4196 : Segment 4196 ⟨4192, 1046, 0x284f38080648d632a4af0f8647b20692281d819879cd97474057dee67fee4c0156b365aebf7c5f316a20549ce1a5d4953fd1eab62e01f9de04968d7⟩
    4452 ⟨4447, 1111, 0x2fe2e9e6c1db7a48ad5aec2c80b561ca342054108998d59839d2c26273896349ba25f7f38e5f6345b4f3da6525d0b98e306024b536592d013651175d⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_4452 : Segment 4452 ⟨4447, 1111, 0x2fe2e9e6c1db7a48ad5aec2c80b561ca342054108998d59839d2c26273896349ba25f7f38e5f6345b4f3da6525d0b98e306024b536592d013651175d⟩
    4708 ⟨4703, 1174, 0x50550faa3c704ecca34afb07517f39fb6b70a7d07ff6497fe9ae2a8ef7b3f5b7678935aa775d01789c2606613e601dfadb9d5aa6056d7b649771fd⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_4708 : Segment 4708 ⟨4703, 1174, 0x50550faa3c704ecca34afb07517f39fb6b70a7d07ff6497fe9ae2a8ef7b3f5b7678935aa775d01789c2606613e601dfadb9d5aa6056d7b649771fd⟩
    4964 ⟨4958, 1237, 0x455e1890c1e86469d7318a849ab82f310e37b79862481047f41bdf95bce328b0f915c4e2ae0f6cb285c43d07e7d1e2607c60070c86c33a5b9abb53e9⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_4964 : Segment 4964 ⟨4958, 1237, 0x455e1890c1e86469d7318a849ab82f310e37b79862481047f41bdf95bce328b0f915c4e2ae0f6cb285c43d07e7d1e2607c60070c86c33a5b9abb53e9⟩
    5220 ⟨5215, 1302, 0x2eb05baea4ca9340f00509b3e3776ac1721109f47c625973a5b125f3a5336365facd3b26a02b7d967a8eeaf13744ab6ec5a69a0f47467788e9dfa349⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_5220 : Segment 5220 ⟨5215, 1302, 0x2eb05baea4ca9340f00509b3e3776ac1721109f47c625973a5b125f3a5336365facd3b26a02b7d967a8eeaf13744ab6ec5a69a0f47467788e9dfa349⟩
    5476 ⟨5470, 1366, 0x51f3cb1728c38799916722eefaa5eff0621534201eea19c776df7cfc57994215faa8f836acd7e5e35ef514c6546032180442fc9da3fb944e24961f63⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_5476 : Segment 5476 ⟨5470, 1366, 0x51f3cb1728c38799916722eefaa5eff0621534201eea19c776df7cfc57994215faa8f836acd7e5e35ef514c6546032180442fc9da3fb944e24961f63⟩
    5732 ⟨5726, 1430, 0x35ac0e804a73c0e0fa3ad1fc4571282765cf816e16ac2fcc86a7e349d3ce9f345a5ad93ca7b0c93e781c2ba6074430d13d24eea3e1f057baa900ed3d⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_5732 : Segment 5732 ⟨5726, 1430, 0x35ac0e804a73c0e0fa3ad1fc4571282765cf816e16ac2fcc86a7e349d3ce9f345a5ad93ca7b0c93e781c2ba6074430d13d24eea3e1f057baa900ed3d⟩
    5988 ⟨5981, 1493, 0x3d58ad2353d1223039308a301ff0b9ae39f3dcc0fefbed4fe125e33cea88d7216c88054678a739962a5b8c04801ae9fee3ac19e734ce13de30548b7d⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_5988 : Segment 5988 ⟨5981, 1493, 0x3d58ad2353d1223039308a301ff0b9ae39f3dcc0fefbed4fe125e33cea88d7216c88054678a739962a5b8c04801ae9fee3ac19e734ce13de30548b7d⟩
    6244 ⟨6239, 1556, 0x43fcc439dc51d9c9418883cdcdd15cba53f2473aa3ce80c00f94b102e12d7b373c2b40ade2de0da257c1b9bc3eee356d92f0bf00dbd97e806d73d1b⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_6244 : Segment 6244 ⟨6239, 1556, 0x43fcc439dc51d9c9418883cdcdd15cba53f2473aa3ce80c00f94b102e12d7b373c2b40ade2de0da257c1b9bc3eee356d92f0bf00dbd97e806d73d1b⟩
    6500 ⟨6494, 1624, 0x2e789dc7dd543536efcba73368e65c368e656de7bf83bc0b891d51e725c4ae1bd3544bf35eecb740f050ce2e6f79d5a332d8c13dcce739cc9bc90ef5⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_6500 : Segment 6500 ⟨6494, 1624, 0x2e789dc7dd543536efcba73368e65c368e656de7bf83bc0b891d51e725c4ae1bd3544bf35eecb740f050ce2e6f79d5a332d8c13dcce739cc9bc90ef5⟩
    6756 ⟨6750, 1687, 0x18ebd6ca674c683e244350c0c7686af5a76d099015be9784cbfeb60e09eebde8a61fee41cf5bcc9e59079ccd275b65d70eba54614ea9ab06d13ddd79⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_6756 : Segment 6756 ⟨6750, 1687, 0x18ebd6ca674c683e244350c0c7686af5a76d099015be9784cbfeb60e09eebde8a61fee41cf5bcc9e59079ccd275b65d70eba54614ea9ab06d13ddd79⟩
    7012 ⟨7005, 1751, 0x38d25a0a02e724cfdca35de92fe366532d1534d2089362941e3b78372b283d1810a57ccb08ec369583e4c2c991d5cb78a2bc4e04bf39ade7a05fc2d9⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_7012 : Segment 7012 ⟨7005, 1751, 0x38d25a0a02e724cfdca35de92fe366532d1534d2089362941e3b78372b283d1810a57ccb08ec369583e4c2c991d5cb78a2bc4e04bf39ade7a05fc2d9⟩
    7268 ⟨7262, 1814, 0x172024d2214b600c0f8358ec9d02b423c60c35d8f9ba84bb610ee82961cb48b97ad625da9d2faf3deff4d726022aad43d6a2c4be58eefa712bcef79b⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_7268 : Segment 7268 ⟨7262, 1814, 0x172024d2214b600c0f8358ec9d02b423c60c35d8f9ba84bb610ee82961cb48b97ad625da9d2faf3deff4d726022aad43d6a2c4be58eefa712bcef79b⟩
    7524 ⟨7517, 1878, 0x43061aff5b6f8034459fbf95f82352c2656352b5272872ec826a5eeb79862c0f67790fc377d38d8dead5ac2694a497c28fe20720fe3cfe714d723721⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_7524 : Segment 7524 ⟨7517, 1878, 0x43061aff5b6f8034459fbf95f82352c2656352b5272872ec826a5eeb79862c0f67790fc377d38d8dead5ac2694a497c28fe20720fe3cfe714d723721⟩
    7780 ⟨7773, 1943, 0x354ade5a252b0e0c0d4b35923b0424ce117e2d433f5303185199ae2bf1ad49100880575881a369aae2e421be70fa78c3176a95614491669ff79d0d27⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_7780 : Segment 7780 ⟨7773, 1943, 0x354ade5a252b0e0c0d4b35923b0424ce117e2d433f5303185199ae2bf1ad49100880575881a369aae2e421be70fa78c3176a95614491669ff79d0d27⟩
    8036 ⟨8028, 2006, 0x15ef4467c4dff18262271200e2ab7d36ad278716874ac5be047036c466ae0a3c83a8c7163ef212f6b38ae5606629b46399a82622b1fbd761fc962d1f⟩ :=
  checkRun_sound (count := 256) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem segment_8036 : Segment 8036 ⟨8028, 2006, 0x15ef4467c4dff18262271200e2ab7d36ad278716874ac5be047036c466ae0a3c83a8c7163ef212f6b38ae5606629b46399a82622b1fbd761fc962d1f⟩
    8192 ⟨8191, 2045, 0x222564f0a20fe6803eeb84eb15d365cbb850cd191b28e9796992a279ac95a4e6bd6f8dba56ec0bf414dd7aff76b994559eef6edeee471ed44cb5a1df⟩ :=
  checkRun_sound (count := 156) (by decide +kernel)

private theorem certifiedRange : Segment 100 ⟨97, 24, 0x106f6ab089092f6ffdeef50307fb93eef65fd2d3347353bed1865184c6545980aa75211064b1d88f5a96871346c5ed⟩
    8192 ⟨8191, 2045, 0x222564f0a20fe6803eeb84eb15d365cbb850cd191b28e9796992a279ac95a4e6bd6f8dba56ec0bf414dd7aff76b994559eef6edeee471ed44cb5a1df⟩ :=
  (joinSegments (joinSegments (joinSegments (joinSegments (joinSegments segment_100 segment_356) (joinSegments segment_612 segment_868)) (joinSegments (joinSegments segment_1124 segment_1380) (joinSegments segment_1636 segment_1892))) (joinSegments (joinSegments (joinSegments segment_2148 segment_2404) (joinSegments segment_2660 segment_2916)) (joinSegments (joinSegments segment_3172 segment_3428) (joinSegments segment_3684 segment_3940)))) (joinSegments (joinSegments (joinSegments (joinSegments segment_4196 segment_4452) (joinSegments segment_4708 segment_4964)) (joinSegments (joinSegments segment_5220 segment_5476) (joinSegments segment_5732 segment_5988))) (joinSegments (joinSegments (joinSegments segment_6244 segment_6500) (joinSegments segment_6756 segment_7012)) (joinSegments (joinSegments segment_7268 segment_7524) (joinSegments segment_7780 segment_8036)))))

/-- Above the checked interval, the nonzero even digits still have to occur. -/
def H1 : Prop := ∀ n : ℕ, 8192 < n → ∀ d : ℕ,
  0 < d → d < 10 → Even d → d ∈ Nat.digits 10 n.factorial

/-- Above the checked interval, the odd digits still have to occur. -/
def H2 : Prop := ∀ n : ℕ, 8192 < n → ∀ d : ℕ,
  d < 10 → Odd d → d ∈ Nat.digits 10 n.factorial

theorem main : H1 → H2 → OMA.R_oeis_a182049_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo d hdhi
  by_cases hz : d = 0
  · subst d
    exact zero_mem_factorial (by omega)
  by_cases hn : n ≤ 8192
  · exact (certifiedRange initialState).2 n hlo hn d (by omega) hdhi
  · rcases Nat.even_or_odd d with he | ho
    · exact h1 n (by omega) d (by omega) hdhi he
    · exact h2 n (by omega) d hdhi ho

end OMA.R_oeis_a182049_R1_H2_R1_H2_R1_H2_R1
