import OMAReductions.R_oeis_a279142_R1_H2_R1
import Mathlib

open OMA.S_oeis_a279142

/-!
The value of a cell after `s + 1` steps depends only on the five cells around it after `s` steps.
So the nine cells on the axis after 18 steps are fixed by a window that shrinks by one cell per
step. Row `u` of table `rk` is a bit mask: bit `v` is the state of the cell `(u - 18, v - 18)`
after `k` steps (rows outside the window are left at zero). Each table is checked against the
previous one by evaluation, and the last line compares rows 18 to 26 of tables 12 and 18.
-/


/-- Bit `v` of row `u` of a table, as a number. -/
private def tb (r : List ℕ) (u v : ℕ) : ℕ := ((r.getD u 0).testBit v).toNat

/-- The table `r` gives the state after `s` steps on the window that is still needed. -/
private def Ok (s : ℕ) (r : List ℕ) : Prop :=
  ∀ u v : ℕ, s ≤ u → u + s ≤ 44 → s ≤ v → v + s ≤ 36 →
    cell 137 s ((u : ℤ) - 18) ((v : ℤ) - 18) = (r.getD u 0).testBit v

/-- Table `r'` is one step of the rule applied to table `r`, on the smaller window. -/
private def chk (s : ℕ) (r r' : List ℕ) : Bool :=
  (List.range 45).all fun u => (List.range 37).all fun v =>
    !(decide (s + 1 ≤ u ∧ u + (s + 1) ≤ 44 ∧ s + 1 ≤ v ∧ v + (s + 1) ≤ 36)) ||
      ((r'.getD u 0).testBit v ==
        (137).testBit (tb r u v + 2 * (tb r (u + 1) v + tb r (u - 1) v + tb r u (v + 1) + tb r u (v - 1))))

private theorem stepOk {s : ℕ} {r r' : List ℕ} (h : Ok s r) (hc : chk s r r' = true) : Ok (s + 1) r' := by
  intro u v hu1 hu2 hv1 hv2
  have h1 := List.all_eq_true.mp hc u (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega))
  rw [decide_eq_true (show s + 1 ≤ u ∧ u + (s + 1) ≤ 44 ∧ s + 1 ≤ v ∧ v + (s + 1) ≤ 36 from ⟨hu1, hu2, hv1, hv2⟩)] at h2
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  rw [h2]
  have e1 : ((u : ℤ) - 18) + 1 = ((u + 1 : ℕ) : ℤ) - 18 := by push_cast; ring
  have e2 : ((u : ℤ) - 18) - 1 = ((u - 1 : ℕ) : ℤ) - 18 := by
    have h1 : 1 ≤ u := by omega
    push_cast [Nat.cast_sub h1]; ring
  have e3 : ((v : ℤ) - 18) + 1 = ((v + 1 : ℕ) : ℤ) - 18 := by push_cast; ring
  have e4 : ((v : ℤ) - 18) - 1 = ((v - 1 : ℕ) : ℤ) - 18 := by
    have h1 : 1 ≤ v := by omega
    push_cast [Nat.cast_sub h1]; ring
  simp only [cell]
  rw [e1, e2, e3, e4, h u v (by omega) (by omega) (by omega) (by omega),
    h (u + 1) v (by omega) (by omega) (by omega) (by omega),
    h (u - 1) v (by omega) (by omega) (by omega) (by omega),
    h u (v + 1) (by omega) (by omega) (by omega) (by omega),
    h u (v - 1) (by omega) (by omega) (by omega) (by omega)]
  rfl

private def r0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r1 : List ℕ := [0, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719214590, 68718559230, 68719214590, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 68719476734, 0]

private def r2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 1376256, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r3 : List ℕ := [0, 0, 0, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179607032, 17178951672, 17178492920, 17175707640, 17178492920, 17178951672, 17179607032, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 17179869176, 0, 0, 0]

private def r4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 262144, 0, 5586944, 0, 262144, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r5 : List ℕ := [0, 0, 0, 0, 0, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294705120, 4294049760, 4294705120, 4294049760, 4289380320, 4278198240, 4289380320, 4294049760, 4294705120, 4294049760, 4294705120, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 4294967264, 0, 0, 0, 0, 0]

private def r6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 1376256, 655360, 4472832, 2129920, 22368256, 2129920, 4472832, 655360, 1376256, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1073741696, 1073741696, 1073741696, 1073741696, 1073479552, 1072824192, 1072365440, 1069580160, 1067499392, 1058086784, 1049243520, 1006634880, 1049243520, 1058086784, 1067499392, 1069580160, 1072365440, 1072824192, 1073479552, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 1073741696, 0, 0, 0, 0, 0, 0, 0]

private def r8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 262144, 0, 1376256, 917504, 4472832, 2129920, 91608064, 2129920, 4472832, 917504, 1376256, 0, 262144, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 268172800, 267517440, 268172800, 267517440, 267058688, 264535552, 262848000, 253042176, 178956800, 5324800, 178956800, 253042176, 262848000, 264535552, 267058688, 267517440, 268172800, 267517440, 268172800, 268434944, 268434944, 268434944, 268434944, 268434944, 268434944, 268434944, 268434944, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r10 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1376256, 655360, 262144, 0, 1114112, 0, 71320576, 33556480, 84153344, 33556480, 71320576, 0, 1114112, 0, 262144, 655360, 1376256, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r11 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65075200, 66189312, 65730560, 63207424, 61782016, 18812928, 12296192, 7454720, 12296192, 18812928, 61782016, 63207424, 65730560, 66189312, 65075200, 62945280, 65730560, 66189312, 66844672, 67106816, 67106816, 67106816, 67106816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1376256, 0, 1376256, 0, 21254144, 0, 22368256, 0, 21254144, 0, 1376256, 0, 1376256, 917504, 5586944, 0, 262144, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r13 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15392768, 12607488, 11182080, 1114112, 11182080, 0, 11182080, 1114112, 11182080, 12607488, 15392768, 12869632, 11182080, 262144, 11182080, 15851520, 16506880, 15851520, 16506880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1376256, 0, 4472832, 0, 5586944, 0, 4472832, 0, 1376256, 2129920, 1114112, 0, 5324800, 2129920, 4472832, 655360, 1376256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2785280, 1114112, 2785280, 0, 2785280, 1114112, 2785280, 0, 655360, 262144, 3047424, 262144, 655360, 1114112, 2129920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r16 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 1376256, 0, 262144, 0, 1376256, 0, 1376256, 655360, 1376256, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 655360, 0, 655360, 0, 655360, 0, 655360, 0, 0, 0, 655360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def r18 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 0, 262144, 0, 262144, 0, 262144, 262144, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


private theorem ok0 : Ok 0 r0 := by
  intro u v _ hu _ hv
  have hd : ∀ u < 45, ∀ v < 37, (r0.getD u 0).testBit v = decide (u = 18 ∧ v = 18) := by
    decide +kernel
  rw [hd u (by omega) v (by omega)]
  simp only [cell]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, b⟩; omega
  · rintro ⟨a, b⟩; omega

private theorem ok1 : Ok 1 r1 := stepOk ok0 (by decide +kernel)

private theorem ok2 : Ok 2 r2 := stepOk ok1 (by decide +kernel)

private theorem ok3 : Ok 3 r3 := stepOk ok2 (by decide +kernel)

private theorem ok4 : Ok 4 r4 := stepOk ok3 (by decide +kernel)

private theorem ok5 : Ok 5 r5 := stepOk ok4 (by decide +kernel)

private theorem ok6 : Ok 6 r6 := stepOk ok5 (by decide +kernel)

private theorem ok7 : Ok 7 r7 := stepOk ok6 (by decide +kernel)

private theorem ok8 : Ok 8 r8 := stepOk ok7 (by decide +kernel)

private theorem ok9 : Ok 9 r9 := stepOk ok8 (by decide +kernel)

private theorem ok10 : Ok 10 r10 := stepOk ok9 (by decide +kernel)

private theorem ok11 : Ok 11 r11 := stepOk ok10 (by decide +kernel)

private theorem ok12 : Ok 12 r12 := stepOk ok11 (by decide +kernel)

private theorem ok13 : Ok 13 r13 := stepOk ok12 (by decide +kernel)

private theorem ok14 : Ok 14 r14 := stepOk ok13 (by decide +kernel)

private theorem ok15 : Ok 15 r15 := stepOk ok14 (by decide +kernel)

private theorem ok16 : Ok 16 r16 := stepOk ok15 (by decide +kernel)

private theorem ok17 : Ok 17 r17 := stepOk ok16 (by decide +kernel)

private theorem ok18 : Ok 18 r18 := stepOk ok17 (by decide +kernel)


theorem OMA.solution : OMA.R_oeis_a279142_R1_H2_R1.H1 := by
  intro t x h12 h13 hx
  obtain rfl : t = 12 := by omega
  have a := ok18 (x + 18) 18 (by omega) (by omega) (by omega) (by omega)
  have b := ok12 (x + 18) 18 (by omega) (by omega) (by omega) (by omega)
  have e : (((x + 18 : ℕ) : ℤ) - 18) = (x : ℤ) := by push_cast; ring
  have e' : (((18 : ℕ) : ℤ) - 18) = 0 := by norm_num
  rw [e, e'] at a b
  rw [a, b]
  interval_cases x <;> decide +kernel
