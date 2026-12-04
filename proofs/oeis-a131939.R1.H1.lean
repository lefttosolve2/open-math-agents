import OMAReductions.R_oeis_a131939_R1
import Mathlib

/-!
Step `oeis-a131939.R1.H1`.

A131939 restricted to `1 ≤ n ≤ 20`: for each `n` an explicit gap between consecutive
3-almost-primes of length exactly `n` is exhibited. The three side-conditions (both
endpoints have exactly three prime factors, and the open interval between them contains
none) are literal factorisations discharged by `decide`.
-/

namespace OMA.AlmostPrimeGapFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 1) ∧
    ∀ j ∈ Finset.Ioo m (m + 1), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨27, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 2) ∧
    ∀ j ∈ Finset.Ioo m (m + 2), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨18, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 3) ∧
    ∀ j ∈ Finset.Ioo m (m + 3), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨63, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 4) ∧
    ∀ j ∈ Finset.Ioo m (m + 4), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨8, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 5) ∧
    ∀ j ∈ Finset.Ioo m (m + 5), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨45, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 6) ∧
    ∀ j ∈ Finset.Ioo m (m + 6), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨12, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 7) ∧
    ∀ j ∈ Finset.Ioo m (m + 7), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨20, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 8) ∧
    ∀ j ∈ Finset.Ioo m (m + 8), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨130, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 9) ∧
    ∀ j ∈ Finset.Ioo m (m + 9), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨138, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 10) ∧
    ∀ j ∈ Finset.Ioo m (m + 10), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨154, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c11 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 11) ∧
    ∀ j ∈ Finset.Ioo m (m + 11), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨52, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c12 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 12) ∧
    ∀ j ∈ Finset.Ioo m (m + 12), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨30, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c13 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 13) ∧
    ∀ j ∈ Finset.Ioo m (m + 13), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨561, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c14 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 14) ∧
    ∀ j ∈ Finset.Ioo m (m + 14), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨78, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c15 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 15) ∧
    ∀ j ∈ Finset.Ioo m (m + 15), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨1194, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c16 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 16) ∧
    ∀ j ∈ Finset.Ioo m (m + 16), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨1930, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c17 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 17) ∧
    ∀ j ∈ Finset.Ioo m (m + 17), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨4277, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c18 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 18) ∧
    ∀ j ∈ Finset.Ioo m (m + 18), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨292, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c19 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 19) ∧
    ∀ j ∈ Finset.Ioo m (m + 19), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨5343, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c20 : ∃ m : ℕ, OMA.S_oeis_a131939.IsThreeAlmostPrime m ∧ OMA.S_oeis_a131939.IsThreeAlmostPrime (m + 20) ∧
    ∀ j ∈ Finset.Ioo m (m + 20), ¬ OMA.S_oeis_a131939.IsThreeAlmostPrime j :=
  ⟨26353, by decide, by decide, by decide⟩

end OMA.AlmostPrimeGapFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c1
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c2
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c3
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c4
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c5
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c6
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c7
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c8
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c9
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c10
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c11
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c12
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c13
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c14
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c15
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c16
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c17
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c18
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c19
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := OMA.AlmostPrimeGapFin.c20
    exact ⟨m, hm1, hm2, fun j hj1 hj2 => hm3 j (Finset.mem_Ioo.mpr ⟨hj1, hj2⟩)⟩
