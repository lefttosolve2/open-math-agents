import OMAStatements.S_oeis_a191796
import Mathlib

namespace OMA.S_oeis_a191796

open PowerSeries

lemma ne_zero_of (F F0 : PowerSeries ℚ) (e : ℕ) (h : F = X ^ e * F0) (h0 : constantCoeff F0 ≠ 0) : F ≠ 0 := by
  intro hF
  rw [h] at hF
  rcases mul_eq_zero.1 hF with h1 | h1
  · exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  · exact h0 (by simp [h1])

@[simp] lemma dn2 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2
@[simp] lemma cc2 : constantCoeff (2 : PowerSeries ℚ) = 2 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2
lemma cm2 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2 : PowerSeries ℚ) * F) = 2 * coeff m F := by
  have e : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3 : derivative ℚ (3 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3
@[simp] lemma cc3 : constantCoeff (3 : PowerSeries ℚ) = 3 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3
lemma cm3 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3 : PowerSeries ℚ) * F) = 3 * coeff m F := by
  have e : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat C 3).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4
@[simp] lemma cc4 : constantCoeff (4 : PowerSeries ℚ) = 4 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4
lemma cm4 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4 : PowerSeries ℚ) * F) = 4 * coeff m F := by
  have e : (4 : PowerSeries ℚ) = C (4 : ℚ) := (map_ofNat C 4).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5 : derivative ℚ (5 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5
@[simp] lemma cc5 : constantCoeff (5 : PowerSeries ℚ) = 5 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5
lemma cm5 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5 : PowerSeries ℚ) * F) = 5 * coeff m F := by
  have e : (5 : PowerSeries ℚ) = C (5 : ℚ) := (map_ofNat C 5).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6 : derivative ℚ (6 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6
@[simp] lemma cc6 : constantCoeff (6 : PowerSeries ℚ) = 6 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6
lemma cm6 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6 : PowerSeries ℚ) * F) = 6 * coeff m F := by
  have e : (6 : PowerSeries ℚ) = C (6 : ℚ) := (map_ofNat C 6).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7 : derivative ℚ (7 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7
@[simp] lemma cc7 : constantCoeff (7 : PowerSeries ℚ) = 7 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7
lemma cm7 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7 : PowerSeries ℚ) * F) = 7 * coeff m F := by
  have e : (7 : PowerSeries ℚ) = C (7 : ℚ) := (map_ofNat C 7).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8 : derivative ℚ (8 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8
@[simp] lemma cc8 : constantCoeff (8 : PowerSeries ℚ) = 8 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8
lemma cm8 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8 : PowerSeries ℚ) * F) = 8 * coeff m F := by
  have e : (8 : PowerSeries ℚ) = C (8 : ℚ) := (map_ofNat C 8).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9 : derivative ℚ (9 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9
@[simp] lemma cc9 : constantCoeff (9 : PowerSeries ℚ) = 9 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9
lemma cm9 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9 : PowerSeries ℚ) * F) = 9 * coeff m F := by
  have e : (9 : PowerSeries ℚ) = C (9 : ℚ) := (map_ofNat C 9).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10 : derivative ℚ (10 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10
@[simp] lemma cc10 : constantCoeff (10 : PowerSeries ℚ) = 10 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10
lemma cm10 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10 : PowerSeries ℚ) * F) = 10 * coeff m F := by
  have e : (10 : PowerSeries ℚ) = C (10 : ℚ) := (map_ofNat C 10).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11 : derivative ℚ (11 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11
@[simp] lemma cc11 : constantCoeff (11 : PowerSeries ℚ) = 11 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11
lemma cm11 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11 : PowerSeries ℚ) * F) = 11 * coeff m F := by
  have e : (11 : PowerSeries ℚ) = C (11 : ℚ) := (map_ofNat C 11).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12 : derivative ℚ (12 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12
@[simp] lemma cc12 : constantCoeff (12 : PowerSeries ℚ) = 12 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12
lemma cm12 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12 : PowerSeries ℚ) * F) = 12 * coeff m F := by
  have e : (12 : PowerSeries ℚ) = C (12 : ℚ) := (map_ofNat C 12).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13 : derivative ℚ (13 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13
@[simp] lemma cc13 : constantCoeff (13 : PowerSeries ℚ) = 13 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13
lemma cm13 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13 : PowerSeries ℚ) * F) = 13 * coeff m F := by
  have e : (13 : PowerSeries ℚ) = C (13 : ℚ) := (map_ofNat C 13).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14 : derivative ℚ (14 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14
@[simp] lemma cc14 : constantCoeff (14 : PowerSeries ℚ) = 14 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14
lemma cm14 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14 : PowerSeries ℚ) * F) = 14 * coeff m F := by
  have e : (14 : PowerSeries ℚ) = C (14 : ℚ) := (map_ofNat C 14).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15 : derivative ℚ (15 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15
@[simp] lemma cc15 : constantCoeff (15 : PowerSeries ℚ) = 15 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15
lemma cm15 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15 : PowerSeries ℚ) * F) = 15 * coeff m F := by
  have e : (15 : PowerSeries ℚ) = C (15 : ℚ) := (map_ofNat C 15).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn16 : derivative ℚ (16 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 16
@[simp] lemma cc16 : constantCoeff (16 : PowerSeries ℚ) = 16 := by simpa using map_natCast (constantCoeff (R := ℚ)) 16
lemma cm16 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((16 : PowerSeries ℚ) * F) = 16 * coeff m F := by
  have e : (16 : PowerSeries ℚ) = C (16 : ℚ) := (map_ofNat C 16).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17 : derivative ℚ (17 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17
@[simp] lemma cc17 : constantCoeff (17 : PowerSeries ℚ) = 17 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17
lemma cm17 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17 : PowerSeries ℚ) * F) = 17 * coeff m F := by
  have e : (17 : PowerSeries ℚ) = C (17 : ℚ) := (map_ofNat C 17).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18 : derivative ℚ (18 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18
@[simp] lemma cc18 : constantCoeff (18 : PowerSeries ℚ) = 18 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18
lemma cm18 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18 : PowerSeries ℚ) * F) = 18 * coeff m F := by
  have e : (18 : PowerSeries ℚ) = C (18 : ℚ) := (map_ofNat C 18).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19 : derivative ℚ (19 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19
@[simp] lemma cc19 : constantCoeff (19 : PowerSeries ℚ) = 19 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19
lemma cm19 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19 : PowerSeries ℚ) * F) = 19 * coeff m F := by
  have e : (19 : PowerSeries ℚ) = C (19 : ℚ) := (map_ofNat C 19).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn20 : derivative ℚ (20 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 20
@[simp] lemma cc20 : constantCoeff (20 : PowerSeries ℚ) = 20 := by simpa using map_natCast (constantCoeff (R := ℚ)) 20
lemma cm20 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((20 : PowerSeries ℚ) * F) = 20 * coeff m F := by
  have e : (20 : PowerSeries ℚ) = C (20 : ℚ) := (map_ofNat C 20).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn21 : derivative ℚ (21 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 21
@[simp] lemma cc21 : constantCoeff (21 : PowerSeries ℚ) = 21 := by simpa using map_natCast (constantCoeff (R := ℚ)) 21
lemma cm21 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((21 : PowerSeries ℚ) * F) = 21 * coeff m F := by
  have e : (21 : PowerSeries ℚ) = C (21 : ℚ) := (map_ofNat C 21).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22 : derivative ℚ (22 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22
@[simp] lemma cc22 : constantCoeff (22 : PowerSeries ℚ) = 22 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22
lemma cm22 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22 : PowerSeries ℚ) * F) = 22 * coeff m F := by
  have e : (22 : PowerSeries ℚ) = C (22 : ℚ) := (map_ofNat C 22).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn23 : derivative ℚ (23 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 23
@[simp] lemma cc23 : constantCoeff (23 : PowerSeries ℚ) = 23 := by simpa using map_natCast (constantCoeff (R := ℚ)) 23
lemma cm23 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((23 : PowerSeries ℚ) * F) = 23 * coeff m F := by
  have e : (23 : PowerSeries ℚ) = C (23 : ℚ) := (map_ofNat C 23).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24 : derivative ℚ (24 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24
@[simp] lemma cc24 : constantCoeff (24 : PowerSeries ℚ) = 24 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24
lemma cm24 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24 : PowerSeries ℚ) * F) = 24 * coeff m F := by
  have e : (24 : PowerSeries ℚ) = C (24 : ℚ) := (map_ofNat C 24).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25 : derivative ℚ (25 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25
@[simp] lemma cc25 : constantCoeff (25 : PowerSeries ℚ) = 25 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25
lemma cm25 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25 : PowerSeries ℚ) * F) = 25 * coeff m F := by
  have e : (25 : PowerSeries ℚ) = C (25 : ℚ) := (map_ofNat C 25).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26 : derivative ℚ (26 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26
@[simp] lemma cc26 : constantCoeff (26 : PowerSeries ℚ) = 26 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26
lemma cm26 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26 : PowerSeries ℚ) * F) = 26 * coeff m F := by
  have e : (26 : PowerSeries ℚ) = C (26 : ℚ) := (map_ofNat C 26).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28 : derivative ℚ (28 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28
@[simp] lemma cc28 : constantCoeff (28 : PowerSeries ℚ) = 28 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28
lemma cm28 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28 : PowerSeries ℚ) * F) = 28 * coeff m F := by
  have e : (28 : PowerSeries ℚ) = C (28 : ℚ) := (map_ofNat C 28).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30 : derivative ℚ (30 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30
@[simp] lemma cc30 : constantCoeff (30 : PowerSeries ℚ) = 30 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30
lemma cm30 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30 : PowerSeries ℚ) * F) = 30 * coeff m F := by
  have e : (30 : PowerSeries ℚ) = C (30 : ℚ) := (map_ofNat C 30).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn31 : derivative ℚ (31 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 31
@[simp] lemma cc31 : constantCoeff (31 : PowerSeries ℚ) = 31 := by simpa using map_natCast (constantCoeff (R := ℚ)) 31
lemma cm31 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((31 : PowerSeries ℚ) * F) = 31 * coeff m F := by
  have e : (31 : PowerSeries ℚ) = C (31 : ℚ) := (map_ofNat C 31).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn32 : derivative ℚ (32 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 32
@[simp] lemma cc32 : constantCoeff (32 : PowerSeries ℚ) = 32 := by simpa using map_natCast (constantCoeff (R := ℚ)) 32
lemma cm32 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((32 : PowerSeries ℚ) * F) = 32 * coeff m F := by
  have e : (32 : PowerSeries ℚ) = C (32 : ℚ) := (map_ofNat C 32).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn33 : derivative ℚ (33 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 33
@[simp] lemma cc33 : constantCoeff (33 : PowerSeries ℚ) = 33 := by simpa using map_natCast (constantCoeff (R := ℚ)) 33
lemma cm33 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((33 : PowerSeries ℚ) * F) = 33 * coeff m F := by
  have e : (33 : PowerSeries ℚ) = C (33 : ℚ) := (map_ofNat C 33).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn35 : derivative ℚ (35 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 35
@[simp] lemma cc35 : constantCoeff (35 : PowerSeries ℚ) = 35 := by simpa using map_natCast (constantCoeff (R := ℚ)) 35
lemma cm35 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((35 : PowerSeries ℚ) * F) = 35 * coeff m F := by
  have e : (35 : PowerSeries ℚ) = C (35 : ℚ) := (map_ofNat C 35).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36 : derivative ℚ (36 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36
@[simp] lemma cc36 : constantCoeff (36 : PowerSeries ℚ) = 36 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36
lemma cm36 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36 : PowerSeries ℚ) * F) = 36 * coeff m F := by
  have e : (36 : PowerSeries ℚ) = C (36 : ℚ) := (map_ofNat C 36).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37 : derivative ℚ (37 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37
@[simp] lemma cc37 : constantCoeff (37 : PowerSeries ℚ) = 37 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37
lemma cm37 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37 : PowerSeries ℚ) * F) = 37 * coeff m F := by
  have e : (37 : PowerSeries ℚ) = C (37 : ℚ) := (map_ofNat C 37).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn38 : derivative ℚ (38 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 38
@[simp] lemma cc38 : constantCoeff (38 : PowerSeries ℚ) = 38 := by simpa using map_natCast (constantCoeff (R := ℚ)) 38
lemma cm38 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((38 : PowerSeries ℚ) * F) = 38 * coeff m F := by
  have e : (38 : PowerSeries ℚ) = C (38 : ℚ) := (map_ofNat C 38).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn39 : derivative ℚ (39 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 39
@[simp] lemma cc39 : constantCoeff (39 : PowerSeries ℚ) = 39 := by simpa using map_natCast (constantCoeff (R := ℚ)) 39
lemma cm39 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((39 : PowerSeries ℚ) * F) = 39 * coeff m F := by
  have e : (39 : PowerSeries ℚ) = C (39 : ℚ) := (map_ofNat C 39).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn40 : derivative ℚ (40 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 40
@[simp] lemma cc40 : constantCoeff (40 : PowerSeries ℚ) = 40 := by simpa using map_natCast (constantCoeff (R := ℚ)) 40
lemma cm40 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((40 : PowerSeries ℚ) * F) = 40 * coeff m F := by
  have e : (40 : PowerSeries ℚ) = C (40 : ℚ) := (map_ofNat C 40).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn42 : derivative ℚ (42 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 42
@[simp] lemma cc42 : constantCoeff (42 : PowerSeries ℚ) = 42 := by simpa using map_natCast (constantCoeff (R := ℚ)) 42
lemma cm42 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((42 : PowerSeries ℚ) * F) = 42 * coeff m F := by
  have e : (42 : PowerSeries ℚ) = C (42 : ℚ) := (map_ofNat C 42).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn44 : derivative ℚ (44 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 44
@[simp] lemma cc44 : constantCoeff (44 : PowerSeries ℚ) = 44 := by simpa using map_natCast (constantCoeff (R := ℚ)) 44
lemma cm44 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((44 : PowerSeries ℚ) * F) = 44 * coeff m F := by
  have e : (44 : PowerSeries ℚ) = C (44 : ℚ) := (map_ofNat C 44).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn47 : derivative ℚ (47 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 47
@[simp] lemma cc47 : constantCoeff (47 : PowerSeries ℚ) = 47 := by simpa using map_natCast (constantCoeff (R := ℚ)) 47
lemma cm47 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((47 : PowerSeries ℚ) * F) = 47 * coeff m F := by
  have e : (47 : PowerSeries ℚ) = C (47 : ℚ) := (map_ofNat C 47).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn48 : derivative ℚ (48 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 48
@[simp] lemma cc48 : constantCoeff (48 : PowerSeries ℚ) = 48 := by simpa using map_natCast (constantCoeff (R := ℚ)) 48
lemma cm48 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((48 : PowerSeries ℚ) * F) = 48 * coeff m F := by
  have e : (48 : PowerSeries ℚ) = C (48 : ℚ) := (map_ofNat C 48).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn52 : derivative ℚ (52 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 52
@[simp] lemma cc52 : constantCoeff (52 : PowerSeries ℚ) = 52 := by simpa using map_natCast (constantCoeff (R := ℚ)) 52
lemma cm52 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((52 : PowerSeries ℚ) * F) = 52 * coeff m F := by
  have e : (52 : PowerSeries ℚ) = C (52 : ℚ) := (map_ofNat C 52).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn56 : derivative ℚ (56 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 56
@[simp] lemma cc56 : constantCoeff (56 : PowerSeries ℚ) = 56 := by simpa using map_natCast (constantCoeff (R := ℚ)) 56
lemma cm56 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((56 : PowerSeries ℚ) * F) = 56 * coeff m F := by
  have e : (56 : PowerSeries ℚ) = C (56 : ℚ) := (map_ofNat C 56).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60 : derivative ℚ (60 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60
@[simp] lemma cc60 : constantCoeff (60 : PowerSeries ℚ) = 60 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60
lemma cm60 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60 : PowerSeries ℚ) * F) = 60 * coeff m F := by
  have e : (60 : PowerSeries ℚ) = C (60 : ℚ) := (map_ofNat C 60).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn62 : derivative ℚ (62 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 62
@[simp] lemma cc62 : constantCoeff (62 : PowerSeries ℚ) = 62 := by simpa using map_natCast (constantCoeff (R := ℚ)) 62
lemma cm62 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((62 : PowerSeries ℚ) * F) = 62 * coeff m F := by
  have e : (62 : PowerSeries ℚ) = C (62 : ℚ) := (map_ofNat C 62).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64 : derivative ℚ (64 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64
@[simp] lemma cc64 : constantCoeff (64 : PowerSeries ℚ) = 64 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64
lemma cm64 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64 : PowerSeries ℚ) * F) = 64 * coeff m F := by
  have e : (64 : PowerSeries ℚ) = C (64 : ℚ) := (map_ofNat C 64).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn68 : derivative ℚ (68 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 68
@[simp] lemma cc68 : constantCoeff (68 : PowerSeries ℚ) = 68 := by simpa using map_natCast (constantCoeff (R := ℚ)) 68
lemma cm68 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((68 : PowerSeries ℚ) * F) = 68 * coeff m F := by
  have e : (68 : PowerSeries ℚ) = C (68 : ℚ) := (map_ofNat C 68).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn72 : derivative ℚ (72 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 72
@[simp] lemma cc72 : constantCoeff (72 : PowerSeries ℚ) = 72 := by simpa using map_natCast (constantCoeff (R := ℚ)) 72
lemma cm72 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((72 : PowerSeries ℚ) * F) = 72 * coeff m F := by
  have e : (72 : PowerSeries ℚ) = C (72 : ℚ) := (map_ofNat C 72).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn80 : derivative ℚ (80 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 80
@[simp] lemma cc80 : constantCoeff (80 : PowerSeries ℚ) = 80 := by simpa using map_natCast (constantCoeff (R := ℚ)) 80
lemma cm80 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((80 : PowerSeries ℚ) * F) = 80 * coeff m F := by
  have e : (80 : PowerSeries ℚ) = C (80 : ℚ) := (map_ofNat C 80).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn81 : derivative ℚ (81 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 81
@[simp] lemma cc81 : constantCoeff (81 : PowerSeries ℚ) = 81 := by simpa using map_natCast (constantCoeff (R := ℚ)) 81
lemma cm81 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((81 : PowerSeries ℚ) * F) = 81 * coeff m F := by
  have e : (81 : PowerSeries ℚ) = C (81 : ℚ) := (map_ofNat C 81).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn82 : derivative ℚ (82 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 82
@[simp] lemma cc82 : constantCoeff (82 : PowerSeries ℚ) = 82 := by simpa using map_natCast (constantCoeff (R := ℚ)) 82
lemma cm82 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((82 : PowerSeries ℚ) * F) = 82 * coeff m F := by
  have e : (82 : PowerSeries ℚ) = C (82 : ℚ) := (map_ofNat C 82).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn85 : derivative ℚ (85 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 85
@[simp] lemma cc85 : constantCoeff (85 : PowerSeries ℚ) = 85 := by simpa using map_natCast (constantCoeff (R := ℚ)) 85
lemma cm85 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((85 : PowerSeries ℚ) * F) = 85 * coeff m F := by
  have e : (85 : PowerSeries ℚ) = C (85 : ℚ) := (map_ofNat C 85).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn92 : derivative ℚ (92 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 92
@[simp] lemma cc92 : constantCoeff (92 : PowerSeries ℚ) = 92 := by simpa using map_natCast (constantCoeff (R := ℚ)) 92
lemma cm92 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((92 : PowerSeries ℚ) * F) = 92 * coeff m F := by
  have e : (92 : PowerSeries ℚ) = C (92 : ℚ) := (map_ofNat C 92).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn96 : derivative ℚ (96 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 96
@[simp] lemma cc96 : constantCoeff (96 : PowerSeries ℚ) = 96 := by simpa using map_natCast (constantCoeff (R := ℚ)) 96
lemma cm96 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((96 : PowerSeries ℚ) * F) = 96 * coeff m F := by
  have e : (96 : PowerSeries ℚ) = C (96 : ℚ) := (map_ofNat C 96).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn100 : derivative ℚ (100 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 100
@[simp] lemma cc100 : constantCoeff (100 : PowerSeries ℚ) = 100 := by simpa using map_natCast (constantCoeff (R := ℚ)) 100
lemma cm100 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((100 : PowerSeries ℚ) * F) = 100 * coeff m F := by
  have e : (100 : PowerSeries ℚ) = C (100 : ℚ) := (map_ofNat C 100).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn104 : derivative ℚ (104 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 104
@[simp] lemma cc104 : constantCoeff (104 : PowerSeries ℚ) = 104 := by simpa using map_natCast (constantCoeff (R := ℚ)) 104
lemma cm104 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((104 : PowerSeries ℚ) * F) = 104 * coeff m F := by
  have e : (104 : PowerSeries ℚ) = C (104 : ℚ) := (map_ofNat C 104).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn108 : derivative ℚ (108 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 108
@[simp] lemma cc108 : constantCoeff (108 : PowerSeries ℚ) = 108 := by simpa using map_natCast (constantCoeff (R := ℚ)) 108
lemma cm108 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((108 : PowerSeries ℚ) * F) = 108 * coeff m F := by
  have e : (108 : PowerSeries ℚ) = C (108 : ℚ) := (map_ofNat C 108).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn109 : derivative ℚ (109 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 109
@[simp] lemma cc109 : constantCoeff (109 : PowerSeries ℚ) = 109 := by simpa using map_natCast (constantCoeff (R := ℚ)) 109
lemma cm109 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((109 : PowerSeries ℚ) * F) = 109 * coeff m F := by
  have e : (109 : PowerSeries ℚ) = C (109 : ℚ) := (map_ofNat C 109).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn110 : derivative ℚ (110 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 110
@[simp] lemma cc110 : constantCoeff (110 : PowerSeries ℚ) = 110 := by simpa using map_natCast (constantCoeff (R := ℚ)) 110
lemma cm110 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((110 : PowerSeries ℚ) * F) = 110 * coeff m F := by
  have e : (110 : PowerSeries ℚ) = C (110 : ℚ) := (map_ofNat C 110).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn112 : derivative ℚ (112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 112
@[simp] lemma cc112 : constantCoeff (112 : PowerSeries ℚ) = 112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 112
lemma cm112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((112 : PowerSeries ℚ) * F) = 112 * coeff m F := by
  have e : (112 : PowerSeries ℚ) = C (112 : ℚ) := (map_ofNat C 112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn114 : derivative ℚ (114 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 114
@[simp] lemma cc114 : constantCoeff (114 : PowerSeries ℚ) = 114 := by simpa using map_natCast (constantCoeff (R := ℚ)) 114
lemma cm114 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((114 : PowerSeries ℚ) * F) = 114 * coeff m F := by
  have e : (114 : PowerSeries ℚ) = C (114 : ℚ) := (map_ofNat C 114).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn125 : derivative ℚ (125 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 125
@[simp] lemma cc125 : constantCoeff (125 : PowerSeries ℚ) = 125 := by simpa using map_natCast (constantCoeff (R := ℚ)) 125
lemma cm125 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((125 : PowerSeries ℚ) * F) = 125 * coeff m F := by
  have e : (125 : PowerSeries ℚ) = C (125 : ℚ) := (map_ofNat C 125).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn126 : derivative ℚ (126 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 126
@[simp] lemma cc126 : constantCoeff (126 : PowerSeries ℚ) = 126 := by simpa using map_natCast (constantCoeff (R := ℚ)) 126
lemma cm126 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((126 : PowerSeries ℚ) * F) = 126 * coeff m F := by
  have e : (126 : PowerSeries ℚ) = C (126 : ℚ) := (map_ofNat C 126).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn127 : derivative ℚ (127 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 127
@[simp] lemma cc127 : constantCoeff (127 : PowerSeries ℚ) = 127 := by simpa using map_natCast (constantCoeff (R := ℚ)) 127
lemma cm127 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((127 : PowerSeries ℚ) * F) = 127 * coeff m F := by
  have e : (127 : PowerSeries ℚ) = C (127 : ℚ) := (map_ofNat C 127).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn128 : derivative ℚ (128 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 128
@[simp] lemma cc128 : constantCoeff (128 : PowerSeries ℚ) = 128 := by simpa using map_natCast (constantCoeff (R := ℚ)) 128
lemma cm128 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((128 : PowerSeries ℚ) * F) = 128 * coeff m F := by
  have e : (128 : PowerSeries ℚ) = C (128 : ℚ) := (map_ofNat C 128).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn140 : derivative ℚ (140 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 140
@[simp] lemma cc140 : constantCoeff (140 : PowerSeries ℚ) = 140 := by simpa using map_natCast (constantCoeff (R := ℚ)) 140
lemma cm140 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((140 : PowerSeries ℚ) * F) = 140 * coeff m F := by
  have e : (140 : PowerSeries ℚ) = C (140 : ℚ) := (map_ofNat C 140).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn141 : derivative ℚ (141 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 141
@[simp] lemma cc141 : constantCoeff (141 : PowerSeries ℚ) = 141 := by simpa using map_natCast (constantCoeff (R := ℚ)) 141
lemma cm141 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((141 : PowerSeries ℚ) * F) = 141 * coeff m F := by
  have e : (141 : PowerSeries ℚ) = C (141 : ℚ) := (map_ofNat C 141).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn151 : derivative ℚ (151 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 151
@[simp] lemma cc151 : constantCoeff (151 : PowerSeries ℚ) = 151 := by simpa using map_natCast (constantCoeff (R := ℚ)) 151
lemma cm151 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((151 : PowerSeries ℚ) * F) = 151 * coeff m F := by
  have e : (151 : PowerSeries ℚ) = C (151 : ℚ) := (map_ofNat C 151).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn152 : derivative ℚ (152 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 152
@[simp] lemma cc152 : constantCoeff (152 : PowerSeries ℚ) = 152 := by simpa using map_natCast (constantCoeff (R := ℚ)) 152
lemma cm152 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((152 : PowerSeries ℚ) * F) = 152 * coeff m F := by
  have e : (152 : PowerSeries ℚ) = C (152 : ℚ) := (map_ofNat C 152).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn154 : derivative ℚ (154 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 154
@[simp] lemma cc154 : constantCoeff (154 : PowerSeries ℚ) = 154 := by simpa using map_natCast (constantCoeff (R := ℚ)) 154
lemma cm154 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((154 : PowerSeries ℚ) * F) = 154 * coeff m F := by
  have e : (154 : PowerSeries ℚ) = C (154 : ℚ) := (map_ofNat C 154).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn158 : derivative ℚ (158 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 158
@[simp] lemma cc158 : constantCoeff (158 : PowerSeries ℚ) = 158 := by simpa using map_natCast (constantCoeff (R := ℚ)) 158
lemma cm158 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((158 : PowerSeries ℚ) * F) = 158 * coeff m F := by
  have e : (158 : PowerSeries ℚ) = C (158 : ℚ) := (map_ofNat C 158).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn162 : derivative ℚ (162 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 162
@[simp] lemma cc162 : constantCoeff (162 : PowerSeries ℚ) = 162 := by simpa using map_natCast (constantCoeff (R := ℚ)) 162
lemma cm162 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((162 : PowerSeries ℚ) * F) = 162 * coeff m F := by
  have e : (162 : PowerSeries ℚ) = C (162 : ℚ) := (map_ofNat C 162).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn176 : derivative ℚ (176 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 176
@[simp] lemma cc176 : constantCoeff (176 : PowerSeries ℚ) = 176 := by simpa using map_natCast (constantCoeff (R := ℚ)) 176
lemma cm176 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((176 : PowerSeries ℚ) * F) = 176 * coeff m F := by
  have e : (176 : PowerSeries ℚ) = C (176 : ℚ) := (map_ofNat C 176).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn190 : derivative ℚ (190 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 190
@[simp] lemma cc190 : constantCoeff (190 : PowerSeries ℚ) = 190 := by simpa using map_natCast (constantCoeff (R := ℚ)) 190
lemma cm190 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((190 : PowerSeries ℚ) * F) = 190 * coeff m F := by
  have e : (190 : PowerSeries ℚ) = C (190 : ℚ) := (map_ofNat C 190).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn208 : derivative ℚ (208 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 208
@[simp] lemma cc208 : constantCoeff (208 : PowerSeries ℚ) = 208 := by simpa using map_natCast (constantCoeff (R := ℚ)) 208
lemma cm208 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((208 : PowerSeries ℚ) * F) = 208 * coeff m F := by
  have e : (208 : PowerSeries ℚ) = C (208 : ℚ) := (map_ofNat C 208).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn212 : derivative ℚ (212 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 212
@[simp] lemma cc212 : constantCoeff (212 : PowerSeries ℚ) = 212 := by simpa using map_natCast (constantCoeff (R := ℚ)) 212
lemma cm212 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((212 : PowerSeries ℚ) * F) = 212 * coeff m F := by
  have e : (212 : PowerSeries ℚ) = C (212 : ℚ) := (map_ofNat C 212).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn234 : derivative ℚ (234 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 234
@[simp] lemma cc234 : constantCoeff (234 : PowerSeries ℚ) = 234 := by simpa using map_natCast (constantCoeff (R := ℚ)) 234
lemma cm234 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((234 : PowerSeries ℚ) * F) = 234 * coeff m F := by
  have e : (234 : PowerSeries ℚ) = C (234 : ℚ) := (map_ofNat C 234).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn238 : derivative ℚ (238 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 238
@[simp] lemma cc238 : constantCoeff (238 : PowerSeries ℚ) = 238 := by simpa using map_natCast (constantCoeff (R := ℚ)) 238
lemma cm238 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((238 : PowerSeries ℚ) * F) = 238 * coeff m F := by
  have e : (238 : PowerSeries ℚ) = C (238 : ℚ) := (map_ofNat C 238).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn240 : derivative ℚ (240 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 240
@[simp] lemma cc240 : constantCoeff (240 : PowerSeries ℚ) = 240 := by simpa using map_natCast (constantCoeff (R := ℚ)) 240
lemma cm240 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((240 : PowerSeries ℚ) * F) = 240 * coeff m F := by
  have e : (240 : PowerSeries ℚ) = C (240 : ℚ) := (map_ofNat C 240).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn246 : derivative ℚ (246 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 246
@[simp] lemma cc246 : constantCoeff (246 : PowerSeries ℚ) = 246 := by simpa using map_natCast (constantCoeff (R := ℚ)) 246
lemma cm246 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((246 : PowerSeries ℚ) * F) = 246 * coeff m F := by
  have e : (246 : PowerSeries ℚ) = C (246 : ℚ) := (map_ofNat C 246).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn256 : derivative ℚ (256 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 256
@[simp] lemma cc256 : constantCoeff (256 : PowerSeries ℚ) = 256 := by simpa using map_natCast (constantCoeff (R := ℚ)) 256
lemma cm256 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((256 : PowerSeries ℚ) * F) = 256 * coeff m F := by
  have e : (256 : PowerSeries ℚ) = C (256 : ℚ) := (map_ofNat C 256).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn258 : derivative ℚ (258 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 258
@[simp] lemma cc258 : constantCoeff (258 : PowerSeries ℚ) = 258 := by simpa using map_natCast (constantCoeff (R := ℚ)) 258
lemma cm258 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((258 : PowerSeries ℚ) * F) = 258 * coeff m F := by
  have e : (258 : PowerSeries ℚ) = C (258 : ℚ) := (map_ofNat C 258).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn268 : derivative ℚ (268 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 268
@[simp] lemma cc268 : constantCoeff (268 : PowerSeries ℚ) = 268 := by simpa using map_natCast (constantCoeff (R := ℚ)) 268
lemma cm268 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((268 : PowerSeries ℚ) * F) = 268 * coeff m F := by
  have e : (268 : PowerSeries ℚ) = C (268 : ℚ) := (map_ofNat C 268).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn276 : derivative ℚ (276 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 276
@[simp] lemma cc276 : constantCoeff (276 : PowerSeries ℚ) = 276 := by simpa using map_natCast (constantCoeff (R := ℚ)) 276
lemma cm276 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((276 : PowerSeries ℚ) * F) = 276 * coeff m F := by
  have e : (276 : PowerSeries ℚ) = C (276 : ℚ) := (map_ofNat C 276).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn286 : derivative ℚ (286 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 286
@[simp] lemma cc286 : constantCoeff (286 : PowerSeries ℚ) = 286 := by simpa using map_natCast (constantCoeff (R := ℚ)) 286
lemma cm286 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((286 : PowerSeries ℚ) * F) = 286 * coeff m F := by
  have e : (286 : PowerSeries ℚ) = C (286 : ℚ) := (map_ofNat C 286).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn296 : derivative ℚ (296 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 296
@[simp] lemma cc296 : constantCoeff (296 : PowerSeries ℚ) = 296 := by simpa using map_natCast (constantCoeff (R := ℚ)) 296
lemma cm296 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((296 : PowerSeries ℚ) * F) = 296 * coeff m F := by
  have e : (296 : PowerSeries ℚ) = C (296 : ℚ) := (map_ofNat C 296).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn312 : derivative ℚ (312 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 312
@[simp] lemma cc312 : constantCoeff (312 : PowerSeries ℚ) = 312 := by simpa using map_natCast (constantCoeff (R := ℚ)) 312
lemma cm312 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((312 : PowerSeries ℚ) * F) = 312 * coeff m F := by
  have e : (312 : PowerSeries ℚ) = C (312 : ℚ) := (map_ofNat C 312).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn317 : derivative ℚ (317 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 317
@[simp] lemma cc317 : constantCoeff (317 : PowerSeries ℚ) = 317 := by simpa using map_natCast (constantCoeff (R := ℚ)) 317
lemma cm317 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((317 : PowerSeries ℚ) * F) = 317 * coeff m F := by
  have e : (317 : PowerSeries ℚ) = C (317 : ℚ) := (map_ofNat C 317).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn320 : derivative ℚ (320 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 320
@[simp] lemma cc320 : constantCoeff (320 : PowerSeries ℚ) = 320 := by simpa using map_natCast (constantCoeff (R := ℚ)) 320
lemma cm320 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((320 : PowerSeries ℚ) * F) = 320 * coeff m F := by
  have e : (320 : PowerSeries ℚ) = C (320 : ℚ) := (map_ofNat C 320).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn327 : derivative ℚ (327 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 327
@[simp] lemma cc327 : constantCoeff (327 : PowerSeries ℚ) = 327 := by simpa using map_natCast (constantCoeff (R := ℚ)) 327
lemma cm327 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((327 : PowerSeries ℚ) * F) = 327 * coeff m F := by
  have e : (327 : PowerSeries ℚ) = C (327 : ℚ) := (map_ofNat C 327).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn336 : derivative ℚ (336 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 336
@[simp] lemma cc336 : constantCoeff (336 : PowerSeries ℚ) = 336 := by simpa using map_natCast (constantCoeff (R := ℚ)) 336
lemma cm336 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((336 : PowerSeries ℚ) * F) = 336 * coeff m F := by
  have e : (336 : PowerSeries ℚ) = C (336 : ℚ) := (map_ofNat C 336).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn338 : derivative ℚ (338 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 338
@[simp] lemma cc338 : constantCoeff (338 : PowerSeries ℚ) = 338 := by simpa using map_natCast (constantCoeff (R := ℚ)) 338
lemma cm338 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((338 : PowerSeries ℚ) * F) = 338 * coeff m F := by
  have e : (338 : PowerSeries ℚ) = C (338 : ℚ) := (map_ofNat C 338).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn342 : derivative ℚ (342 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 342
@[simp] lemma cc342 : constantCoeff (342 : PowerSeries ℚ) = 342 := by simpa using map_natCast (constantCoeff (R := ℚ)) 342
lemma cm342 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((342 : PowerSeries ℚ) * F) = 342 * coeff m F := by
  have e : (342 : PowerSeries ℚ) = C (342 : ℚ) := (map_ofNat C 342).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn372 : derivative ℚ (372 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 372
@[simp] lemma cc372 : constantCoeff (372 : PowerSeries ℚ) = 372 := by simpa using map_natCast (constantCoeff (R := ℚ)) 372
lemma cm372 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((372 : PowerSeries ℚ) * F) = 372 * coeff m F := by
  have e : (372 : PowerSeries ℚ) = C (372 : ℚ) := (map_ofNat C 372).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn376 : derivative ℚ (376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 376
@[simp] lemma cc376 : constantCoeff (376 : PowerSeries ℚ) = 376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 376
lemma cm376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((376 : PowerSeries ℚ) * F) = 376 * coeff m F := by
  have e : (376 : PowerSeries ℚ) = C (376 : ℚ) := (map_ofNat C 376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn384 : derivative ℚ (384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 384
@[simp] lemma cc384 : constantCoeff (384 : PowerSeries ℚ) = 384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 384
lemma cm384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((384 : PowerSeries ℚ) * F) = 384 * coeff m F := by
  have e : (384 : PowerSeries ℚ) = C (384 : ℚ) := (map_ofNat C 384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn392 : derivative ℚ (392 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 392
@[simp] lemma cc392 : constantCoeff (392 : PowerSeries ℚ) = 392 := by simpa using map_natCast (constantCoeff (R := ℚ)) 392
lemma cm392 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((392 : PowerSeries ℚ) * F) = 392 * coeff m F := by
  have e : (392 : PowerSeries ℚ) = C (392 : ℚ) := (map_ofNat C 392).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn408 : derivative ℚ (408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 408
@[simp] lemma cc408 : constantCoeff (408 : PowerSeries ℚ) = 408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 408
lemma cm408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((408 : PowerSeries ℚ) * F) = 408 * coeff m F := by
  have e : (408 : PowerSeries ℚ) = C (408 : ℚ) := (map_ofNat C 408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn425 : derivative ℚ (425 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 425
@[simp] lemma cc425 : constantCoeff (425 : PowerSeries ℚ) = 425 := by simpa using map_natCast (constantCoeff (R := ℚ)) 425
lemma cm425 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((425 : PowerSeries ℚ) * F) = 425 * coeff m F := by
  have e : (425 : PowerSeries ℚ) = C (425 : ℚ) := (map_ofNat C 425).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn448 : derivative ℚ (448 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 448
@[simp] lemma cc448 : constantCoeff (448 : PowerSeries ℚ) = 448 := by simpa using map_natCast (constantCoeff (R := ℚ)) 448
lemma cm448 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((448 : PowerSeries ℚ) * F) = 448 * coeff m F := by
  have e : (448 : PowerSeries ℚ) = C (448 : ℚ) := (map_ofNat C 448).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn467 : derivative ℚ (467 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 467
@[simp] lemma cc467 : constantCoeff (467 : PowerSeries ℚ) = 467 := by simpa using map_natCast (constantCoeff (R := ℚ)) 467
lemma cm467 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((467 : PowerSeries ℚ) * F) = 467 * coeff m F := by
  have e : (467 : PowerSeries ℚ) = C (467 : ℚ) := (map_ofNat C 467).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn468 : derivative ℚ (468 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 468
@[simp] lemma cc468 : constantCoeff (468 : PowerSeries ℚ) = 468 := by simpa using map_natCast (constantCoeff (R := ℚ)) 468
lemma cm468 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((468 : PowerSeries ℚ) * F) = 468 * coeff m F := by
  have e : (468 : PowerSeries ℚ) = C (468 : ℚ) := (map_ofNat C 468).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn480 : derivative ℚ (480 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 480
@[simp] lemma cc480 : constantCoeff (480 : PowerSeries ℚ) = 480 := by simpa using map_natCast (constantCoeff (R := ℚ)) 480
lemma cm480 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((480 : PowerSeries ℚ) * F) = 480 * coeff m F := by
  have e : (480 : PowerSeries ℚ) = C (480 : ℚ) := (map_ofNat C 480).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn486 : derivative ℚ (486 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 486
@[simp] lemma cc486 : constantCoeff (486 : PowerSeries ℚ) = 486 := by simpa using map_natCast (constantCoeff (R := ℚ)) 486
lemma cm486 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((486 : PowerSeries ℚ) * F) = 486 * coeff m F := by
  have e : (486 : PowerSeries ℚ) = C (486 : ℚ) := (map_ofNat C 486).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn512 : derivative ℚ (512 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 512
@[simp] lemma cc512 : constantCoeff (512 : PowerSeries ℚ) = 512 := by simpa using map_natCast (constantCoeff (R := ℚ)) 512
lemma cm512 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((512 : PowerSeries ℚ) * F) = 512 * coeff m F := by
  have e : (512 : PowerSeries ℚ) = C (512 : ℚ) := (map_ofNat C 512).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn516 : derivative ℚ (516 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 516
@[simp] lemma cc516 : constantCoeff (516 : PowerSeries ℚ) = 516 := by simpa using map_natCast (constantCoeff (R := ℚ)) 516
lemma cm516 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((516 : PowerSeries ℚ) * F) = 516 * coeff m F := by
  have e : (516 : PowerSeries ℚ) = C (516 : ℚ) := (map_ofNat C 516).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn552 : derivative ℚ (552 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 552
@[simp] lemma cc552 : constantCoeff (552 : PowerSeries ℚ) = 552 := by simpa using map_natCast (constantCoeff (R := ℚ)) 552
lemma cm552 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((552 : PowerSeries ℚ) * F) = 552 * coeff m F := by
  have e : (552 : PowerSeries ℚ) = C (552 : ℚ) := (map_ofNat C 552).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn568 : derivative ℚ (568 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 568
@[simp] lemma cc568 : constantCoeff (568 : PowerSeries ℚ) = 568 := by simpa using map_natCast (constantCoeff (R := ℚ)) 568
lemma cm568 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((568 : PowerSeries ℚ) * F) = 568 * coeff m F := by
  have e : (568 : PowerSeries ℚ) = C (568 : ℚ) := (map_ofNat C 568).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn608 : derivative ℚ (608 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 608
@[simp] lemma cc608 : constantCoeff (608 : PowerSeries ℚ) = 608 := by simpa using map_natCast (constantCoeff (R := ℚ)) 608
lemma cm608 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((608 : PowerSeries ℚ) * F) = 608 * coeff m F := by
  have e : (608 : PowerSeries ℚ) = C (608 : ℚ) := (map_ofNat C 608).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn614 : derivative ℚ (614 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 614
@[simp] lemma cc614 : constantCoeff (614 : PowerSeries ℚ) = 614 := by simpa using map_natCast (constantCoeff (R := ℚ)) 614
lemma cm614 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((614 : PowerSeries ℚ) * F) = 614 * coeff m F := by
  have e : (614 : PowerSeries ℚ) = C (614 : ℚ) := (map_ofNat C 614).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn656 : derivative ℚ (656 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 656
@[simp] lemma cc656 : constantCoeff (656 : PowerSeries ℚ) = 656 := by simpa using map_natCast (constantCoeff (R := ℚ)) 656
lemma cm656 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((656 : PowerSeries ℚ) * F) = 656 * coeff m F := by
  have e : (656 : PowerSeries ℚ) = C (656 : ℚ) := (map_ofNat C 656).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn684 : derivative ℚ (684 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 684
@[simp] lemma cc684 : constantCoeff (684 : PowerSeries ℚ) = 684 := by simpa using map_natCast (constantCoeff (R := ℚ)) 684
lemma cm684 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((684 : PowerSeries ℚ) * F) = 684 * coeff m F := by
  have e : (684 : PowerSeries ℚ) = C (684 : ℚ) := (map_ofNat C 684).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn696 : derivative ℚ (696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 696
@[simp] lemma cc696 : constantCoeff (696 : PowerSeries ℚ) = 696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 696
lemma cm696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((696 : PowerSeries ℚ) * F) = 696 * coeff m F := by
  have e : (696 : PowerSeries ℚ) = C (696 : ℚ) := (map_ofNat C 696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn704 : derivative ℚ (704 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 704
@[simp] lemma cc704 : constantCoeff (704 : PowerSeries ℚ) = 704 := by simpa using map_natCast (constantCoeff (R := ℚ)) 704
lemma cm704 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((704 : PowerSeries ℚ) * F) = 704 * coeff m F := by
  have e : (704 : PowerSeries ℚ) = C (704 : ℚ) := (map_ofNat C 704).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn722 : derivative ℚ (722 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 722
@[simp] lemma cc722 : constantCoeff (722 : PowerSeries ℚ) = 722 := by simpa using map_natCast (constantCoeff (R := ℚ)) 722
lemma cm722 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((722 : PowerSeries ℚ) * F) = 722 * coeff m F := by
  have e : (722 : PowerSeries ℚ) = C (722 : ℚ) := (map_ofNat C 722).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn768 : derivative ℚ (768 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 768
@[simp] lemma cc768 : constantCoeff (768 : PowerSeries ℚ) = 768 := by simpa using map_natCast (constantCoeff (R := ℚ)) 768
lemma cm768 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((768 : PowerSeries ℚ) * F) = 768 * coeff m F := by
  have e : (768 : PowerSeries ℚ) = C (768 : ℚ) := (map_ofNat C 768).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn784 : derivative ℚ (784 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 784
@[simp] lemma cc784 : constantCoeff (784 : PowerSeries ℚ) = 784 := by simpa using map_natCast (constantCoeff (R := ℚ)) 784
lemma cm784 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((784 : PowerSeries ℚ) * F) = 784 * coeff m F := by
  have e : (784 : PowerSeries ℚ) = C (784 : ℚ) := (map_ofNat C 784).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn792 : derivative ℚ (792 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 792
@[simp] lemma cc792 : constantCoeff (792 : PowerSeries ℚ) = 792 := by simpa using map_natCast (constantCoeff (R := ℚ)) 792
lemma cm792 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((792 : PowerSeries ℚ) * F) = 792 * coeff m F := by
  have e : (792 : PowerSeries ℚ) = C (792 : ℚ) := (map_ofNat C 792).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn810 : derivative ℚ (810 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 810
@[simp] lemma cc810 : constantCoeff (810 : PowerSeries ℚ) = 810 := by simpa using map_natCast (constantCoeff (R := ℚ)) 810
lemma cm810 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((810 : PowerSeries ℚ) * F) = 810 * coeff m F := by
  have e : (810 : PowerSeries ℚ) = C (810 : ℚ) := (map_ofNat C 810).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn892 : derivative ℚ (892 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 892
@[simp] lemma cc892 : constantCoeff (892 : PowerSeries ℚ) = 892 := by simpa using map_natCast (constantCoeff (R := ℚ)) 892
lemma cm892 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((892 : PowerSeries ℚ) * F) = 892 * coeff m F := by
  have e : (892 : PowerSeries ℚ) = C (892 : ℚ) := (map_ofNat C 892).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn896 : derivative ℚ (896 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 896
@[simp] lemma cc896 : constantCoeff (896 : PowerSeries ℚ) = 896 := by simpa using map_natCast (constantCoeff (R := ℚ)) 896
lemma cm896 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((896 : PowerSeries ℚ) * F) = 896 * coeff m F := by
  have e : (896 : PowerSeries ℚ) = C (896 : ℚ) := (map_ofNat C 896).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn912 : derivative ℚ (912 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 912
@[simp] lemma cc912 : constantCoeff (912 : PowerSeries ℚ) = 912 := by simpa using map_natCast (constantCoeff (R := ℚ)) 912
lemma cm912 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((912 : PowerSeries ℚ) * F) = 912 * coeff m F := by
  have e : (912 : PowerSeries ℚ) = C (912 : ℚ) := (map_ofNat C 912).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn926 : derivative ℚ (926 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 926
@[simp] lemma cc926 : constantCoeff (926 : PowerSeries ℚ) = 926 := by simpa using map_natCast (constantCoeff (R := ℚ)) 926
lemma cm926 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((926 : PowerSeries ℚ) * F) = 926 * coeff m F := by
  have e : (926 : PowerSeries ℚ) = C (926 : ℚ) := (map_ofNat C 926).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn951 : derivative ℚ (951 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 951
@[simp] lemma cc951 : constantCoeff (951 : PowerSeries ℚ) = 951 := by simpa using map_natCast (constantCoeff (R := ℚ)) 951
lemma cm951 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((951 : PowerSeries ℚ) * F) = 951 * coeff m F := by
  have e : (951 : PowerSeries ℚ) = C (951 : ℚ) := (map_ofNat C 951).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn960 : derivative ℚ (960 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 960
@[simp] lemma cc960 : constantCoeff (960 : PowerSeries ℚ) = 960 := by simpa using map_natCast (constantCoeff (R := ℚ)) 960
lemma cm960 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((960 : PowerSeries ℚ) * F) = 960 * coeff m F := by
  have e : (960 : PowerSeries ℚ) = C (960 : ℚ) := (map_ofNat C 960).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn991 : derivative ℚ (991 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 991
@[simp] lemma cc991 : constantCoeff (991 : PowerSeries ℚ) = 991 := by simpa using map_natCast (constantCoeff (R := ℚ)) 991
lemma cm991 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((991 : PowerSeries ℚ) * F) = 991 * coeff m F := by
  have e : (991 : PowerSeries ℚ) = C (991 : ℚ) := (map_ofNat C 991).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1024 : derivative ℚ (1024 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1024
@[simp] lemma cc1024 : constantCoeff (1024 : PowerSeries ℚ) = 1024 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1024
lemma cm1024 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1024 : PowerSeries ℚ) * F) = 1024 * coeff m F := by
  have e : (1024 : PowerSeries ℚ) = C (1024 : ℚ) := (map_ofNat C 1024).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1032 : derivative ℚ (1032 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1032
@[simp] lemma cc1032 : constantCoeff (1032 : PowerSeries ℚ) = 1032 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1032
lemma cm1032 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1032 : PowerSeries ℚ) * F) = 1032 * coeff m F := by
  have e : (1032 : PowerSeries ℚ) = C (1032 : ℚ) := (map_ofNat C 1032).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1078 : derivative ℚ (1078 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1078
@[simp] lemma cc1078 : constantCoeff (1078 : PowerSeries ℚ) = 1078 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1078
lemma cm1078 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1078 : PowerSeries ℚ) * F) = 1078 * coeff m F := by
  have e : (1078 : PowerSeries ℚ) = C (1078 : ℚ) := (map_ofNat C 1078).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1164 : derivative ℚ (1164 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1164
@[simp] lemma cc1164 : constantCoeff (1164 : PowerSeries ℚ) = 1164 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1164
lemma cm1164 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1164 : PowerSeries ℚ) * F) = 1164 * coeff m F := by
  have e : (1164 : PowerSeries ℚ) = C (1164 : ℚ) := (map_ofNat C 1164).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1165 : derivative ℚ (1165 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1165
@[simp] lemma cc1165 : constantCoeff (1165 : PowerSeries ℚ) = 1165 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1165
lemma cm1165 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1165 : PowerSeries ℚ) * F) = 1165 * coeff m F := by
  have e : (1165 : PowerSeries ℚ) = C (1165 : ℚ) := (map_ofNat C 1165).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1184 : derivative ℚ (1184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1184
@[simp] lemma cc1184 : constantCoeff (1184 : PowerSeries ℚ) = 1184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1184
lemma cm1184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1184 : PowerSeries ℚ) * F) = 1184 * coeff m F := by
  have e : (1184 : PowerSeries ℚ) = C (1184 : ℚ) := (map_ofNat C 1184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1246 : derivative ℚ (1246 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1246
@[simp] lemma cc1246 : constantCoeff (1246 : PowerSeries ℚ) = 1246 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1246
lemma cm1246 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1246 : PowerSeries ℚ) * F) = 1246 * coeff m F := by
  have e : (1246 : PowerSeries ℚ) = C (1246 : ℚ) := (map_ofNat C 1246).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1332 : derivative ℚ (1332 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1332
@[simp] lemma cc1332 : constantCoeff (1332 : PowerSeries ℚ) = 1332 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1332
lemma cm1332 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1332 : PowerSeries ℚ) * F) = 1332 * coeff m F := by
  have e : (1332 : PowerSeries ℚ) = C (1332 : ℚ) := (map_ofNat C 1332).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1380 : derivative ℚ (1380 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1380
@[simp] lemma cc1380 : constantCoeff (1380 : PowerSeries ℚ) = 1380 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1380
lemma cm1380 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1380 : PowerSeries ℚ) * F) = 1380 * coeff m F := by
  have e : (1380 : PowerSeries ℚ) = C (1380 : ℚ) := (map_ofNat C 1380).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1408 : derivative ℚ (1408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1408
@[simp] lemma cc1408 : constantCoeff (1408 : PowerSeries ℚ) = 1408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1408
lemma cm1408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1408 : PowerSeries ℚ) * F) = 1408 * coeff m F := by
  have e : (1408 : PowerSeries ℚ) = C (1408 : ℚ) := (map_ofNat C 1408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1418 : derivative ℚ (1418 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1418
@[simp] lemma cc1418 : constantCoeff (1418 : PowerSeries ℚ) = 1418 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1418
lemma cm1418 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1418 : PowerSeries ℚ) * F) = 1418 * coeff m F := by
  have e : (1418 : PowerSeries ℚ) = C (1418 : ℚ) := (map_ofNat C 1418).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1472 : derivative ℚ (1472 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1472
@[simp] lemma cc1472 : constantCoeff (1472 : PowerSeries ℚ) = 1472 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1472
lemma cm1472 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1472 : PowerSeries ℚ) * F) = 1472 * coeff m F := by
  have e : (1472 : PowerSeries ℚ) = C (1472 : ℚ) := (map_ofNat C 1472).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1504 : derivative ℚ (1504 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1504
@[simp] lemma cc1504 : constantCoeff (1504 : PowerSeries ℚ) = 1504 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1504
lemma cm1504 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1504 : PowerSeries ℚ) * F) = 1504 * coeff m F := by
  have e : (1504 : PowerSeries ℚ) = C (1504 : ℚ) := (map_ofNat C 1504).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1680 : derivative ℚ (1680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1680
@[simp] lemma cc1680 : constantCoeff (1680 : PowerSeries ℚ) = 1680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1680
lemma cm1680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1680 : PowerSeries ℚ) * F) = 1680 * coeff m F := by
  have e : (1680 : PowerSeries ℚ) = C (1680 : ℚ) := (map_ofNat C 1680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1681 : derivative ℚ (1681 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1681
@[simp] lemma cc1681 : constantCoeff (1681 : PowerSeries ℚ) = 1681 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1681
lemma cm1681 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1681 : PowerSeries ℚ) * F) = 1681 * coeff m F := by
  have e : (1681 : PowerSeries ℚ) = C (1681 : ℚ) := (map_ofNat C 1681).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1712 : derivative ℚ (1712 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1712
@[simp] lemma cc1712 : constantCoeff (1712 : PowerSeries ℚ) = 1712 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1712
lemma cm1712 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1712 : PowerSeries ℚ) * F) = 1712 * coeff m F := by
  have e : (1712 : PowerSeries ℚ) = C (1712 : ℚ) := (map_ofNat C 1712).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1792 : derivative ℚ (1792 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1792
@[simp] lemma cc1792 : constantCoeff (1792 : PowerSeries ℚ) = 1792 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1792
lemma cm1792 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1792 : PowerSeries ℚ) * F) = 1792 * coeff m F := by
  have e : (1792 : PowerSeries ℚ) = C (1792 : ℚ) := (map_ofNat C 1792).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1812 : derivative ℚ (1812 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1812
@[simp] lemma cc1812 : constantCoeff (1812 : PowerSeries ℚ) = 1812 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1812
lemma cm1812 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1812 : PowerSeries ℚ) * F) = 1812 * coeff m F := by
  have e : (1812 : PowerSeries ℚ) = C (1812 : ℚ) := (map_ofNat C 1812).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1816 : derivative ℚ (1816 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1816
@[simp] lemma cc1816 : constantCoeff (1816 : PowerSeries ℚ) = 1816 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1816
lemma cm1816 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1816 : PowerSeries ℚ) * F) = 1816 * coeff m F := by
  have e : (1816 : PowerSeries ℚ) = C (1816 : ℚ) := (map_ofNat C 1816).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1852 : derivative ℚ (1852 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1852
@[simp] lemma cc1852 : constantCoeff (1852 : PowerSeries ℚ) = 1852 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1852
lemma cm1852 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1852 : PowerSeries ℚ) * F) = 1852 * coeff m F := by
  have e : (1852 : PowerSeries ℚ) = C (1852 : ℚ) := (map_ofNat C 1852).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1872 : derivative ℚ (1872 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1872
@[simp] lemma cc1872 : constantCoeff (1872 : PowerSeries ℚ) = 1872 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1872
lemma cm1872 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1872 : PowerSeries ℚ) * F) = 1872 * coeff m F := by
  have e : (1872 : PowerSeries ℚ) = C (1872 : ℚ) := (map_ofNat C 1872).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1913 : derivative ℚ (1913 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1913
@[simp] lemma cc1913 : constantCoeff (1913 : PowerSeries ℚ) = 1913 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1913
lemma cm1913 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1913 : PowerSeries ℚ) * F) = 1913 * coeff m F := by
  have e : (1913 : PowerSeries ℚ) = C (1913 : ℚ) := (map_ofNat C 1913).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1920 : derivative ℚ (1920 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1920
@[simp] lemma cc1920 : constantCoeff (1920 : PowerSeries ℚ) = 1920 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1920
lemma cm1920 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1920 : PowerSeries ℚ) * F) = 1920 * coeff m F := by
  have e : (1920 : PowerSeries ℚ) = C (1920 : ℚ) := (map_ofNat C 1920).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2006 : derivative ℚ (2006 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2006
@[simp] lemma cc2006 : constantCoeff (2006 : PowerSeries ℚ) = 2006 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2006
lemma cm2006 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2006 : PowerSeries ℚ) * F) = 2006 * coeff m F := by
  have e : (2006 : PowerSeries ℚ) = C (2006 : ℚ) := (map_ofNat C 2006).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2012 : derivative ℚ (2012 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2012
@[simp] lemma cc2012 : constantCoeff (2012 : PowerSeries ℚ) = 2012 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2012
lemma cm2012 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2012 : PowerSeries ℚ) * F) = 2012 * coeff m F := by
  have e : (2012 : PowerSeries ℚ) = C (2012 : ℚ) := (map_ofNat C 2012).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2048 : derivative ℚ (2048 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2048
@[simp] lemma cc2048 : constantCoeff (2048 : PowerSeries ℚ) = 2048 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2048
lemma cm2048 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2048 : PowerSeries ℚ) * F) = 2048 * coeff m F := by
  have e : (2048 : PowerSeries ℚ) = C (2048 : ℚ) := (map_ofNat C 2048).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2112 : derivative ℚ (2112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2112
@[simp] lemma cc2112 : constantCoeff (2112 : PowerSeries ℚ) = 2112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2112
lemma cm2112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2112 : PowerSeries ℚ) * F) = 2112 * coeff m F := by
  have e : (2112 : PowerSeries ℚ) = C (2112 : ℚ) := (map_ofNat C 2112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2160 : derivative ℚ (2160 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2160
@[simp] lemma cc2160 : constantCoeff (2160 : PowerSeries ℚ) = 2160 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2160
lemma cm2160 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2160 : PowerSeries ℚ) * F) = 2160 * coeff m F := by
  have e : (2160 : PowerSeries ℚ) = C (2160 : ℚ) := (map_ofNat C 2160).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2180 : derivative ℚ (2180 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2180
@[simp] lemma cc2180 : constantCoeff (2180 : PowerSeries ℚ) = 2180 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2180
lemma cm2180 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2180 : PowerSeries ℚ) * F) = 2180 * coeff m F := by
  have e : (2180 : PowerSeries ℚ) = C (2180 : ℚ) := (map_ofNat C 2180).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2199 : derivative ℚ (2199 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2199
@[simp] lemma cc2199 : constantCoeff (2199 : PowerSeries ℚ) = 2199 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2199
lemma cm2199 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2199 : PowerSeries ℚ) * F) = 2199 * coeff m F := by
  have e : (2199 : PowerSeries ℚ) = C (2199 : ℚ) := (map_ofNat C 2199).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2219 : derivative ℚ (2219 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2219
@[simp] lemma cc2219 : constantCoeff (2219 : PowerSeries ℚ) = 2219 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2219
lemma cm2219 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2219 : PowerSeries ℚ) * F) = 2219 * coeff m F := by
  have e : (2219 : PowerSeries ℚ) = C (2219 : ℚ) := (map_ofNat C 2219).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2335 : derivative ℚ (2335 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2335
@[simp] lemma cc2335 : constantCoeff (2335 : PowerSeries ℚ) = 2335 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2335
lemma cm2335 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2335 : PowerSeries ℚ) * F) = 2335 * coeff m F := by
  have e : (2335 : PowerSeries ℚ) = C (2335 : ℚ) := (map_ofNat C 2335).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2382 : derivative ℚ (2382 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2382
@[simp] lemma cc2382 : constantCoeff (2382 : PowerSeries ℚ) = 2382 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2382
lemma cm2382 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2382 : PowerSeries ℚ) * F) = 2382 * coeff m F := by
  have e : (2382 : PowerSeries ℚ) = C (2382 : ℚ) := (map_ofNat C 2382).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2490 : derivative ℚ (2490 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2490
@[simp] lemma cc2490 : constantCoeff (2490 : PowerSeries ℚ) = 2490 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2490
lemma cm2490 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2490 : PowerSeries ℚ) * F) = 2490 * coeff m F := by
  have e : (2490 : PowerSeries ℚ) = C (2490 : ℚ) := (map_ofNat C 2490).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2527 : derivative ℚ (2527 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2527
@[simp] lemma cc2527 : constantCoeff (2527 : PowerSeries ℚ) = 2527 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2527
lemma cm2527 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2527 : PowerSeries ℚ) * F) = 2527 * coeff m F := by
  have e : (2527 : PowerSeries ℚ) = C (2527 : ℚ) := (map_ofNat C 2527).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2553 : derivative ℚ (2553 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2553
@[simp] lemma cc2553 : constantCoeff (2553 : PowerSeries ℚ) = 2553 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2553
lemma cm2553 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2553 : PowerSeries ℚ) * F) = 2553 * coeff m F := by
  have e : (2553 : PowerSeries ℚ) = C (2553 : ℚ) := (map_ofNat C 2553).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2560 : derivative ℚ (2560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2560
@[simp] lemma cc2560 : constantCoeff (2560 : PowerSeries ℚ) = 2560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2560
lemma cm2560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2560 : PowerSeries ℚ) * F) = 2560 * coeff m F := by
  have e : (2560 : PowerSeries ℚ) = C (2560 : ℚ) := (map_ofNat C 2560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2568 : derivative ℚ (2568 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2568
@[simp] lemma cc2568 : constantCoeff (2568 : PowerSeries ℚ) = 2568 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2568
lemma cm2568 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2568 : PowerSeries ℚ) * F) = 2568 * coeff m F := by
  have e : (2568 : PowerSeries ℚ) = C (2568 : ℚ) := (map_ofNat C 2568).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2624 : derivative ℚ (2624 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2624
@[simp] lemma cc2624 : constantCoeff (2624 : PowerSeries ℚ) = 2624 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2624
lemma cm2624 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2624 : PowerSeries ℚ) * F) = 2624 * coeff m F := by
  have e : (2624 : PowerSeries ℚ) = C (2624 : ℚ) := (map_ofNat C 2624).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2647 : derivative ℚ (2647 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2647
@[simp] lemma cc2647 : constantCoeff (2647 : PowerSeries ℚ) = 2647 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2647
lemma cm2647 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2647 : PowerSeries ℚ) * F) = 2647 * coeff m F := by
  have e : (2647 : PowerSeries ℚ) = C (2647 : ℚ) := (map_ofNat C 2647).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2860 : derivative ℚ (2860 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2860
@[simp] lemma cc2860 : constantCoeff (2860 : PowerSeries ℚ) = 2860 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2860
lemma cm2860 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2860 : PowerSeries ℚ) * F) = 2860 * coeff m F := by
  have e : (2860 : PowerSeries ℚ) = C (2860 : ℚ) := (map_ofNat C 2860).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2913 : derivative ℚ (2913 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2913
@[simp] lemma cc2913 : constantCoeff (2913 : PowerSeries ℚ) = 2913 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2913
lemma cm2913 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2913 : PowerSeries ℚ) * F) = 2913 * coeff m F := by
  have e : (2913 : PowerSeries ℚ) = C (2913 : ℚ) := (map_ofNat C 2913).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3008 : derivative ℚ (3008 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3008
@[simp] lemma cc3008 : constantCoeff (3008 : PowerSeries ℚ) = 3008 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3008
lemma cm3008 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3008 : PowerSeries ℚ) * F) = 3008 * coeff m F := by
  have e : (3008 : PowerSeries ℚ) = C (3008 : ℚ) := (map_ofNat C 3008).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3072 : derivative ℚ (3072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3072
@[simp] lemma cc3072 : constantCoeff (3072 : PowerSeries ℚ) = 3072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3072
lemma cm3072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3072 : PowerSeries ℚ) * F) = 3072 * coeff m F := by
  have e : (3072 : PowerSeries ℚ) = C (3072 : ℚ) := (map_ofNat C 3072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3328 : derivative ℚ (3328 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3328
@[simp] lemma cc3328 : constantCoeff (3328 : PowerSeries ℚ) = 3328 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3328
lemma cm3328 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3328 : PowerSeries ℚ) * F) = 3328 * coeff m F := by
  have e : (3328 : PowerSeries ℚ) = C (3328 : ℚ) := (map_ofNat C 3328).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3384 : derivative ℚ (3384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3384
@[simp] lemma cc3384 : constantCoeff (3384 : PowerSeries ℚ) = 3384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3384
lemma cm3384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3384 : PowerSeries ℚ) * F) = 3384 * coeff m F := by
  have e : (3384 : PowerSeries ℚ) = C (3384 : ℚ) := (map_ofNat C 3384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3400 : derivative ℚ (3400 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3400
@[simp] lemma cc3400 : constantCoeff (3400 : PowerSeries ℚ) = 3400 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3400
lemma cm3400 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3400 : PowerSeries ℚ) * F) = 3400 * coeff m F := by
  have e : (3400 : PowerSeries ℚ) = C (3400 : ℚ) := (map_ofNat C 3400).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3406 : derivative ℚ (3406 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3406
@[simp] lemma cc3406 : constantCoeff (3406 : PowerSeries ℚ) = 3406 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3406
lemma cm3406 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3406 : PowerSeries ℚ) * F) = 3406 * coeff m F := by
  have e : (3406 : PowerSeries ℚ) = C (3406 : ℚ) := (map_ofNat C 3406).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3424 : derivative ℚ (3424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3424
@[simp] lemma cc3424 : constantCoeff (3424 : PowerSeries ℚ) = 3424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3424
lemma cm3424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3424 : PowerSeries ℚ) * F) = 3424 * coeff m F := by
  have e : (3424 : PowerSeries ℚ) = C (3424 : ℚ) := (map_ofNat C 3424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3456 : derivative ℚ (3456 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3456
@[simp] lemma cc3456 : constantCoeff (3456 : PowerSeries ℚ) = 3456 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3456
lemma cm3456 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3456 : PowerSeries ℚ) * F) = 3456 * coeff m F := by
  have e : (3456 : PowerSeries ℚ) = C (3456 : ℚ) := (map_ofNat C 3456).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3621 : derivative ℚ (3621 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3621
@[simp] lemma cc3621 : constantCoeff (3621 : PowerSeries ℚ) = 3621 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3621
lemma cm3621 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3621 : PowerSeries ℚ) * F) = 3621 * coeff m F := by
  have e : (3621 : PowerSeries ℚ) = C (3621 : ℚ) := (map_ofNat C 3621).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3888 : derivative ℚ (3888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3888
@[simp] lemma cc3888 : constantCoeff (3888 : PowerSeries ℚ) = 3888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3888
lemma cm3888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3888 : PowerSeries ℚ) * F) = 3888 * coeff m F := by
  have e : (3888 : PowerSeries ℚ) = C (3888 : ℚ) := (map_ofNat C 3888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4096 : derivative ℚ (4096 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4096
@[simp] lemma cc4096 : constantCoeff (4096 : PowerSeries ℚ) = 4096 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4096
lemma cm4096 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4096 : PowerSeries ℚ) * F) = 4096 * coeff m F := by
  have e : (4096 : PowerSeries ℚ) = C (4096 : ℚ) := (map_ofNat C 4096).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4583 : derivative ℚ (4583 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4583
@[simp] lemma cc4583 : constantCoeff (4583 : PowerSeries ℚ) = 4583 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4583
lemma cm4583 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4583 : PowerSeries ℚ) * F) = 4583 * coeff m F := by
  have e : (4583 : PowerSeries ℚ) = C (4583 : ℚ) := (map_ofNat C 4583).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4698 : derivative ℚ (4698 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4698
@[simp] lemma cc4698 : constantCoeff (4698 : PowerSeries ℚ) = 4698 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4698
lemma cm4698 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4698 : PowerSeries ℚ) * F) = 4698 * coeff m F := by
  have e : (4698 : PowerSeries ℚ) = C (4698 : ℚ) := (map_ofNat C 4698).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4720 : derivative ℚ (4720 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4720
@[simp] lemma cc4720 : constantCoeff (4720 : PowerSeries ℚ) = 4720 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4720
lemma cm4720 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4720 : PowerSeries ℚ) * F) = 4720 * coeff m F := by
  have e : (4720 : PowerSeries ℚ) = C (4720 : ℚ) := (map_ofNat C 4720).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4851 : derivative ℚ (4851 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4851
@[simp] lemma cc4851 : constantCoeff (4851 : PowerSeries ℚ) = 4851 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4851
lemma cm4851 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4851 : PowerSeries ℚ) * F) = 4851 * coeff m F := by
  have e : (4851 : PowerSeries ℚ) = C (4851 : ℚ) := (map_ofNat C 4851).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5120 : derivative ℚ (5120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5120
@[simp] lemma cc5120 : constantCoeff (5120 : PowerSeries ℚ) = 5120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5120
lemma cm5120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5120 : PowerSeries ℚ) * F) = 5120 * coeff m F := by
  have e : (5120 : PowerSeries ℚ) = C (5120 : ℚ) := (map_ofNat C 5120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5470 : derivative ℚ (5470 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5470
@[simp] lemma cc5470 : constantCoeff (5470 : PowerSeries ℚ) = 5470 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5470
lemma cm5470 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5470 : PowerSeries ℚ) * F) = 5470 * coeff m F := by
  have e : (5470 : PowerSeries ℚ) = C (5470 : ℚ) := (map_ofNat C 5470).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5778 : derivative ℚ (5778 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5778
@[simp] lemma cc5778 : constantCoeff (5778 : PowerSeries ℚ) = 5778 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5778
lemma cm5778 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5778 : PowerSeries ℚ) * F) = 5778 * coeff m F := by
  have e : (5778 : PowerSeries ℚ) = C (5778 : ℚ) := (map_ofNat C 5778).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6108 : derivative ℚ (6108 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6108
@[simp] lemma cc6108 : constantCoeff (6108 : PowerSeries ℚ) = 6108 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6108
lemma cm6108 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6108 : PowerSeries ℚ) * F) = 6108 * coeff m F := by
  have e : (6108 : PowerSeries ℚ) = C (6108 : ℚ) := (map_ofNat C 6108).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6553 : derivative ℚ (6553 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6553
@[simp] lemma cc6553 : constantCoeff (6553 : PowerSeries ℚ) = 6553 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6553
lemma cm6553 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6553 : PowerSeries ℚ) * F) = 6553 * coeff m F := by
  have e : (6553 : PowerSeries ℚ) = C (6553 : ℚ) := (map_ofNat C 6553).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6896 : derivative ℚ (6896 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6896
@[simp] lemma cc6896 : constantCoeff (6896 : PowerSeries ℚ) = 6896 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6896
lemma cm6896 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6896 : PowerSeries ℚ) * F) = 6896 * coeff m F := by
  have e : (6896 : PowerSeries ℚ) = C (6896 : ℚ) := (map_ofNat C 6896).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6912 : derivative ℚ (6912 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6912
@[simp] lemma cc6912 : constantCoeff (6912 : PowerSeries ℚ) = 6912 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6912
lemma cm6912 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6912 : PowerSeries ℚ) * F) = 6912 * coeff m F := by
  have e : (6912 : PowerSeries ℚ) = C (6912 : ℚ) := (map_ofNat C 6912).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7264 : derivative ℚ (7264 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7264
@[simp] lemma cc7264 : constantCoeff (7264 : PowerSeries ℚ) = 7264 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7264
lemma cm7264 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7264 : PowerSeries ℚ) * F) = 7264 * coeff m F := by
  have e : (7264 : PowerSeries ℚ) = C (7264 : ℚ) := (map_ofNat C 7264).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7563 : derivative ℚ (7563 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7563
@[simp] lemma cc7563 : constantCoeff (7563 : PowerSeries ℚ) = 7563 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7563
lemma cm7563 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7563 : PowerSeries ℚ) * F) = 7563 * coeff m F := by
  have e : (7563 : PowerSeries ℚ) = C (7563 : ℚ) := (map_ofNat C 7563).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7568 : derivative ℚ (7568 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7568
@[simp] lemma cc7568 : constantCoeff (7568 : PowerSeries ℚ) = 7568 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7568
lemma cm7568 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7568 : PowerSeries ℚ) * F) = 7568 * coeff m F := by
  have e : (7568 : PowerSeries ℚ) = C (7568 : ℚ) := (map_ofNat C 7568).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7581 : derivative ℚ (7581 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7581
@[simp] lemma cc7581 : constantCoeff (7581 : PowerSeries ℚ) = 7581 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7581
lemma cm7581 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7581 : PowerSeries ℚ) * F) = 7581 * coeff m F := by
  have e : (7581 : PowerSeries ℚ) = C (7581 : ℚ) := (map_ofNat C 7581).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8027 : derivative ℚ (8027 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8027
@[simp] lemma cc8027 : constantCoeff (8027 : PowerSeries ℚ) = 8027 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8027
lemma cm8027 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8027 : PowerSeries ℚ) * F) = 8027 * coeff m F := by
  have e : (8027 : PowerSeries ℚ) = C (8027 : ℚ) := (map_ofNat C 8027).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8438 : derivative ℚ (8438 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8438
@[simp] lemma cc8438 : constantCoeff (8438 : PowerSeries ℚ) = 8438 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8438
lemma cm8438 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8438 : PowerSeries ℚ) * F) = 8438 * coeff m F := by
  have e : (8438 : PowerSeries ℚ) = C (8438 : ℚ) := (map_ofNat C 8438).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9260 : derivative ℚ (9260 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9260
@[simp] lemma cc9260 : constantCoeff (9260 : PowerSeries ℚ) = 9260 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9260
lemma cm9260 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9260 : PowerSeries ℚ) * F) = 9260 * coeff m F := by
  have e : (9260 : PowerSeries ℚ) = C (9260 : ℚ) := (map_ofNat C 9260).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9728 : derivative ℚ (9728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9728
@[simp] lemma cc9728 : constantCoeff (9728 : PowerSeries ℚ) = 9728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9728
lemma cm9728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9728 : PowerSeries ℚ) * F) = 9728 * coeff m F := by
  have e : (9728 : PowerSeries ℚ) = C (9728 : ℚ) := (map_ofNat C 9728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9785 : derivative ℚ (9785 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9785
@[simp] lemma cc9785 : constantCoeff (9785 : PowerSeries ℚ) = 9785 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9785
lemma cm9785 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9785 : PowerSeries ℚ) * F) = 9785 * coeff m F := by
  have e : (9785 : PowerSeries ℚ) = C (9785 : ℚ) := (map_ofNat C 9785).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10108 : derivative ℚ (10108 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10108
@[simp] lemma cc10108 : constantCoeff (10108 : PowerSeries ℚ) = 10108 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10108
lemma cm10108 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10108 : PowerSeries ℚ) * F) = 10108 * coeff m F := by
  have e : (10108 : PowerSeries ℚ) = C (10108 : ℚ) := (map_ofNat C 10108).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10389 : derivative ℚ (10389 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10389
@[simp] lemma cc10389 : constantCoeff (10389 : PowerSeries ℚ) = 10389 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10389
lemma cm10389 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10389 : PowerSeries ℚ) * F) = 10389 * coeff m F := by
  have e : (10389 : PowerSeries ℚ) = C (10389 : ℚ) := (map_ofNat C 10389).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11008 : derivative ℚ (11008 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11008
@[simp] lemma cc11008 : constantCoeff (11008 : PowerSeries ℚ) = 11008 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11008
lemma cm11008 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11008 : PowerSeries ℚ) * F) = 11008 * coeff m F := by
  have e : (11008 : PowerSeries ℚ) = C (11008 : ℚ) := (map_ofNat C 11008).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11478 : derivative ℚ (11478 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11478
@[simp] lemma cc11478 : constantCoeff (11478 : PowerSeries ℚ) = 11478 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11478
lemma cm11478 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11478 : PowerSeries ℚ) * F) = 11478 * coeff m F := by
  have e : (11478 : PowerSeries ℚ) = C (11478 : ℚ) := (map_ofNat C 11478).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11520 : derivative ℚ (11520 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11520
@[simp] lemma cc11520 : constantCoeff (11520 : PowerSeries ℚ) = 11520 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11520
lemma cm11520 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11520 : PowerSeries ℚ) * F) = 11520 * coeff m F := by
  have e : (11520 : PowerSeries ℚ) = C (11520 : ℚ) := (map_ofNat C 11520).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11962 : derivative ℚ (11962 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11962
@[simp] lemma cc11962 : constantCoeff (11962 : PowerSeries ℚ) = 11962 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11962
lemma cm11962 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11962 : PowerSeries ℚ) * F) = 11962 * coeff m F := by
  have e : (11962 : PowerSeries ℚ) = C (11962 : ℚ) := (map_ofNat C 11962).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12664 : derivative ℚ (12664 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12664
@[simp] lemma cc12664 : constantCoeff (12664 : PowerSeries ℚ) = 12664 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12664
lemma cm12664 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12664 : PowerSeries ℚ) * F) = 12664 * coeff m F := by
  have e : (12664 : PowerSeries ℚ) = C (12664 : ℚ) := (map_ofNat C 12664).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14448 : derivative ℚ (14448 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14448
@[simp] lemma cc14448 : constantCoeff (14448 : PowerSeries ℚ) = 14448 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14448
lemma cm14448 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14448 : PowerSeries ℚ) * F) = 14448 * coeff m F := by
  have e : (14448 : PowerSeries ℚ) = C (14448 : ℚ) := (map_ofNat C 14448).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14748 : derivative ℚ (14748 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14748
@[simp] lemma cc14748 : constantCoeff (14748 : PowerSeries ℚ) = 14748 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14748
lemma cm14748 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14748 : PowerSeries ℚ) * F) = 14748 * coeff m F := by
  have e : (14748 : PowerSeries ℚ) = C (14748 : ℚ) := (map_ofNat C 14748).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15204 : derivative ℚ (15204 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15204
@[simp] lemma cc15204 : constantCoeff (15204 : PowerSeries ℚ) = 15204 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15204
lemma cm15204 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15204 : PowerSeries ℚ) * F) = 15204 * coeff m F := by
  have e : (15204 : PowerSeries ℚ) = C (15204 : ℚ) := (map_ofNat C 15204).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17152 : derivative ℚ (17152 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17152
@[simp] lemma cc17152 : constantCoeff (17152 : PowerSeries ℚ) = 17152 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17152
lemma cm17152 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17152 : PowerSeries ℚ) * F) = 17152 * coeff m F := by
  have e : (17152 : PowerSeries ℚ) = C (17152 : ℚ) := (map_ofNat C 17152).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17344 : derivative ℚ (17344 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17344
@[simp] lemma cc17344 : constantCoeff (17344 : PowerSeries ℚ) = 17344 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17344
lemma cm17344 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17344 : PowerSeries ℚ) * F) = 17344 * coeff m F := by
  have e : (17344 : PowerSeries ℚ) = C (17344 : ℚ) := (map_ofNat C 17344).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17488 : derivative ℚ (17488 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17488
@[simp] lemma cc17488 : constantCoeff (17488 : PowerSeries ℚ) = 17488 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17488
lemma cm17488 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17488 : PowerSeries ℚ) * F) = 17488 * coeff m F := by
  have e : (17488 : PowerSeries ℚ) = C (17488 : ℚ) := (map_ofNat C 17488).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17805 : derivative ℚ (17805 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17805
@[simp] lemma cc17805 : constantCoeff (17805 : PowerSeries ℚ) = 17805 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17805
lemma cm17805 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17805 : PowerSeries ℚ) * F) = 17805 * coeff m F := by
  have e : (17805 : PowerSeries ℚ) = C (17805 : ℚ) := (map_ofNat C 17805).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17819 : derivative ℚ (17819 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17819
@[simp] lemma cc17819 : constantCoeff (17819 : PowerSeries ℚ) = 17819 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17819
lemma cm17819 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17819 : PowerSeries ℚ) * F) = 17819 * coeff m F := by
  have e : (17819 : PowerSeries ℚ) = C (17819 : ℚ) := (map_ofNat C 17819).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17871 : derivative ℚ (17871 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17871
@[simp] lemma cc17871 : constantCoeff (17871 : PowerSeries ℚ) = 17871 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17871
lemma cm17871 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17871 : PowerSeries ℚ) * F) = 17871 * coeff m F := by
  have e : (17871 : PowerSeries ℚ) = C (17871 : ℚ) := (map_ofNat C 17871).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18209 : derivative ℚ (18209 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18209
@[simp] lemma cc18209 : constantCoeff (18209 : PowerSeries ℚ) = 18209 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18209
lemma cm18209 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18209 : PowerSeries ℚ) * F) = 18209 * coeff m F := by
  have e : (18209 : PowerSeries ℚ) = C (18209 : ℚ) := (map_ofNat C 18209).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18490 : derivative ℚ (18490 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18490
@[simp] lemma cc18490 : constantCoeff (18490 : PowerSeries ℚ) = 18490 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18490
lemma cm18490 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18490 : PowerSeries ℚ) * F) = 18490 * coeff m F := by
  have e : (18490 : PowerSeries ℚ) = C (18490 : ℚ) := (map_ofNat C 18490).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18587 : derivative ℚ (18587 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18587
@[simp] lemma cc18587 : constantCoeff (18587 : PowerSeries ℚ) = 18587 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18587
lemma cm18587 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18587 : PowerSeries ℚ) * F) = 18587 * coeff m F := by
  have e : (18587 : PowerSeries ℚ) = C (18587 : ℚ) := (map_ofNat C 18587).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19961 : derivative ℚ (19961 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19961
@[simp] lemma cc19961 : constantCoeff (19961 : PowerSeries ℚ) = 19961 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19961
lemma cm19961 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19961 : PowerSeries ℚ) * F) = 19961 * coeff m F := by
  have e : (19961 : PowerSeries ℚ) = C (19961 : ℚ) := (map_ofNat C 19961).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn20100 : derivative ℚ (20100 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 20100
@[simp] lemma cc20100 : constantCoeff (20100 : PowerSeries ℚ) = 20100 := by simpa using map_natCast (constantCoeff (R := ℚ)) 20100
lemma cm20100 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((20100 : PowerSeries ℚ) * F) = 20100 * coeff m F := by
  have e : (20100 : PowerSeries ℚ) = C (20100 : ℚ) := (map_ofNat C 20100).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn20992 : derivative ℚ (20992 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 20992
@[simp] lemma cc20992 : constantCoeff (20992 : PowerSeries ℚ) = 20992 := by simpa using map_natCast (constantCoeff (R := ℚ)) 20992
lemma cm20992 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((20992 : PowerSeries ℚ) * F) = 20992 * coeff m F := by
  have e : (20992 : PowerSeries ℚ) = C (20992 : ℚ) := (map_ofNat C 20992).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22410 : derivative ℚ (22410 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22410
@[simp] lemma cc22410 : constantCoeff (22410 : PowerSeries ℚ) = 22410 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22410
lemma cm22410 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22410 : PowerSeries ℚ) * F) = 22410 * coeff m F := by
  have e : (22410 : PowerSeries ℚ) = C (22410 : ℚ) := (map_ofNat C 22410).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22528 : derivative ℚ (22528 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22528
@[simp] lemma cc22528 : constantCoeff (22528 : PowerSeries ℚ) = 22528 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22528
lemma cm22528 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22528 : PowerSeries ℚ) * F) = 22528 * coeff m F := by
  have e : (22528 : PowerSeries ℚ) = C (22528 : ℚ) := (map_ofNat C 22528).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn23774 : derivative ℚ (23774 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 23774
@[simp] lemma cc23774 : constantCoeff (23774 : PowerSeries ℚ) = 23774 := by simpa using map_natCast (constantCoeff (R := ℚ)) 23774
lemma cm23774 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((23774 : PowerSeries ℚ) * F) = 23774 * coeff m F := by
  have e : (23774 : PowerSeries ℚ) = C (23774 : ℚ) := (map_ofNat C 23774).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn23840 : derivative ℚ (23840 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 23840
@[simp] lemma cc23840 : constantCoeff (23840 : PowerSeries ℚ) = 23840 := by simpa using map_natCast (constantCoeff (R := ℚ)) 23840
lemma cm23840 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((23840 : PowerSeries ℚ) * F) = 23840 * coeff m F := by
  have e : (23840 : PowerSeries ℚ) = C (23840 : ℚ) := (map_ofNat C 23840).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24446 : derivative ℚ (24446 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24446
@[simp] lemma cc24446 : constantCoeff (24446 : PowerSeries ℚ) = 24446 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24446
lemma cm24446 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24446 : PowerSeries ℚ) * F) = 24446 * coeff m F := by
  have e : (24446 : PowerSeries ℚ) = C (24446 : ℚ) := (map_ofNat C 24446).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25270 : derivative ℚ (25270 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25270
@[simp] lemma cc25270 : constantCoeff (25270 : PowerSeries ℚ) = 25270 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25270
lemma cm25270 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25270 : PowerSeries ℚ) * F) = 25270 * coeff m F := by
  have e : (25270 : PowerSeries ℚ) = C (25270 : ℚ) := (map_ofNat C 25270).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25574 : derivative ℚ (25574 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25574
@[simp] lemma cc25574 : constantCoeff (25574 : PowerSeries ℚ) = 25574 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25574
lemma cm25574 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25574 : PowerSeries ℚ) * F) = 25574 * coeff m F := by
  have e : (25574 : PowerSeries ℚ) = C (25574 : ℚ) := (map_ofNat C 25574).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25688 : derivative ℚ (25688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25688
@[simp] lemma cc25688 : constantCoeff (25688 : PowerSeries ℚ) = 25688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25688
lemma cm25688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25688 : PowerSeries ℚ) * F) = 25688 * coeff m F := by
  have e : (25688 : PowerSeries ℚ) = C (25688 : ℚ) := (map_ofNat C 25688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25736 : derivative ℚ (25736 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25736
@[simp] lemma cc25736 : constantCoeff (25736 : PowerSeries ℚ) = 25736 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25736
lemma cm25736 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25736 : PowerSeries ℚ) * F) = 25736 * coeff m F := by
  have e : (25736 : PowerSeries ℚ) = C (25736 : ℚ) := (map_ofNat C 25736).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26071 : derivative ℚ (26071 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26071
@[simp] lemma cc26071 : constantCoeff (26071 : PowerSeries ℚ) = 26071 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26071
lemma cm26071 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26071 : PowerSeries ℚ) * F) = 26071 * coeff m F := by
  have e : (26071 : PowerSeries ℚ) = C (26071 : ℚ) := (map_ofNat C 26071).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26360 : derivative ℚ (26360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26360
@[simp] lemma cc26360 : constantCoeff (26360 : PowerSeries ℚ) = 26360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26360
lemma cm26360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26360 : PowerSeries ℚ) * F) = 26360 * coeff m F := by
  have e : (26360 : PowerSeries ℚ) = C (26360 : ℚ) := (map_ofNat C 26360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27536 : derivative ℚ (27536 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27536
@[simp] lemma cc27536 : constantCoeff (27536 : PowerSeries ℚ) = 27536 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27536
lemma cm27536 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27536 : PowerSeries ℚ) * F) = 27536 * coeff m F := by
  have e : (27536 : PowerSeries ℚ) = C (27536 : ℚ) := (map_ofNat C 27536).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27968 : derivative ℚ (27968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27968
@[simp] lemma cc27968 : constantCoeff (27968 : PowerSeries ℚ) = 27968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27968
lemma cm27968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27968 : PowerSeries ℚ) * F) = 27968 * coeff m F := by
  have e : (27968 : PowerSeries ℚ) = C (27968 : ℚ) := (map_ofNat C 27968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29394 : derivative ℚ (29394 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29394
@[simp] lemma cc29394 : constantCoeff (29394 : PowerSeries ℚ) = 29394 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29394
lemma cm29394 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29394 : PowerSeries ℚ) * F) = 29394 * coeff m F := by
  have e : (29394 : PowerSeries ℚ) = C (29394 : ℚ) := (map_ofNat C 29394).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29462 : derivative ℚ (29462 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29462
@[simp] lemma cc29462 : constantCoeff (29462 : PowerSeries ℚ) = 29462 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29462
lemma cm29462 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29462 : PowerSeries ℚ) * F) = 29462 * coeff m F := by
  have e : (29462 : PowerSeries ℚ) = C (29462 : ℚ) := (map_ofNat C 29462).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29760 : derivative ℚ (29760 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29760
@[simp] lemma cc29760 : constantCoeff (29760 : PowerSeries ℚ) = 29760 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29760
lemma cm29760 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29760 : PowerSeries ℚ) * F) = 29760 * coeff m F := by
  have e : (29760 : PowerSeries ℚ) = C (29760 : ℚ) := (map_ofNat C 29760).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn33362 : derivative ℚ (33362 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 33362
@[simp] lemma cc33362 : constantCoeff (33362 : PowerSeries ℚ) = 33362 := by simpa using map_natCast (constantCoeff (R := ℚ)) 33362
lemma cm33362 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((33362 : PowerSeries ℚ) * F) = 33362 * coeff m F := by
  have e : (33362 : PowerSeries ℚ) = C (33362 : ℚ) := (map_ofNat C 33362).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37905 : derivative ℚ (37905 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37905
@[simp] lemma cc37905 : constantCoeff (37905 : PowerSeries ℚ) = 37905 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37905
lemma cm37905 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37905 : PowerSeries ℚ) * F) = 37905 * coeff m F := by
  have e : (37905 : PowerSeries ℚ) = C (37905 : ℚ) := (map_ofNat C 37905).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn38762 : derivative ℚ (38762 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 38762
@[simp] lemma cc38762 : constantCoeff (38762 : PowerSeries ℚ) = 38762 := by simpa using map_natCast (constantCoeff (R := ℚ)) 38762
lemma cm38762 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((38762 : PowerSeries ℚ) * F) = 38762 * coeff m F := by
  have e : (38762 : PowerSeries ℚ) = C (38762 : ℚ) := (map_ofNat C 38762).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn44742 : derivative ℚ (44742 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 44742
@[simp] lemma cc44742 : constantCoeff (44742 : PowerSeries ℚ) = 44742 := by simpa using map_natCast (constantCoeff (R := ℚ)) 44742
lemma cm44742 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((44742 : PowerSeries ℚ) * F) = 44742 * coeff m F := by
  have e : (44742 : PowerSeries ℚ) = C (44742 : ℚ) := (map_ofNat C 44742).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn45575 : derivative ℚ (45575 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 45575
@[simp] lemma cc45575 : constantCoeff (45575 : PowerSeries ℚ) = 45575 := by simpa using map_natCast (constantCoeff (R := ℚ)) 45575
lemma cm45575 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((45575 : PowerSeries ℚ) * F) = 45575 * coeff m F := by
  have e : (45575 : PowerSeries ℚ) = C (45575 : ℚ) := (map_ofNat C 45575).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn48400 : derivative ℚ (48400 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 48400
@[simp] lemma cc48400 : constantCoeff (48400 : PowerSeries ℚ) = 48400 := by simpa using map_natCast (constantCoeff (R := ℚ)) 48400
lemma cm48400 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((48400 : PowerSeries ℚ) * F) = 48400 * coeff m F := by
  have e : (48400 : PowerSeries ℚ) = C (48400 : ℚ) := (map_ofNat C 48400).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn52838 : derivative ℚ (52838 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 52838
@[simp] lemma cc52838 : constantCoeff (52838 : PowerSeries ℚ) = 52838 := by simpa using map_natCast (constantCoeff (R := ℚ)) 52838
lemma cm52838 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((52838 : PowerSeries ℚ) * F) = 52838 * coeff m F := by
  have e : (52838 : PowerSeries ℚ) = C (52838 : ℚ) := (map_ofNat C 52838).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn54289 : derivative ℚ (54289 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 54289
@[simp] lemma cc54289 : constantCoeff (54289 : PowerSeries ℚ) = 54289 := by simpa using map_natCast (constantCoeff (R := ℚ)) 54289
lemma cm54289 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((54289 : PowerSeries ℚ) * F) = 54289 * coeff m F := by
  have e : (54289 : PowerSeries ℚ) = C (54289 : ℚ) := (map_ofNat C 54289).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn56165 : derivative ℚ (56165 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 56165
@[simp] lemma cc56165 : constantCoeff (56165 : PowerSeries ℚ) = 56165 := by simpa using map_natCast (constantCoeff (R := ℚ)) 56165
lemma cm56165 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((56165 : PowerSeries ℚ) * F) = 56165 * coeff m F := by
  have e : (56165 : PowerSeries ℚ) = C (56165 : ℚ) := (map_ofNat C 56165).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn58212 : derivative ℚ (58212 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 58212
@[simp] lemma cc58212 : constantCoeff (58212 : PowerSeries ℚ) = 58212 := by simpa using map_natCast (constantCoeff (R := ℚ)) 58212
lemma cm58212 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((58212 : PowerSeries ℚ) * F) = 58212 * coeff m F := by
  have e : (58212 : PowerSeries ℚ) = C (58212 : ℚ) := (map_ofNat C 58212).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60504 : derivative ℚ (60504 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60504
@[simp] lemma cc60504 : constantCoeff (60504 : PowerSeries ℚ) = 60504 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60504
lemma cm60504 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60504 : PowerSeries ℚ) * F) = 60504 * coeff m F := by
  have e : (60504 : PowerSeries ℚ) = C (60504 : ℚ) := (map_ofNat C 60504).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60648 : derivative ℚ (60648 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60648
@[simp] lemma cc60648 : constantCoeff (60648 : PowerSeries ℚ) = 60648 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60648
lemma cm60648 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60648 : PowerSeries ℚ) * F) = 60648 * coeff m F := by
  have e : (60648 : PowerSeries ℚ) = C (60648 : ℚ) := (map_ofNat C 60648).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64712 : derivative ℚ (64712 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64712
@[simp] lemma cc64712 : constantCoeff (64712 : PowerSeries ℚ) = 64712 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64712
lemma cm64712 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64712 : PowerSeries ℚ) * F) = 64712 * coeff m F := by
  have e : (64712 : PowerSeries ℚ) = C (64712 : ℚ) := (map_ofNat C 64712).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn66560 : derivative ℚ (66560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 66560
@[simp] lemma cc66560 : constantCoeff (66560 : PowerSeries ℚ) = 66560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 66560
lemma cm66560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((66560 : PowerSeries ℚ) * F) = 66560 * coeff m F := by
  have e : (66560 : PowerSeries ℚ) = C (66560 : ℚ) := (map_ofNat C 66560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn68000 : derivative ℚ (68000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 68000
@[simp] lemma cc68000 : constantCoeff (68000 : PowerSeries ℚ) = 68000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 68000
lemma cm68000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((68000 : PowerSeries ℚ) * F) = 68000 * coeff m F := by
  have e : (68000 : PowerSeries ℚ) = C (68000 : ℚ) := (map_ofNat C 68000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn75942 : derivative ℚ (75942 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 75942
@[simp] lemma cc75942 : constantCoeff (75942 : PowerSeries ℚ) = 75942 := by simpa using map_natCast (constantCoeff (R := ℚ)) 75942
lemma cm75942 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((75942 : PowerSeries ℚ) * F) = 75942 * coeff m F := by
  have e : (75942 : PowerSeries ℚ) = C (75942 : ℚ) := (map_ofNat C 75942).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn76800 : derivative ℚ (76800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 76800
@[simp] lemma cc76800 : constantCoeff (76800 : PowerSeries ℚ) = 76800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 76800
lemma cm76800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((76800 : PowerSeries ℚ) * F) = 76800 * coeff m F := by
  have e : (76800 : PowerSeries ℚ) = C (76800 : ℚ) := (map_ofNat C 76800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn78798 : derivative ℚ (78798 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 78798
@[simp] lemma cc78798 : constantCoeff (78798 : PowerSeries ℚ) = 78798 := by simpa using map_natCast (constantCoeff (R := ℚ)) 78798
lemma cm78798 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((78798 : PowerSeries ℚ) * F) = 78798 * coeff m F := by
  have e : (78798 : PowerSeries ℚ) = C (78798 : ℚ) := (map_ofNat C 78798).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn81920 : derivative ℚ (81920 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 81920
@[simp] lemma cc81920 : constantCoeff (81920 : PowerSeries ℚ) = 81920 := by simpa using map_natCast (constantCoeff (R := ℚ)) 81920
lemma cm81920 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((81920 : PowerSeries ℚ) * F) = 81920 * coeff m F := by
  have e : (81920 : PowerSeries ℚ) = C (81920 : ℚ) := (map_ofNat C 81920).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn90972 : derivative ℚ (90972 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 90972
@[simp] lemma cc90972 : constantCoeff (90972 : PowerSeries ℚ) = 90972 := by simpa using map_natCast (constantCoeff (R := ℚ)) 90972
lemma cm90972 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((90972 : PowerSeries ℚ) * F) = 90972 * coeff m F := by
  have e : (90972 : PowerSeries ℚ) = C (90972 : ℚ) := (map_ofNat C 90972).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn97280 : derivative ℚ (97280 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 97280
@[simp] lemma cc97280 : constantCoeff (97280 : PowerSeries ℚ) = 97280 := by simpa using map_natCast (constantCoeff (R := ℚ)) 97280
lemma cm97280 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((97280 : PowerSeries ℚ) * F) = 97280 * coeff m F := by
  have e : (97280 : PowerSeries ℚ) = C (97280 : ℚ) := (map_ofNat C 97280).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn101064 : derivative ℚ (101064 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 101064
@[simp] lemma cc101064 : constantCoeff (101064 : PowerSeries ℚ) = 101064 := by simpa using map_natCast (constantCoeff (R := ℚ)) 101064
lemma cm101064 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((101064 : PowerSeries ℚ) * F) = 101064 * coeff m F := by
  have e : (101064 : PowerSeries ℚ) = C (101064 : ℚ) := (map_ofNat C 101064).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn107635 : derivative ℚ (107635 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 107635
@[simp] lemma cc107635 : constantCoeff (107635 : PowerSeries ℚ) = 107635 := by simpa using map_natCast (constantCoeff (R := ℚ)) 107635
lemma cm107635 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((107635 : PowerSeries ℚ) * F) = 107635 * coeff m F := by
  have e : (107635 : PowerSeries ℚ) = C (107635 : ℚ) := (map_ofNat C 107635).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn109580 : derivative ℚ (109580 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 109580
@[simp] lemma cc109580 : constantCoeff (109580 : PowerSeries ℚ) = 109580 := by simpa using map_natCast (constantCoeff (R := ℚ)) 109580
lemma cm109580 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((109580 : PowerSeries ℚ) * F) = 109580 * coeff m F := by
  have e : (109580 : PowerSeries ℚ) = C (109580 : ℚ) := (map_ofNat C 109580).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn110592 : derivative ℚ (110592 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 110592
@[simp] lemma cc110592 : constantCoeff (110592 : PowerSeries ℚ) = 110592 := by simpa using map_natCast (constantCoeff (R := ℚ)) 110592
lemma cm110592 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((110592 : PowerSeries ℚ) * F) = 110592 * coeff m F := by
  have e : (110592 : PowerSeries ℚ) = C (110592 : ℚ) := (map_ofNat C 110592).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn114048 : derivative ℚ (114048 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 114048
@[simp] lemma cc114048 : constantCoeff (114048 : PowerSeries ℚ) = 114048 := by simpa using map_natCast (constantCoeff (R := ℚ)) 114048
lemma cm114048 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((114048 : PowerSeries ℚ) * F) = 114048 * coeff m F := by
  have e : (114048 : PowerSeries ℚ) = C (114048 : ℚ) := (map_ofNat C 114048).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn121296 : derivative ℚ (121296 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 121296
@[simp] lemma cc121296 : constantCoeff (121296 : PowerSeries ℚ) = 121296 := by simpa using map_natCast (constantCoeff (R := ℚ)) 121296
lemma cm121296 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((121296 : PowerSeries ℚ) * F) = 121296 * coeff m F := by
  have e : (121296 : PowerSeries ℚ) = C (121296 : ℚ) := (map_ofNat C 121296).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn130597 : derivative ℚ (130597 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 130597
@[simp] lemma cc130597 : constantCoeff (130597 : PowerSeries ℚ) = 130597 := by simpa using map_natCast (constantCoeff (R := ℚ)) 130597
lemma cm130597 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((130597 : PowerSeries ℚ) * F) = 130597 * coeff m F := by
  have e : (130597 : PowerSeries ℚ) = C (130597 : ℚ) := (map_ofNat C 130597).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn146560 : derivative ℚ (146560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 146560
@[simp] lemma cc146560 : constantCoeff (146560 : PowerSeries ℚ) = 146560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 146560
lemma cm146560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((146560 : PowerSeries ℚ) * F) = 146560 * coeff m F := by
  have e : (146560 : PowerSeries ℚ) = C (146560 : ℚ) := (map_ofNat C 146560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn157420 : derivative ℚ (157420 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 157420
@[simp] lemma cc157420 : constantCoeff (157420 : PowerSeries ℚ) = 157420 := by simpa using map_natCast (constantCoeff (R := ℚ)) 157420
lemma cm157420 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((157420 : PowerSeries ℚ) * F) = 157420 * coeff m F := by
  have e : (157420 : PowerSeries ℚ) = C (157420 : ℚ) := (map_ofNat C 157420).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn159171 : derivative ℚ (159171 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 159171
@[simp] lemma cc159171 : constantCoeff (159171 : PowerSeries ℚ) = 159171 := by simpa using map_natCast (constantCoeff (R := ℚ)) 159171
lemma cm159171 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((159171 : PowerSeries ℚ) * F) = 159171 * coeff m F := by
  have e : (159171 : PowerSeries ℚ) = C (159171 : ℚ) := (map_ofNat C 159171).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn160812 : derivative ℚ (160812 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 160812
@[simp] lemma cc160812 : constantCoeff (160812 : PowerSeries ℚ) = 160812 := by simpa using map_natCast (constantCoeff (R := ℚ)) 160812
lemma cm160812 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((160812 : PowerSeries ℚ) * F) = 160812 * coeff m F := by
  have e : (160812 : PowerSeries ℚ) = C (160812 : ℚ) := (map_ofNat C 160812).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn177296 : derivative ℚ (177296 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 177296
@[simp] lemma cc177296 : constantCoeff (177296 : PowerSeries ℚ) = 177296 := by simpa using map_natCast (constantCoeff (R := ℚ)) 177296
lemma cm177296 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((177296 : PowerSeries ℚ) * F) = 177296 * coeff m F := by
  have e : (177296 : PowerSeries ℚ) = C (177296 : ℚ) := (map_ofNat C 177296).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn182090 : derivative ℚ (182090 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 182090
@[simp] lemma cc182090 : constantCoeff (182090 : PowerSeries ℚ) = 182090 := by simpa using map_natCast (constantCoeff (R := ℚ)) 182090
lemma cm182090 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((182090 : PowerSeries ℚ) * F) = 182090 * coeff m F := by
  have e : (182090 : PowerSeries ℚ) = C (182090 : ℚ) := (map_ofNat C 182090).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn195855 : derivative ℚ (195855 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 195855
@[simp] lemma cc195855 : constantCoeff (195855 : PowerSeries ℚ) = 195855 := by simpa using map_natCast (constantCoeff (R := ℚ)) 195855
lemma cm195855 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((195855 : PowerSeries ℚ) * F) = 195855 * coeff m F := by
  have e : (195855 : PowerSeries ℚ) = C (195855 : ℚ) := (map_ofNat C 195855).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn197106 : derivative ℚ (197106 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 197106
@[simp] lemma cc197106 : constantCoeff (197106 : PowerSeries ℚ) = 197106 := by simpa using map_natCast (constantCoeff (R := ℚ)) 197106
lemma cm197106 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((197106 : PowerSeries ℚ) * F) = 197106 * coeff m F := by
  have e : (197106 : PowerSeries ℚ) = C (197106 : ℚ) := (map_ofNat C 197106).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn199859 : derivative ℚ (199859 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 199859
@[simp] lemma cc199859 : constantCoeff (199859 : PowerSeries ℚ) = 199859 := by simpa using map_natCast (constantCoeff (R := ℚ)) 199859
lemma cm199859 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((199859 : PowerSeries ℚ) * F) = 199859 * coeff m F := by
  have e : (199859 : PowerSeries ℚ) = C (199859 : ℚ) := (map_ofNat C 199859).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn202160 : derivative ℚ (202160 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 202160
@[simp] lemma cc202160 : constantCoeff (202160 : PowerSeries ℚ) = 202160 := by simpa using map_natCast (constantCoeff (R := ℚ)) 202160
lemma cm202160 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((202160 : PowerSeries ℚ) * F) = 202160 * coeff m F := by
  have e : (202160 : PowerSeries ℚ) = C (202160 : ℚ) := (map_ofNat C 202160).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn207360 : derivative ℚ (207360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 207360
@[simp] lemma cc207360 : constantCoeff (207360 : PowerSeries ℚ) = 207360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 207360
lemma cm207360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((207360 : PowerSeries ℚ) * F) = 207360 * coeff m F := by
  have e : (207360 : PowerSeries ℚ) = C (207360 : ℚ) := (map_ofNat C 207360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn211380 : derivative ℚ (211380 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 211380
@[simp] lemma cc211380 : constantCoeff (211380 : PowerSeries ℚ) = 211380 := by simpa using map_natCast (constantCoeff (R := ℚ)) 211380
lemma cm211380 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((211380 : PowerSeries ℚ) * F) = 211380 * coeff m F := by
  have e : (211380 : PowerSeries ℚ) = C (211380 : ℚ) := (map_ofNat C 211380).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn229242 : derivative ℚ (229242 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 229242
@[simp] lemma cc229242 : constantCoeff (229242 : PowerSeries ℚ) = 229242 := by simpa using map_natCast (constantCoeff (R := ℚ)) 229242
lemma cm229242 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((229242 : PowerSeries ℚ) * F) = 229242 * coeff m F := by
  have e : (229242 : PowerSeries ℚ) = C (229242 : ℚ) := (map_ofNat C 229242).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn231053 : derivative ℚ (231053 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 231053
@[simp] lemma cc231053 : constantCoeff (231053 : PowerSeries ℚ) = 231053 := by simpa using map_natCast (constantCoeff (R := ℚ)) 231053
lemma cm231053 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((231053 : PowerSeries ℚ) * F) = 231053 * coeff m F := by
  have e : (231053 : PowerSeries ℚ) = C (231053 : ℚ) := (map_ofNat C 231053).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn244832 : derivative ℚ (244832 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 244832
@[simp] lemma cc244832 : constantCoeff (244832 : PowerSeries ℚ) = 244832 := by simpa using map_natCast (constantCoeff (R := ℚ)) 244832
lemma cm244832 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((244832 : PowerSeries ℚ) * F) = 244832 * coeff m F := by
  have e : (244832 : PowerSeries ℚ) = C (244832 : ℚ) := (map_ofNat C 244832).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn247968 : derivative ℚ (247968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 247968
@[simp] lemma cc247968 : constantCoeff (247968 : PowerSeries ℚ) = 247968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 247968
lemma cm247968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((247968 : PowerSeries ℚ) * F) = 247968 * coeff m F := by
  have e : (247968 : PowerSeries ℚ) = C (247968 : ℚ) := (map_ofNat C 247968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn259493 : derivative ℚ (259493 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 259493
@[simp] lemma cc259493 : constantCoeff (259493 : PowerSeries ℚ) = 259493 := by simpa using map_natCast (constantCoeff (R := ℚ)) 259493
lemma cm259493 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((259493 : PowerSeries ℚ) * F) = 259493 * coeff m F := by
  have e : (259493 : PowerSeries ℚ) = C (259493 : ℚ) := (map_ofNat C 259493).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn260064 : derivative ℚ (260064 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 260064
@[simp] lemma cc260064 : constantCoeff (260064 : PowerSeries ℚ) = 260064 := by simpa using map_natCast (constantCoeff (R := ℚ)) 260064
lemma cm260064 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((260064 : PowerSeries ℚ) * F) = 260064 * coeff m F := by
  have e : (260064 : PowerSeries ℚ) = C (260064 : ℚ) := (map_ofNat C 260064).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn260160 : derivative ℚ (260160 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 260160
@[simp] lemma cc260160 : constantCoeff (260160 : PowerSeries ℚ) = 260160 := by simpa using map_natCast (constantCoeff (R := ℚ)) 260160
lemma cm260160 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((260160 : PowerSeries ℚ) * F) = 260160 * coeff m F := by
  have e : (260160 : PowerSeries ℚ) = C (260160 : ℚ) := (map_ofNat C 260160).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn268752 : derivative ℚ (268752 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 268752
@[simp] lemma cc268752 : constantCoeff (268752 : PowerSeries ℚ) = 268752 := by simpa using map_natCast (constantCoeff (R := ℚ)) 268752
lemma cm268752 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((268752 : PowerSeries ℚ) * F) = 268752 * coeff m F := by
  have e : (268752 : PowerSeries ℚ) = C (268752 : ℚ) := (map_ofNat C 268752).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn282108 : derivative ℚ (282108 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 282108
@[simp] lemma cc282108 : constantCoeff (282108 : PowerSeries ℚ) = 282108 := by simpa using map_natCast (constantCoeff (R := ℚ)) 282108
lemma cm282108 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((282108 : PowerSeries ℚ) * F) = 282108 * coeff m F := by
  have e : (282108 : PowerSeries ℚ) = C (282108 : ℚ) := (map_ofNat C 282108).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn291392 : derivative ℚ (291392 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 291392
@[simp] lemma cc291392 : constantCoeff (291392 : PowerSeries ℚ) = 291392 := by simpa using map_natCast (constantCoeff (R := ℚ)) 291392
lemma cm291392 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((291392 : PowerSeries ℚ) * F) = 291392 * coeff m F := by
  have e : (291392 : PowerSeries ℚ) = C (291392 : ℚ) := (map_ofNat C 291392).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn293120 : derivative ℚ (293120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 293120
@[simp] lemma cc293120 : constantCoeff (293120 : PowerSeries ℚ) = 293120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 293120
lemma cm293120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((293120 : PowerSeries ℚ) * F) = 293120 * coeff m F := by
  have e : (293120 : PowerSeries ℚ) = C (293120 : ℚ) := (map_ofNat C 293120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn293200 : derivative ℚ (293200 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 293200
@[simp] lemma cc293200 : constantCoeff (293200 : PowerSeries ℚ) = 293200 := by simpa using map_natCast (constantCoeff (R := ℚ)) 293200
lemma cm293200 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((293200 : PowerSeries ℚ) * F) = 293200 * coeff m F := by
  have e : (293200 : PowerSeries ℚ) = C (293200 : ℚ) := (map_ofNat C 293200).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn293352 : derivative ℚ (293352 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 293352
@[simp] lemma cc293352 : constantCoeff (293352 : PowerSeries ℚ) = 293352 := by simpa using map_natCast (constantCoeff (R := ℚ)) 293352
lemma cm293352 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((293352 : PowerSeries ℚ) * F) = 293352 * coeff m F := by
  have e : (293352 : PowerSeries ℚ) = C (293352 : ℚ) := (map_ofNat C 293352).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn294848 : derivative ℚ (294848 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 294848
@[simp] lemma cc294848 : constantCoeff (294848 : PowerSeries ℚ) = 294848 := by simpa using map_natCast (constantCoeff (R := ℚ)) 294848
lemma cm294848 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((294848 : PowerSeries ℚ) * F) = 294848 * coeff m F := by
  have e : (294848 : PowerSeries ℚ) = C (294848 : ℚ) := (map_ofNat C 294848).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn301500 : derivative ℚ (301500 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 301500
@[simp] lemma cc301500 : constantCoeff (301500 : PowerSeries ℚ) = 301500 := by simpa using map_natCast (constantCoeff (R := ℚ)) 301500
lemma cm301500 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((301500 : PowerSeries ℚ) * F) = 301500 * coeff m F := by
  have e : (301500 : PowerSeries ℚ) = C (301500 : ℚ) := (map_ofNat C 301500).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn308808 : derivative ℚ (308808 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 308808
@[simp] lemma cc308808 : constantCoeff (308808 : PowerSeries ℚ) = 308808 := by simpa using map_natCast (constantCoeff (R := ℚ)) 308808
lemma cm308808 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((308808 : PowerSeries ℚ) * F) = 308808 * coeff m F := by
  have e : (308808 : PowerSeries ℚ) = C (308808 : ℚ) := (map_ofNat C 308808).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn325983 : derivative ℚ (325983 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 325983
@[simp] lemma cc325983 : constantCoeff (325983 : PowerSeries ℚ) = 325983 := by simpa using map_natCast (constantCoeff (R := ℚ)) 325983
lemma cm325983 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((325983 : PowerSeries ℚ) * F) = 325983 * coeff m F := by
  have e : (325983 : PowerSeries ℚ) = C (325983 : ℚ) := (map_ofNat C 325983).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn332462 : derivative ℚ (332462 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 332462
@[simp] lemma cc332462 : constantCoeff (332462 : PowerSeries ℚ) = 332462 := by simpa using map_natCast (constantCoeff (R := ℚ)) 332462
lemma cm332462 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((332462 : PowerSeries ℚ) * F) = 332462 * coeff m F := by
  have e : (332462 : PowerSeries ℚ) = C (332462 : ℚ) := (map_ofNat C 332462).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn333792 : derivative ℚ (333792 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 333792
@[simp] lemma cc333792 : constantCoeff (333792 : PowerSeries ℚ) = 333792 := by simpa using map_natCast (constantCoeff (R := ℚ)) 333792
lemma cm333792 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((333792 : PowerSeries ℚ) * F) = 333792 * coeff m F := by
  have e : (333792 : PowerSeries ℚ) = C (333792 : ℚ) := (map_ofNat C 333792).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn338688 : derivative ℚ (338688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 338688
@[simp] lemma cc338688 : constantCoeff (338688 : PowerSeries ℚ) = 338688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 338688
lemma cm338688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((338688 : PowerSeries ℚ) * F) = 338688 * coeff m F := by
  have e : (338688 : PowerSeries ℚ) = C (338688 : ℚ) := (map_ofNat C 338688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn341543 : derivative ℚ (341543 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 341543
@[simp] lemma cc341543 : constantCoeff (341543 : PowerSeries ℚ) = 341543 := by simpa using map_natCast (constantCoeff (R := ℚ)) 341543
lemma cm341543 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((341543 : PowerSeries ℚ) * F) = 341543 * coeff m F := by
  have e : (341543 : PowerSeries ℚ) = C (341543 : ℚ) := (map_ofNat C 341543).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn359930 : derivative ℚ (359930 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 359930
@[simp] lemma cc359930 : constantCoeff (359930 : PowerSeries ℚ) = 359930 := by simpa using map_natCast (constantCoeff (R := ℚ)) 359930
lemma cm359930 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((359930 : PowerSeries ℚ) * F) = 359930 * coeff m F := by
  have e : (359930 : PowerSeries ℚ) = C (359930 : ℚ) := (map_ofNat C 359930).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn368229 : derivative ℚ (368229 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 368229
@[simp] lemma cc368229 : constantCoeff (368229 : PowerSeries ℚ) = 368229 := by simpa using map_natCast (constantCoeff (R := ℚ)) 368229
lemma cm368229 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((368229 : PowerSeries ℚ) * F) = 368229 * coeff m F := by
  have e : (368229 : PowerSeries ℚ) = C (368229 : ℚ) := (map_ofNat C 368229).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn369600 : derivative ℚ (369600 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 369600
@[simp] lemma cc369600 : constantCoeff (369600 : PowerSeries ℚ) = 369600 := by simpa using map_natCast (constantCoeff (R := ℚ)) 369600
lemma cm369600 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((369600 : PowerSeries ℚ) * F) = 369600 * coeff m F := by
  have e : (369600 : PowerSeries ℚ) = C (369600 : ℚ) := (map_ofNat C 369600).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn380384 : derivative ℚ (380384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 380384
@[simp] lemma cc380384 : constantCoeff (380384 : PowerSeries ℚ) = 380384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 380384
lemma cm380384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((380384 : PowerSeries ℚ) * F) = 380384 * coeff m F := by
  have e : (380384 : PowerSeries ℚ) = C (380384 : ℚ) := (map_ofNat C 380384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn384104 : derivative ℚ (384104 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 384104
@[simp] lemma cc384104 : constantCoeff (384104 : PowerSeries ℚ) = 384104 := by simpa using map_natCast (constantCoeff (R := ℚ)) 384104
lemma cm384104 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((384104 : PowerSeries ℚ) * F) = 384104 * coeff m F := by
  have e : (384104 : PowerSeries ℚ) = C (384104 : ℚ) := (map_ofNat C 384104).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn387328 : derivative ℚ (387328 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 387328
@[simp] lemma cc387328 : constantCoeff (387328 : PowerSeries ℚ) = 387328 := by simpa using map_natCast (constantCoeff (R := ℚ)) 387328
lemma cm387328 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((387328 : PowerSeries ℚ) * F) = 387328 * coeff m F := by
  have e : (387328 : PowerSeries ℚ) = C (387328 : ℚ) := (map_ofNat C 387328).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn395400 : derivative ℚ (395400 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 395400
@[simp] lemma cc395400 : constantCoeff (395400 : PowerSeries ℚ) = 395400 := by simpa using map_natCast (constantCoeff (R := ℚ)) 395400
lemma cm395400 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((395400 : PowerSeries ℚ) * F) = 395400 * coeff m F := by
  have e : (395400 : PowerSeries ℚ) = C (395400 : ℚ) := (map_ofNat C 395400).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn449800 : derivative ℚ (449800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 449800
@[simp] lemma cc449800 : constantCoeff (449800 : PowerSeries ℚ) = 449800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 449800
lemma cm449800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((449800 : PowerSeries ℚ) * F) = 449800 * coeff m F := by
  have e : (449800 : PowerSeries ℚ) = C (449800 : ℚ) := (map_ofNat C 449800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn458700 : derivative ℚ (458700 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 458700
@[simp] lemma cc458700 : constantCoeff (458700 : PowerSeries ℚ) = 458700 := by simpa using map_natCast (constantCoeff (R := ℚ)) 458700
lemma cm458700 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((458700 : PowerSeries ℚ) * F) = 458700 * coeff m F := by
  have e : (458700 : PowerSeries ℚ) = C (458700 : ℚ) := (map_ofNat C 458700).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn485184 : derivative ℚ (485184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 485184
@[simp] lemma cc485184 : constantCoeff (485184 : PowerSeries ℚ) = 485184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 485184
lemma cm485184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((485184 : PowerSeries ℚ) * F) = 485184 * coeff m F := by
  have e : (485184 : PowerSeries ℚ) = C (485184 : ℚ) := (map_ofNat C 485184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn600912 : derivative ℚ (600912 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 600912
@[simp] lemma cc600912 : constantCoeff (600912 : PowerSeries ℚ) = 600912 := by simpa using map_natCast (constantCoeff (R := ℚ)) 600912
lemma cm600912 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((600912 : PowerSeries ℚ) * F) = 600912 * coeff m F := by
  have e : (600912 : PowerSeries ℚ) = C (600912 : ℚ) := (map_ofNat C 600912).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn621699 : derivative ℚ (621699 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 621699
@[simp] lemma cc621699 : constantCoeff (621699 : PowerSeries ℚ) = 621699 := by simpa using map_natCast (constantCoeff (R := ℚ)) 621699
lemma cm621699 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((621699 : PowerSeries ℚ) * F) = 621699 * coeff m F := by
  have e : (621699 : PowerSeries ℚ) = C (621699 : ℚ) := (map_ofNat C 621699).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn660096 : derivative ℚ (660096 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 660096
@[simp] lemma cc660096 : constantCoeff (660096 : PowerSeries ℚ) = 660096 := by simpa using map_natCast (constantCoeff (R := ℚ)) 660096
lemma cm660096 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((660096 : PowerSeries ℚ) * F) = 660096 * coeff m F := by
  have e : (660096 : PowerSeries ℚ) = C (660096 : ℚ) := (map_ofNat C 660096).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn730203 : derivative ℚ (730203 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 730203
@[simp] lemma cc730203 : constantCoeff (730203 : PowerSeries ℚ) = 730203 := by simpa using map_natCast (constantCoeff (R := ℚ)) 730203
lemma cm730203 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((730203 : PowerSeries ℚ) * F) = 730203 * coeff m F := by
  have e : (730203 : PowerSeries ℚ) = C (730203 : ℚ) := (map_ofNat C 730203).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn735357 : derivative ℚ (735357 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 735357
@[simp] lemma cc735357 : constantCoeff (735357 : PowerSeries ℚ) = 735357 := by simpa using map_natCast (constantCoeff (R := ℚ)) 735357
lemma cm735357 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((735357 : PowerSeries ℚ) * F) = 735357 * coeff m F := by
  have e : (735357 : PowerSeries ℚ) = C (735357 : ℚ) := (map_ofNat C 735357).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn815888 : derivative ℚ (815888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 815888
@[simp] lemma cc815888 : constantCoeff (815888 : PowerSeries ℚ) = 815888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 815888
lemma cm815888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((815888 : PowerSeries ℚ) * F) = 815888 * coeff m F := by
  have e : (815888 : PowerSeries ℚ) = C (815888 : ℚ) := (map_ofNat C 815888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn858790 : derivative ℚ (858790 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 858790
@[simp] lemma cc858790 : constantCoeff (858790 : PowerSeries ℚ) = 858790 := by simpa using map_natCast (constantCoeff (R := ℚ)) 858790
lemma cm858790 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((858790 : PowerSeries ℚ) * F) = 858790 * coeff m F := by
  have e : (858790 : PowerSeries ℚ) = C (858790 : ℚ) := (map_ofNat C 858790).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn983344 : derivative ℚ (983344 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 983344
@[simp] lemma cc983344 : constantCoeff (983344 : PowerSeries ℚ) = 983344 := by simpa using map_natCast (constantCoeff (R := ℚ)) 983344
lemma cm983344 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((983344 : PowerSeries ℚ) * F) = 983344 * coeff m F := by
  have e : (983344 : PowerSeries ℚ) = C (983344 : ℚ) := (map_ofNat C 983344).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1266096 : derivative ℚ (1266096 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1266096
@[simp] lemma cc1266096 : constantCoeff (1266096 : PowerSeries ℚ) = 1266096 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1266096
lemma cm1266096 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1266096 : PowerSeries ℚ) * F) = 1266096 * coeff m F := by
  have e : (1266096 : PowerSeries ℚ) = C (1266096 : ℚ) := (map_ofNat C 1266096).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1266968 : derivative ℚ (1266968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1266968
@[simp] lemma cc1266968 : constantCoeff (1266968 : PowerSeries ℚ) = 1266968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1266968
lemma cm1266968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1266968 : PowerSeries ℚ) * F) = 1266968 * coeff m F := by
  have e : (1266968 : PowerSeries ℚ) = C (1266968 : ℚ) := (map_ofNat C 1266968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1492968 : derivative ℚ (1492968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1492968
@[simp] lemma cc1492968 : constantCoeff (1492968 : PowerSeries ℚ) = 1492968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1492968
lemma cm1492968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1492968 : PowerSeries ℚ) * F) = 1492968 * coeff m F := by
  have e : (1492968 : PowerSeries ℚ) = C (1492968 : ℚ) := (map_ofNat C 1492968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1849764 : derivative ℚ (1849764 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1849764
@[simp] lemma cc1849764 : constantCoeff (1849764 : PowerSeries ℚ) = 1849764 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1849764
lemma cm1849764 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1849764 : PowerSeries ℚ) * F) = 1849764 * coeff m F := by
  have e : (1849764 : PowerSeries ℚ) = C (1849764 : ℚ) := (map_ofNat C 1849764).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2084775 : derivative ℚ (2084775 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2084775
@[simp] lemma cc2084775 : constantCoeff (2084775 : PowerSeries ℚ) = 2084775 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2084775
lemma cm2084775 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2084775 : PowerSeries ℚ) * F) = 2084775 * coeff m F := by
  have e : (2084775 : PowerSeries ℚ) = C (2084775 : ℚ) := (map_ofNat C 2084775).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2825186 : derivative ℚ (2825186 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2825186
@[simp] lemma cc2825186 : constantCoeff (2825186 : PowerSeries ℚ) = 2825186 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2825186
lemma cm2825186 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2825186 : PowerSeries ℚ) * F) = 2825186 * coeff m F := by
  have e : (2825186 : PowerSeries ℚ) = C (2825186 : ℚ) := (map_ofNat C 2825186).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3439680 : derivative ℚ (3439680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3439680
@[simp] lemma cc3439680 : constantCoeff (3439680 : PowerSeries ℚ) = 3439680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3439680
lemma cm3439680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3439680 : PowerSeries ℚ) * F) = 3439680 * coeff m F := by
  have e : (3439680 : PowerSeries ℚ) = C (3439680 : ℚ) := (map_ofNat C 3439680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4118884 : derivative ℚ (4118884 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4118884
@[simp] lemma cc4118884 : constantCoeff (4118884 : PowerSeries ℚ) = 4118884 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4118884
lemma cm4118884 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4118884 : PowerSeries ℚ) * F) = 4118884 * coeff m F := by
  have e : (4118884 : PowerSeries ℚ) = C (4118884 : ℚ) := (map_ofNat C 4118884).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5729775 : derivative ℚ (5729775 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5729775
@[simp] lemma cc5729775 : constantCoeff (5729775 : PowerSeries ℚ) = 5729775 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5729775
lemma cm5729775 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5729775 : PowerSeries ℚ) * F) = 5729775 * coeff m F := by
  have e : (5729775 : PowerSeries ℚ) = C (5729775 : ℚ) := (map_ofNat C 5729775).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5920320 : derivative ℚ (5920320 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5920320
@[simp] lemma cc5920320 : constantCoeff (5920320 : PowerSeries ℚ) = 5920320 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5920320
lemma cm5920320 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5920320 : PowerSeries ℚ) * F) = 5920320 * coeff m F := by
  have e : (5920320 : PowerSeries ℚ) = C (5920320 : ℚ) := (map_ofNat C 5920320).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12526112 : derivative ℚ (12526112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12526112
@[simp] lemma cc12526112 : constantCoeff (12526112 : PowerSeries ℚ) = 12526112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12526112
lemma cm12526112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12526112 : PowerSeries ℚ) * F) = 12526112 * coeff m F := by
  have e : (12526112 : PowerSeries ℚ) = C (12526112 : ℚ) := (map_ofNat C 12526112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18532240 : derivative ℚ (18532240 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18532240
@[simp] lemma cc18532240 : constantCoeff (18532240 : PowerSeries ℚ) = 18532240 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18532240
lemma cm18532240 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18532240 : PowerSeries ℚ) * F) = 18532240 * coeff m F := by
  have e : (18532240 : PowerSeries ℚ) = C (18532240 : ℚ) := (map_ofNat C 18532240).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19229184 : derivative ℚ (19229184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19229184
@[simp] lemma cc19229184 : constantCoeff (19229184 : PowerSeries ℚ) = 19229184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19229184
lemma cm19229184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19229184 : PowerSeries ℚ) * F) = 19229184 * coeff m F := by
  have e : (19229184 : PowerSeries ℚ) = C (19229184 : ℚ) := (map_ofNat C 19229184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25493852 : derivative ℚ (25493852 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25493852
@[simp] lemma cc25493852 : constantCoeff (25493852 : PowerSeries ℚ) = 25493852 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25493852
lemma cm25493852 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25493852 : PowerSeries ℚ) * F) = 25493852 * coeff m F := by
  have e : (25493852 : PowerSeries ℚ) = C (25493852 : ℚ) := (map_ofNat C 25493852).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn35192832 : derivative ℚ (35192832 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 35192832
@[simp] lemma cc35192832 : constantCoeff (35192832 : PowerSeries ℚ) = 35192832 := by simpa using map_natCast (constantCoeff (R := ℚ)) 35192832
lemma cm35192832 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((35192832 : PowerSeries ℚ) * F) = 35192832 * coeff m F := by
  have e : (35192832 : PowerSeries ℚ) = C (35192832 : ℚ) := (map_ofNat C 35192832).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn35471289 : derivative ℚ (35471289 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 35471289
@[simp] lemma cc35471289 : constantCoeff (35471289 : PowerSeries ℚ) = 35471289 := by simpa using map_natCast (constantCoeff (R := ℚ)) 35471289
lemma cm35471289 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((35471289 : PowerSeries ℚ) * F) = 35471289 * coeff m F := by
  have e : (35471289 : PowerSeries ℚ) = C (35471289 : ℚ) := (map_ofNat C 35471289).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn52644192 : derivative ℚ (52644192 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 52644192
@[simp] lemma cc52644192 : constantCoeff (52644192 : PowerSeries ℚ) = 52644192 := by simpa using map_natCast (constantCoeff (R := ℚ)) 52644192
lemma cm52644192 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((52644192 : PowerSeries ℚ) * F) = 52644192 * coeff m F := by
  have e : (52644192 : PowerSeries ℚ) = C (52644192 : ℚ) := (map_ofNat C 52644192).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn53082990 : derivative ℚ (53082990 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 53082990
@[simp] lemma cc53082990 : constantCoeff (53082990 : PowerSeries ℚ) = 53082990 := by simpa using map_natCast (constantCoeff (R := ℚ)) 53082990
lemma cm53082990 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((53082990 : PowerSeries ℚ) * F) = 53082990 * coeff m F := by
  have e : (53082990 : PowerSeries ℚ) = C (53082990 : ℚ) := (map_ofNat C 53082990).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn55550295 : derivative ℚ (55550295 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 55550295
@[simp] lemma cc55550295 : constantCoeff (55550295 : PowerSeries ℚ) = 55550295 := by simpa using map_natCast (constantCoeff (R := ℚ)) 55550295
lemma cm55550295 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((55550295 : PowerSeries ℚ) * F) = 55550295 * coeff m F := by
  have e : (55550295 : PowerSeries ℚ) = C (55550295 : ℚ) := (map_ofNat C 55550295).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn79529856 : derivative ℚ (79529856 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 79529856
@[simp] lemma cc79529856 : constantCoeff (79529856 : PowerSeries ℚ) = 79529856 := by simpa using map_natCast (constantCoeff (R := ℚ)) 79529856
lemma cm79529856 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((79529856 : PowerSeries ℚ) * F) = 79529856 * coeff m F := by
  have e : (79529856 : PowerSeries ℚ) = C (79529856 : ℚ) := (map_ofNat C 79529856).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn98413799 : derivative ℚ (98413799 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 98413799
@[simp] lemma cc98413799 : constantCoeff (98413799 : PowerSeries ℚ) = 98413799 := by simpa using map_natCast (constantCoeff (R := ℚ)) 98413799
lemma cm98413799 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((98413799 : PowerSeries ℚ) * F) = 98413799 * coeff m F := by
  have e : (98413799 : PowerSeries ℚ) = C (98413799 : ℚ) := (map_ofNat C 98413799).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn128590014 : derivative ℚ (128590014 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 128590014
@[simp] lemma cc128590014 : constantCoeff (128590014 : PowerSeries ℚ) = 128590014 := by simpa using map_natCast (constantCoeff (R := ℚ)) 128590014
lemma cm128590014 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((128590014 : PowerSeries ℚ) * F) = 128590014 * coeff m F := by
  have e : (128590014 : PowerSeries ℚ) = C (128590014 : ℚ) := (map_ofNat C 128590014).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn150856120 : derivative ℚ (150856120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 150856120
@[simp] lemma cc150856120 : constantCoeff (150856120 : PowerSeries ℚ) = 150856120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 150856120
lemma cm150856120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((150856120 : PowerSeries ℚ) * F) = 150856120 * coeff m F := by
  have e : (150856120 : PowerSeries ℚ) = C (150856120 : ℚ) := (map_ofNat C 150856120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn404865576 : derivative ℚ (404865576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 404865576
@[simp] lemma cc404865576 : constantCoeff (404865576 : PowerSeries ℚ) = 404865576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 404865576
lemma cm404865576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((404865576 : PowerSeries ℚ) * F) = 404865576 * coeff m F := by
  have e : (404865576 : PowerSeries ℚ) = C (404865576 : ℚ) := (map_ofNat C 404865576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1051365656 : derivative ℚ (1051365656 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1051365656
@[simp] lemma cc1051365656 : constantCoeff (1051365656 : PowerSeries ℚ) = 1051365656 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1051365656
lemma cm1051365656 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1051365656 : PowerSeries ℚ) * F) = 1051365656 * coeff m F := by
  have e : (1051365656 : PowerSeries ℚ) = C (1051365656 : ℚ) := (map_ofNat C 1051365656).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1065615360 : derivative ℚ (1065615360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1065615360
@[simp] lemma cc1065615360 : constantCoeff (1065615360 : PowerSeries ℚ) = 1065615360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1065615360
lemma cm1065615360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1065615360 : PowerSeries ℚ) * F) = 1065615360 * coeff m F := by
  have e : (1065615360 : PowerSeries ℚ) = C (1065615360 : ℚ) := (map_ofNat C 1065615360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2081688072 : derivative ℚ (2081688072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2081688072
@[simp] lemma cc2081688072 : constantCoeff (2081688072 : PowerSeries ℚ) = 2081688072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2081688072
lemma cm2081688072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2081688072 : PowerSeries ℚ) * F) = 2081688072 * coeff m F := by
  have e : (2081688072 : PowerSeries ℚ) = C (2081688072 : ℚ) := (map_ofNat C 2081688072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2995937280 : derivative ℚ (2995937280 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2995937280
@[simp] lemma cc2995937280 : constantCoeff (2995937280 : PowerSeries ℚ) = 2995937280 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2995937280
lemma cm2995937280 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2995937280 : PowerSeries ℚ) * F) = 2995937280 * coeff m F := by
  have e : (2995937280 : PowerSeries ℚ) = C (2995937280 : ℚ) := (map_ofNat C 2995937280).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4676341676 : derivative ℚ (4676341676 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4676341676
@[simp] lemma cc4676341676 : constantCoeff (4676341676 : PowerSeries ℚ) = 4676341676 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4676341676
lemma cm4676341676 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4676341676 : PowerSeries ℚ) * F) = 4676341676 * coeff m F := by
  have e : (4676341676 : PowerSeries ℚ) = C (4676341676 : ℚ) := (map_ofNat C 4676341676).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6624362496 : derivative ℚ (6624362496 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6624362496
@[simp] lemma cc6624362496 : constantCoeff (6624362496 : PowerSeries ℚ) = 6624362496 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6624362496
lemma cm6624362496 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6624362496 : PowerSeries ℚ) * F) = 6624362496 * coeff m F := by
  have e : (6624362496 : PowerSeries ℚ) = C (6624362496 : ℚ) := (map_ofNat C 6624362496).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7490430900 : derivative ℚ (7490430900 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7490430900
@[simp] lemma cc7490430900 : constantCoeff (7490430900 : PowerSeries ℚ) = 7490430900 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7490430900
lemma cm7490430900 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7490430900 : PowerSeries ℚ) * F) = 7490430900 * coeff m F := by
  have e : (7490430900 : PowerSeries ℚ) = C (7490430900 : ℚ) := (map_ofNat C 7490430900).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13809799848 : derivative ℚ (13809799848 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13809799848
@[simp] lemma cc13809799848 : constantCoeff (13809799848 : PowerSeries ℚ) = 13809799848 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13809799848
lemma cm13809799848 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13809799848 : PowerSeries ℚ) * F) = 13809799848 * coeff m F := by
  have e : (13809799848 : PowerSeries ℚ) = C (13809799848 : ℚ) := (map_ofNat C 13809799848).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14033176832 : derivative ℚ (14033176832 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14033176832
@[simp] lemma cc14033176832 : constantCoeff (14033176832 : PowerSeries ℚ) = 14033176832 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14033176832
lemma cm14033176832 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14033176832 : PowerSeries ℚ) * F) = 14033176832 * coeff m F := by
  have e : (14033176832 : PowerSeries ℚ) = C (14033176832 : ℚ) := (map_ofNat C 14033176832).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19139721496 : derivative ℚ (19139721496 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19139721496
@[simp] lemma cc19139721496 : constantCoeff (19139721496 : PowerSeries ℚ) = 19139721496 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19139721496
lemma cm19139721496 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19139721496 : PowerSeries ℚ) * F) = 19139721496 * coeff m F := by
  have e : (19139721496 : PowerSeries ℚ) = C (19139721496 : ℚ) := (map_ofNat C 19139721496).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19999685632 : derivative ℚ (19999685632 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19999685632
@[simp] lemma cc19999685632 : constantCoeff (19999685632 : PowerSeries ℚ) = 19999685632 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19999685632
lemma cm19999685632 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19999685632 : PowerSeries ℚ) * F) = 19999685632 * coeff m F := by
  have e : (19999685632 : PowerSeries ℚ) = C (19999685632 : ℚ) := (map_ofNat C 19999685632).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27314200636 : derivative ℚ (27314200636 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27314200636
@[simp] lemma cc27314200636 : constantCoeff (27314200636 : PowerSeries ℚ) = 27314200636 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27314200636
lemma cm27314200636 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27314200636 : PowerSeries ℚ) * F) = 27314200636 * coeff m F := by
  have e : (27314200636 : PowerSeries ℚ) = C (27314200636 : ℚ) := (map_ofNat C 27314200636).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29462525504 : derivative ℚ (29462525504 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29462525504
@[simp] lemma cc29462525504 : constantCoeff (29462525504 : PowerSeries ℚ) = 29462525504 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29462525504
lemma cm29462525504 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29462525504 : PowerSeries ℚ) * F) = 29462525504 * coeff m F := by
  have e : (29462525504 : PowerSeries ℚ) = C (29462525504 : ℚ) := (map_ofNat C 29462525504).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34551061412 : derivative ℚ (34551061412 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34551061412
@[simp] lemma cc34551061412 : constantCoeff (34551061412 : PowerSeries ℚ) = 34551061412 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34551061412
lemma cm34551061412 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34551061412 : PowerSeries ℚ) * F) = 34551061412 * coeff m F := by
  have e : (34551061412 : PowerSeries ℚ) = C (34551061412 : ℚ) := (map_ofNat C 34551061412).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn35656549104 : derivative ℚ (35656549104 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 35656549104
@[simp] lemma cc35656549104 : constantCoeff (35656549104 : PowerSeries ℚ) = 35656549104 := by simpa using map_natCast (constantCoeff (R := ℚ)) 35656549104
lemma cm35656549104 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((35656549104 : PowerSeries ℚ) * F) = 35656549104 * coeff m F := by
  have e : (35656549104 : PowerSeries ℚ) = C (35656549104 : ℚ) := (map_ofNat C 35656549104).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36513616960 : derivative ℚ (36513616960 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36513616960
@[simp] lemma cc36513616960 : constantCoeff (36513616960 : PowerSeries ℚ) = 36513616960 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36513616960
lemma cm36513616960 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36513616960 : PowerSeries ℚ) * F) = 36513616960 * coeff m F := by
  have e : (36513616960 : PowerSeries ℚ) = C (36513616960 : ℚ) := (map_ofNat C 36513616960).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn43252478560 : derivative ℚ (43252478560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 43252478560
@[simp] lemma cc43252478560 : constantCoeff (43252478560 : PowerSeries ℚ) = 43252478560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 43252478560
lemma cm43252478560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((43252478560 : PowerSeries ℚ) * F) = 43252478560 * coeff m F := by
  have e : (43252478560 : PowerSeries ℚ) = C (43252478560 : ℚ) := (map_ofNat C 43252478560).symm
  rw [e, coeff_C_mul]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ode_G (G : PowerSeries ℚ) (hP : ((1) * G ^ 1 + (-2) * X ^ 1 * G ^ 1 + (-1) * X ^ 1 * G ^ 2 + (-7) * X ^ 2 * G ^ 1 + (4) * X ^ 2 * G ^ 2 + (13) * X ^ 3 * G ^ 1 + (-1) * X ^ 4 + (14) * X ^ 4 * G ^ 1 + (-16) * X ^ 4 * G ^ 2 + (-1) * X ^ 5 + (-20) * X ^ 5 * G ^ 1 + (16) * X ^ 5 * G ^ 2 + (4) * X ^ 6 + (-8) * X ^ 6 * G ^ 1 + (5) * X ^ 7 : PowerSeries ℚ) = 0) : ((146560) * G ^ 1 + (109580) * X ^ 1 * (derivative ℚ G) + (-458700) * X ^ 1 * G ^ 1 + (-26071) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (-44742) * X ^ 2 * (derivative ℚ G) + (-15204) * X ^ 2 * G ^ 1 + (-2527) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (52838) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (-369600) * X ^ 3 * (derivative ℚ G) + (268752) * X ^ 3 * G ^ 1 + (-2527) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (229242) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-333792) * X ^ 4 * (derivative ℚ G) + (260160) * X ^ 4 * G ^ 1 + (25270) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-160812) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-260160) * X ^ 5 * (derivative ℚ G) + (10108) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-600912) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (-60648) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = ((211380) * X ^ 4 : PowerSeries ℚ) := by
  have d1 : ((1) * (derivative ℚ G) + (-2) * G ^ 1 + (-1) * G ^ 2 + (-2) * X ^ 1 * (derivative ℚ G) + (-14) * X ^ 1 * G ^ 1 + (-2) * X ^ 1 * G ^ 1 * (derivative ℚ G) + (8) * X ^ 1 * G ^ 2 + (-7) * X ^ 2 * (derivative ℚ G) + (39) * X ^ 2 * G ^ 1 + (8) * X ^ 2 * G ^ 1 * (derivative ℚ G) + (-4) * X ^ 3 + (13) * X ^ 3 * (derivative ℚ G) + (56) * X ^ 3 * G ^ 1 + (-64) * X ^ 3 * G ^ 2 + (-5) * X ^ 4 + (14) * X ^ 4 * (derivative ℚ G) + (-100) * X ^ 4 * G ^ 1 + (-32) * X ^ 4 * G ^ 1 * (derivative ℚ G) + (80) * X ^ 4 * G ^ 2 + (24) * X ^ 5 + (-20) * X ^ 5 * (derivative ℚ G) + (-48) * X ^ 5 * G ^ 1 + (32) * X ^ 5 * G ^ 1 * (derivative ℚ G) + (35) * X ^ 6 + (-8) * X ^ 6 * (derivative ℚ G) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L1 : ((1) * X ^ 1 * (derivative ℚ G) + (-28) * X ^ 3 * (derivative ℚ G) + (-4) * X ^ 4 * (derivative ℚ G) + (342) * X ^ 5 * (derivative ℚ G) + (92) * X ^ 6 * (derivative ℚ G) + (-2382) * X ^ 7 * (derivative ℚ G) + (-892) * X ^ 8 * (derivative ℚ G) + (10389) * X ^ 9 * (derivative ℚ G) + (4720) * X ^ 10 * (derivative ℚ G) + (-29394) * X ^ 11 * (derivative ℚ G) + (-14748) * X ^ 12 * (derivative ℚ G) + (54289) * X ^ 13 * (derivative ℚ G) + (27536) * X ^ 14 * (derivative ℚ G) + (-64712) * X ^ 15 * (derivative ℚ G) + (-29760) * X ^ 16 * (derivative ℚ G) + (48400) * X ^ 17 * (derivative ℚ G) + (17152) * X ^ 18 * (derivative ℚ G) + (-20992) * X ^ 19 * (derivative ℚ G) + (-4096) * X ^ 20 * (derivative ℚ G) + (4096) * X ^ 21 * (derivative ℚ G) : PowerSeries ℚ) = ((-1) * G ^ 1 + (2) * X ^ 1 * G ^ 1 + (26) * X ^ 2 * G ^ 1 + (-47) * X ^ 3 * G ^ 1 + (5) * X ^ 4 + (-296) * X ^ 4 * G ^ 1 + (16) * X ^ 5 + (467) * X ^ 5 * G ^ 1 + (-81) * X ^ 6 + (1913) * X ^ 6 * G ^ 1 + (-317) * X ^ 7 + (-2553) * X ^ 7 * G ^ 1 + (425) * X ^ 8 + (-7563) * X ^ 8 * G ^ 1 + (2490) * X ^ 9 + (8438) * X ^ 9 * G ^ 1 + (-286) * X ^ 10 + (18209) * X ^ 10 * G ^ 1 + (-9785) * X ^ 11 + (-17805) * X ^ 11 * G ^ 1 + (-4851) * X ^ 12 + (-24446) * X ^ 12 * G ^ 1 + (19961) * X ^ 13 + (25574) * X ^ 13 * G ^ 1 + (17488) * X ^ 14 + (12664) * X ^ 14 * G ^ 1 + (-20100) * X ^ 15 + (-26360) * X ^ 15 * G ^ 1 + (-23774) * X ^ 16 + (6912) * X ^ 16 * G ^ 1 + (9260) * X ^ 17 + (17344) * X ^ 17 * G ^ 1 + (14448) * X ^ 18 + (-11520) * X ^ 18 * G ^ 1 + (-1472) * X ^ 19 + (-5120) * X ^ 19 * G ^ 1 + (-3328) * X ^ 20 + (4096) * X ^ 20 * G ^ 1 : PowerSeries ℚ) := by
    linear_combination (((1) * X ^ 1 + (2) * X ^ 2 + (-2) * X ^ 2 * G ^ 1 + (-17) * X ^ 3 + (-37) * X ^ 4 + (36) * X ^ 4 * G ^ 1 + (109) * X ^ 5 + (4) * X ^ 5 * G ^ 1 + (268) * X ^ 6 + (-258) * X ^ 6 * G ^ 1 + (-312) * X ^ 7 + (-52) * X ^ 7 * G ^ 1 + (-951) * X ^ 8 + (926) * X ^ 8 * G ^ 1 + (317) * X ^ 9 + (240) * X ^ 9 * G ^ 1 + (1681) * X ^ 10 + (-1712) * X ^ 10 * G ^ 1 + (162) * X ^ 11 + (-448) * X ^ 11 * G ^ 1 + (-1332) * X ^ 12 + (1504) * X ^ 12 * G ^ 1 + (-376) * X ^ 13 + (256) * X ^ 13 * G ^ 1 + (384) * X ^ 14 + (-512) * X ^ 14 * G ^ 1 + (128) * X ^ 15 : PowerSeries ℚ)) * d1 + (((1) * X ^ 0 + (2) * X ^ 1 + (2) * X ^ 1 * G ^ 1 + (3) * X ^ 2 + (4) * X ^ 2 * (derivative ℚ G) + (-8) * X ^ 2 * G ^ 1 + (9) * X ^ 3 + (-68) * X ^ 3 * G ^ 1 + (-151) * X ^ 4 + (-72) * X ^ 4 * (derivative ℚ G) + (108) * X ^ 4 * G ^ 1 + (-408) * X ^ 5 + (-8) * X ^ 5 * (derivative ℚ G) + (722) * X ^ 5 * G ^ 1 + (792) * X ^ 6 + (516) * X ^ 6 * (derivative ℚ G) + (-468) * X ^ 6 * G ^ 1 + (2647) * X ^ 7 + (104) * X ^ 7 * (derivative ℚ G) + (-3406) * X ^ 7 * G ^ 1 + (-991) * X ^ 8 + (-1852) * X ^ 8 * (derivative ℚ G) + (552) * X ^ 8 * G ^ 1 + (-6553) * X ^ 9 + (-480) * X ^ 9 * (derivative ℚ G) + (7568) * X ^ 9 * G ^ 1 + (-1418) * X ^ 10 + (3424) * X ^ 10 * (derivative ℚ G) + (608) * X ^ 10 * G ^ 1 + (6108) * X ^ 11 + (896) * X ^ 11 * (derivative ℚ G) + (-7264) * X ^ 11 * G ^ 1 + (2568) * X ^ 12 + (-3008) * X ^ 12 * (derivative ℚ G) + (-768) * X ^ 12 * G ^ 1 + (-1920) * X ^ 13 + (-512) * X ^ 13 * (derivative ℚ G) + (2560) * X ^ 13 * G ^ 1 + (-896) * X ^ 14 + (1024) * X ^ 14 * (derivative ℚ G) : PowerSeries ℚ)) * hP
  have e2 : ((2) * (derivative ℚ G) + (-2) * G ^ 1 + (1) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (-2) * X ^ 1 * (derivative ℚ G) + (-52) * X ^ 1 * G ^ 1 + (-110) * X ^ 2 * (derivative ℚ G) + (141) * X ^ 2 * G ^ 1 + (-20) * X ^ 3 + (-28) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (31) * X ^ 3 * (derivative ℚ G) + (1184) * X ^ 3 * G ^ 1 + (-80) * X ^ 4 + (-4) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (2006) * X ^ 4 * (derivative ℚ G) + (-2335) * X ^ 4 * G ^ 1 + (486) * X ^ 5 + (342) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (85) * X ^ 5 * (derivative ℚ G) + (-11478) * X ^ 5 * G ^ 1 + (2219) * X ^ 6 + (92) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (-18587) * X ^ 6 * (derivative ℚ G) + (17871) * X ^ 6 * G ^ 1 + (-3400) * X ^ 7 + (-2382) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (-4583) * X ^ 7 * (derivative ℚ G) + (60504) * X ^ 7 * G ^ 1 + (-22410) * X ^ 8 + (-892) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (101064) * X ^ 8 * (derivative ℚ G) + (-75942) * X ^ 8 * G ^ 1 + (2860) * X ^ 9 + (10389) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (38762) * X ^ 9 * (derivative ℚ G) + (-182090) * X ^ 9 * G ^ 1 + (107635) * X ^ 10 + (4720) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (-341543) * X ^ 10 * (derivative ℚ G) + (195855) * X ^ 10 * G ^ 1 + (58212) * X ^ 11 + (-29394) * X ^ 11 * (derivative ℚ (derivative ℚ G)) + (-159171) * X ^ 11 * (derivative ℚ G) + (293352) * X ^ 11 * G ^ 1 + (-259493) * X ^ 12 + (-14748) * X ^ 12 * (derivative ℚ (derivative ℚ G)) + (730203) * X ^ 12 * (derivative ℚ G) + (-332462) * X ^ 12 * G ^ 1 + (-244832) * X ^ 13 + (54289) * X ^ 13 * (derivative ℚ (derivative ℚ G)) + (359930) * X ^ 13 * (derivative ℚ G) + (-177296) * X ^ 13 * G ^ 1 + (301500) * X ^ 14 + (27536) * X ^ 14 * (derivative ℚ (derivative ℚ G)) + (-983344) * X ^ 14 * (derivative ℚ G) + (395400) * X ^ 14 * G ^ 1 + (380384) * X ^ 15 + (-64712) * X ^ 15 * (derivative ℚ (derivative ℚ G)) + (-449800) * X ^ 15 * (derivative ℚ G) + (-110592) * X ^ 15 * G ^ 1 + (-157420) * X ^ 16 + (-29760) * X ^ 16 * (derivative ℚ (derivative ℚ G)) + (815888) * X ^ 16 * (derivative ℚ G) + (-294848) * X ^ 16 * G ^ 1 + (-260064) * X ^ 17 + (48400) * X ^ 17 * (derivative ℚ (derivative ℚ G)) + (291392) * X ^ 17 * (derivative ℚ G) + (207360) * X ^ 17 * G ^ 1 + (27968) * X ^ 18 + (17152) * X ^ 18 * (derivative ℚ (derivative ℚ G)) + (-387328) * X ^ 18 * (derivative ℚ G) + (97280) * X ^ 18 * G ^ 1 + (66560) * X ^ 19 + (-20992) * X ^ 19 * (derivative ℚ (derivative ℚ G)) + (-76800) * X ^ 19 * (derivative ℚ G) + (-81920) * X ^ 19 * G ^ 1 + (-4096) * X ^ 20 * (derivative ℚ (derivative ℚ G)) + (81920) * X ^ 20 * (derivative ℚ G) + (4096) * X ^ 21 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) L1
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L2 : ((-1) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (2) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (13) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-25) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-62) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (112) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (128) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (-208) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (-96) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (128) * X ^ 11 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = ((-2) * G ^ 1 + (8) * X ^ 1 * G ^ 1 + (12) * X ^ 2 * G ^ 1 + (-82) * X ^ 3 * G ^ 1 + (-10) * X ^ 4 + (16) * X ^ 4 * G ^ 1 + (-38) * X ^ 5 + (276) * X ^ 5 * G ^ 1 + (-12) * X ^ 6 + (-152) * X ^ 6 * G ^ 1 + (154) * X ^ 7 + (-256) * X ^ 7 * G ^ 1 + (176) * X ^ 8 : PowerSeries ℚ) := by
    have hm : ((1) * X ^ 0 + (2) * X ^ 1 + (-20) * X ^ 2 + (-44) * X ^ 3 + (158) * X ^ 4 + (392) * X ^ 5 + (-614) * X ^ 6 + (-1816) * X ^ 7 + (1165) * X ^ 8 + (4698) * X ^ 9 + (-810) * X ^ 10 + (-6896) * X ^ 11 + (-327) * X ^ 12 + (5778) * X ^ 13 + (704) * X ^ 14 + (-2624) * X ^ 15 + (-256) * X ^ 16 + (512) * X ^ 17 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((1) * X ^ 0 + (2) * X ^ 1 + (-20) * X ^ 2 + (-44) * X ^ 3 + (158) * X ^ 4 + (392) * X ^ 5 + (-614) * X ^ 6 + (-1816) * X ^ 7 + (1165) * X ^ 8 + (4698) * X ^ 9 + (-810) * X ^ 10 + (-6896) * X ^ 11 + (-327) * X ^ 12 + (5778) * X ^ 13 + (704) * X ^ 14 + (-2624) * X ^ 15 + (-256) * X ^ 16 + (512) * X ^ 17 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
    apply mul_left_cancel₀ hm
    linear_combination (((-1) * X ^ 1 + (9) * X ^ 3 + (1) * X ^ 4 + (-24) * X ^ 5 + (-4) * X ^ 6 + (16) * X ^ 7 : PowerSeries ℚ)) * e2 + (((2) * X ^ 0 + (-2) * X ^ 1 + (-72) * X ^ 2 + (-1) * X ^ 3 + (338) * X ^ 4 + (60) * X ^ 5 + (-320) * X ^ 6 : PowerSeries ℚ)) * L1 + ((0 : PowerSeries ℚ)) * hP
  have e3 : ((2) * (derivative ℚ G) + (-8) * G ^ 1 + (-2) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (-8) * X ^ 1 * (derivative ℚ G) + (-24) * X ^ 1 * G ^ 1 + (-1) * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (6) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (-12) * X ^ 2 * (derivative ℚ G) + (246) * X ^ 2 * G ^ 1 + (40) * X ^ 3 + (2) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (52) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (82) * X ^ 3 * (derivative ℚ G) + (-64) * X ^ 3 * G ^ 1 + (190) * X ^ 4 + (13) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-125) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-16) * X ^ 4 * (derivative ℚ G) + (-1380) * X ^ 4 * G ^ 1 + (72) * X ^ 5 + (-25) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-372) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-276) * X ^ 5 * (derivative ℚ G) + (912) * X ^ 5 * G ^ 1 + (-1078) * X ^ 6 + (-62) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (784) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (152) * X ^ 6 * (derivative ℚ G) + (1792) * X ^ 6 * G ^ 1 + (-1408) * X ^ 7 + (112) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (1024) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (256) * X ^ 7 * (derivative ℚ G) + (128) * X ^ 8 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-1872) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (-208) * X ^ 9 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-960) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (-96) * X ^ 10 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (1408) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (128) * X ^ 11 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) L2
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L3 : ((1) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-2) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-17) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (33) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (114) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-212) * X ^ 8 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-376) * X ^ 9 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (656) * X ^ 10 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (608) * X ^ 11 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-960) * X ^ 12 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-384) * X ^ 13 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (512) * X ^ 14 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = ((-6) * G ^ 1 + (24) * X ^ 1 * G ^ 1 + (60) * X ^ 2 * G ^ 1 + (-336) * X ^ 3 * G ^ 1 + (30) * X ^ 4 + (-72) * X ^ 4 * G ^ 1 + (126) * X ^ 5 + (1680) * X ^ 5 * G ^ 1 + (234) * X ^ 6 + (-1032) * X ^ 6 * G ^ 1 + (48) * X ^ 7 + (-3888) * X ^ 7 * G ^ 1 + (-684) * X ^ 8 + (3456) * X ^ 8 * G ^ 1 + (-2160) * X ^ 9 + (3072) * X ^ 9 * G ^ 1 + (-2112) * X ^ 10 : PowerSeries ℚ) := by
    have hm : ((1) * X ^ 0 + (2) * X ^ 1 + (-20) * X ^ 2 + (-44) * X ^ 3 + (158) * X ^ 4 + (392) * X ^ 5 + (-614) * X ^ 6 + (-1816) * X ^ 7 + (1165) * X ^ 8 + (4698) * X ^ 9 + (-810) * X ^ 10 + (-6896) * X ^ 11 + (-327) * X ^ 12 + (5778) * X ^ 13 + (704) * X ^ 14 + (-2624) * X ^ 15 + (-256) * X ^ 16 + (512) * X ^ 17 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((1) * X ^ 0 + (2) * X ^ 1 + (-20) * X ^ 2 + (-44) * X ^ 3 + (158) * X ^ 4 + (392) * X ^ 5 + (-614) * X ^ 6 + (-1816) * X ^ 7 + (1165) * X ^ 8 + (4698) * X ^ 9 + (-810) * X ^ 10 + (-6896) * X ^ 11 + (-327) * X ^ 12 + (5778) * X ^ 13 + (704) * X ^ 14 + (-2624) * X ^ 15 + (-256) * X ^ 16 + (512) * X ^ 17 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
    apply mul_left_cancel₀ hm
    linear_combination (((-1) * X ^ 1 + (-2) * X ^ 2 + (24) * X ^ 3 + (52) * X ^ 4 + (-238) * X ^ 5 + (-568) * X ^ 6 + (1246) * X ^ 7 + (3384) * X ^ 8 + (-3621) * X ^ 9 + (-11962) * X ^ 10 + (5470) * X ^ 11 + (25688) * X ^ 12 + (-2913) * X ^ 13 + (-33362) * X ^ 14 + (-2012) * X ^ 15 + (25736) * X ^ 16 + (3072) * X ^ 17 + (-11008) * X ^ 18 + (-1024) * X ^ 19 + (2048) * X ^ 20 : PowerSeries ℚ)) * e3 + (((2) * X ^ 0 + (2) * X ^ 1 + (-82) * X ^ 2 + (-127) * X ^ 3 + (1164) * X ^ 4 + (2199) * X ^ 5 + (-8027) * X ^ 6 + (-17819) * X ^ 7 + (29462) * X ^ 8 + (78798) * X ^ 9 + (-56165) * X ^ 10 + (-199859) * X ^ 11 + (45575) * X ^ 12 + (293200) * X ^ 13 + (2180) * X ^ 14 + (-247968) * X ^ 15 + (-23840) * X ^ 16 + (114048) * X ^ 17 + (9728) * X ^ 18 + (-22528) * X ^ 19 : PowerSeries ℚ)) * L2 + (((2) * X ^ 0 + (-4) * X ^ 1 + (-20) * X ^ 2 + (42) * X ^ 3 + (68) * X ^ 4 + (-140) * X ^ 5 + (-128) * X ^ 6 : PowerSeries ℚ)) * L1 + ((0 : PowerSeries ℚ)) * hP
  have hm : ((1) * X ^ 0 + (-28) * X ^ 2 + (-4) * X ^ 3 + (342) * X ^ 4 + (92) * X ^ 5 + (-2382) * X ^ 6 + (-892) * X ^ 7 + (10389) * X ^ 8 + (4720) * X ^ 9 + (-29394) * X ^ 10 + (-14748) * X ^ 11 + (54289) * X ^ 12 + (27536) * X ^ 13 + (-64712) * X ^ 14 + (-29760) * X ^ 15 + (48400) * X ^ 16 + (17152) * X ^ 17 + (-20992) * X ^ 18 + (-4096) * X ^ 19 + (4096) * X ^ 20 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((1) * X ^ 0 + (-28) * X ^ 2 + (-4) * X ^ 3 + (342) * X ^ 4 + (92) * X ^ 5 + (-2382) * X ^ 6 + (-892) * X ^ 7 + (10389) * X ^ 8 + (4720) * X ^ 9 + (-29394) * X ^ 10 + (-14748) * X ^ 11 + (54289) * X ^ 12 + (27536) * X ^ 13 + (-64712) * X ^ 14 + (-29760) * X ^ 15 + (48400) * X ^ 16 + (17152) * X ^ 17 + (-20992) * X ^ 18 + (-4096) * X ^ 19 + (4096) * X ^ 20 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
  apply mul_left_cancel₀ hm
  linear_combination (((109580) * X ^ 0 + (-44742) * X ^ 1 + (-369600) * X ^ 2 + (-333792) * X ^ 3 + (-260160) * X ^ 4 : PowerSeries ℚ)) * L1 + (((26071) * X ^ 0 + (-696) * X ^ 1 + (-621699) * X ^ 2 + (-368229) * X ^ 3 + (5729775) * X ^ 4 + (5920320) * X ^ 5 + (-25493852) * X ^ 6 + (-35471289) * X ^ 7 + (55550295) * X ^ 8 + (98413799) * X ^ 9 + (-53082990) * X ^ 10 + (-128590014) * X ^ 11 + (18532240) * X ^ 12 + (79529856) * X ^ 13 + (-338688) * X ^ 14 + (-19229184) * X ^ 15 : PowerSeries ℚ)) * L2 + (((-2527) * X ^ 0 + (-7581) * X ^ 1 + (37905) * X ^ 2 + (121296) * X ^ 3 + (-197106) * X ^ 4 + (-735357) * X ^ 5 + (384104) * X ^ 6 + (2084775) * X ^ 7 + (-90972) * X ^ 8 + (-2825186) * X ^ 9 + (-325983) * X ^ 10 + (1849764) * X ^ 11 + (202160) * X ^ 12 + (-485184) * X ^ 13 : PowerSeries ℚ)) * L3 + ((0 : PowerSeries ℚ)) * hP

set_option maxHeartbeats 4000000 in
lemma rec_a (G : PowerSeries ℚ) (hP : ((1) * G ^ 1 + (-2) * X ^ 1 * G ^ 1 + (-1) * X ^ 1 * G ^ 2 + (-7) * X ^ 2 * G ^ 1 + (4) * X ^ 2 * G ^ 2 + (13) * X ^ 3 * G ^ 1 + (-1) * X ^ 4 + (14) * X ^ 4 * G ^ 1 + (-16) * X ^ 4 * G ^ 2 + (-1) * X ^ 5 + (-20) * X ^ 5 * G ^ 1 + (16) * X ^ 5 * G ^ 2 + (4) * X ^ 6 + (-8) * X ^ 6 * G ^ 1 + (5) * X ^ 7 : PowerSeries ℚ) = 0) (k : ℕ) : (-2527*((k + 5 : ℕ) : ℚ)^3 - 18490*((k + 5 : ℕ) : ℚ)^2 + 130597*((k + 5 : ℕ) : ℚ) + 146560) * coeff (k + 5) G + (-2527*((k + 5 : ℕ) : ℚ)^3 + 68000*((k + 5 : ℕ) : ℚ)^2 - 231053*((k + 5 : ℕ) : ℚ) - 293120) * coeff (k + 4) G + (25270*((k + 5 : ℕ) : ℚ)^3 + 1812*((k + 5 : ℕ) : ℚ)^2 - 858790*((k + 5 : ℕ) : ℚ) + 1492968) * coeff (k + 3) G + (10108*((k + 5 : ℕ) : ℚ)^3 - 282108*((k + 5 : ℕ) : ℚ)^2 + 1266968*((k + 5 : ℕ) : ℚ) - 1266096) * coeff (k + 2) G + (-60648*((k + 5 : ℕ) : ℚ)^3 + 308808*((k + 5 : ℕ) : ℚ)^2 + 660096*((k + 5 : ℕ) : ℚ) - 3439680) * coeff (k + 1) G = 0 := by
  have h := congrArg (coeff (k + 5)) (ode_G G hP)
  rcases k with _ | _ | k
  all_goals
    simp only [add_mul, sub_mul, neg_mul, one_mul, map_add, map_sub, map_neg, mul_assoc, cm2, cm3, cm4, cm5, cm6, cm7, cm8, cm9, cm10, cm11, cm12, cm13, cm14, cm15, cm16, cm17, cm18, cm19, cm20, cm21, cm22, cm23, cm24, cm25, cm26, cm28, cm30, cm31, cm32, cm33, cm35, cm36, cm37, cm38, cm39, cm40, cm42, cm44, cm47, cm48, cm52, cm56, cm60, cm62, cm64, cm68, cm72, cm80, cm81, cm82, cm85, cm92, cm96, cm100, cm104, cm108, cm109, cm110, cm112, cm114, cm125, cm126, cm127, cm128, cm140, cm141, cm151, cm152, cm154, cm158, cm162, cm176, cm190, cm208, cm212, cm234, cm238, cm240, cm246, cm256, cm258, cm268, cm276, cm286, cm296, cm312, cm317, cm320, cm327, cm336, cm338, cm342, cm372, cm376, cm384, cm392, cm408, cm425, cm448, cm467, cm468, cm480, cm486, cm512, cm516, cm552, cm568, cm608, cm614, cm656, cm684, cm696, cm704, cm722, cm768, cm784, cm792, cm810, cm892, cm896, cm912, cm926, cm951, cm960, cm991, cm1024, cm1032, cm1078, cm1164, cm1165, cm1184, cm1246, cm1332, cm1380, cm1408, cm1418, cm1472, cm1504, cm1680, cm1681, cm1712, cm1792, cm1812, cm1816, cm1852, cm1872, cm1913, cm1920, cm2006, cm2012, cm2048, cm2112, cm2160, cm2180, cm2199, cm2219, cm2335, cm2382, cm2490, cm2527, cm2553, cm2560, cm2568, cm2624, cm2647, cm2860, cm2913, cm3008, cm3072, cm3328, cm3384, cm3400, cm3406, cm3424, cm3456, cm3621, cm3888, cm4096, cm4583, cm4698, cm4720, cm4851, cm5120, cm5470, cm5778, cm6108, cm6553, cm6896, cm6912, cm7264, cm7563, cm7568, cm7581, cm8027, cm8438, cm9260, cm9728, cm9785, cm10108, cm10389, cm11008, cm11478, cm11520, cm11962, cm12664, cm14448, cm14748, cm15204, cm17152, cm17344, cm17488, cm17805, cm17819, cm17871, cm18209, cm18490, cm18587, cm19961, cm20100, cm20992, cm22410, cm22528, cm23774, cm23840, cm24446, cm25270, cm25574, cm25688, cm25736, cm26071, cm26360, cm27536, cm27968, cm29394, cm29462, cm29760, cm33362, cm37905, cm38762, cm44742, cm45575, cm48400, cm52838, cm54289, cm56165, cm58212, cm60504, cm60648, cm64712, cm66560, cm68000, cm75942, cm76800, cm78798, cm81920, cm90972, cm97280, cm101064, cm107635, cm109580, cm110592, cm114048, cm121296, cm130597, cm146560, cm157420, cm159171, cm160812, cm177296, cm182090, cm195855, cm197106, cm199859, cm202160, cm207360, cm211380, cm229242, cm231053, cm244832, cm247968, cm259493, cm260064, cm260160, cm268752, cm282108, cm291392, cm293120, cm293200, cm293352, cm294848, cm301500, cm308808, cm325983, cm332462, cm333792, cm338688, cm341543, cm359930, cm368229, cm369600, cm380384, cm384104, cm387328, cm395400, cm449800, cm458700, cm485184, cm600912, cm621699, cm660096, cm730203, cm735357, cm815888, cm858790, cm983344, cm1266096, cm1266968, cm1492968, cm1849764, cm2084775, cm2825186, cm3439680, cm4118884, cm5729775, cm5920320, cm12526112, cm18532240, cm19229184, cm25493852, cm35192832, cm35471289, cm52644192, cm53082990, cm55550295, cm79529856, cm98413799, cm128590014, cm150856120, cm404865576, cm1051365656, cm1065615360, cm2081688072, cm2995937280, cm4676341676, cm6624362496, cm7490430900, cm13809799848, cm14033176832, cm19139721496, cm19999685632, cm27314200636, cm29462525504, cm34551061412, cm35656549104, cm36513616960, cm43252478560, coeff_X_pow_mul', coeff_derivative] at h
    simp [PowerSeries.coeff_X] at h
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at h ⊢
    push_cast at h ⊢
    try simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
    linear_combination h

lemma hR1 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

lemma S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

lemma cc0' (c : ℚ) : coeff 0 (C c : ℚ⟦X⟧) = c := by rw [coeff_C, if_pos rfl]

lemma S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero (a := (R - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    unfold S
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff (S - 1) = 0 := h1
  rw [map_sub, map_one, sub_eq_zero] at h3
  exact h3

end OMA.S_oeis_a191796


open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a191796.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  obtain ⟨G, hGc⟩ : ∃ G : ℚ⟦X⟧, ∀ m, coeff m G = OMA.S_oeis_a191796.a m := ⟨mk fun m => OMA.S_oeis_a191796.a m, fun m => coeff_mk _ _⟩
  have hS : (OMA.S_oeis_a191796.S : ℚ⟦X⟧) ^ 2 = 1 - 4 * X ^ 2 := OMA.S_oeis_a191796.S_sq
  have hS0 : constantCoeff (OMA.S_oeis_a191796.S : ℚ⟦X⟧) = 1 := OMA.S_oeis_a191796.S_const
  have hDc : constantCoeff (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) ≠ 0 := by simp
  have hDen := PowerSeries.mul_inv_cancel (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) hDc
  set F : ℚ⟦X⟧ := (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * OMA.S_oeis_a191796.S) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧)⁻¹ with hFdef
  have hFeq : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) * F = 1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * OMA.S_oeis_a191796.S := by
    rw [hFdef]
    linear_combination (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * OMA.S_oeis_a191796.S) * hDen
  have hF0 : constantCoeff F = 0 := by
    have := congrArg constantCoeff hFeq
    simp [hS0] at this
    exact this
  have hXG : F = X * G := by
    ext m
    cases m with
    | zero => simp [hF0, coeff_zero_eq_constantCoeff_apply]
    | succ m => rw [coeff_succ_X_mul, hGc]; rfl
  have hx' : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) * (X * G) = 1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * OMA.S_oeis_a191796.S := by
    rw [← hXG]; exact hFeq
  have hx : (-4 * X * (1 - 4 * X ^ 2) : ℚ⟦X⟧) * (((1) * G ^ 1 + (-2) * X ^ 1 * G ^ 1 + (-1) * X ^ 1 * G ^ 2 + (-7) * X ^ 2 * G ^ 1 + (4) * X ^ 2 * G ^ 2 + (13) * X ^ 3 * G ^ 1 + (-1) * X ^ 4 + (14) * X ^ 4 * G ^ 1 + (-16) * X ^ 4 * G ^ 2 + (-1) * X ^ 5 + (-20) * X ^ 5 * G ^ 1 + (16) * X ^ 5 * G ^ 2 + (4) * X ^ 6 + (-8) * X ^ 6 * G ^ 1 + (5) * X ^ 7 : PowerSeries ℚ)) = 0 := by
    linear_combination ((2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) * (X * G) - (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * OMA.S_oeis_a191796.S) * hx' + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) ^ 2 * hS
  have hne : (-4 * X * (1 - 4 * X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by intro h0; have := congrArg constantCoeff h0; simp at this) PowerSeries.X_ne_zero) ?_
    intro h0
    have := congrArg constantCoeff h0
    simp at this
  have hP : ((1) * G ^ 1 + (-2) * X ^ 1 * G ^ 1 + (-1) * X ^ 1 * G ^ 2 + (-7) * X ^ 2 * G ^ 1 + (4) * X ^ 2 * G ^ 2 + (13) * X ^ 3 * G ^ 1 + (-1) * X ^ 4 + (14) * X ^ 4 * G ^ 1 + (-16) * X ^ 4 * G ^ 2 + (-1) * X ^ 5 + (-20) * X ^ 5 * G ^ 1 + (16) * X ^ 5 * G ^ 2 + (4) * X ^ 6 + (-8) * X ^ 6 * G ^ 1 + (5) * X ^ 7 : PowerSeries ℚ) = 0 := (mul_eq_zero.1 hx).resolve_left hne
  have h := OMA.S_oeis_a191796.rec_a G hP k
  simp only [show k + 5 - 1 = k + 4 from by omega, show k + 5 - 2 = k + 3 from by omega, show k + 5 - 3 = k + 2 from by omega, show k + 5 - 4 = k + 1 from by omega]
  simp only [hGc] at h ⊢
  push_cast at h ⊢
  linear_combination h
