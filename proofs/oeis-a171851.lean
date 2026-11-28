import OMAStatements.S_oeis_a171851
import Mathlib

namespace OMA.S_oeis_a171851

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
@[simp] lemma dn27 : derivative ℚ (27 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27
@[simp] lemma cc27 : constantCoeff (27 : PowerSeries ℚ) = 27 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27
lemma cm27 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27 : PowerSeries ℚ) * F) = 27 * coeff m F := by
  have e : (27 : PowerSeries ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28 : derivative ℚ (28 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28
@[simp] lemma cc28 : constantCoeff (28 : PowerSeries ℚ) = 28 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28
lemma cm28 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28 : PowerSeries ℚ) * F) = 28 * coeff m F := by
  have e : (28 : PowerSeries ℚ) = C (28 : ℚ) := (map_ofNat C 28).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29 : derivative ℚ (29 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29
@[simp] lemma cc29 : constantCoeff (29 : PowerSeries ℚ) = 29 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29
lemma cm29 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29 : PowerSeries ℚ) * F) = 29 * coeff m F := by
  have e : (29 : PowerSeries ℚ) = C (29 : ℚ) := (map_ofNat C 29).symm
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
@[simp] lemma dn34 : derivative ℚ (34 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34
@[simp] lemma cc34 : constantCoeff (34 : PowerSeries ℚ) = 34 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34
lemma cm34 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34 : PowerSeries ℚ) * F) = 34 * coeff m F := by
  have e : (34 : PowerSeries ℚ) = C (34 : ℚ) := (map_ofNat C 34).symm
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
@[simp] lemma dn45 : derivative ℚ (45 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 45
@[simp] lemma cc45 : constantCoeff (45 : PowerSeries ℚ) = 45 := by simpa using map_natCast (constantCoeff (R := ℚ)) 45
lemma cm45 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((45 : PowerSeries ℚ) * F) = 45 * coeff m F := by
  have e : (45 : PowerSeries ℚ) = C (45 : ℚ) := (map_ofNat C 45).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn46 : derivative ℚ (46 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 46
@[simp] lemma cc46 : constantCoeff (46 : PowerSeries ℚ) = 46 := by simpa using map_natCast (constantCoeff (R := ℚ)) 46
lemma cm46 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((46 : PowerSeries ℚ) * F) = 46 * coeff m F := by
  have e : (46 : PowerSeries ℚ) = C (46 : ℚ) := (map_ofNat C 46).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn48 : derivative ℚ (48 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 48
@[simp] lemma cc48 : constantCoeff (48 : PowerSeries ℚ) = 48 := by simpa using map_natCast (constantCoeff (R := ℚ)) 48
lemma cm48 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((48 : PowerSeries ℚ) * F) = 48 * coeff m F := by
  have e : (48 : PowerSeries ℚ) = C (48 : ℚ) := (map_ofNat C 48).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn51 : derivative ℚ (51 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 51
@[simp] lemma cc51 : constantCoeff (51 : PowerSeries ℚ) = 51 := by simpa using map_natCast (constantCoeff (R := ℚ)) 51
lemma cm51 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((51 : PowerSeries ℚ) * F) = 51 * coeff m F := by
  have e : (51 : PowerSeries ℚ) = C (51 : ℚ) := (map_ofNat C 51).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn52 : derivative ℚ (52 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 52
@[simp] lemma cc52 : constantCoeff (52 : PowerSeries ℚ) = 52 := by simpa using map_natCast (constantCoeff (R := ℚ)) 52
lemma cm52 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((52 : PowerSeries ℚ) * F) = 52 * coeff m F := by
  have e : (52 : PowerSeries ℚ) = C (52 : ℚ) := (map_ofNat C 52).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn55 : derivative ℚ (55 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 55
@[simp] lemma cc55 : constantCoeff (55 : PowerSeries ℚ) = 55 := by simpa using map_natCast (constantCoeff (R := ℚ)) 55
lemma cm55 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((55 : PowerSeries ℚ) * F) = 55 * coeff m F := by
  have e : (55 : PowerSeries ℚ) = C (55 : ℚ) := (map_ofNat C 55).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn56 : derivative ℚ (56 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 56
@[simp] lemma cc56 : constantCoeff (56 : PowerSeries ℚ) = 56 := by simpa using map_natCast (constantCoeff (R := ℚ)) 56
lemma cm56 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((56 : PowerSeries ℚ) * F) = 56 * coeff m F := by
  have e : (56 : PowerSeries ℚ) = C (56 : ℚ) := (map_ofNat C 56).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn57 : derivative ℚ (57 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 57
@[simp] lemma cc57 : constantCoeff (57 : PowerSeries ℚ) = 57 := by simpa using map_natCast (constantCoeff (R := ℚ)) 57
lemma cm57 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((57 : PowerSeries ℚ) * F) = 57 * coeff m F := by
  have e : (57 : PowerSeries ℚ) = C (57 : ℚ) := (map_ofNat C 57).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn58 : derivative ℚ (58 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 58
@[simp] lemma cc58 : constantCoeff (58 : PowerSeries ℚ) = 58 := by simpa using map_natCast (constantCoeff (R := ℚ)) 58
lemma cm58 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((58 : PowerSeries ℚ) * F) = 58 * coeff m F := by
  have e : (58 : PowerSeries ℚ) = C (58 : ℚ) := (map_ofNat C 58).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn59 : derivative ℚ (59 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 59
@[simp] lemma cc59 : constantCoeff (59 : PowerSeries ℚ) = 59 := by simpa using map_natCast (constantCoeff (R := ℚ)) 59
lemma cm59 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((59 : PowerSeries ℚ) * F) = 59 * coeff m F := by
  have e : (59 : PowerSeries ℚ) = C (59 : ℚ) := (map_ofNat C 59).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60 : derivative ℚ (60 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60
@[simp] lemma cc60 : constantCoeff (60 : PowerSeries ℚ) = 60 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60
lemma cm60 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60 : PowerSeries ℚ) * F) = 60 * coeff m F := by
  have e : (60 : PowerSeries ℚ) = C (60 : ℚ) := (map_ofNat C 60).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64 : derivative ℚ (64 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64
@[simp] lemma cc64 : constantCoeff (64 : PowerSeries ℚ) = 64 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64
lemma cm64 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64 : PowerSeries ℚ) * F) = 64 * coeff m F := by
  have e : (64 : PowerSeries ℚ) = C (64 : ℚ) := (map_ofNat C 64).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn65 : derivative ℚ (65 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 65
@[simp] lemma cc65 : constantCoeff (65 : PowerSeries ℚ) = 65 := by simpa using map_natCast (constantCoeff (R := ℚ)) 65
lemma cm65 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((65 : PowerSeries ℚ) * F) = 65 * coeff m F := by
  have e : (65 : PowerSeries ℚ) = C (65 : ℚ) := (map_ofNat C 65).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn66 : derivative ℚ (66 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 66
@[simp] lemma cc66 : constantCoeff (66 : PowerSeries ℚ) = 66 := by simpa using map_natCast (constantCoeff (R := ℚ)) 66
lemma cm66 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((66 : PowerSeries ℚ) * F) = 66 * coeff m F := by
  have e : (66 : PowerSeries ℚ) = C (66 : ℚ) := (map_ofNat C 66).symm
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
@[simp] lemma dn76 : derivative ℚ (76 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 76
@[simp] lemma cc76 : constantCoeff (76 : PowerSeries ℚ) = 76 := by simpa using map_natCast (constantCoeff (R := ℚ)) 76
lemma cm76 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((76 : PowerSeries ℚ) * F) = 76 * coeff m F := by
  have e : (76 : PowerSeries ℚ) = C (76 : ℚ) := (map_ofNat C 76).symm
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
@[simp] lemma dn84 : derivative ℚ (84 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 84
@[simp] lemma cc84 : constantCoeff (84 : PowerSeries ℚ) = 84 := by simpa using map_natCast (constantCoeff (R := ℚ)) 84
lemma cm84 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((84 : PowerSeries ℚ) * F) = 84 * coeff m F := by
  have e : (84 : PowerSeries ℚ) = C (84 : ℚ) := (map_ofNat C 84).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn86 : derivative ℚ (86 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 86
@[simp] lemma cc86 : constantCoeff (86 : PowerSeries ℚ) = 86 := by simpa using map_natCast (constantCoeff (R := ℚ)) 86
lemma cm86 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((86 : PowerSeries ℚ) * F) = 86 * coeff m F := by
  have e : (86 : PowerSeries ℚ) = C (86 : ℚ) := (map_ofNat C 86).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn87 : derivative ℚ (87 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 87
@[simp] lemma cc87 : constantCoeff (87 : PowerSeries ℚ) = 87 := by simpa using map_natCast (constantCoeff (R := ℚ)) 87
lemma cm87 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((87 : PowerSeries ℚ) * F) = 87 * coeff m F := by
  have e : (87 : PowerSeries ℚ) = C (87 : ℚ) := (map_ofNat C 87).symm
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
@[simp] lemma dn112 : derivative ℚ (112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 112
@[simp] lemma cc112 : constantCoeff (112 : PowerSeries ℚ) = 112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 112
lemma cm112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((112 : PowerSeries ℚ) * F) = 112 * coeff m F := by
  have e : (112 : PowerSeries ℚ) = C (112 : ℚ) := (map_ofNat C 112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn116 : derivative ℚ (116 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 116
@[simp] lemma cc116 : constantCoeff (116 : PowerSeries ℚ) = 116 := by simpa using map_natCast (constantCoeff (R := ℚ)) 116
lemma cm116 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((116 : PowerSeries ℚ) * F) = 116 * coeff m F := by
  have e : (116 : PowerSeries ℚ) = C (116 : ℚ) := (map_ofNat C 116).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn120 : derivative ℚ (120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 120
@[simp] lemma cc120 : constantCoeff (120 : PowerSeries ℚ) = 120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 120
lemma cm120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((120 : PowerSeries ℚ) * F) = 120 * coeff m F := by
  have e : (120 : PowerSeries ℚ) = C (120 : ℚ) := (map_ofNat C 120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn122 : derivative ℚ (122 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 122
@[simp] lemma cc122 : constantCoeff (122 : PowerSeries ℚ) = 122 := by simpa using map_natCast (constantCoeff (R := ℚ)) 122
lemma cm122 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((122 : PowerSeries ℚ) * F) = 122 * coeff m F := by
  have e : (122 : PowerSeries ℚ) = C (122 : ℚ) := (map_ofNat C 122).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn125 : derivative ℚ (125 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 125
@[simp] lemma cc125 : constantCoeff (125 : PowerSeries ℚ) = 125 := by simpa using map_natCast (constantCoeff (R := ℚ)) 125
lemma cm125 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((125 : PowerSeries ℚ) * F) = 125 * coeff m F := by
  have e : (125 : PowerSeries ℚ) = C (125 : ℚ) := (map_ofNat C 125).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn128 : derivative ℚ (128 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 128
@[simp] lemma cc128 : constantCoeff (128 : PowerSeries ℚ) = 128 := by simpa using map_natCast (constantCoeff (R := ℚ)) 128
lemma cm128 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((128 : PowerSeries ℚ) * F) = 128 * coeff m F := by
  have e : (128 : PowerSeries ℚ) = C (128 : ℚ) := (map_ofNat C 128).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn138 : derivative ℚ (138 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 138
@[simp] lemma cc138 : constantCoeff (138 : PowerSeries ℚ) = 138 := by simpa using map_natCast (constantCoeff (R := ℚ)) 138
lemma cm138 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((138 : PowerSeries ℚ) * F) = 138 * coeff m F := by
  have e : (138 : PowerSeries ℚ) = C (138 : ℚ) := (map_ofNat C 138).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn140 : derivative ℚ (140 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 140
@[simp] lemma cc140 : constantCoeff (140 : PowerSeries ℚ) = 140 := by simpa using map_natCast (constantCoeff (R := ℚ)) 140
lemma cm140 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((140 : PowerSeries ℚ) * F) = 140 * coeff m F := by
  have e : (140 : PowerSeries ℚ) = C (140 : ℚ) := (map_ofNat C 140).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn144 : derivative ℚ (144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 144
@[simp] lemma cc144 : constantCoeff (144 : PowerSeries ℚ) = 144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 144
lemma cm144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((144 : PowerSeries ℚ) * F) = 144 * coeff m F := by
  have e : (144 : PowerSeries ℚ) = C (144 : ℚ) := (map_ofNat C 144).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn148 : derivative ℚ (148 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 148
@[simp] lemma cc148 : constantCoeff (148 : PowerSeries ℚ) = 148 := by simpa using map_natCast (constantCoeff (R := ℚ)) 148
lemma cm148 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((148 : PowerSeries ℚ) * F) = 148 * coeff m F := by
  have e : (148 : PowerSeries ℚ) = C (148 : ℚ) := (map_ofNat C 148).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn149 : derivative ℚ (149 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 149
@[simp] lemma cc149 : constantCoeff (149 : PowerSeries ℚ) = 149 := by simpa using map_natCast (constantCoeff (R := ℚ)) 149
lemma cm149 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((149 : PowerSeries ℚ) * F) = 149 * coeff m F := by
  have e : (149 : PowerSeries ℚ) = C (149 : ℚ) := (map_ofNat C 149).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn156 : derivative ℚ (156 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 156
@[simp] lemma cc156 : constantCoeff (156 : PowerSeries ℚ) = 156 := by simpa using map_natCast (constantCoeff (R := ℚ)) 156
lemma cm156 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((156 : PowerSeries ℚ) * F) = 156 * coeff m F := by
  have e : (156 : PowerSeries ℚ) = C (156 : ℚ) := (map_ofNat C 156).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn160 : derivative ℚ (160 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 160
@[simp] lemma cc160 : constantCoeff (160 : PowerSeries ℚ) = 160 := by simpa using map_natCast (constantCoeff (R := ℚ)) 160
lemma cm160 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((160 : PowerSeries ℚ) * F) = 160 * coeff m F := by
  have e : (160 : PowerSeries ℚ) = C (160 : ℚ) := (map_ofNat C 160).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn168 : derivative ℚ (168 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 168
@[simp] lemma cc168 : constantCoeff (168 : PowerSeries ℚ) = 168 := by simpa using map_natCast (constantCoeff (R := ℚ)) 168
lemma cm168 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((168 : PowerSeries ℚ) * F) = 168 * coeff m F := by
  have e : (168 : PowerSeries ℚ) = C (168 : ℚ) := (map_ofNat C 168).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn172 : derivative ℚ (172 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 172
@[simp] lemma cc172 : constantCoeff (172 : PowerSeries ℚ) = 172 := by simpa using map_natCast (constantCoeff (R := ℚ)) 172
lemma cm172 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((172 : PowerSeries ℚ) * F) = 172 * coeff m F := by
  have e : (172 : PowerSeries ℚ) = C (172 : ℚ) := (map_ofNat C 172).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn174 : derivative ℚ (174 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 174
@[simp] lemma cc174 : constantCoeff (174 : PowerSeries ℚ) = 174 := by simpa using map_natCast (constantCoeff (R := ℚ)) 174
lemma cm174 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((174 : PowerSeries ℚ) * F) = 174 * coeff m F := by
  have e : (174 : PowerSeries ℚ) = C (174 : ℚ) := (map_ofNat C 174).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn182 : derivative ℚ (182 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 182
@[simp] lemma cc182 : constantCoeff (182 : PowerSeries ℚ) = 182 := by simpa using map_natCast (constantCoeff (R := ℚ)) 182
lemma cm182 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((182 : PowerSeries ℚ) * F) = 182 * coeff m F := by
  have e : (182 : PowerSeries ℚ) = C (182 : ℚ) := (map_ofNat C 182).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn192 : derivative ℚ (192 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 192
@[simp] lemma cc192 : constantCoeff (192 : PowerSeries ℚ) = 192 := by simpa using map_natCast (constantCoeff (R := ℚ)) 192
lemma cm192 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((192 : PowerSeries ℚ) * F) = 192 * coeff m F := by
  have e : (192 : PowerSeries ℚ) = C (192 : ℚ) := (map_ofNat C 192).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn194 : derivative ℚ (194 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 194
@[simp] lemma cc194 : constantCoeff (194 : PowerSeries ℚ) = 194 := by simpa using map_natCast (constantCoeff (R := ℚ)) 194
lemma cm194 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((194 : PowerSeries ℚ) * F) = 194 * coeff m F := by
  have e : (194 : PowerSeries ℚ) = C (194 : ℚ) := (map_ofNat C 194).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn202 : derivative ℚ (202 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 202
@[simp] lemma cc202 : constantCoeff (202 : PowerSeries ℚ) = 202 := by simpa using map_natCast (constantCoeff (R := ℚ)) 202
lemma cm202 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((202 : PowerSeries ℚ) * F) = 202 * coeff m F := by
  have e : (202 : PowerSeries ℚ) = C (202 : ℚ) := (map_ofNat C 202).symm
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
@[simp] lemma dn220 : derivative ℚ (220 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 220
@[simp] lemma cc220 : constantCoeff (220 : PowerSeries ℚ) = 220 := by simpa using map_natCast (constantCoeff (R := ℚ)) 220
lemma cm220 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((220 : PowerSeries ℚ) * F) = 220 * coeff m F := by
  have e : (220 : PowerSeries ℚ) = C (220 : ℚ) := (map_ofNat C 220).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn230 : derivative ℚ (230 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 230
@[simp] lemma cc230 : constantCoeff (230 : PowerSeries ℚ) = 230 := by simpa using map_natCast (constantCoeff (R := ℚ)) 230
lemma cm230 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((230 : PowerSeries ℚ) * F) = 230 * coeff m F := by
  have e : (230 : PowerSeries ℚ) = C (230 : ℚ) := (map_ofNat C 230).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn234 : derivative ℚ (234 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 234
@[simp] lemma cc234 : constantCoeff (234 : PowerSeries ℚ) = 234 := by simpa using map_natCast (constantCoeff (R := ℚ)) 234
lemma cm234 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((234 : PowerSeries ℚ) * F) = 234 * coeff m F := by
  have e : (234 : PowerSeries ℚ) = C (234 : ℚ) := (map_ofNat C 234).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn240 : derivative ℚ (240 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 240
@[simp] lemma cc240 : constantCoeff (240 : PowerSeries ℚ) = 240 := by simpa using map_natCast (constantCoeff (R := ℚ)) 240
lemma cm240 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((240 : PowerSeries ℚ) * F) = 240 * coeff m F := by
  have e : (240 : PowerSeries ℚ) = C (240 : ℚ) := (map_ofNat C 240).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn250 : derivative ℚ (250 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 250
@[simp] lemma cc250 : constantCoeff (250 : PowerSeries ℚ) = 250 := by simpa using map_natCast (constantCoeff (R := ℚ)) 250
lemma cm250 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((250 : PowerSeries ℚ) * F) = 250 * coeff m F := by
  have e : (250 : PowerSeries ℚ) = C (250 : ℚ) := (map_ofNat C 250).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn252 : derivative ℚ (252 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 252
@[simp] lemma cc252 : constantCoeff (252 : PowerSeries ℚ) = 252 := by simpa using map_natCast (constantCoeff (R := ℚ)) 252
lemma cm252 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((252 : PowerSeries ℚ) * F) = 252 * coeff m F := by
  have e : (252 : PowerSeries ℚ) = C (252 : ℚ) := (map_ofNat C 252).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn256 : derivative ℚ (256 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 256
@[simp] lemma cc256 : constantCoeff (256 : PowerSeries ℚ) = 256 := by simpa using map_natCast (constantCoeff (R := ℚ)) 256
lemma cm256 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((256 : PowerSeries ℚ) * F) = 256 * coeff m F := by
  have e : (256 : PowerSeries ℚ) = C (256 : ℚ) := (map_ofNat C 256).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn262 : derivative ℚ (262 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 262
@[simp] lemma cc262 : constantCoeff (262 : PowerSeries ℚ) = 262 := by simpa using map_natCast (constantCoeff (R := ℚ)) 262
lemma cm262 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((262 : PowerSeries ℚ) * F) = 262 * coeff m F := by
  have e : (262 : PowerSeries ℚ) = C (262 : ℚ) := (map_ofNat C 262).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn270 : derivative ℚ (270 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 270
@[simp] lemma cc270 : constantCoeff (270 : PowerSeries ℚ) = 270 := by simpa using map_natCast (constantCoeff (R := ℚ)) 270
lemma cm270 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((270 : PowerSeries ℚ) * F) = 270 * coeff m F := by
  have e : (270 : PowerSeries ℚ) = C (270 : ℚ) := (map_ofNat C 270).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn276 : derivative ℚ (276 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 276
@[simp] lemma cc276 : constantCoeff (276 : PowerSeries ℚ) = 276 := by simpa using map_natCast (constantCoeff (R := ℚ)) 276
lemma cm276 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((276 : PowerSeries ℚ) * F) = 276 * coeff m F := by
  have e : (276 : PowerSeries ℚ) = C (276 : ℚ) := (map_ofNat C 276).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn281 : derivative ℚ (281 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 281
@[simp] lemma cc281 : constantCoeff (281 : PowerSeries ℚ) = 281 := by simpa using map_natCast (constantCoeff (R := ℚ)) 281
lemma cm281 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((281 : PowerSeries ℚ) * F) = 281 * coeff m F := by
  have e : (281 : PowerSeries ℚ) = C (281 : ℚ) := (map_ofNat C 281).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn282 : derivative ℚ (282 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 282
@[simp] lemma cc282 : constantCoeff (282 : PowerSeries ℚ) = 282 := by simpa using map_natCast (constantCoeff (R := ℚ)) 282
lemma cm282 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((282 : PowerSeries ℚ) * F) = 282 * coeff m F := by
  have e : (282 : PowerSeries ℚ) = C (282 : ℚ) := (map_ofNat C 282).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn312 : derivative ℚ (312 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 312
@[simp] lemma cc312 : constantCoeff (312 : PowerSeries ℚ) = 312 := by simpa using map_natCast (constantCoeff (R := ℚ)) 312
lemma cm312 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((312 : PowerSeries ℚ) * F) = 312 * coeff m F := by
  have e : (312 : PowerSeries ℚ) = C (312 : ℚ) := (map_ofNat C 312).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn314 : derivative ℚ (314 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 314
@[simp] lemma cc314 : constantCoeff (314 : PowerSeries ℚ) = 314 := by simpa using map_natCast (constantCoeff (R := ℚ)) 314
lemma cm314 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((314 : PowerSeries ℚ) * F) = 314 * coeff m F := by
  have e : (314 : PowerSeries ℚ) = C (314 : ℚ) := (map_ofNat C 314).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn316 : derivative ℚ (316 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 316
@[simp] lemma cc316 : constantCoeff (316 : PowerSeries ℚ) = 316 := by simpa using map_natCast (constantCoeff (R := ℚ)) 316
lemma cm316 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((316 : PowerSeries ℚ) * F) = 316 * coeff m F := by
  have e : (316 : PowerSeries ℚ) = C (316 : ℚ) := (map_ofNat C 316).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn329 : derivative ℚ (329 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 329
@[simp] lemma cc329 : constantCoeff (329 : PowerSeries ℚ) = 329 := by simpa using map_natCast (constantCoeff (R := ℚ)) 329
lemma cm329 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((329 : PowerSeries ℚ) * F) = 329 * coeff m F := by
  have e : (329 : PowerSeries ℚ) = C (329 : ℚ) := (map_ofNat C 329).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn336 : derivative ℚ (336 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 336
@[simp] lemma cc336 : constantCoeff (336 : PowerSeries ℚ) = 336 := by simpa using map_natCast (constantCoeff (R := ℚ)) 336
lemma cm336 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((336 : PowerSeries ℚ) * F) = 336 * coeff m F := by
  have e : (336 : PowerSeries ℚ) = C (336 : ℚ) := (map_ofNat C 336).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn344 : derivative ℚ (344 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 344
@[simp] lemma cc344 : constantCoeff (344 : PowerSeries ℚ) = 344 := by simpa using map_natCast (constantCoeff (R := ℚ)) 344
lemma cm344 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((344 : PowerSeries ℚ) * F) = 344 * coeff m F := by
  have e : (344 : PowerSeries ℚ) = C (344 : ℚ) := (map_ofNat C 344).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn348 : derivative ℚ (348 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 348
@[simp] lemma cc348 : constantCoeff (348 : PowerSeries ℚ) = 348 := by simpa using map_natCast (constantCoeff (R := ℚ)) 348
lemma cm348 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((348 : PowerSeries ℚ) * F) = 348 * coeff m F := by
  have e : (348 : PowerSeries ℚ) = C (348 : ℚ) := (map_ofNat C 348).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn354 : derivative ℚ (354 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 354
@[simp] lemma cc354 : constantCoeff (354 : PowerSeries ℚ) = 354 := by simpa using map_natCast (constantCoeff (R := ℚ)) 354
lemma cm354 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((354 : PowerSeries ℚ) * F) = 354 * coeff m F := by
  have e : (354 : PowerSeries ℚ) = C (354 : ℚ) := (map_ofNat C 354).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn364 : derivative ℚ (364 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 364
@[simp] lemma cc364 : constantCoeff (364 : PowerSeries ℚ) = 364 := by simpa using map_natCast (constantCoeff (R := ℚ)) 364
lemma cm364 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((364 : PowerSeries ℚ) * F) = 364 * coeff m F := by
  have e : (364 : PowerSeries ℚ) = C (364 : ℚ) := (map_ofNat C 364).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn376 : derivative ℚ (376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 376
@[simp] lemma cc376 : constantCoeff (376 : PowerSeries ℚ) = 376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 376
lemma cm376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((376 : PowerSeries ℚ) * F) = 376 * coeff m F := by
  have e : (376 : PowerSeries ℚ) = C (376 : ℚ) := (map_ofNat C 376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn378 : derivative ℚ (378 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 378
@[simp] lemma cc378 : constantCoeff (378 : PowerSeries ℚ) = 378 := by simpa using map_natCast (constantCoeff (R := ℚ)) 378
lemma cm378 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((378 : PowerSeries ℚ) * F) = 378 * coeff m F := by
  have e : (378 : PowerSeries ℚ) = C (378 : ℚ) := (map_ofNat C 378).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn404 : derivative ℚ (404 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 404
@[simp] lemma cc404 : constantCoeff (404 : PowerSeries ℚ) = 404 := by simpa using map_natCast (constantCoeff (R := ℚ)) 404
lemma cm404 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((404 : PowerSeries ℚ) * F) = 404 * coeff m F := by
  have e : (404 : PowerSeries ℚ) = C (404 : ℚ) := (map_ofNat C 404).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn410 : derivative ℚ (410 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 410
@[simp] lemma cc410 : constantCoeff (410 : PowerSeries ℚ) = 410 := by simpa using map_natCast (constantCoeff (R := ℚ)) 410
lemma cm410 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((410 : PowerSeries ℚ) * F) = 410 * coeff m F := by
  have e : (410 : PowerSeries ℚ) = C (410 : ℚ) := (map_ofNat C 410).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn424 : derivative ℚ (424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 424
@[simp] lemma cc424 : constantCoeff (424 : PowerSeries ℚ) = 424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 424
lemma cm424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((424 : PowerSeries ℚ) * F) = 424 * coeff m F := by
  have e : (424 : PowerSeries ℚ) = C (424 : ℚ) := (map_ofNat C 424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn438 : derivative ℚ (438 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 438
@[simp] lemma cc438 : constantCoeff (438 : PowerSeries ℚ) = 438 := by simpa using map_natCast (constantCoeff (R := ℚ)) 438
lemma cm438 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((438 : PowerSeries ℚ) * F) = 438 * coeff m F := by
  have e : (438 : PowerSeries ℚ) = C (438 : ℚ) := (map_ofNat C 438).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn450 : derivative ℚ (450 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 450
@[simp] lemma cc450 : constantCoeff (450 : PowerSeries ℚ) = 450 := by simpa using map_natCast (constantCoeff (R := ℚ)) 450
lemma cm450 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((450 : PowerSeries ℚ) * F) = 450 * coeff m F := by
  have e : (450 : PowerSeries ℚ) = C (450 : ℚ) := (map_ofNat C 450).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn454 : derivative ℚ (454 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 454
@[simp] lemma cc454 : constantCoeff (454 : PowerSeries ℚ) = 454 := by simpa using map_natCast (constantCoeff (R := ℚ)) 454
lemma cm454 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((454 : PowerSeries ℚ) * F) = 454 * coeff m F := by
  have e : (454 : PowerSeries ℚ) = C (454 : ℚ) := (map_ofNat C 454).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn460 : derivative ℚ (460 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 460
@[simp] lemma cc460 : constantCoeff (460 : PowerSeries ℚ) = 460 := by simpa using map_natCast (constantCoeff (R := ℚ)) 460
lemma cm460 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((460 : PowerSeries ℚ) * F) = 460 * coeff m F := by
  have e : (460 : PowerSeries ℚ) = C (460 : ℚ) := (map_ofNat C 460).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn468 : derivative ℚ (468 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 468
@[simp] lemma cc468 : constantCoeff (468 : PowerSeries ℚ) = 468 := by simpa using map_natCast (constantCoeff (R := ℚ)) 468
lemma cm468 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((468 : PowerSeries ℚ) * F) = 468 * coeff m F := by
  have e : (468 : PowerSeries ℚ) = C (468 : ℚ) := (map_ofNat C 468).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn505 : derivative ℚ (505 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 505
@[simp] lemma cc505 : constantCoeff (505 : PowerSeries ℚ) = 505 := by simpa using map_natCast (constantCoeff (R := ℚ)) 505
lemma cm505 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((505 : PowerSeries ℚ) * F) = 505 * coeff m F := by
  have e : (505 : PowerSeries ℚ) = C (505 : ℚ) := (map_ofNat C 505).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn514 : derivative ℚ (514 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 514
@[simp] lemma cc514 : constantCoeff (514 : PowerSeries ℚ) = 514 := by simpa using map_natCast (constantCoeff (R := ℚ)) 514
lemma cm514 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((514 : PowerSeries ℚ) * F) = 514 * coeff m F := by
  have e : (514 : PowerSeries ℚ) = C (514 : ℚ) := (map_ofNat C 514).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn522 : derivative ℚ (522 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 522
@[simp] lemma cc522 : constantCoeff (522 : PowerSeries ℚ) = 522 := by simpa using map_natCast (constantCoeff (R := ℚ)) 522
lemma cm522 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((522 : PowerSeries ℚ) * F) = 522 * coeff m F := by
  have e : (522 : PowerSeries ℚ) = C (522 : ℚ) := (map_ofNat C 522).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn544 : derivative ℚ (544 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 544
@[simp] lemma cc544 : constantCoeff (544 : PowerSeries ℚ) = 544 := by simpa using map_natCast (constantCoeff (R := ℚ)) 544
lemma cm544 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((544 : PowerSeries ℚ) * F) = 544 * coeff m F := by
  have e : (544 : PowerSeries ℚ) = C (544 : ℚ) := (map_ofNat C 544).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn548 : derivative ℚ (548 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 548
@[simp] lemma cc548 : constantCoeff (548 : PowerSeries ℚ) = 548 := by simpa using map_natCast (constantCoeff (R := ℚ)) 548
lemma cm548 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((548 : PowerSeries ℚ) * F) = 548 * coeff m F := by
  have e : (548 : PowerSeries ℚ) = C (548 : ℚ) := (map_ofNat C 548).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn568 : derivative ℚ (568 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 568
@[simp] lemma cc568 : constantCoeff (568 : PowerSeries ℚ) = 568 := by simpa using map_natCast (constantCoeff (R := ℚ)) 568
lemma cm568 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((568 : PowerSeries ℚ) * F) = 568 * coeff m F := by
  have e : (568 : PowerSeries ℚ) = C (568 : ℚ) := (map_ofNat C 568).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn591 : derivative ℚ (591 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 591
@[simp] lemma cc591 : constantCoeff (591 : PowerSeries ℚ) = 591 := by simpa using map_natCast (constantCoeff (R := ℚ)) 591
lemma cm591 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((591 : PowerSeries ℚ) * F) = 591 * coeff m F := by
  have e : (591 : PowerSeries ℚ) = C (591 : ℚ) := (map_ofNat C 591).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn608 : derivative ℚ (608 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 608
@[simp] lemma cc608 : constantCoeff (608 : PowerSeries ℚ) = 608 := by simpa using map_natCast (constantCoeff (R := ℚ)) 608
lemma cm608 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((608 : PowerSeries ℚ) * F) = 608 * coeff m F := by
  have e : (608 : PowerSeries ℚ) = C (608 : ℚ) := (map_ofNat C 608).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn620 : derivative ℚ (620 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 620
@[simp] lemma cc620 : constantCoeff (620 : PowerSeries ℚ) = 620 := by simpa using map_natCast (constantCoeff (R := ℚ)) 620
lemma cm620 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((620 : PowerSeries ℚ) * F) = 620 * coeff m F := by
  have e : (620 : PowerSeries ℚ) = C (620 : ℚ) := (map_ofNat C 620).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn628 : derivative ℚ (628 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 628
@[simp] lemma cc628 : constantCoeff (628 : PowerSeries ℚ) = 628 := by simpa using map_natCast (constantCoeff (R := ℚ)) 628
lemma cm628 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((628 : PowerSeries ℚ) * F) = 628 * coeff m F := by
  have e : (628 : PowerSeries ℚ) = C (628 : ℚ) := (map_ofNat C 628).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn632 : derivative ℚ (632 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 632
@[simp] lemma cc632 : constantCoeff (632 : PowerSeries ℚ) = 632 := by simpa using map_natCast (constantCoeff (R := ℚ)) 632
lemma cm632 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((632 : PowerSeries ℚ) * F) = 632 * coeff m F := by
  have e : (632 : PowerSeries ℚ) = C (632 : ℚ) := (map_ofNat C 632).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn664 : derivative ℚ (664 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 664
@[simp] lemma cc664 : constantCoeff (664 : PowerSeries ℚ) = 664 := by simpa using map_natCast (constantCoeff (R := ℚ)) 664
lemma cm664 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((664 : PowerSeries ℚ) * F) = 664 * coeff m F := by
  have e : (664 : PowerSeries ℚ) = C (664 : ℚ) := (map_ofNat C 664).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn672 : derivative ℚ (672 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 672
@[simp] lemma cc672 : constantCoeff (672 : PowerSeries ℚ) = 672 := by simpa using map_natCast (constantCoeff (R := ℚ)) 672
lemma cm672 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((672 : PowerSeries ℚ) * F) = 672 * coeff m F := by
  have e : (672 : PowerSeries ℚ) = C (672 : ℚ) := (map_ofNat C 672).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn694 : derivative ℚ (694 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 694
@[simp] lemma cc694 : constantCoeff (694 : PowerSeries ℚ) = 694 := by simpa using map_natCast (constantCoeff (R := ℚ)) 694
lemma cm694 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((694 : PowerSeries ℚ) * F) = 694 * coeff m F := by
  have e : (694 : PowerSeries ℚ) = C (694 : ℚ) := (map_ofNat C 694).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn696 : derivative ℚ (696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 696
@[simp] lemma cc696 : constantCoeff (696 : PowerSeries ℚ) = 696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 696
lemma cm696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((696 : PowerSeries ℚ) * F) = 696 * coeff m F := by
  have e : (696 : PowerSeries ℚ) = C (696 : ℚ) := (map_ofNat C 696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn728 : derivative ℚ (728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 728
@[simp] lemma cc728 : constantCoeff (728 : PowerSeries ℚ) = 728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 728
lemma cm728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((728 : PowerSeries ℚ) * F) = 728 * coeff m F := by
  have e : (728 : PowerSeries ℚ) = C (728 : ℚ) := (map_ofNat C 728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn760 : derivative ℚ (760 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 760
@[simp] lemma cc760 : constantCoeff (760 : PowerSeries ℚ) = 760 := by simpa using map_natCast (constantCoeff (R := ℚ)) 760
lemma cm760 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((760 : PowerSeries ℚ) * F) = 760 * coeff m F := by
  have e : (760 : PowerSeries ℚ) = C (760 : ℚ) := (map_ofNat C 760).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn768 : derivative ℚ (768 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 768
@[simp] lemma cc768 : constantCoeff (768 : PowerSeries ℚ) = 768 := by simpa using map_natCast (constantCoeff (R := ℚ)) 768
lemma cm768 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((768 : PowerSeries ℚ) * F) = 768 * coeff m F := by
  have e : (768 : PowerSeries ℚ) = C (768 : ℚ) := (map_ofNat C 768).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn769 : derivative ℚ (769 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 769
@[simp] lemma cc769 : constantCoeff (769 : PowerSeries ℚ) = 769 := by simpa using map_natCast (constantCoeff (R := ℚ)) 769
lemma cm769 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((769 : PowerSeries ℚ) * F) = 769 * coeff m F := by
  have e : (769 : PowerSeries ℚ) = C (769 : ℚ) := (map_ofNat C 769).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn816 : derivative ℚ (816 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 816
@[simp] lemma cc816 : constantCoeff (816 : PowerSeries ℚ) = 816 := by simpa using map_natCast (constantCoeff (R := ℚ)) 816
lemma cm816 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((816 : PowerSeries ℚ) * F) = 816 * coeff m F := by
  have e : (816 : PowerSeries ℚ) = C (816 : ℚ) := (map_ofNat C 816).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn824 : derivative ℚ (824 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 824
@[simp] lemma cc824 : constantCoeff (824 : PowerSeries ℚ) = 824 := by simpa using map_natCast (constantCoeff (R := ℚ)) 824
lemma cm824 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((824 : PowerSeries ℚ) * F) = 824 * coeff m F := by
  have e : (824 : PowerSeries ℚ) = C (824 : ℚ) := (map_ofNat C 824).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn886 : derivative ℚ (886 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 886
@[simp] lemma cc886 : constantCoeff (886 : PowerSeries ℚ) = 886 := by simpa using map_natCast (constantCoeff (R := ℚ)) 886
lemma cm886 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((886 : PowerSeries ℚ) * F) = 886 * coeff m F := by
  have e : (886 : PowerSeries ℚ) = C (886 : ℚ) := (map_ofNat C 886).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn887 : derivative ℚ (887 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 887
@[simp] lemma cc887 : constantCoeff (887 : PowerSeries ℚ) = 887 := by simpa using map_natCast (constantCoeff (R := ℚ)) 887
lemma cm887 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((887 : PowerSeries ℚ) * F) = 887 * coeff m F := by
  have e : (887 : PowerSeries ℚ) = C (887 : ℚ) := (map_ofNat C 887).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn968 : derivative ℚ (968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 968
@[simp] lemma cc968 : constantCoeff (968 : PowerSeries ℚ) = 968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 968
lemma cm968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((968 : PowerSeries ℚ) * F) = 968 * coeff m F := by
  have e : (968 : PowerSeries ℚ) = C (968 : ℚ) := (map_ofNat C 968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn980 : derivative ℚ (980 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 980
@[simp] lemma cc980 : constantCoeff (980 : PowerSeries ℚ) = 980 := by simpa using map_natCast (constantCoeff (R := ℚ)) 980
lemma cm980 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((980 : PowerSeries ℚ) * F) = 980 * coeff m F := by
  have e : (980 : PowerSeries ℚ) = C (980 : ℚ) := (map_ofNat C 980).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn984 : derivative ℚ (984 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 984
@[simp] lemma cc984 : constantCoeff (984 : PowerSeries ℚ) = 984 := by simpa using map_natCast (constantCoeff (R := ℚ)) 984
lemma cm984 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((984 : PowerSeries ℚ) * F) = 984 * coeff m F := by
  have e : (984 : PowerSeries ℚ) = C (984 : ℚ) := (map_ofNat C 984).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1004 : derivative ℚ (1004 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1004
@[simp] lemma cc1004 : constantCoeff (1004 : PowerSeries ℚ) = 1004 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1004
lemma cm1004 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1004 : PowerSeries ℚ) * F) = 1004 * coeff m F := by
  have e : (1004 : PowerSeries ℚ) = C (1004 : ℚ) := (map_ofNat C 1004).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1048 : derivative ℚ (1048 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1048
@[simp] lemma cc1048 : constantCoeff (1048 : PowerSeries ℚ) = 1048 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1048
lemma cm1048 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1048 : PowerSeries ℚ) * F) = 1048 * coeff m F := by
  have e : (1048 : PowerSeries ℚ) = C (1048 : ℚ) := (map_ofNat C 1048).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1182 : derivative ℚ (1182 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1182
@[simp] lemma cc1182 : constantCoeff (1182 : PowerSeries ℚ) = 1182 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1182
lemma cm1182 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1182 : PowerSeries ℚ) * F) = 1182 * coeff m F := by
  have e : (1182 : PowerSeries ℚ) = C (1182 : ℚ) := (map_ofNat C 1182).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1209 : derivative ℚ (1209 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1209
@[simp] lemma cc1209 : constantCoeff (1209 : PowerSeries ℚ) = 1209 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1209
lemma cm1209 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1209 : PowerSeries ℚ) * F) = 1209 * coeff m F := by
  have e : (1209 : PowerSeries ℚ) = C (1209 : ℚ) := (map_ofNat C 1209).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1232 : derivative ℚ (1232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1232
@[simp] lemma cc1232 : constantCoeff (1232 : PowerSeries ℚ) = 1232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1232
lemma cm1232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1232 : PowerSeries ℚ) * F) = 1232 * coeff m F := by
  have e : (1232 : PowerSeries ℚ) = C (1232 : ℚ) := (map_ofNat C 1232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1298 : derivative ℚ (1298 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1298
@[simp] lemma cc1298 : constantCoeff (1298 : PowerSeries ℚ) = 1298 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1298
lemma cm1298 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1298 : PowerSeries ℚ) * F) = 1298 * coeff m F := by
  have e : (1298 : PowerSeries ℚ) = C (1298 : ℚ) := (map_ofNat C 1298).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1316 : derivative ℚ (1316 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1316
@[simp] lemma cc1316 : constantCoeff (1316 : PowerSeries ℚ) = 1316 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1316
lemma cm1316 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1316 : PowerSeries ℚ) * F) = 1316 * coeff m F := by
  have e : (1316 : PowerSeries ℚ) = C (1316 : ℚ) := (map_ofNat C 1316).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1336 : derivative ℚ (1336 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1336
@[simp] lemma cc1336 : constantCoeff (1336 : PowerSeries ℚ) = 1336 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1336
lemma cm1336 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1336 : PowerSeries ℚ) * F) = 1336 * coeff m F := by
  have e : (1336 : PowerSeries ℚ) = C (1336 : ℚ) := (map_ofNat C 1336).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1372 : derivative ℚ (1372 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1372
@[simp] lemma cc1372 : constantCoeff (1372 : PowerSeries ℚ) = 1372 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1372
lemma cm1372 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1372 : PowerSeries ℚ) * F) = 1372 * coeff m F := by
  have e : (1372 : PowerSeries ℚ) = C (1372 : ℚ) := (map_ofNat C 1372).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1476 : derivative ℚ (1476 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1476
@[simp] lemma cc1476 : constantCoeff (1476 : PowerSeries ℚ) = 1476 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1476
lemma cm1476 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1476 : PowerSeries ℚ) * F) = 1476 * coeff m F := by
  have e : (1476 : PowerSeries ℚ) = C (1476 : ℚ) := (map_ofNat C 1476).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1562 : derivative ℚ (1562 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1562
@[simp] lemma cc1562 : constantCoeff (1562 : PowerSeries ℚ) = 1562 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1562
lemma cm1562 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1562 : PowerSeries ℚ) * F) = 1562 * coeff m F := by
  have e : (1562 : PowerSeries ℚ) = C (1562 : ℚ) := (map_ofNat C 1562).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1574 : derivative ℚ (1574 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1574
@[simp] lemma cc1574 : constantCoeff (1574 : PowerSeries ℚ) = 1574 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1574
lemma cm1574 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1574 : PowerSeries ℚ) * F) = 1574 * coeff m F := by
  have e : (1574 : PowerSeries ℚ) = C (1574 : ℚ) := (map_ofNat C 1574).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1576 : derivative ℚ (1576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1576
@[simp] lemma cc1576 : constantCoeff (1576 : PowerSeries ℚ) = 1576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1576
lemma cm1576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1576 : PowerSeries ℚ) * F) = 1576 * coeff m F := by
  have e : (1576 : PowerSeries ℚ) = C (1576 : ℚ) := (map_ofNat C 1576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1632 : derivative ℚ (1632 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1632
@[simp] lemma cc1632 : constantCoeff (1632 : PowerSeries ℚ) = 1632 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1632
lemma cm1632 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1632 : PowerSeries ℚ) * F) = 1632 * coeff m F := by
  have e : (1632 : PowerSeries ℚ) = C (1632 : ℚ) := (map_ofNat C 1632).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1708 : derivative ℚ (1708 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1708
@[simp] lemma cc1708 : constantCoeff (1708 : PowerSeries ℚ) = 1708 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1708
lemma cm1708 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1708 : PowerSeries ℚ) * F) = 1708 * coeff m F := by
  have e : (1708 : PowerSeries ℚ) = C (1708 : ℚ) := (map_ofNat C 1708).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1760 : derivative ℚ (1760 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1760
@[simp] lemma cc1760 : constantCoeff (1760 : PowerSeries ℚ) = 1760 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1760
lemma cm1760 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1760 : PowerSeries ℚ) * F) = 1760 * coeff m F := by
  have e : (1760 : PowerSeries ℚ) = C (1760 : ℚ) := (map_ofNat C 1760).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1770 : derivative ℚ (1770 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1770
@[simp] lemma cc1770 : constantCoeff (1770 : PowerSeries ℚ) = 1770 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1770
lemma cm1770 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1770 : PowerSeries ℚ) * F) = 1770 * coeff m F := by
  have e : (1770 : PowerSeries ℚ) = C (1770 : ℚ) := (map_ofNat C 1770).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1793 : derivative ℚ (1793 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1793
@[simp] lemma cc1793 : constantCoeff (1793 : PowerSeries ℚ) = 1793 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1793
lemma cm1793 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1793 : PowerSeries ℚ) * F) = 1793 * coeff m F := by
  have e : (1793 : PowerSeries ℚ) = C (1793 : ℚ) := (map_ofNat C 1793).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1800 : derivative ℚ (1800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1800
@[simp] lemma cc1800 : constantCoeff (1800 : PowerSeries ℚ) = 1800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1800
lemma cm1800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1800 : PowerSeries ℚ) * F) = 1800 * coeff m F := by
  have e : (1800 : PowerSeries ℚ) = C (1800 : ℚ) := (map_ofNat C 1800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1812 : derivative ℚ (1812 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1812
@[simp] lemma cc1812 : constantCoeff (1812 : PowerSeries ℚ) = 1812 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1812
lemma cm1812 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1812 : PowerSeries ℚ) * F) = 1812 * coeff m F := by
  have e : (1812 : PowerSeries ℚ) = C (1812 : ℚ) := (map_ofNat C 1812).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1920 : derivative ℚ (1920 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1920
@[simp] lemma cc1920 : constantCoeff (1920 : PowerSeries ℚ) = 1920 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1920
lemma cm1920 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1920 : PowerSeries ℚ) * F) = 1920 * coeff m F := by
  have e : (1920 : PowerSeries ℚ) = C (1920 : ℚ) := (map_ofNat C 1920).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2008 : derivative ℚ (2008 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2008
@[simp] lemma cc2008 : constantCoeff (2008 : PowerSeries ℚ) = 2008 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2008
lemma cm2008 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2008 : PowerSeries ℚ) * F) = 2008 * coeff m F := by
  have e : (2008 : PowerSeries ℚ) = C (2008 : ℚ) := (map_ofNat C 2008).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2048 : derivative ℚ (2048 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2048
@[simp] lemma cc2048 : constantCoeff (2048 : PowerSeries ℚ) = 2048 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2048
lemma cm2048 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2048 : PowerSeries ℚ) * F) = 2048 * coeff m F := by
  have e : (2048 : PowerSeries ℚ) = C (2048 : ℚ) := (map_ofNat C 2048).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2176 : derivative ℚ (2176 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2176
@[simp] lemma cc2176 : constantCoeff (2176 : PowerSeries ℚ) = 2176 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2176
lemma cm2176 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2176 : PowerSeries ℚ) * F) = 2176 * coeff m F := by
  have e : (2176 : PowerSeries ℚ) = C (2176 : ℚ) := (map_ofNat C 2176).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2264 : derivative ℚ (2264 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2264
@[simp] lemma cc2264 : constantCoeff (2264 : PowerSeries ℚ) = 2264 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2264
lemma cm2264 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2264 : PowerSeries ℚ) * F) = 2264 * coeff m F := by
  have e : (2264 : PowerSeries ℚ) = C (2264 : ℚ) := (map_ofNat C 2264).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2272 : derivative ℚ (2272 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2272
@[simp] lemma cc2272 : constantCoeff (2272 : PowerSeries ℚ) = 2272 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2272
lemma cm2272 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2272 : PowerSeries ℚ) * F) = 2272 * coeff m F := by
  have e : (2272 : PowerSeries ℚ) = C (2272 : ℚ) := (map_ofNat C 2272).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2300 : derivative ℚ (2300 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2300
@[simp] lemma cc2300 : constantCoeff (2300 : PowerSeries ℚ) = 2300 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2300
lemma cm2300 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2300 : PowerSeries ℚ) * F) = 2300 * coeff m F := by
  have e : (2300 : PowerSeries ℚ) = C (2300 : ℚ) := (map_ofNat C 2300).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2446 : derivative ℚ (2446 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2446
@[simp] lemma cc2446 : constantCoeff (2446 : PowerSeries ℚ) = 2446 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2446
lemma cm2446 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2446 : PowerSeries ℚ) * F) = 2446 * coeff m F := by
  have e : (2446 : PowerSeries ℚ) = C (2446 : ℚ) := (map_ofNat C 2446).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2705 : derivative ℚ (2705 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2705
@[simp] lemma cc2705 : constantCoeff (2705 : PowerSeries ℚ) = 2705 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2705
lemma cm2705 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2705 : PowerSeries ℚ) * F) = 2705 * coeff m F := by
  have e : (2705 : PowerSeries ℚ) = C (2705 : ℚ) := (map_ofNat C 2705).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2768 : derivative ℚ (2768 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2768
@[simp] lemma cc2768 : constantCoeff (2768 : PowerSeries ℚ) = 2768 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2768
lemma cm2768 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2768 : PowerSeries ℚ) * F) = 2768 * coeff m F := by
  have e : (2768 : PowerSeries ℚ) = C (2768 : ℚ) := (map_ofNat C 2768).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2776 : derivative ℚ (2776 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2776
@[simp] lemma cc2776 : constantCoeff (2776 : PowerSeries ℚ) = 2776 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2776
lemma cm2776 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2776 : PowerSeries ℚ) * F) = 2776 * coeff m F := by
  have e : (2776 : PowerSeries ℚ) = C (2776 : ℚ) := (map_ofNat C 2776).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3090 : derivative ℚ (3090 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3090
@[simp] lemma cc3090 : constantCoeff (3090 : PowerSeries ℚ) = 3090 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3090
lemma cm3090 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3090 : PowerSeries ℚ) * F) = 3090 * coeff m F := by
  have e : (3090 : PowerSeries ℚ) = C (3090 : ℚ) := (map_ofNat C 3090).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3202 : derivative ℚ (3202 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3202
@[simp] lemma cc3202 : constantCoeff (3202 : PowerSeries ℚ) = 3202 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3202
lemma cm3202 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3202 : PowerSeries ℚ) * F) = 3202 * coeff m F := by
  have e : (3202 : PowerSeries ℚ) = C (3202 : ℚ) := (map_ofNat C 3202).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3258 : derivative ℚ (3258 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3258
@[simp] lemma cc3258 : constantCoeff (3258 : PowerSeries ℚ) = 3258 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3258
lemma cm3258 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3258 : PowerSeries ℚ) * F) = 3258 * coeff m F := by
  have e : (3258 : PowerSeries ℚ) = C (3258 : ℚ) := (map_ofNat C 3258).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3624 : derivative ℚ (3624 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3624
@[simp] lemma cc3624 : constantCoeff (3624 : PowerSeries ℚ) = 3624 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3624
lemma cm3624 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3624 : PowerSeries ℚ) * F) = 3624 * coeff m F := by
  have e : (3624 : PowerSeries ℚ) = C (3624 : ℚ) := (map_ofNat C 3624).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4144 : derivative ℚ (4144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4144
@[simp] lemma cc4144 : constantCoeff (4144 : PowerSeries ℚ) = 4144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4144
lemma cm4144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4144 : PowerSeries ℚ) * F) = 4144 * coeff m F := by
  have e : (4144 : PowerSeries ℚ) = C (4144 : ℚ) := (map_ofNat C 4144).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4235 : derivative ℚ (4235 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4235
@[simp] lemma cc4235 : constantCoeff (4235 : PowerSeries ℚ) = 4235 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4235
lemma cm4235 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4235 : PowerSeries ℚ) * F) = 4235 * coeff m F := by
  have e : (4235 : PowerSeries ℚ) = C (4235 : ℚ) := (map_ofNat C 4235).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4292 : derivative ℚ (4292 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4292
@[simp] lemma cc4292 : constantCoeff (4292 : PowerSeries ℚ) = 4292 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4292
lemma cm4292 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4292 : PowerSeries ℚ) * F) = 4292 * coeff m F := by
  have e : (4292 : PowerSeries ℚ) = C (4292 : ℚ) := (map_ofNat C 4292).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4352 : derivative ℚ (4352 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4352
@[simp] lemma cc4352 : constantCoeff (4352 : PowerSeries ℚ) = 4352 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4352
lemma cm4352 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4352 : PowerSeries ℚ) * F) = 4352 * coeff m F := by
  have e : (4352 : PowerSeries ℚ) = C (4352 : ℚ) := (map_ofNat C 4352).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4528 : derivative ℚ (4528 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4528
@[simp] lemma cc4528 : constantCoeff (4528 : PowerSeries ℚ) = 4528 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4528
lemma cm4528 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4528 : PowerSeries ℚ) * F) = 4528 * coeff m F := by
  have e : (4528 : PowerSeries ℚ) = C (4528 : ℚ) := (map_ofNat C 4528).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4530 : derivative ℚ (4530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4530
@[simp] lemma cc4530 : constantCoeff (4530 : PowerSeries ℚ) = 4530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4530
lemma cm4530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4530 : PowerSeries ℚ) * F) = 4530 * coeff m F := by
  have e : (4530 : PowerSeries ℚ) = C (4530 : ℚ) := (map_ofNat C 4530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4716 : derivative ℚ (4716 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4716
@[simp] lemma cc4716 : constantCoeff (4716 : PowerSeries ℚ) = 4716 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4716
lemma cm4716 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4716 : PowerSeries ℚ) * F) = 4716 * coeff m F := by
  have e : (4716 : PowerSeries ℚ) = C (4716 : ℚ) := (map_ofNat C 4716).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4850 : derivative ℚ (4850 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4850
@[simp] lemma cc4850 : constantCoeff (4850 : PowerSeries ℚ) = 4850 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4850
lemma cm4850 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4850 : PowerSeries ℚ) * F) = 4850 * coeff m F := by
  have e : (4850 : PowerSeries ℚ) = C (4850 : ℚ) := (map_ofNat C 4850).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4860 : derivative ℚ (4860 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4860
@[simp] lemma cc4860 : constantCoeff (4860 : PowerSeries ℚ) = 4860 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4860
lemma cm4860 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4860 : PowerSeries ℚ) * F) = 4860 * coeff m F := by
  have e : (4860 : PowerSeries ℚ) = C (4860 : ℚ) := (map_ofNat C 4860).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5502 : derivative ℚ (5502 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5502
@[simp] lemma cc5502 : constantCoeff (5502 : PowerSeries ℚ) = 5502 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5502
lemma cm5502 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5502 : PowerSeries ℚ) * F) = 5502 * coeff m F := by
  have e : (5502 : PowerSeries ℚ) = C (5502 : ℚ) := (map_ofNat C 5502).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5529 : derivative ℚ (5529 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5529
@[simp] lemma cc5529 : constantCoeff (5529 : PowerSeries ℚ) = 5529 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5529
lemma cm5529 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5529 : PowerSeries ℚ) * F) = 5529 * coeff m F := by
  have e : (5529 : PowerSeries ℚ) = C (5529 : ℚ) := (map_ofNat C 5529).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5638 : derivative ℚ (5638 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5638
@[simp] lemma cc5638 : constantCoeff (5638 : PowerSeries ℚ) = 5638 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5638
lemma cm5638 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5638 : PowerSeries ℚ) * F) = 5638 * coeff m F := by
  have e : (5638 : PowerSeries ℚ) = C (5638 : ℚ) := (map_ofNat C 5638).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5688 : derivative ℚ (5688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5688
@[simp] lemma cc5688 : constantCoeff (5688 : PowerSeries ℚ) = 5688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5688
lemma cm5688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5688 : PowerSeries ℚ) * F) = 5688 * coeff m F := by
  have e : (5688 : PowerSeries ℚ) = C (5688 : ℚ) := (map_ofNat C 5688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5710 : derivative ℚ (5710 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5710
@[simp] lemma cc5710 : constantCoeff (5710 : PowerSeries ℚ) = 5710 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5710
lemma cm5710 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5710 : PowerSeries ℚ) * F) = 5710 * coeff m F := by
  have e : (5710 : PowerSeries ℚ) = C (5710 : ℚ) := (map_ofNat C 5710).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5762 : derivative ℚ (5762 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5762
@[simp] lemma cc5762 : constantCoeff (5762 : PowerSeries ℚ) = 5762 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5762
lemma cm5762 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5762 : PowerSeries ℚ) * F) = 5762 * coeff m F := by
  have e : (5762 : PowerSeries ℚ) = C (5762 : ℚ) := (map_ofNat C 5762).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5804 : derivative ℚ (5804 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5804
@[simp] lemma cc5804 : constantCoeff (5804 : PowerSeries ℚ) = 5804 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5804
lemma cm5804 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5804 : PowerSeries ℚ) * F) = 5804 * coeff m F := by
  have e : (5804 : PowerSeries ℚ) = C (5804 : ℚ) := (map_ofNat C 5804).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5860 : derivative ℚ (5860 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5860
@[simp] lemma cc5860 : constantCoeff (5860 : PowerSeries ℚ) = 5860 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5860
lemma cm5860 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5860 : PowerSeries ℚ) * F) = 5860 * coeff m F := by
  have e : (5860 : PowerSeries ℚ) = C (5860 : ℚ) := (map_ofNat C 5860).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5996 : derivative ℚ (5996 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5996
@[simp] lemma cc5996 : constantCoeff (5996 : PowerSeries ℚ) = 5996 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5996
lemma cm5996 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5996 : PowerSeries ℚ) * F) = 5996 * coeff m F := by
  have e : (5996 : PowerSeries ℚ) = C (5996 : ℚ) := (map_ofNat C 5996).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6052 : derivative ℚ (6052 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6052
@[simp] lemma cc6052 : constantCoeff (6052 : PowerSeries ℚ) = 6052 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6052
lemma cm6052 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6052 : PowerSeries ℚ) * F) = 6052 * coeff m F := by
  have e : (6052 : PowerSeries ℚ) = C (6052 : ℚ) := (map_ofNat C 6052).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6306 : derivative ℚ (6306 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6306
@[simp] lemma cc6306 : constantCoeff (6306 : PowerSeries ℚ) = 6306 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6306
lemma cm6306 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6306 : PowerSeries ℚ) * F) = 6306 * coeff m F := by
  have e : (6306 : PowerSeries ℚ) = C (6306 : ℚ) := (map_ofNat C 6306).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6560 : derivative ℚ (6560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6560
@[simp] lemma cc6560 : constantCoeff (6560 : PowerSeries ℚ) = 6560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6560
lemma cm6560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6560 : PowerSeries ℚ) * F) = 6560 * coeff m F := by
  have e : (6560 : PowerSeries ℚ) = C (6560 : ℚ) := (map_ofNat C 6560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6900 : derivative ℚ (6900 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6900
@[simp] lemma cc6900 : constantCoeff (6900 : PowerSeries ℚ) = 6900 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6900
lemma cm6900 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6900 : PowerSeries ℚ) * F) = 6900 * coeff m F := by
  have e : (6900 : PowerSeries ℚ) = C (6900 : ℚ) := (map_ofNat C 6900).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6904 : derivative ℚ (6904 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6904
@[simp] lemma cc6904 : constantCoeff (6904 : PowerSeries ℚ) = 6904 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6904
lemma cm6904 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6904 : PowerSeries ℚ) * F) = 6904 * coeff m F := by
  have e : (6904 : PowerSeries ℚ) = C (6904 : ℚ) := (map_ofNat C 6904).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7024 : derivative ℚ (7024 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7024
@[simp] lemma cc7024 : constantCoeff (7024 : PowerSeries ℚ) = 7024 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7024
lemma cm7024 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7024 : PowerSeries ℚ) * F) = 7024 * coeff m F := by
  have e : (7024 : PowerSeries ℚ) = C (7024 : ℚ) := (map_ofNat C 7024).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7666 : derivative ℚ (7666 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7666
@[simp] lemma cc7666 : constantCoeff (7666 : PowerSeries ℚ) = 7666 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7666
lemma cm7666 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7666 : PowerSeries ℚ) * F) = 7666 * coeff m F := by
  have e : (7666 : PowerSeries ℚ) = C (7666 : ℚ) := (map_ofNat C 7666).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7696 : derivative ℚ (7696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7696
@[simp] lemma cc7696 : constantCoeff (7696 : PowerSeries ℚ) = 7696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7696
lemma cm7696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7696 : PowerSeries ℚ) * F) = 7696 * coeff m F := by
  have e : (7696 : PowerSeries ℚ) = C (7696 : ℚ) := (map_ofNat C 7696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7800 : derivative ℚ (7800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7800
@[simp] lemma cc7800 : constantCoeff (7800 : PowerSeries ℚ) = 7800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7800
lemma cm7800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7800 : PowerSeries ℚ) * F) = 7800 * coeff m F := by
  have e : (7800 : PowerSeries ℚ) = C (7800 : ℚ) := (map_ofNat C 7800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8482 : derivative ℚ (8482 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8482
@[simp] lemma cc8482 : constantCoeff (8482 : PowerSeries ℚ) = 8482 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8482
lemma cm8482 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8482 : PowerSeries ℚ) * F) = 8482 * coeff m F := by
  have e : (8482 : PowerSeries ℚ) = C (8482 : ℚ) := (map_ofNat C 8482).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8540 : derivative ℚ (8540 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8540
@[simp] lemma cc8540 : constantCoeff (8540 : PowerSeries ℚ) = 8540 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8540
lemma cm8540 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8540 : PowerSeries ℚ) * F) = 8540 * coeff m F := by
  have e : (8540 : PowerSeries ℚ) = C (8540 : ℚ) := (map_ofNat C 8540).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9089 : derivative ℚ (9089 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9089
@[simp] lemma cc9089 : constantCoeff (9089 : PowerSeries ℚ) = 9089 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9089
lemma cm9089 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9089 : PowerSeries ℚ) * F) = 9089 * coeff m F := by
  have e : (9089 : PowerSeries ℚ) = C (9089 : ℚ) := (map_ofNat C 9089).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9466 : derivative ℚ (9466 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9466
@[simp] lemma cc9466 : constantCoeff (9466 : PowerSeries ℚ) = 9466 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9466
lemma cm9466 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9466 : PowerSeries ℚ) * F) = 9466 * coeff m F := by
  have e : (9466 : PowerSeries ℚ) = C (9466 : ℚ) := (map_ofNat C 9466).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9571 : derivative ℚ (9571 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9571
@[simp] lemma cc9571 : constantCoeff (9571 : PowerSeries ℚ) = 9571 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9571
lemma cm9571 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9571 : PowerSeries ℚ) * F) = 9571 * coeff m F := by
  have e : (9571 : PowerSeries ℚ) = C (9571 : ℚ) := (map_ofNat C 9571).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10125 : derivative ℚ (10125 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10125
@[simp] lemma cc10125 : constantCoeff (10125 : PowerSeries ℚ) = 10125 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10125
lemma cm10125 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10125 : PowerSeries ℚ) * F) = 10125 * coeff m F := by
  have e : (10125 : PowerSeries ℚ) = C (10125 : ℚ) := (map_ofNat C 10125).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10273 : derivative ℚ (10273 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10273
@[simp] lemma cc10273 : constantCoeff (10273 : PowerSeries ℚ) = 10273 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10273
lemma cm10273 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10273 : PowerSeries ℚ) * F) = 10273 * coeff m F := by
  have e : (10273 : PowerSeries ℚ) = C (10273 : ℚ) := (map_ofNat C 10273).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10336 : derivative ℚ (10336 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10336
@[simp] lemma cc10336 : constantCoeff (10336 : PowerSeries ℚ) = 10336 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10336
lemma cm10336 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10336 : PowerSeries ℚ) * F) = 10336 * coeff m F := by
  have e : (10336 : PowerSeries ℚ) = C (10336 : ℚ) := (map_ofNat C 10336).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10968 : derivative ℚ (10968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10968
@[simp] lemma cc10968 : constantCoeff (10968 : PowerSeries ℚ) = 10968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10968
lemma cm10968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10968 : PowerSeries ℚ) * F) = 10968 * coeff m F := by
  have e : (10968 : PowerSeries ℚ) = C (10968 : ℚ) := (map_ofNat C 10968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11232 : derivative ℚ (11232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11232
@[simp] lemma cc11232 : constantCoeff (11232 : PowerSeries ℚ) = 11232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11232
lemma cm11232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11232 : PowerSeries ℚ) * F) = 11232 * coeff m F := by
  have e : (11232 : PowerSeries ℚ) = C (11232 : ℚ) := (map_ofNat C 11232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11308 : derivative ℚ (11308 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11308
@[simp] lemma cc11308 : constantCoeff (11308 : PowerSeries ℚ) = 11308 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11308
lemma cm11308 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11308 : PowerSeries ℚ) * F) = 11308 * coeff m F := by
  have e : (11308 : PowerSeries ℚ) = C (11308 : ℚ) := (map_ofNat C 11308).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12740 : derivative ℚ (12740 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12740
@[simp] lemma cc12740 : constantCoeff (12740 : PowerSeries ℚ) = 12740 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12740
lemma cm12740 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12740 : PowerSeries ℚ) * F) = 12740 * coeff m F := by
  have e : (12740 : PowerSeries ℚ) = C (12740 : ℚ) := (map_ofNat C 12740).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12890 : derivative ℚ (12890 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12890
@[simp] lemma cc12890 : constantCoeff (12890 : PowerSeries ℚ) = 12890 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12890
lemma cm12890 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12890 : PowerSeries ℚ) * F) = 12890 * coeff m F := by
  have e : (12890 : PowerSeries ℚ) = C (12890 : ℚ) := (map_ofNat C 12890).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13232 : derivative ℚ (13232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13232
@[simp] lemma cc13232 : constantCoeff (13232 : PowerSeries ℚ) = 13232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13232
lemma cm13232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13232 : PowerSeries ℚ) * F) = 13232 * coeff m F := by
  have e : (13232 : PowerSeries ℚ) = C (13232 : ℚ) := (map_ofNat C 13232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13298 : derivative ℚ (13298 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13298
@[simp] lemma cc13298 : constantCoeff (13298 : PowerSeries ℚ) = 13298 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13298
lemma cm13298 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13298 : PowerSeries ℚ) * F) = 13298 * coeff m F := by
  have e : (13298 : PowerSeries ℚ) = C (13298 : ℚ) := (map_ofNat C 13298).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13408 : derivative ℚ (13408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13408
@[simp] lemma cc13408 : constantCoeff (13408 : PowerSeries ℚ) = 13408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13408
lemma cm13408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13408 : PowerSeries ℚ) * F) = 13408 * coeff m F := by
  have e : (13408 : PowerSeries ℚ) = C (13408 : ℚ) := (map_ofNat C 13408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13496 : derivative ℚ (13496 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13496
@[simp] lemma cc13496 : constantCoeff (13496 : PowerSeries ℚ) = 13496 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13496
lemma cm13496 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13496 : PowerSeries ℚ) * F) = 13496 * coeff m F := by
  have e : (13496 : PowerSeries ℚ) = C (13496 : ℚ) := (map_ofNat C 13496).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14099 : derivative ℚ (14099 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14099
@[simp] lemma cc14099 : constantCoeff (14099 : PowerSeries ℚ) = 14099 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14099
lemma cm14099 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14099 : PowerSeries ℚ) * F) = 14099 * coeff m F := by
  have e : (14099 : PowerSeries ℚ) = C (14099 : ℚ) := (map_ofNat C 14099).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14550 : derivative ℚ (14550 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14550
@[simp] lemma cc14550 : constantCoeff (14550 : PowerSeries ℚ) = 14550 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14550
lemma cm14550 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14550 : PowerSeries ℚ) * F) = 14550 * coeff m F := by
  have e : (14550 : PowerSeries ℚ) = C (14550 : ℚ) := (map_ofNat C 14550).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15203 : derivative ℚ (15203 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15203
@[simp] lemma cc15203 : constantCoeff (15203 : PowerSeries ℚ) = 15203 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15203
lemma cm15203 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15203 : PowerSeries ℚ) * F) = 15203 * coeff m F := by
  have e : (15203 : PowerSeries ℚ) = C (15203 : ℚ) := (map_ofNat C 15203).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15470 : derivative ℚ (15470 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15470
@[simp] lemma cc15470 : constantCoeff (15470 : PowerSeries ℚ) = 15470 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15470
lemma cm15470 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15470 : PowerSeries ℚ) * F) = 15470 * coeff m F := by
  have e : (15470 : PowerSeries ℚ) = C (15470 : ℚ) := (map_ofNat C 15470).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15702 : derivative ℚ (15702 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15702
@[simp] lemma cc15702 : constantCoeff (15702 : PowerSeries ℚ) = 15702 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15702
lemma cm15702 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15702 : PowerSeries ℚ) * F) = 15702 * coeff m F := by
  have e : (15702 : PowerSeries ℚ) = C (15702 : ℚ) := (map_ofNat C 15702).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15954 : derivative ℚ (15954 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15954
@[simp] lemma cc15954 : constantCoeff (15954 : PowerSeries ℚ) = 15954 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15954
lemma cm15954 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15954 : PowerSeries ℚ) * F) = 15954 * coeff m F := by
  have e : (15954 : PowerSeries ℚ) = C (15954 : ℚ) := (map_ofNat C 15954).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17249 : derivative ℚ (17249 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17249
@[simp] lemma cc17249 : constantCoeff (17249 : PowerSeries ℚ) = 17249 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17249
lemma cm17249 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17249 : PowerSeries ℚ) * F) = 17249 * coeff m F := by
  have e : (17249 : PowerSeries ℚ) = C (17249 : ℚ) := (map_ofNat C 17249).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17408 : derivative ℚ (17408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17408
@[simp] lemma cc17408 : constantCoeff (17408 : PowerSeries ℚ) = 17408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17408
lemma cm17408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17408 : PowerSeries ℚ) * F) = 17408 * coeff m F := by
  have e : (17408 : PowerSeries ℚ) = C (17408 : ℚ) := (map_ofNat C 17408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17740 : derivative ℚ (17740 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17740
@[simp] lemma cc17740 : constantCoeff (17740 : PowerSeries ℚ) = 17740 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17740
lemma cm17740 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17740 : PowerSeries ℚ) * F) = 17740 * coeff m F := by
  have e : (17740 : PowerSeries ℚ) = C (17740 : ℚ) := (map_ofNat C 17740).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19548 : derivative ℚ (19548 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19548
@[simp] lemma cc19548 : constantCoeff (19548 : PowerSeries ℚ) = 19548 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19548
lemma cm19548 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19548 : PowerSeries ℚ) * F) = 19548 * coeff m F := by
  have e : (19548 : PowerSeries ℚ) = C (19548 : ℚ) := (map_ofNat C 19548).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19645 : derivative ℚ (19645 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19645
@[simp] lemma cc19645 : constantCoeff (19645 : PowerSeries ℚ) = 19645 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19645
lemma cm19645 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19645 : PowerSeries ℚ) * F) = 19645 * coeff m F := by
  have e : (19645 : PowerSeries ℚ) = C (19645 : ℚ) := (map_ofNat C 19645).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn20028 : derivative ℚ (20028 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 20028
@[simp] lemma cc20028 : constantCoeff (20028 : PowerSeries ℚ) = 20028 := by simpa using map_natCast (constantCoeff (R := ℚ)) 20028
lemma cm20028 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((20028 : PowerSeries ℚ) * F) = 20028 * coeff m F := by
  have e : (20028 : PowerSeries ℚ) = C (20028 : ℚ) := (map_ofNat C 20028).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn21213 : derivative ℚ (21213 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 21213
@[simp] lemma cc21213 : constantCoeff (21213 : PowerSeries ℚ) = 21213 := by simpa using map_natCast (constantCoeff (R := ℚ)) 21213
lemma cm21213 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((21213 : PowerSeries ℚ) * F) = 21213 * coeff m F := by
  have e : (21213 : PowerSeries ℚ) = C (21213 : ℚ) := (map_ofNat C 21213).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn21474 : derivative ℚ (21474 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 21474
@[simp] lemma cc21474 : constantCoeff (21474 : PowerSeries ℚ) = 21474 := by simpa using map_natCast (constantCoeff (R := ℚ)) 21474
lemma cm21474 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((21474 : PowerSeries ℚ) * F) = 21474 * coeff m F := by
  have e : (21474 : PowerSeries ℚ) = C (21474 : ℚ) := (map_ofNat C 21474).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22885 : derivative ℚ (22885 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22885
@[simp] lemma cc22885 : constantCoeff (22885 : PowerSeries ℚ) = 22885 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22885
lemma cm22885 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22885 : PowerSeries ℚ) * F) = 22885 * coeff m F := by
  have e : (22885 : PowerSeries ℚ) = C (22885 : ℚ) := (map_ofNat C 22885).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn23936 : derivative ℚ (23936 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 23936
@[simp] lemma cc23936 : constantCoeff (23936 : PowerSeries ℚ) = 23936 := by simpa using map_natCast (constantCoeff (R := ℚ)) 23936
lemma cm23936 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((23936 : PowerSeries ℚ) * F) = 23936 * coeff m F := by
  have e : (23936 : PowerSeries ℚ) = C (23936 : ℚ) := (map_ofNat C 23936).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24576 : derivative ℚ (24576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24576
@[simp] lemma cc24576 : constantCoeff (24576 : PowerSeries ℚ) = 24576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24576
lemma cm24576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24576 : PowerSeries ℚ) * F) = 24576 * coeff m F := by
  have e : (24576 : PowerSeries ℚ) = C (24576 : ℚ) := (map_ofNat C 24576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24904 : derivative ℚ (24904 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24904
@[simp] lemma cc24904 : constantCoeff (24904 : PowerSeries ℚ) = 24904 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24904
lemma cm24904 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24904 : PowerSeries ℚ) * F) = 24904 * coeff m F := by
  have e : (24904 : PowerSeries ℚ) = C (24904 : ℚ) := (map_ofNat C 24904).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25668 : derivative ℚ (25668 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25668
@[simp] lemma cc25668 : constantCoeff (25668 : PowerSeries ℚ) = 25668 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25668
lemma cm25668 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25668 : PowerSeries ℚ) * F) = 25668 * coeff m F := by
  have e : (25668 : PowerSeries ℚ) = C (25668 : ℚ) := (map_ofNat C 25668).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26339 : derivative ℚ (26339 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26339
@[simp] lemma cc26339 : constantCoeff (26339 : PowerSeries ℚ) = 26339 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26339
lemma cm26339 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26339 : PowerSeries ℚ) * F) = 26339 * coeff m F := by
  have e : (26339 : PowerSeries ℚ) = C (26339 : ℚ) := (map_ofNat C 26339).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26903 : derivative ℚ (26903 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26903
@[simp] lemma cc26903 : constantCoeff (26903 : PowerSeries ℚ) = 26903 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26903
lemma cm26903 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26903 : PowerSeries ℚ) * F) = 26903 * coeff m F := by
  have e : (26903 : PowerSeries ℚ) = C (26903 : ℚ) := (map_ofNat C 26903).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27054 : derivative ℚ (27054 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27054
@[simp] lemma cc27054 : constantCoeff (27054 : PowerSeries ℚ) = 27054 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27054
lemma cm27054 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27054 : PowerSeries ℚ) * F) = 27054 * coeff m F := by
  have e : (27054 : PowerSeries ℚ) = C (27054 : ℚ) := (map_ofNat C 27054).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28917 : derivative ℚ (28917 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28917
@[simp] lemma cc28917 : constantCoeff (28917 : PowerSeries ℚ) = 28917 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28917
lemma cm28917 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28917 : PowerSeries ℚ) * F) = 28917 * coeff m F := by
  have e : (28917 : PowerSeries ℚ) = C (28917 : ℚ) := (map_ofNat C 28917).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29352 : derivative ℚ (29352 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29352
@[simp] lemma cc29352 : constantCoeff (29352 : PowerSeries ℚ) = 29352 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29352
lemma cm29352 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29352 : PowerSeries ℚ) * F) = 29352 * coeff m F := by
  have e : (29352 : PowerSeries ℚ) = C (29352 : ℚ) := (map_ofNat C 29352).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30290 : derivative ℚ (30290 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30290
@[simp] lemma cc30290 : constantCoeff (30290 : PowerSeries ℚ) = 30290 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30290
lemma cm30290 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30290 : PowerSeries ℚ) * F) = 30290 * coeff m F := by
  have e : (30290 : PowerSeries ℚ) = C (30290 : ℚ) := (map_ofNat C 30290).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30569 : derivative ℚ (30569 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30569
@[simp] lemma cc30569 : constantCoeff (30569 : PowerSeries ℚ) = 30569 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30569
lemma cm30569 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30569 : PowerSeries ℚ) * F) = 30569 * coeff m F := by
  have e : (30569 : PowerSeries ℚ) = C (30569 : ℚ) := (map_ofNat C 30569).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn31530 : derivative ℚ (31530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 31530
@[simp] lemma cc31530 : constantCoeff (31530 : PowerSeries ℚ) = 31530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 31530
lemma cm31530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((31530 : PowerSeries ℚ) * F) = 31530 * coeff m F := by
  have e : (31530 : PowerSeries ℚ) = C (31530 : ℚ) := (map_ofNat C 31530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn31756 : derivative ℚ (31756 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 31756
@[simp] lemma cc31756 : constantCoeff (31756 : PowerSeries ℚ) = 31756 := by simpa using map_natCast (constantCoeff (R := ℚ)) 31756
lemma cm31756 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((31756 : PowerSeries ℚ) * F) = 31756 * coeff m F := by
  have e : (31756 : PowerSeries ℚ) = C (31756 : ℚ) := (map_ofNat C 31756).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn31765 : derivative ℚ (31765 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 31765
@[simp] lemma cc31765 : constantCoeff (31765 : PowerSeries ℚ) = 31765 := by simpa using map_natCast (constantCoeff (R := ℚ)) 31765
lemma cm31765 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((31765 : PowerSeries ℚ) * F) = 31765 * coeff m F := by
  have e : (31765 : PowerSeries ℚ) = C (31765 : ℚ) := (map_ofNat C 31765).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn31966 : derivative ℚ (31966 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 31966
@[simp] lemma cc31966 : constantCoeff (31966 : PowerSeries ℚ) = 31966 := by simpa using map_natCast (constantCoeff (R := ℚ)) 31966
lemma cm31966 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((31966 : PowerSeries ℚ) * F) = 31966 * coeff m F := by
  have e : (31966 : PowerSeries ℚ) = C (31966 : ℚ) := (map_ofNat C 31966).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn32332 : derivative ℚ (32332 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 32332
@[simp] lemma cc32332 : constantCoeff (32332 : PowerSeries ℚ) = 32332 := by simpa using map_natCast (constantCoeff (R := ℚ)) 32332
lemma cm32332 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((32332 : PowerSeries ℚ) * F) = 32332 * coeff m F := by
  have e : (32332 : PowerSeries ℚ) = C (32332 : ℚ) := (map_ofNat C 32332).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34020 : derivative ℚ (34020 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34020
@[simp] lemma cc34020 : constantCoeff (34020 : PowerSeries ℚ) = 34020 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34020
lemma cm34020 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34020 : PowerSeries ℚ) * F) = 34020 * coeff m F := by
  have e : (34020 : PowerSeries ℚ) = C (34020 : ℚ) := (map_ofNat C 34020).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34156 : derivative ℚ (34156 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34156
@[simp] lemma cc34156 : constantCoeff (34156 : PowerSeries ℚ) = 34156 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34156
lemma cm34156 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34156 : PowerSeries ℚ) * F) = 34156 * coeff m F := by
  have e : (34156 : PowerSeries ℚ) = C (34156 : ℚ) := (map_ofNat C 34156).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34482 : derivative ℚ (34482 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34482
@[simp] lemma cc34482 : constantCoeff (34482 : PowerSeries ℚ) = 34482 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34482
lemma cm34482 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34482 : PowerSeries ℚ) * F) = 34482 * coeff m F := by
  have e : (34482 : PowerSeries ℚ) = C (34482 : ℚ) := (map_ofNat C 34482).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36356 : derivative ℚ (36356 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36356
@[simp] lemma cc36356 : constantCoeff (36356 : PowerSeries ℚ) = 36356 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36356
lemma cm36356 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36356 : PowerSeries ℚ) * F) = 36356 * coeff m F := by
  have e : (36356 : PowerSeries ℚ) = C (36356 : ℚ) := (map_ofNat C 36356).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36548 : derivative ℚ (36548 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36548
@[simp] lemma cc36548 : constantCoeff (36548 : PowerSeries ℚ) = 36548 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36548
lemma cm36548 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36548 : PowerSeries ℚ) * F) = 36548 * coeff m F := by
  have e : (36548 : PowerSeries ℚ) = C (36548 : ℚ) := (map_ofNat C 36548).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36734 : derivative ℚ (36734 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36734
@[simp] lemma cc36734 : constantCoeff (36734 : PowerSeries ℚ) = 36734 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36734
lemma cm36734 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36734 : PowerSeries ℚ) * F) = 36734 * coeff m F := by
  have e : (36734 : PowerSeries ℚ) = C (36734 : ℚ) := (map_ofNat C 36734).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37458 : derivative ℚ (37458 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37458
@[simp] lemma cc37458 : constantCoeff (37458 : PowerSeries ℚ) = 37458 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37458
lemma cm37458 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37458 : PowerSeries ℚ) * F) = 37458 * coeff m F := by
  have e : (37458 : PowerSeries ℚ) = C (37458 : ℚ) := (map_ofNat C 37458).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37686 : derivative ℚ (37686 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37686
@[simp] lemma cc37686 : constantCoeff (37686 : PowerSeries ℚ) = 37686 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37686
lemma cm37686 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37686 : PowerSeries ℚ) * F) = 37686 * coeff m F := by
  have e : (37686 : PowerSeries ℚ) = C (37686 : ℚ) := (map_ofNat C 37686).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn38066 : derivative ℚ (38066 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 38066
@[simp] lemma cc38066 : constantCoeff (38066 : PowerSeries ℚ) = 38066 := by simpa using map_natCast (constantCoeff (R := ℚ)) 38066
lemma cm38066 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((38066 : PowerSeries ℚ) * F) = 38066 * coeff m F := by
  have e : (38066 : PowerSeries ℚ) = C (38066 : ℚ) := (map_ofNat C 38066).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn40104 : derivative ℚ (40104 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 40104
@[simp] lemma cc40104 : constantCoeff (40104 : PowerSeries ℚ) = 40104 := by simpa using map_natCast (constantCoeff (R := ℚ)) 40104
lemma cm40104 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((40104 : PowerSeries ℚ) * F) = 40104 * coeff m F := by
  have e : (40104 : PowerSeries ℚ) = C (40104 : ℚ) := (map_ofNat C 40104).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn41693 : derivative ℚ (41693 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 41693
@[simp] lemma cc41693 : constantCoeff (41693 : PowerSeries ℚ) = 41693 := by simpa using map_natCast (constantCoeff (R := ℚ)) 41693
lemma cm41693 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((41693 : PowerSeries ℚ) * F) = 41693 * coeff m F := by
  have e : (41693 : PowerSeries ℚ) = C (41693 : ℚ) := (map_ofNat C 41693).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn46474 : derivative ℚ (46474 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 46474
@[simp] lemma cc46474 : constantCoeff (46474 : PowerSeries ℚ) = 46474 := by simpa using map_natCast (constantCoeff (R := ℚ)) 46474
lemma cm46474 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((46474 : PowerSeries ℚ) * F) = 46474 * coeff m F := by
  have e : (46474 : PowerSeries ℚ) = C (46474 : ℚ) := (map_ofNat C 46474).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn46880 : derivative ℚ (46880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 46880
@[simp] lemma cc46880 : constantCoeff (46880 : PowerSeries ℚ) = 46880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 46880
lemma cm46880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((46880 : PowerSeries ℚ) * F) = 46880 * coeff m F := by
  have e : (46880 : PowerSeries ℚ) = C (46880 : ℚ) := (map_ofNat C 46880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn47212 : derivative ℚ (47212 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 47212
@[simp] lemma cc47212 : constantCoeff (47212 : PowerSeries ℚ) = 47212 := by simpa using map_natCast (constantCoeff (R := ℚ)) 47212
lemma cm47212 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((47212 : PowerSeries ℚ) * F) = 47212 * coeff m F := by
  have e : (47212 : PowerSeries ℚ) = C (47212 : ℚ) := (map_ofNat C 47212).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn47655 : derivative ℚ (47655 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 47655
@[simp] lemma cc47655 : constantCoeff (47655 : PowerSeries ℚ) = 47655 := by simpa using map_natCast (constantCoeff (R := ℚ)) 47655
lemma cm47655 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((47655 : PowerSeries ℚ) * F) = 47655 * coeff m F := by
  have e : (47655 : PowerSeries ℚ) = C (47655 : ℚ) := (map_ofNat C 47655).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn49368 : derivative ℚ (49368 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 49368
@[simp] lemma cc49368 : constantCoeff (49368 : PowerSeries ℚ) = 49368 := by simpa using map_natCast (constantCoeff (R := ℚ)) 49368
lemma cm49368 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((49368 : PowerSeries ℚ) * F) = 49368 * coeff m F := by
  have e : (49368 : PowerSeries ℚ) = C (49368 : ℚ) := (map_ofNat C 49368).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn50314 : derivative ℚ (50314 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 50314
@[simp] lemma cc50314 : constantCoeff (50314 : PowerSeries ℚ) = 50314 := by simpa using map_natCast (constantCoeff (R := ℚ)) 50314
lemma cm50314 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((50314 : PowerSeries ℚ) * F) = 50314 * coeff m F := by
  have e : (50314 : PowerSeries ℚ) = C (50314 : ℚ) := (map_ofNat C 50314).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn52810 : derivative ℚ (52810 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 52810
@[simp] lemma cc52810 : constantCoeff (52810 : PowerSeries ℚ) = 52810 := by simpa using map_natCast (constantCoeff (R := ℚ)) 52810
lemma cm52810 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((52810 : PowerSeries ℚ) * F) = 52810 * coeff m F := by
  have e : (52810 : PowerSeries ℚ) = C (52810 : ℚ) := (map_ofNat C 52810).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn53964 : derivative ℚ (53964 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 53964
@[simp] lemma cc53964 : constantCoeff (53964 : PowerSeries ℚ) = 53964 := by simpa using map_natCast (constantCoeff (R := ℚ)) 53964
lemma cm53964 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((53964 : PowerSeries ℚ) * F) = 53964 * coeff m F := by
  have e : (53964 : PowerSeries ℚ) = C (53964 : ℚ) := (map_ofNat C 53964).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn55294 : derivative ℚ (55294 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 55294
@[simp] lemma cc55294 : constantCoeff (55294 : PowerSeries ℚ) = 55294 := by simpa using map_natCast (constantCoeff (R := ℚ)) 55294
lemma cm55294 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((55294 : PowerSeries ℚ) * F) = 55294 * coeff m F := by
  have e : (55294 : PowerSeries ℚ) = C (55294 : ℚ) := (map_ofNat C 55294).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn55789 : derivative ℚ (55789 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 55789
@[simp] lemma cc55789 : constantCoeff (55789 : PowerSeries ℚ) = 55789 := by simpa using map_natCast (constantCoeff (R := ℚ)) 55789
lemma cm55789 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((55789 : PowerSeries ℚ) * F) = 55789 * coeff m F := by
  have e : (55789 : PowerSeries ℚ) = C (55789 : ℚ) := (map_ofNat C 55789).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn56380 : derivative ℚ (56380 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 56380
@[simp] lemma cc56380 : constantCoeff (56380 : PowerSeries ℚ) = 56380 := by simpa using map_natCast (constantCoeff (R := ℚ)) 56380
lemma cm56380 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((56380 : PowerSeries ℚ) * F) = 56380 * coeff m F := by
  have e : (56380 : PowerSeries ℚ) = C (56380 : ℚ) := (map_ofNat C 56380).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn57916 : derivative ℚ (57916 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 57916
@[simp] lemma cc57916 : constantCoeff (57916 : PowerSeries ℚ) = 57916 := by simpa using map_natCast (constantCoeff (R := ℚ)) 57916
lemma cm57916 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((57916 : PowerSeries ℚ) * F) = 57916 * coeff m F := by
  have e : (57916 : PowerSeries ℚ) = C (57916 : ℚ) := (map_ofNat C 57916).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn59252 : derivative ℚ (59252 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 59252
@[simp] lemma cc59252 : constantCoeff (59252 : PowerSeries ℚ) = 59252 := by simpa using map_natCast (constantCoeff (R := ℚ)) 59252
lemma cm59252 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((59252 : PowerSeries ℚ) * F) = 59252 * coeff m F := by
  have e : (59252 : PowerSeries ℚ) = C (59252 : ℚ) := (map_ofNat C 59252).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60530 : derivative ℚ (60530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60530
@[simp] lemma cc60530 : constantCoeff (60530 : PowerSeries ℚ) = 60530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60530
lemma cm60530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60530 : PowerSeries ℚ) * F) = 60530 * coeff m F := by
  have e : (60530 : PowerSeries ℚ) = C (60530 : ℚ) := (map_ofNat C 60530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn61245 : derivative ℚ (61245 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 61245
@[simp] lemma cc61245 : constantCoeff (61245 : PowerSeries ℚ) = 61245 := by simpa using map_natCast (constantCoeff (R := ℚ)) 61245
lemma cm61245 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((61245 : PowerSeries ℚ) * F) = 61245 * coeff m F := by
  have e : (61245 : PowerSeries ℚ) = C (61245 : ℚ) := (map_ofNat C 61245).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn63582 : derivative ℚ (63582 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 63582
@[simp] lemma cc63582 : constantCoeff (63582 : PowerSeries ℚ) = 63582 := by simpa using map_natCast (constantCoeff (R := ℚ)) 63582
lemma cm63582 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((63582 : PowerSeries ℚ) * F) = 63582 * coeff m F := by
  have e : (63582 : PowerSeries ℚ) = C (63582 : ℚ) := (map_ofNat C 63582).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64534 : derivative ℚ (64534 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64534
@[simp] lemma cc64534 : constantCoeff (64534 : PowerSeries ℚ) = 64534 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64534
lemma cm64534 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64534 : PowerSeries ℚ) * F) = 64534 * coeff m F := by
  have e : (64534 : PowerSeries ℚ) = C (64534 : ℚ) := (map_ofNat C 64534).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn65018 : derivative ℚ (65018 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 65018
@[simp] lemma cc65018 : constantCoeff (65018 : PowerSeries ℚ) = 65018 := by simpa using map_natCast (constantCoeff (R := ℚ)) 65018
lemma cm65018 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((65018 : PowerSeries ℚ) * F) = 65018 * coeff m F := by
  have e : (65018 : PowerSeries ℚ) = C (65018 : ℚ) := (map_ofNat C 65018).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn66548 : derivative ℚ (66548 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 66548
@[simp] lemma cc66548 : constantCoeff (66548 : PowerSeries ℚ) = 66548 := by simpa using map_natCast (constantCoeff (R := ℚ)) 66548
lemma cm66548 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((66548 : PowerSeries ℚ) * F) = 66548 * coeff m F := by
  have e : (66548 : PowerSeries ℚ) = C (66548 : ℚ) := (map_ofNat C 66548).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn67814 : derivative ℚ (67814 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 67814
@[simp] lemma cc67814 : constantCoeff (67814 : PowerSeries ℚ) = 67814 := by simpa using map_natCast (constantCoeff (R := ℚ)) 67814
lemma cm67814 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((67814 : PowerSeries ℚ) * F) = 67814 * coeff m F := by
  have e : (67814 : PowerSeries ℚ) = C (67814 : ℚ) := (map_ofNat C 67814).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn72498 : derivative ℚ (72498 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 72498
@[simp] lemma cc72498 : constantCoeff (72498 : PowerSeries ℚ) = 72498 := by simpa using map_natCast (constantCoeff (R := ℚ)) 72498
lemma cm72498 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((72498 : PowerSeries ℚ) * F) = 72498 * coeff m F := by
  have e : (72498 : PowerSeries ℚ) = C (72498 : ℚ) := (map_ofNat C 72498).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn74306 : derivative ℚ (74306 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 74306
@[simp] lemma cc74306 : constantCoeff (74306 : PowerSeries ℚ) = 74306 := by simpa using map_natCast (constantCoeff (R := ℚ)) 74306
lemma cm74306 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((74306 : PowerSeries ℚ) * F) = 74306 * coeff m F := by
  have e : (74306 : PowerSeries ℚ) = C (74306 : ℚ) := (map_ofNat C 74306).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn78510 : derivative ℚ (78510 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 78510
@[simp] lemma cc78510 : constantCoeff (78510 : PowerSeries ℚ) = 78510 := by simpa using map_natCast (constantCoeff (R := ℚ)) 78510
lemma cm78510 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((78510 : PowerSeries ℚ) * F) = 78510 * coeff m F := by
  have e : (78510 : PowerSeries ℚ) = C (78510 : ℚ) := (map_ofNat C 78510).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn82551 : derivative ℚ (82551 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 82551
@[simp] lemma cc82551 : constantCoeff (82551 : PowerSeries ℚ) = 82551 := by simpa using map_natCast (constantCoeff (R := ℚ)) 82551
lemma cm82551 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((82551 : PowerSeries ℚ) * F) = 82551 * coeff m F := by
  have e : (82551 : PowerSeries ℚ) = C (82551 : ℚ) := (map_ofNat C 82551).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn84512 : derivative ℚ (84512 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 84512
@[simp] lemma cc84512 : constantCoeff (84512 : PowerSeries ℚ) = 84512 := by simpa using map_natCast (constantCoeff (R := ℚ)) 84512
lemma cm84512 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((84512 : PowerSeries ℚ) * F) = 84512 * coeff m F := by
  have e : (84512 : PowerSeries ℚ) = C (84512 : ℚ) := (map_ofNat C 84512).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn86440 : derivative ℚ (86440 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 86440
@[simp] lemma cc86440 : constantCoeff (86440 : PowerSeries ℚ) = 86440 := by simpa using map_natCast (constantCoeff (R := ℚ)) 86440
lemma cm86440 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((86440 : PowerSeries ℚ) * F) = 86440 * coeff m F := by
  have e : (86440 : PowerSeries ℚ) = C (86440 : ℚ) := (map_ofNat C 86440).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn91616 : derivative ℚ (91616 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 91616
@[simp] lemma cc91616 : constantCoeff (91616 : PowerSeries ℚ) = 91616 := by simpa using map_natCast (constantCoeff (R := ℚ)) 91616
lemma cm91616 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((91616 : PowerSeries ℚ) * F) = 91616 * coeff m F := by
  have e : (91616 : PowerSeries ℚ) = C (91616 : ℚ) := (map_ofNat C 91616).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn100740 : derivative ℚ (100740 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 100740
@[simp] lemma cc100740 : constantCoeff (100740 : PowerSeries ℚ) = 100740 := by simpa using map_natCast (constantCoeff (R := ℚ)) 100740
lemma cm100740 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((100740 : PowerSeries ℚ) * F) = 100740 * coeff m F := by
  have e : (100740 : PowerSeries ℚ) = C (100740 : ℚ) := (map_ofNat C 100740).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn102720 : derivative ℚ (102720 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 102720
@[simp] lemma cc102720 : constantCoeff (102720 : PowerSeries ℚ) = 102720 := by simpa using map_natCast (constantCoeff (R := ℚ)) 102720
lemma cm102720 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((102720 : PowerSeries ℚ) * F) = 102720 * coeff m F := by
  have e : (102720 : PowerSeries ℚ) = C (102720 : ℚ) := (map_ofNat C 102720).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn102780 : derivative ℚ (102780 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 102780
@[simp] lemma cc102780 : constantCoeff (102780 : PowerSeries ℚ) = 102780 := by simpa using map_natCast (constantCoeff (R := ℚ)) 102780
lemma cm102780 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((102780 : PowerSeries ℚ) * F) = 102780 * coeff m F := by
  have e : (102780 : PowerSeries ℚ) = C (102780 : ℚ) := (map_ofNat C 102780).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn104073 : derivative ℚ (104073 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 104073
@[simp] lemma cc104073 : constantCoeff (104073 : PowerSeries ℚ) = 104073 := by simpa using map_natCast (constantCoeff (R := ℚ)) 104073
lemma cm104073 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((104073 : PowerSeries ℚ) * F) = 104073 * coeff m F := by
  have e : (104073 : PowerSeries ℚ) = C (104073 : ℚ) := (map_ofNat C 104073).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn114634 : derivative ℚ (114634 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 114634
@[simp] lemma cc114634 : constantCoeff (114634 : PowerSeries ℚ) = 114634 := by simpa using map_natCast (constantCoeff (R := ℚ)) 114634
lemma cm114634 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((114634 : PowerSeries ℚ) * F) = 114634 * coeff m F := by
  have e : (114634 : PowerSeries ℚ) = C (114634 : ℚ) := (map_ofNat C 114634).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn120244 : derivative ℚ (120244 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 120244
@[simp] lemma cc120244 : constantCoeff (120244 : PowerSeries ℚ) = 120244 := by simpa using map_natCast (constantCoeff (R := ℚ)) 120244
lemma cm120244 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((120244 : PowerSeries ℚ) * F) = 120244 * coeff m F := by
  have e : (120244 : PowerSeries ℚ) = C (120244 : ℚ) := (map_ofNat C 120244).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn130414 : derivative ℚ (130414 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 130414
@[simp] lemma cc130414 : constantCoeff (130414 : PowerSeries ℚ) = 130414 := by simpa using map_natCast (constantCoeff (R := ℚ)) 130414
lemma cm130414 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((130414 : PowerSeries ℚ) * F) = 130414 * coeff m F := by
  have e : (130414 : PowerSeries ℚ) = C (130414 : ℚ) := (map_ofNat C 130414).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn130666 : derivative ℚ (130666 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 130666
@[simp] lemma cc130666 : constantCoeff (130666 : PowerSeries ℚ) = 130666 := by simpa using map_natCast (constantCoeff (R := ℚ)) 130666
lemma cm130666 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((130666 : PowerSeries ℚ) * F) = 130666 * coeff m F := by
  have e : (130666 : PowerSeries ℚ) = C (130666 : ℚ) := (map_ofNat C 130666).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn131264 : derivative ℚ (131264 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 131264
@[simp] lemma cc131264 : constantCoeff (131264 : PowerSeries ℚ) = 131264 := by simpa using map_natCast (constantCoeff (R := ℚ)) 131264
lemma cm131264 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((131264 : PowerSeries ℚ) * F) = 131264 * coeff m F := by
  have e : (131264 : PowerSeries ℚ) = C (131264 : ℚ) := (map_ofNat C 131264).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn132760 : derivative ℚ (132760 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 132760
@[simp] lemma cc132760 : constantCoeff (132760 : PowerSeries ℚ) = 132760 := by simpa using map_natCast (constantCoeff (R := ℚ)) 132760
lemma cm132760 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((132760 : PowerSeries ℚ) * F) = 132760 * coeff m F := by
  have e : (132760 : PowerSeries ℚ) = C (132760 : ℚ) := (map_ofNat C 132760).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn145664 : derivative ℚ (145664 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 145664
@[simp] lemma cc145664 : constantCoeff (145664 : PowerSeries ℚ) = 145664 := by simpa using map_natCast (constantCoeff (R := ℚ)) 145664
lemma cm145664 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((145664 : PowerSeries ℚ) * F) = 145664 * coeff m F := by
  have e : (145664 : PowerSeries ℚ) = C (145664 : ℚ) := (map_ofNat C 145664).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn158034 : derivative ℚ (158034 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 158034
@[simp] lemma cc158034 : constantCoeff (158034 : PowerSeries ℚ) = 158034 := by simpa using map_natCast (constantCoeff (R := ℚ)) 158034
lemma cm158034 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((158034 : PowerSeries ℚ) * F) = 158034 * coeff m F := by
  have e : (158034 : PowerSeries ℚ) = C (158034 : ℚ) := (map_ofNat C 158034).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn165110 : derivative ℚ (165110 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 165110
@[simp] lemma cc165110 : constantCoeff (165110 : PowerSeries ℚ) = 165110 := by simpa using map_natCast (constantCoeff (R := ℚ)) 165110
lemma cm165110 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((165110 : PowerSeries ℚ) * F) = 165110 * coeff m F := by
  have e : (165110 : PowerSeries ℚ) = C (165110 : ℚ) := (map_ofNat C 165110).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn176724 : derivative ℚ (176724 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 176724
@[simp] lemma cc176724 : constantCoeff (176724 : PowerSeries ℚ) = 176724 := by simpa using map_natCast (constantCoeff (R := ℚ)) 176724
lemma cm176724 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((176724 : PowerSeries ℚ) * F) = 176724 * coeff m F := by
  have e : (176724 : PowerSeries ℚ) = C (176724 : ℚ) := (map_ofNat C 176724).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn191770 : derivative ℚ (191770 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 191770
@[simp] lemma cc191770 : constantCoeff (191770 : PowerSeries ℚ) = 191770 := by simpa using map_natCast (constantCoeff (R := ℚ)) 191770
lemma cm191770 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((191770 : PowerSeries ℚ) * F) = 191770 * coeff m F := by
  have e : (191770 : PowerSeries ℚ) = C (191770 : ℚ) := (map_ofNat C 191770).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn192236 : derivative ℚ (192236 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 192236
@[simp] lemma cc192236 : constantCoeff (192236 : PowerSeries ℚ) = 192236 := by simpa using map_natCast (constantCoeff (R := ℚ)) 192236
lemma cm192236 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((192236 : PowerSeries ℚ) * F) = 192236 * coeff m F := by
  have e : (192236 : PowerSeries ℚ) = C (192236 : ℚ) := (map_ofNat C 192236).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn209478 : derivative ℚ (209478 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 209478
@[simp] lemma cc209478 : constantCoeff (209478 : PowerSeries ℚ) = 209478 := by simpa using map_natCast (constantCoeff (R := ℚ)) 209478
lemma cm209478 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((209478 : PowerSeries ℚ) * F) = 209478 * coeff m F := by
  have e : (209478 : PowerSeries ℚ) = C (209478 : ℚ) := (map_ofNat C 209478).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn243375 : derivative ℚ (243375 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 243375
@[simp] lemma cc243375 : constantCoeff (243375 : PowerSeries ℚ) = 243375 := by simpa using map_natCast (constantCoeff (R := ℚ)) 243375
lemma cm243375 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((243375 : PowerSeries ℚ) * F) = 243375 * coeff m F := by
  have e : (243375 : PowerSeries ℚ) = C (243375 : ℚ) := (map_ofNat C 243375).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn263802 : derivative ℚ (263802 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 263802
@[simp] lemma cc263802 : constantCoeff (263802 : PowerSeries ℚ) = 263802 := by simpa using map_natCast (constantCoeff (R := ℚ)) 263802
lemma cm263802 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((263802 : PowerSeries ℚ) * F) = 263802 * coeff m F := by
  have e : (263802 : PowerSeries ℚ) = C (263802 : ℚ) := (map_ofNat C 263802).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn277810 : derivative ℚ (277810 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 277810
@[simp] lemma cc277810 : constantCoeff (277810 : PowerSeries ℚ) = 277810 := by simpa using map_natCast (constantCoeff (R := ℚ)) 277810
lemma cm277810 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((277810 : PowerSeries ℚ) * F) = 277810 * coeff m F := by
  have e : (277810 : PowerSeries ℚ) = C (277810 : ℚ) := (map_ofNat C 277810).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn289782 : derivative ℚ (289782 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 289782
@[simp] lemma cc289782 : constantCoeff (289782 : PowerSeries ℚ) = 289782 := by simpa using map_natCast (constantCoeff (R := ℚ)) 289782
lemma cm289782 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((289782 : PowerSeries ℚ) * F) = 289782 * coeff m F := by
  have e : (289782 : PowerSeries ℚ) = C (289782 : ℚ) := (map_ofNat C 289782).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn314320 : derivative ℚ (314320 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 314320
@[simp] lemma cc314320 : constantCoeff (314320 : PowerSeries ℚ) = 314320 := by simpa using map_natCast (constantCoeff (R := ℚ)) 314320
lemma cm314320 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((314320 : PowerSeries ℚ) * F) = 314320 * coeff m F := by
  have e : (314320 : PowerSeries ℚ) = C (314320 : ℚ) := (map_ofNat C 314320).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn315000 : derivative ℚ (315000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 315000
@[simp] lemma cc315000 : constantCoeff (315000 : PowerSeries ℚ) = 315000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 315000
lemma cm315000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((315000 : PowerSeries ℚ) * F) = 315000 * coeff m F := by
  have e : (315000 : PowerSeries ℚ) = C (315000 : ℚ) := (map_ofNat C 315000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn329876 : derivative ℚ (329876 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 329876
@[simp] lemma cc329876 : constantCoeff (329876 : PowerSeries ℚ) = 329876 := by simpa using map_natCast (constantCoeff (R := ℚ)) 329876
lemma cm329876 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((329876 : PowerSeries ℚ) * F) = 329876 * coeff m F := by
  have e : (329876 : PowerSeries ℚ) = C (329876 : ℚ) := (map_ofNat C 329876).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn359888 : derivative ℚ (359888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 359888
@[simp] lemma cc359888 : constantCoeff (359888 : PowerSeries ℚ) = 359888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 359888
lemma cm359888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((359888 : PowerSeries ℚ) * F) = 359888 * coeff m F := by
  have e : (359888 : PowerSeries ℚ) = C (359888 : ℚ) := (map_ofNat C 359888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn362530 : derivative ℚ (362530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 362530
@[simp] lemma cc362530 : constantCoeff (362530 : PowerSeries ℚ) = 362530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 362530
lemma cm362530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((362530 : PowerSeries ℚ) * F) = 362530 * coeff m F := by
  have e : (362530 : PowerSeries ℚ) = C (362530 : ℚ) := (map_ofNat C 362530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn375476 : derivative ℚ (375476 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 375476
@[simp] lemma cc375476 : constantCoeff (375476 : PowerSeries ℚ) = 375476 := by simpa using map_natCast (constantCoeff (R := ℚ)) 375476
lemma cm375476 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((375476 : PowerSeries ℚ) * F) = 375476 * coeff m F := by
  have e : (375476 : PowerSeries ℚ) = C (375476 : ℚ) := (map_ofNat C 375476).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn381240 : derivative ℚ (381240 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 381240
@[simp] lemma cc381240 : constantCoeff (381240 : PowerSeries ℚ) = 381240 := by simpa using map_natCast (constantCoeff (R := ℚ)) 381240
lemma cm381240 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((381240 : PowerSeries ℚ) * F) = 381240 * coeff m F := by
  have e : (381240 : PowerSeries ℚ) = C (381240 : ℚ) := (map_ofNat C 381240).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn400608 : derivative ℚ (400608 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 400608
@[simp] lemma cc400608 : constantCoeff (400608 : PowerSeries ℚ) = 400608 := by simpa using map_natCast (constantCoeff (R := ℚ)) 400608
lemma cm400608 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((400608 : PowerSeries ℚ) * F) = 400608 * coeff m F := by
  have e : (400608 : PowerSeries ℚ) = C (400608 : ℚ) := (map_ofNat C 400608).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn410688 : derivative ℚ (410688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 410688
@[simp] lemma cc410688 : constantCoeff (410688 : PowerSeries ℚ) = 410688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 410688
lemma cm410688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((410688 : PowerSeries ℚ) * F) = 410688 * coeff m F := by
  have e : (410688 : PowerSeries ℚ) = C (410688 : ℚ) := (map_ofNat C 410688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn431566 : derivative ℚ (431566 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 431566
@[simp] lemma cc431566 : constantCoeff (431566 : PowerSeries ℚ) = 431566 := by simpa using map_natCast (constantCoeff (R := ℚ)) 431566
lemma cm431566 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((431566 : PowerSeries ℚ) * F) = 431566 * coeff m F := by
  have e : (431566 : PowerSeries ℚ) = C (431566 : ℚ) := (map_ofNat C 431566).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn443836 : derivative ℚ (443836 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 443836
@[simp] lemma cc443836 : constantCoeff (443836 : PowerSeries ℚ) = 443836 := by simpa using map_natCast (constantCoeff (R := ℚ)) 443836
lemma cm443836 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((443836 : PowerSeries ℚ) * F) = 443836 * coeff m F := by
  have e : (443836 : PowerSeries ℚ) = C (443836 : ℚ) := (map_ofNat C 443836).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn454350 : derivative ℚ (454350 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 454350
@[simp] lemma cc454350 : constantCoeff (454350 : PowerSeries ℚ) = 454350 := by simpa using map_natCast (constantCoeff (R := ℚ)) 454350
lemma cm454350 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((454350 : PowerSeries ℚ) * F) = 454350 * coeff m F := by
  have e : (454350 : PowerSeries ℚ) = C (454350 : ℚ) := (map_ofNat C 454350).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn474190 : derivative ℚ (474190 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 474190
@[simp] lemma cc474190 : constantCoeff (474190 : PowerSeries ℚ) = 474190 := by simpa using map_natCast (constantCoeff (R := ℚ)) 474190
lemma cm474190 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((474190 : PowerSeries ℚ) * F) = 474190 * coeff m F := by
  have e : (474190 : PowerSeries ℚ) = C (474190 : ℚ) := (map_ofNat C 474190).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn474890 : derivative ℚ (474890 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 474890
@[simp] lemma cc474890 : constantCoeff (474890 : PowerSeries ℚ) = 474890 := by simpa using map_natCast (constantCoeff (R := ℚ)) 474890
lemma cm474890 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((474890 : PowerSeries ℚ) * F) = 474890 * coeff m F := by
  have e : (474890 : PowerSeries ℚ) = C (474890 : ℚ) := (map_ofNat C 474890).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn511724 : derivative ℚ (511724 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 511724
@[simp] lemma cc511724 : constantCoeff (511724 : PowerSeries ℚ) = 511724 := by simpa using map_natCast (constantCoeff (R := ℚ)) 511724
lemma cm511724 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((511724 : PowerSeries ℚ) * F) = 511724 * coeff m F := by
  have e : (511724 : PowerSeries ℚ) = C (511724 : ℚ) := (map_ofNat C 511724).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn521244 : derivative ℚ (521244 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 521244
@[simp] lemma cc521244 : constantCoeff (521244 : PowerSeries ℚ) = 521244 := by simpa using map_natCast (constantCoeff (R := ℚ)) 521244
lemma cm521244 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((521244 : PowerSeries ℚ) * F) = 521244 * coeff m F := by
  have e : (521244 : PowerSeries ℚ) = C (521244 : ℚ) := (map_ofNat C 521244).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn580456 : derivative ℚ (580456 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 580456
@[simp] lemma cc580456 : constantCoeff (580456 : PowerSeries ℚ) = 580456 := by simpa using map_natCast (constantCoeff (R := ℚ)) 580456
lemma cm580456 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((580456 : PowerSeries ℚ) * F) = 580456 * coeff m F := by
  have e : (580456 : PowerSeries ℚ) = C (580456 : ℚ) := (map_ofNat C 580456).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn583702 : derivative ℚ (583702 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 583702
@[simp] lemma cc583702 : constantCoeff (583702 : PowerSeries ℚ) = 583702 := by simpa using map_natCast (constantCoeff (R := ℚ)) 583702
lemma cm583702 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((583702 : PowerSeries ℚ) * F) = 583702 * coeff m F := by
  have e : (583702 : PowerSeries ℚ) = C (583702 : ℚ) := (map_ofNat C 583702).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn645340 : derivative ℚ (645340 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 645340
@[simp] lemma cc645340 : constantCoeff (645340 : PowerSeries ℚ) = 645340 := by simpa using map_natCast (constantCoeff (R := ℚ)) 645340
lemma cm645340 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((645340 : PowerSeries ℚ) * F) = 645340 * coeff m F := by
  have e : (645340 : PowerSeries ℚ) = C (645340 : ℚ) := (map_ofNat C 645340).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn686530 : derivative ℚ (686530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 686530
@[simp] lemma cc686530 : constantCoeff (686530 : PowerSeries ℚ) = 686530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 686530
lemma cm686530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((686530 : PowerSeries ℚ) * F) = 686530 * coeff m F := by
  have e : (686530 : PowerSeries ℚ) = C (686530 : ℚ) := (map_ofNat C 686530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn701232 : derivative ℚ (701232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 701232
@[simp] lemma cc701232 : constantCoeff (701232 : PowerSeries ℚ) = 701232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 701232
lemma cm701232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((701232 : PowerSeries ℚ) * F) = 701232 * coeff m F := by
  have e : (701232 : PowerSeries ℚ) = C (701232 : ℚ) := (map_ofNat C 701232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn712666 : derivative ℚ (712666 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 712666
@[simp] lemma cc712666 : constantCoeff (712666 : PowerSeries ℚ) = 712666 := by simpa using map_natCast (constantCoeff (R := ℚ)) 712666
lemma cm712666 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((712666 : PowerSeries ℚ) * F) = 712666 * coeff m F := by
  have e : (712666 : PowerSeries ℚ) = C (712666 : ℚ) := (map_ofNat C 712666).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn715198 : derivative ℚ (715198 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 715198
@[simp] lemma cc715198 : constantCoeff (715198 : PowerSeries ℚ) = 715198 := by simpa using map_natCast (constantCoeff (R := ℚ)) 715198
lemma cm715198 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((715198 : PowerSeries ℚ) * F) = 715198 * coeff m F := by
  have e : (715198 : PowerSeries ℚ) = C (715198 : ℚ) := (map_ofNat C 715198).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn734940 : derivative ℚ (734940 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 734940
@[simp] lemma cc734940 : constantCoeff (734940 : PowerSeries ℚ) = 734940 := by simpa using map_natCast (constantCoeff (R := ℚ)) 734940
lemma cm734940 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((734940 : PowerSeries ℚ) * F) = 734940 * coeff m F := by
  have e : (734940 : PowerSeries ℚ) = C (734940 : ℚ) := (map_ofNat C 734940).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn877320 : derivative ℚ (877320 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 877320
@[simp] lemma cc877320 : constantCoeff (877320 : PowerSeries ℚ) = 877320 := by simpa using map_natCast (constantCoeff (R := ℚ)) 877320
lemma cm877320 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((877320 : PowerSeries ℚ) * F) = 877320 * coeff m F := by
  have e : (877320 : PowerSeries ℚ) = C (877320 : ℚ) := (map_ofNat C 877320).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn930376 : derivative ℚ (930376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 930376
@[simp] lemma cc930376 : constantCoeff (930376 : PowerSeries ℚ) = 930376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 930376
lemma cm930376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((930376 : PowerSeries ℚ) * F) = 930376 * coeff m F := by
  have e : (930376 : PowerSeries ℚ) = C (930376 : ℚ) := (map_ofNat C 930376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1100704 : derivative ℚ (1100704 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1100704
@[simp] lemma cc1100704 : constantCoeff (1100704 : PowerSeries ℚ) = 1100704 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1100704
lemma cm1100704 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1100704 : PowerSeries ℚ) * F) = 1100704 * coeff m F := by
  have e : (1100704 : PowerSeries ℚ) = C (1100704 : ℚ) := (map_ofNat C 1100704).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1134616 : derivative ℚ (1134616 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1134616
@[simp] lemma cc1134616 : constantCoeff (1134616 : PowerSeries ℚ) = 1134616 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1134616
lemma cm1134616 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1134616 : PowerSeries ℚ) * F) = 1134616 * coeff m F := by
  have e : (1134616 : PowerSeries ℚ) = C (1134616 : ℚ) := (map_ofNat C 1134616).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1214824 : derivative ℚ (1214824 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1214824
@[simp] lemma cc1214824 : constantCoeff (1214824 : PowerSeries ℚ) = 1214824 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1214824
lemma cm1214824 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1214824 : PowerSeries ℚ) * F) = 1214824 * coeff m F := by
  have e : (1214824 : PowerSeries ℚ) = C (1214824 : ℚ) := (map_ofNat C 1214824).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3144224 : derivative ℚ (3144224 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3144224
@[simp] lemma cc3144224 : constantCoeff (3144224 : PowerSeries ℚ) = 3144224 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3144224
lemma cm3144224 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3144224 : PowerSeries ℚ) * F) = 3144224 * coeff m F := by
  have e : (3144224 : PowerSeries ℚ) = C (3144224 : ℚ) := (map_ofNat C 3144224).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5772048 : derivative ℚ (5772048 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5772048
@[simp] lemma cc5772048 : constantCoeff (5772048 : PowerSeries ℚ) = 5772048 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5772048
lemma cm5772048 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5772048 : PowerSeries ℚ) * F) = 5772048 * coeff m F := by
  have e : (5772048 : PowerSeries ℚ) = C (5772048 : ℚ) := (map_ofNat C 5772048).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10787815 : derivative ℚ (10787815 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10787815
@[simp] lemma cc10787815 : constantCoeff (10787815 : PowerSeries ℚ) = 10787815 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10787815
lemma cm10787815 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10787815 : PowerSeries ℚ) * F) = 10787815 * coeff m F := by
  have e : (10787815 : PowerSeries ℚ) = C (10787815 : ℚ) := (map_ofNat C 10787815).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30106392 : derivative ℚ (30106392 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30106392
@[simp] lemma cc30106392 : constantCoeff (30106392 : PowerSeries ℚ) = 30106392 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30106392
lemma cm30106392 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30106392 : PowerSeries ℚ) * F) = 30106392 * coeff m F := by
  have e : (30106392 : PowerSeries ℚ) = C (30106392 : ℚ) := (map_ofNat C 30106392).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34884128 : derivative ℚ (34884128 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34884128
@[simp] lemma cc34884128 : constantCoeff (34884128 : PowerSeries ℚ) = 34884128 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34884128
lemma cm34884128 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34884128 : PowerSeries ℚ) * F) = 34884128 * coeff m F := by
  have e : (34884128 : PowerSeries ℚ) = C (34884128 : ℚ) := (map_ofNat C 34884128).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn49463848 : derivative ℚ (49463848 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 49463848
@[simp] lemma cc49463848 : constantCoeff (49463848 : PowerSeries ℚ) = 49463848 := by simpa using map_natCast (constantCoeff (R := ℚ)) 49463848
lemma cm49463848 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((49463848 : PowerSeries ℚ) * F) = 49463848 * coeff m F := by
  have e : (49463848 : PowerSeries ℚ) = C (49463848 : ℚ) := (map_ofNat C 49463848).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn70558202 : derivative ℚ (70558202 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 70558202
@[simp] lemma cc70558202 : constantCoeff (70558202 : PowerSeries ℚ) = 70558202 := by simpa using map_natCast (constantCoeff (R := ℚ)) 70558202
lemma cm70558202 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((70558202 : PowerSeries ℚ) * F) = 70558202 * coeff m F := by
  have e : (70558202 : PowerSeries ℚ) = C (70558202 : ℚ) := (map_ofNat C 70558202).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn121239960 : derivative ℚ (121239960 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 121239960
@[simp] lemma cc121239960 : constantCoeff (121239960 : PowerSeries ℚ) = 121239960 := by simpa using map_natCast (constantCoeff (R := ℚ)) 121239960
lemma cm121239960 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((121239960 : PowerSeries ℚ) * F) = 121239960 * coeff m F := by
  have e : (121239960 : PowerSeries ℚ) = C (121239960 : ℚ) := (map_ofNat C 121239960).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn140531614 : derivative ℚ (140531614 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 140531614
@[simp] lemma cc140531614 : constantCoeff (140531614 : PowerSeries ℚ) = 140531614 := by simpa using map_natCast (constantCoeff (R := ℚ)) 140531614
lemma cm140531614 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((140531614 : PowerSeries ℚ) * F) = 140531614 * coeff m F := by
  have e : (140531614 : PowerSeries ℚ) = C (140531614 : ℚ) := (map_ofNat C 140531614).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn240038306 : derivative ℚ (240038306 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 240038306
@[simp] lemma cc240038306 : constantCoeff (240038306 : PowerSeries ℚ) = 240038306 := by simpa using map_natCast (constantCoeff (R := ℚ)) 240038306
lemma cm240038306 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((240038306 : PowerSeries ℚ) * F) = 240038306 * coeff m F := by
  have e : (240038306 : PowerSeries ℚ) = C (240038306 : ℚ) := (map_ofNat C 240038306).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn282339612 : derivative ℚ (282339612 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 282339612
@[simp] lemma cc282339612 : constantCoeff (282339612 : PowerSeries ℚ) = 282339612 := by simpa using map_natCast (constantCoeff (R := ℚ)) 282339612
lemma cm282339612 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((282339612 : PowerSeries ℚ) * F) = 282339612 * coeff m F := by
  have e : (282339612 : PowerSeries ℚ) = C (282339612 : ℚ) := (map_ofNat C 282339612).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn325232535 : derivative ℚ (325232535 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 325232535
@[simp] lemma cc325232535 : constantCoeff (325232535 : PowerSeries ℚ) = 325232535 := by simpa using map_natCast (constantCoeff (R := ℚ)) 325232535
lemma cm325232535 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((325232535 : PowerSeries ℚ) * F) = 325232535 * coeff m F := by
  have e : (325232535 : PowerSeries ℚ) = C (325232535 : ℚ) := (map_ofNat C 325232535).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn352187138 : derivative ℚ (352187138 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 352187138
@[simp] lemma cc352187138 : constantCoeff (352187138 : PowerSeries ℚ) = 352187138 := by simpa using map_natCast (constantCoeff (R := ℚ)) 352187138
lemma cm352187138 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((352187138 : PowerSeries ℚ) * F) = 352187138 * coeff m F := by
  have e : (352187138 : PowerSeries ℚ) = C (352187138 : ℚ) := (map_ofNat C 352187138).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn365837642 : derivative ℚ (365837642 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 365837642
@[simp] lemma cc365837642 : constantCoeff (365837642 : PowerSeries ℚ) = 365837642 := by simpa using map_natCast (constantCoeff (R := ℚ)) 365837642
lemma cm365837642 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((365837642 : PowerSeries ℚ) * F) = 365837642 * coeff m F := by
  have e : (365837642 : PowerSeries ℚ) = C (365837642 : ℚ) := (map_ofNat C 365837642).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn437048082 : derivative ℚ (437048082 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 437048082
@[simp] lemma cc437048082 : constantCoeff (437048082 : PowerSeries ℚ) = 437048082 := by simpa using map_natCast (constantCoeff (R := ℚ)) 437048082
lemma cm437048082 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((437048082 : PowerSeries ℚ) * F) = 437048082 * coeff m F := by
  have e : (437048082 : PowerSeries ℚ) = C (437048082 : ℚ) := (map_ofNat C 437048082).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn445020612 : derivative ℚ (445020612 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 445020612
@[simp] lemma cc445020612 : constantCoeff (445020612 : PowerSeries ℚ) = 445020612 := by simpa using map_natCast (constantCoeff (R := ℚ)) 445020612
lemma cm445020612 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((445020612 : PowerSeries ℚ) * F) = 445020612 * coeff m F := by
  have e : (445020612 : PowerSeries ℚ) = C (445020612 : ℚ) := (map_ofNat C 445020612).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn513872169 : derivative ℚ (513872169 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 513872169
@[simp] lemma cc513872169 : constantCoeff (513872169 : PowerSeries ℚ) = 513872169 := by simpa using map_natCast (constantCoeff (R := ℚ)) 513872169
lemma cm513872169 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((513872169 : PowerSeries ℚ) * F) = 513872169 * coeff m F := by
  have e : (513872169 : PowerSeries ℚ) = C (513872169 : ℚ) := (map_ofNat C 513872169).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn840396530 : derivative ℚ (840396530 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 840396530
@[simp] lemma cc840396530 : constantCoeff (840396530 : PowerSeries ℚ) = 840396530 := by simpa using map_natCast (constantCoeff (R := ℚ)) 840396530
lemma cm840396530 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((840396530 : PowerSeries ℚ) * F) = 840396530 * coeff m F := by
  have e : (840396530 : PowerSeries ℚ) = C (840396530 : ℚ) := (map_ofNat C 840396530).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn887518766 : derivative ℚ (887518766 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 887518766
@[simp] lemma cc887518766 : constantCoeff (887518766 : PowerSeries ℚ) = 887518766 := by simpa using map_natCast (constantCoeff (R := ℚ)) 887518766
lemma cm887518766 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((887518766 : PowerSeries ℚ) * F) = 887518766 * coeff m F := by
  have e : (887518766 : PowerSeries ℚ) = C (887518766 : ℚ) := (map_ofNat C 887518766).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1263534490 : derivative ℚ (1263534490 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1263534490
@[simp] lemma cc1263534490 : constantCoeff (1263534490 : PowerSeries ℚ) = 1263534490 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1263534490
lemma cm1263534490 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1263534490 : PowerSeries ℚ) * F) = 1263534490 * coeff m F := by
  have e : (1263534490 : PowerSeries ℚ) = C (1263534490 : ℚ) := (map_ofNat C 1263534490).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1419233670 : derivative ℚ (1419233670 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1419233670
@[simp] lemma cc1419233670 : constantCoeff (1419233670 : PowerSeries ℚ) = 1419233670 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1419233670
lemma cm1419233670 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1419233670 : PowerSeries ℚ) * F) = 1419233670 * coeff m F := by
  have e : (1419233670 : PowerSeries ℚ) = C (1419233670 : ℚ) := (map_ofNat C 1419233670).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1670826348 : derivative ℚ (1670826348 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1670826348
@[simp] lemma cc1670826348 : constantCoeff (1670826348 : PowerSeries ℚ) = 1670826348 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1670826348
lemma cm1670826348 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1670826348 : PowerSeries ℚ) * F) = 1670826348 * coeff m F := by
  have e : (1670826348 : PowerSeries ℚ) = C (1670826348 : ℚ) := (map_ofNat C 1670826348).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1852289602 : derivative ℚ (1852289602 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1852289602
@[simp] lemma cc1852289602 : constantCoeff (1852289602 : PowerSeries ℚ) = 1852289602 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1852289602
lemma cm1852289602 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1852289602 : PowerSeries ℚ) * F) = 1852289602 * coeff m F := by
  have e : (1852289602 : PowerSeries ℚ) = C (1852289602 : ℚ) := (map_ofNat C 1852289602).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1971577297 : derivative ℚ (1971577297 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1971577297
@[simp] lemma cc1971577297 : constantCoeff (1971577297 : PowerSeries ℚ) = 1971577297 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1971577297
lemma cm1971577297 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1971577297 : PowerSeries ℚ) * F) = 1971577297 * coeff m F := by
  have e : (1971577297 : PowerSeries ℚ) = C (1971577297 : ℚ) := (map_ofNat C 1971577297).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2119760130 : derivative ℚ (2119760130 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2119760130
@[simp] lemma cc2119760130 : constantCoeff (2119760130 : PowerSeries ℚ) = 2119760130 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2119760130
lemma cm2119760130 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2119760130 : PowerSeries ℚ) * F) = 2119760130 * coeff m F := by
  have e : (2119760130 : PowerSeries ℚ) = C (2119760130 : ℚ) := (map_ofNat C 2119760130).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2148540684 : derivative ℚ (2148540684 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2148540684
@[simp] lemma cc2148540684 : constantCoeff (2148540684 : PowerSeries ℚ) = 2148540684 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2148540684
lemma cm2148540684 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2148540684 : PowerSeries ℚ) * F) = 2148540684 * coeff m F := by
  have e : (2148540684 : PowerSeries ℚ) = C (2148540684 : ℚ) := (map_ofNat C 2148540684).symm
  rw [e, coeff_C_mul]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma ode_G (G : PowerSeries ℚ) (hP : ((-2) * G ^ 1 + (9) * X ^ 1 * G ^ 1 + (-10) * X ^ 2 * G ^ 1 + (1) * X ^ 2 * G ^ 2 + (2) * X ^ 3 + (6) * X ^ 3 * G ^ 1 + (-4) * X ^ 3 * G ^ 2 + (-1) * X ^ 4 + (-18) * X ^ 4 * G ^ 1 + (2) * X ^ 4 * G ^ 2 + (2) * X ^ 5 + (11) * X ^ 5 * G ^ 1 + (-8) * X ^ 6 * G ^ 1 + (11) * X ^ 6 * G ^ 2 + (6) * X ^ 7 * G ^ 1 + (-4) * X ^ 8 * G ^ 1 + (2) * X ^ 8 * G ^ 2 + (1) * X ^ 9 * G ^ 1 + (-4) * X ^ 9 * G ^ 2 + (1) * X ^ 10 * G ^ 2 : PowerSeries ℚ) = 0) : ((25668) * G ^ 1 + (6306) * X ^ 1 * (derivative ℚ G) + (-104073) * X ^ 1 * G ^ 1 + (-2176) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (-22885) * X ^ 2 * (derivative ℚ G) + (74306) * X ^ 2 * G ^ 1 + (10968) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (24576) * X ^ 3 * (derivative ℚ G) + (12890) * X ^ 3 * G ^ 1 + (-13408) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-5762) * X ^ 4 * (derivative ℚ G) + (100740) * X ^ 4 * G ^ 1 + (4528) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-50314) * X ^ 5 * (derivative ℚ G) + (-82551) * X ^ 5 * G ^ 1 + (-23936) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (30569) * X ^ 6 * (derivative ℚ G) + (-40104) * X ^ 6 * G ^ 1 + (24904) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (-20028) * X ^ 7 * (derivative ℚ G) + (63582) * X ^ 7 * G ^ 1 + (-4352) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (67814) * X ^ 8 * (derivative ℚ G) + (-38066) * X ^ 8 * G ^ 1 + (13232) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (-60530) * X ^ 9 * (derivative ℚ G) + (9571) * X ^ 9 * G ^ 1 + (-11232) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (14099) * X ^ 10 * (derivative ℚ G) + (2264) * X ^ 11 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = ((31530) * X ^ 3 + (-7800) * X ^ 4 + (3090) * X ^ 5 : PowerSeries ℚ) := by
  have d1 : ((-2) * (derivative ℚ G) + (9) * G ^ 1 + (9) * X ^ 1 * (derivative ℚ G) + (-20) * X ^ 1 * G ^ 1 + (2) * X ^ 1 * G ^ 2 + (6) * X ^ 2 + (-10) * X ^ 2 * (derivative ℚ G) + (18) * X ^ 2 * G ^ 1 + (2) * X ^ 2 * G ^ 1 * (derivative ℚ G) + (-12) * X ^ 2 * G ^ 2 + (-4) * X ^ 3 + (6) * X ^ 3 * (derivative ℚ G) + (-72) * X ^ 3 * G ^ 1 + (-8) * X ^ 3 * G ^ 1 * (derivative ℚ G) + (8) * X ^ 3 * G ^ 2 + (10) * X ^ 4 + (-18) * X ^ 4 * (derivative ℚ G) + (55) * X ^ 4 * G ^ 1 + (4) * X ^ 4 * G ^ 1 * (derivative ℚ G) + (11) * X ^ 5 * (derivative ℚ G) + (-48) * X ^ 5 * G ^ 1 + (66) * X ^ 5 * G ^ 2 + (-8) * X ^ 6 * (derivative ℚ G) + (42) * X ^ 6 * G ^ 1 + (22) * X ^ 6 * G ^ 1 * (derivative ℚ G) + (6) * X ^ 7 * (derivative ℚ G) + (-32) * X ^ 7 * G ^ 1 + (16) * X ^ 7 * G ^ 2 + (-4) * X ^ 8 * (derivative ℚ G) + (9) * X ^ 8 * G ^ 1 + (4) * X ^ 8 * G ^ 1 * (derivative ℚ G) + (-36) * X ^ 8 * G ^ 2 + (1) * X ^ 9 * (derivative ℚ G) + (-8) * X ^ 9 * G ^ 1 * (derivative ℚ G) + (10) * X ^ 9 * G ^ 2 + (2) * X ^ 10 * G ^ 1 * (derivative ℚ G) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L1 : ((16) * X ^ 1 * (derivative ℚ G) + (-192) * X ^ 2 * (derivative ℚ G) + (968) * X ^ 3 * (derivative ℚ G) + (-2776) * X ^ 4 * (derivative ℚ G) + (5529) * X ^ 5 * (derivative ℚ G) + (-9466) * X ^ 6 * (derivative ℚ G) + (15203) * X ^ 7 * (derivative ℚ G) + (-21474) * X ^ 8 * (derivative ℚ G) + (26903) * X ^ 9 * (derivative ℚ G) + (-31756) * X ^ 10 * (derivative ℚ G) + (34482) * X ^ 11 * (derivative ℚ G) + (-34156) * X ^ 12 * (derivative ℚ G) + (31765) * X ^ 13 * (derivative ℚ G) + (-27054) * X ^ 14 * (derivative ℚ G) + (21213) * X ^ 15 * (derivative ℚ G) + (-15470) * X ^ 16 * (derivative ℚ G) + (10125) * X ^ 17 * (derivative ℚ G) + (-6052) * X ^ 18 * (derivative ℚ G) + (3202) * X ^ 19 * (derivative ℚ G) + (-1476) * X ^ 20 * (derivative ℚ G) + (591) * X ^ 21 * (derivative ℚ G) + (-194) * X ^ 22 * (derivative ℚ G) + (51) * X ^ 23 * (derivative ℚ G) + (-10) * X ^ 24 * (derivative ℚ G) + (1) * X ^ 25 * (derivative ℚ G) : PowerSeries ℚ) = ((-32) * G ^ 1 + (376) * X ^ 1 * G ^ 1 + (-1812) * X ^ 2 * G ^ 1 + (80) * X ^ 3 + (4850) * X ^ 3 * G ^ 1 + (-568) * X ^ 4 + (-9089) * X ^ 4 * G ^ 1 + (1708) * X ^ 5 + (15702) * X ^ 5 * G ^ 1 + (-3258) * X ^ 6 + (-26339) * X ^ 6 * G ^ 1 + (4860) * X ^ 7 + (37686) * X ^ 7 * G ^ 1 + (-5860) * X ^ 8 + (-47655) * X ^ 8 * G ^ 1 + (5996) * X ^ 9 + (57916) * X ^ 9 * G ^ 1 + (-5638) * X ^ 10 + (-64534) * X ^ 10 * G ^ 1 + (4292) * X ^ 11 + (65018) * X ^ 11 * G ^ 1 + (-2446) * X ^ 12 + (-61245) * X ^ 12 * G ^ 1 + (980) * X ^ 13 + (52810) * X ^ 13 * G ^ 1 + (122) * X ^ 14 + (-41693) * X ^ 14 * G ^ 1 + (-460) * X ^ 15 + (30290) * X ^ 15 * G ^ 1 + (410) * X ^ 16 + (-19645) * X ^ 16 * G ^ 1 + (-256) * X ^ 17 + (11308) * X ^ 17 * G ^ 1 + (100) * X ^ 18 + (-5710) * X ^ 18 * G ^ 1 + (-32) * X ^ 19 + (2446) * X ^ 19 * G ^ 1 + (6) * X ^ 20 + (-887) * X ^ 20 * G ^ 1 + (262) * X ^ 21 * G ^ 1 + (-59) * X ^ 22 * G ^ 1 + (10) * X ^ 23 * G ^ 1 + (-1) * X ^ 24 * G ^ 1 : PowerSeries ℚ) := by
    linear_combination (((-8) * X ^ 1 + (60) * X ^ 2 + (-174) * X ^ 3 + (8) * X ^ 3 * G ^ 1 + (281) * X ^ 4 + (-56) * X ^ 4 * G ^ 1 + (-378) * X ^ 5 + (138) * X ^ 5 * G ^ 1 + (505) * X ^ 6 + (-172) * X ^ 6 * G ^ 1 + (-548) * X ^ 7 + (234) * X ^ 7 * G ^ 1 + (514) * X ^ 8 + (-364) * X ^ 8 * G ^ 1 + (-450) * X ^ 9 + (348) * X ^ 9 * G ^ 1 + (329) * X ^ 10 + (-316) * X ^ 10 * G ^ 1 + (-220) * X ^ 11 + (314) * X ^ 11 * G ^ 1 + (122) * X ^ 12 + (-212) * X ^ 12 * G ^ 1 + (-58) * X ^ 13 + (156) * X ^ 13 * G ^ 1 + (21) * X ^ 14 + (-84) * X ^ 14 * G ^ 1 + (-6) * X ^ 15 + (34) * X ^ 15 * G ^ 1 + (1) * X ^ 16 + (-12) * X ^ 16 * G ^ 1 + (2) * X ^ 17 * G ^ 1 : PowerSeries ℚ)) * d1 + (((-16) * X ^ 0 + (80) * X ^ 1 + (-116) * X ^ 2 + (-16) * X ^ 2 * G ^ 1 + (-16) * X ^ 3 * (derivative ℚ G) + (144) * X ^ 3 * G ^ 1 + (252) * X ^ 4 + (112) * X ^ 4 * (derivative ℚ G) + (-404) * X ^ 4 * G ^ 1 + (-620) * X ^ 5 + (-276) * X ^ 5 * (derivative ℚ G) + (544) * X ^ 5 * G ^ 1 + (984) * X ^ 6 + (344) * X ^ 6 * (derivative ℚ G) + (-1004) * X ^ 6 * G ^ 1 + (-1232) * X ^ 7 + (-468) * X ^ 7 * (derivative ℚ G) + (1920) * X ^ 7 * G ^ 1 + (1372) * X ^ 8 + (728) * X ^ 8 * (derivative ℚ G) + (-2008) * X ^ 8 * G ^ 1 + (-1316) * X ^ 9 + (-696) * X ^ 9 * (derivative ℚ G) + (2048) * X ^ 9 * G ^ 1 + (1048) * X ^ 10 + (632) * X ^ 10 * (derivative ℚ G) + (-2300) * X ^ 10 * G ^ 1 + (-672) * X ^ 11 + (-628) * X ^ 11 * (derivative ℚ G) + (1760) * X ^ 11 * G ^ 1 + (364) * X ^ 12 + (424) * X ^ 12 * (derivative ℚ G) + (-1336) * X ^ 12 * G ^ 1 + (-140) * X ^ 13 + (-312) * X ^ 13 * (derivative ℚ G) + (768) * X ^ 13 * G ^ 1 + (44) * X ^ 14 + (168) * X ^ 14 * (derivative ℚ G) + (-316) * X ^ 14 * G ^ 1 + (-8) * X ^ 15 + (-68) * X ^ 15 * (derivative ℚ G) + (112) * X ^ 15 * G ^ 1 + (24) * X ^ 16 * (derivative ℚ G) + (-20) * X ^ 16 * G ^ 1 + (-4) * X ^ 17 * (derivative ℚ G) : PowerSeries ℚ)) * hP
  have e2 : ((48) * (derivative ℚ G) + (-376) * G ^ 1 + (16) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (-760) * X ^ 1 * (derivative ℚ G) + (3624) * X ^ 1 * G ^ 1 + (-240) * X ^ 2 + (-192) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (4716) * X ^ 2 * (derivative ℚ G) + (-14550) * X ^ 2 * G ^ 1 + (2272) * X ^ 3 + (968) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (-15954) * X ^ 3 * (derivative ℚ G) + (36356) * X ^ 3 * G ^ 1 + (-8540) * X ^ 4 + (-2776) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (36734) * X ^ 4 * (derivative ℚ G) + (-78510) * X ^ 4 * G ^ 1 + (19548) * X ^ 5 + (5529) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-72498) * X ^ 5 * (derivative ℚ G) + (158034) * X ^ 5 * G ^ 1 + (-34020) * X ^ 6 + (-9466) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (132760) * X ^ 6 * (derivative ℚ G) + (-263802) * X ^ 6 * G ^ 1 + (46880) * X ^ 7 + (15203) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (-209478) * X ^ 7 * (derivative ℚ G) + (381240) * X ^ 7 * G ^ 1 + (-53964) * X ^ 8 + (-21474) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (289782) * X ^ 8 * (derivative ℚ G) + (-521244) * X ^ 8 * G ^ 1 + (56380) * X ^ 9 + (26903) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (-375476) * X ^ 9 * (derivative ℚ G) + (645340) * X ^ 9 * G ^ 1 + (-47212) * X ^ 10 + (-31756) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (443836) * X ^ 10 * (derivative ℚ G) + (-715198) * X ^ 10 * G ^ 1 + (29352) * X ^ 11 + (34482) * X ^ 11 * (derivative ℚ (derivative ℚ G)) + (-474890) * X ^ 11 * (derivative ℚ G) + (734940) * X ^ 11 * G ^ 1 + (-12740) * X ^ 12 + (-34156) * X ^ 12 * (derivative ℚ (derivative ℚ G)) + (474190) * X ^ 12 * (derivative ℚ G) + (-686530) * X ^ 12 * G ^ 1 + (-1708) * X ^ 13 + (31765) * X ^ 13 * (derivative ℚ (derivative ℚ G)) + (-431566) * X ^ 13 * (derivative ℚ G) + (583702) * X ^ 13 * G ^ 1 + (6900) * X ^ 14 + (-27054) * X ^ 14 * (derivative ℚ (derivative ℚ G)) + (359888) * X ^ 14 * (derivative ℚ G) + (-454350) * X ^ 14 * G ^ 1 + (-6560) * X ^ 15 + (21213) * X ^ 15 * (derivative ℚ (derivative ℚ G)) + (-277810) * X ^ 15 * (derivative ℚ G) + (314320) * X ^ 15 * G ^ 1 + (4352) * X ^ 16 + (-15470) * X ^ 16 * (derivative ℚ (derivative ℚ G)) + (191770) * X ^ 16 * (derivative ℚ G) + (-192236) * X ^ 16 * G ^ 1 + (-1800) * X ^ 17 + (10125) * X ^ 17 * (derivative ℚ (derivative ℚ G)) + (-120244) * X ^ 17 * (derivative ℚ G) + (102780) * X ^ 17 * G ^ 1 + (608) * X ^ 18 + (-6052) * X ^ 18 * (derivative ℚ (derivative ℚ G)) + (66548) * X ^ 18 * (derivative ℚ G) + (-46474) * X ^ 18 * G ^ 1 + (-120) * X ^ 19 + (3202) * X ^ 19 * (derivative ℚ (derivative ℚ G)) + (-31966) * X ^ 19 * (derivative ℚ G) + (17740) * X ^ 19 * G ^ 1 + (-1476) * X ^ 20 * (derivative ℚ (derivative ℚ G)) + (13298) * X ^ 20 * (derivative ℚ G) + (-5502) * X ^ 20 * G ^ 1 + (591) * X ^ 21 * (derivative ℚ (derivative ℚ G)) + (-4530) * X ^ 21 * (derivative ℚ G) + (1298) * X ^ 21 * G ^ 1 + (-194) * X ^ 22 * (derivative ℚ (derivative ℚ G)) + (1232) * X ^ 22 * (derivative ℚ G) + (-230) * X ^ 22 * G ^ 1 + (51) * X ^ 23 * (derivative ℚ (derivative ℚ G)) + (-250) * X ^ 23 * (derivative ℚ G) + (24) * X ^ 23 * G ^ 1 + (-10) * X ^ 24 * (derivative ℚ (derivative ℚ G)) + (26) * X ^ 24 * (derivative ℚ G) + (1) * X ^ 25 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) L1
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L2 : ((-2) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (15) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (-37) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (38) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-57) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (125) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (-96) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (87) * X ^ 9 * (derivative ℚ (derivative ℚ G)) + (-149) * X ^ 10 * (derivative ℚ (derivative ℚ G)) + (81) * X ^ 11 * (derivative ℚ (derivative ℚ G)) + (-72) * X ^ 12 * (derivative ℚ (derivative ℚ G)) + (59) * X ^ 13 * (derivative ℚ (derivative ℚ G)) + (-31) * X ^ 14 * (derivative ℚ (derivative ℚ G)) + (18) * X ^ 15 * (derivative ℚ (derivative ℚ G)) + (-7) * X ^ 16 * (derivative ℚ (derivative ℚ G)) + (1) * X ^ 17 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = ((-12) * G ^ 1 + (86) * X ^ 1 * G ^ 1 + (-182) * X ^ 2 * G ^ 1 + (112) * X ^ 3 * G ^ 1 + (-44) * X ^ 4 + (-282) * X ^ 4 * G ^ 1 + (-56) * X ^ 5 + (694) * X ^ 5 * G ^ 1 + (-144) * X ^ 6 + (-144) * X ^ 6 * G ^ 1 + (168) * X ^ 7 + (522) * X ^ 7 * G ^ 1 + (-208) * X ^ 8 + (-886) * X ^ 8 * G ^ 1 + (84) * X ^ 9 + (378) * X ^ 9 * G ^ 1 + (56) * X ^ 10 + (-336) * X ^ 10 * G ^ 1 + (-36) * X ^ 11 + (454) * X ^ 11 * G ^ 1 + (-270) * X ^ 12 * G ^ 1 + (76) * X ^ 13 * G ^ 1 + (-14) * X ^ 14 * G ^ 1 + (2) * X ^ 15 * G ^ 1 : PowerSeries ℚ) := by
    have hm : ((16) * X ^ 0 + (-128) * X ^ 1 + (424) * X ^ 2 + (-824) * X ^ 3 + (1209) * X ^ 4 + (-1574) * X ^ 5 + (1793) * X ^ 6 + (-1770) * X ^ 7 + (1562) * X ^ 8 + (-1182) * X ^ 9 + (769) * X ^ 10 + (-438) * X ^ 11 + (202) * X ^ 12 + (-82) * X ^ 13 + (25) * X ^ 14 + (-6) * X ^ 15 + (1) * X ^ 16 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((16) * X ^ 0 + (-128) * X ^ 1 + (424) * X ^ 2 + (-824) * X ^ 3 + (1209) * X ^ 4 + (-1574) * X ^ 5 + (1793) * X ^ 6 + (-1770) * X ^ 7 + (1562) * X ^ 8 + (-1182) * X ^ 9 + (769) * X ^ 10 + (-438) * X ^ 11 + (202) * X ^ 12 + (-82) * X ^ 13 + (25) * X ^ 14 + (-6) * X ^ 15 + (1) * X ^ 16 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
    apply mul_left_cancel₀ hm
    linear_combination (((-2) * X ^ 1 + (7) * X ^ 2 + (-5) * X ^ 3 + (4) * X ^ 4 + (-9) * X ^ 5 + (4) * X ^ 6 + (-3) * X ^ 7 + (1) * X ^ 8 : PowerSeries ℚ)) * e2 + (((6) * X ^ 0 + (-44) * X ^ 1 + (46) * X ^ 2 + (-52) * X ^ 3 + (148) * X ^ 4 + (-80) * X ^ 5 + (68) * X ^ 6 + (-26) * X ^ 7 : PowerSeries ℚ)) * L1 + ((0 : PowerSeries ℚ)) * hP
  have hm : ((16) * X ^ 0 + (-160) * X ^ 1 + (664) * X ^ 2 + (-1576) * X ^ 3 + (2705) * X ^ 4 + (-4144) * X ^ 5 + (5804) * X ^ 6 + (-7024) * X ^ 7 + (7666) * X ^ 8 + (-7696) * X ^ 9 + (6904) * X ^ 10 + (-5688) * X ^ 11 + (4235) * X ^ 12 + (-2768) * X ^ 13 + (1632) * X ^ 14 + (-816) * X ^ 15 + (354) * X ^ 16 + (-128) * X ^ 17 + (36) * X ^ 18 + (-8) * X ^ 19 + (1) * X ^ 20 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((16) * X ^ 0 + (-160) * X ^ 1 + (664) * X ^ 2 + (-1576) * X ^ 3 + (2705) * X ^ 4 + (-4144) * X ^ 5 + (5804) * X ^ 6 + (-7024) * X ^ 7 + (7666) * X ^ 8 + (-7696) * X ^ 9 + (6904) * X ^ 10 + (-5688) * X ^ 11 + (4235) * X ^ 12 + (-2768) * X ^ 13 + (1632) * X ^ 14 + (-816) * X ^ 15 + (354) * X ^ 16 + (-128) * X ^ 17 + (36) * X ^ 18 + (-8) * X ^ 19 + (1) * X ^ 20 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
  apply mul_left_cancel₀ hm
  linear_combination (((6306) * X ^ 0 + (-10273) * X ^ 1 + (10336) * X ^ 2 + (17249) * X ^ 3 + (-32332) * X ^ 4 + (14099) * X ^ 5 : PowerSeries ℚ)) * L1 + (((17408) * X ^ 0 + (-131264) * X ^ 1 + (400608) * X ^ 2 + (-701232) * X ^ 3 + (930376) * X ^ 4 + (-1134616) * X ^ 5 + (1214824) * X ^ 6 + (-1100704) * X ^ 7 + (877320) * X ^ 8 + (-580456) * X ^ 9 + (315000) * X ^ 10 + (-145664) * X ^ 11 + (49368) * X ^ 12 + (-13496) * X ^ 13 + (2264) * X ^ 14 : PowerSeries ℚ)) * L2 + ((0 : PowerSeries ℚ)) * hP

set_option maxHeartbeats 4000000 in
lemma rec_a (G : PowerSeries ℚ) (hP : ((-2) * G ^ 1 + (9) * X ^ 1 * G ^ 1 + (-10) * X ^ 2 * G ^ 1 + (1) * X ^ 2 * G ^ 2 + (2) * X ^ 3 + (6) * X ^ 3 * G ^ 1 + (-4) * X ^ 3 * G ^ 2 + (-1) * X ^ 4 + (-18) * X ^ 4 * G ^ 1 + (2) * X ^ 4 * G ^ 2 + (2) * X ^ 5 + (11) * X ^ 5 * G ^ 1 + (-8) * X ^ 6 * G ^ 1 + (11) * X ^ 6 * G ^ 2 + (6) * X ^ 7 * G ^ 1 + (-4) * X ^ 8 * G ^ 1 + (2) * X ^ 8 * G ^ 2 + (1) * X ^ 9 * G ^ 1 + (-4) * X ^ 9 * G ^ 2 + (1) * X ^ 10 * G ^ 2 : PowerSeries ℚ) = 0) (k : ℕ) : (-2176*((k + 9 : ℕ) : ℚ)^2 + 8482*((k + 9 : ℕ) : ℚ) + 25668) * coeff (k + 9) G + (10968*((k + 9 : ℕ) : ℚ)^2 - 55789*((k + 9 : ℕ) : ℚ) - 59252) * coeff (k + 8) G + (-13408*((k + 9 : ℕ) : ℚ)^2 + 91616*((k + 9 : ℕ) : ℚ) - 55294) * coeff (k + 7) G + (4528*((k + 9 : ℕ) : ℚ)^2 - 37458*((k + 9 : ℕ) : ℚ) + 84512) * coeff (k + 6) G + (-23936*((k + 9 : ℕ) : ℚ)^2 + 165110*((k + 9 : ℕ) : ℚ) - 176724) * coeff (k + 5) G + (24904*((k + 9 : ℕ) : ℚ)^2 - 243375*((k + 9 : ℕ) : ℚ) + 511724) * coeff (k + 4) G + (-4352*((k + 9 : ℕ) : ℚ)^2 + 36548*((k + 9 : ℕ) : ℚ) - 102720) * coeff (k + 3) G + (13232*((k + 9 : ℕ) : ℚ)^2 - 130666*((k + 9 : ℕ) : ℚ) + 329876) * coeff (k + 2) G + (-11232*((k + 9 : ℕ) : ℚ)^2 + 130414*((k + 9 : ℕ) : ℚ) - 362530) * coeff (k + 1) G + (2264*((k + 9 : ℕ) : ℚ)^2 - 28917*((k + 9 : ℕ) : ℚ) + 86440) * coeff (k + 0) G = 0 := by
  have h := congrArg (coeff (k + 9)) (ode_G G hP)
  rcases k with _ | _ | k
  all_goals
    simp only [add_mul, sub_mul, neg_mul, one_mul, map_add, map_sub, map_neg, mul_assoc, cm2, cm3, cm4, cm5, cm6, cm7, cm8, cm9, cm10, cm11, cm12, cm13, cm14, cm15, cm16, cm17, cm18, cm19, cm20, cm21, cm22, cm23, cm24, cm25, cm26, cm27, cm28, cm29, cm31, cm32, cm34, cm35, cm36, cm37, cm38, cm42, cm44, cm45, cm46, cm48, cm51, cm52, cm55, cm56, cm57, cm58, cm59, cm60, cm64, cm65, cm66, cm68, cm72, cm76, cm80, cm81, cm82, cm84, cm86, cm87, cm96, cm100, cm112, cm116, cm120, cm122, cm125, cm128, cm138, cm140, cm144, cm148, cm149, cm156, cm160, cm168, cm172, cm174, cm182, cm192, cm194, cm202, cm208, cm212, cm220, cm230, cm234, cm240, cm250, cm252, cm256, cm262, cm270, cm276, cm281, cm282, cm312, cm314, cm316, cm329, cm336, cm344, cm348, cm354, cm364, cm376, cm378, cm404, cm410, cm424, cm438, cm450, cm454, cm460, cm468, cm505, cm514, cm522, cm544, cm548, cm568, cm591, cm608, cm620, cm628, cm632, cm664, cm672, cm694, cm696, cm728, cm760, cm768, cm769, cm816, cm824, cm886, cm887, cm968, cm980, cm984, cm1004, cm1048, cm1182, cm1209, cm1232, cm1298, cm1316, cm1336, cm1372, cm1476, cm1562, cm1574, cm1576, cm1632, cm1708, cm1760, cm1770, cm1793, cm1800, cm1812, cm1920, cm2008, cm2048, cm2176, cm2264, cm2272, cm2300, cm2446, cm2705, cm2768, cm2776, cm3090, cm3202, cm3258, cm3624, cm4144, cm4235, cm4292, cm4352, cm4528, cm4530, cm4716, cm4850, cm4860, cm5502, cm5529, cm5638, cm5688, cm5710, cm5762, cm5804, cm5860, cm5996, cm6052, cm6306, cm6560, cm6900, cm6904, cm7024, cm7666, cm7696, cm7800, cm8482, cm8540, cm9089, cm9466, cm9571, cm10125, cm10273, cm10336, cm10968, cm11232, cm11308, cm12740, cm12890, cm13232, cm13298, cm13408, cm13496, cm14099, cm14550, cm15203, cm15470, cm15702, cm15954, cm17249, cm17408, cm17740, cm19548, cm19645, cm20028, cm21213, cm21474, cm22885, cm23936, cm24576, cm24904, cm25668, cm26339, cm26903, cm27054, cm28917, cm29352, cm30290, cm30569, cm31530, cm31756, cm31765, cm31966, cm32332, cm34020, cm34156, cm34482, cm36356, cm36548, cm36734, cm37458, cm37686, cm38066, cm40104, cm41693, cm46474, cm46880, cm47212, cm47655, cm49368, cm50314, cm52810, cm53964, cm55294, cm55789, cm56380, cm57916, cm59252, cm60530, cm61245, cm63582, cm64534, cm65018, cm66548, cm67814, cm72498, cm74306, cm78510, cm82551, cm84512, cm86440, cm91616, cm100740, cm102720, cm102780, cm104073, cm114634, cm120244, cm130414, cm130666, cm131264, cm132760, cm145664, cm158034, cm165110, cm176724, cm191770, cm192236, cm209478, cm243375, cm263802, cm277810, cm289782, cm314320, cm315000, cm329876, cm359888, cm362530, cm375476, cm381240, cm400608, cm410688, cm431566, cm443836, cm454350, cm474190, cm474890, cm511724, cm521244, cm580456, cm583702, cm645340, cm686530, cm701232, cm712666, cm715198, cm734940, cm877320, cm930376, cm1100704, cm1134616, cm1214824, cm3144224, cm5772048, cm10787815, cm30106392, cm34884128, cm49463848, cm70558202, cm121239960, cm140531614, cm240038306, cm282339612, cm325232535, cm352187138, cm365837642, cm437048082, cm445020612, cm513872169, cm840396530, cm887518766, cm1263534490, cm1419233670, cm1670826348, cm1852289602, cm1971577297, cm2119760130, cm2148540684, coeff_X_pow_mul', coeff_derivative] at h
    simp [PowerSeries.coeff_X] at h
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at h ⊢
    push_cast at h ⊢
    try simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
    linear_combination h

end OMA.S_oeis_a171851

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a171851.main := by
  intro T G hT hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  have hP : ((-2) * G ^ 1 + (9) * X ^ 1 * G ^ 1 + (-10) * X ^ 2 * G ^ 1 + (1) * X ^ 2 * G ^ 2 + (2) * X ^ 3 + (6) * X ^ 3 * G ^ 1 + (-4) * X ^ 3 * G ^ 2 + (-1) * X ^ 4 + (-18) * X ^ 4 * G ^ 1 + (2) * X ^ 4 * G ^ 2 + (2) * X ^ 5 + (11) * X ^ 5 * G ^ 1 + (-8) * X ^ 6 * G ^ 1 + (11) * X ^ 6 * G ^ 2 + (6) * X ^ 7 * G ^ 1 + (-4) * X ^ 8 * G ^ 1 + (2) * X ^ 8 * G ^ 2 + (1) * X ^ 9 * G ^ 1 + (-4) * X ^ 9 * G ^ 2 + (1) * X ^ 10 * G ^ 2 : PowerSeries ℚ) = 0 := by
    have hx : (-1 * X ^ 4 : PowerSeries ℚ) * (X^10*G^2 - 4*X^9*G^2 + X^9*G + 2*X^8*G^2 - 4*X^8*G + 6*X^7*G + 11*X^6*G^2 - 8*X^6*G + 11*X^5*G + 2*X^5 + 2*X^4*G^2 - 18*X^4*G - X^4 - 4*X^3*G^2 + 6*X^3*G + 2*X^3 + X^2*G^2 - 10*X^2*G + 9*X*G - 2*G) = 0 := by
      linear_combination (-4*G^2*X^12 + 8*G^2*X^11 + 4*G^2*X^10 + 8*G^2*X^9 - 4*G^2*X^8 + 2*G*T*X^12 - 6*G*T*X^10 + 8*G*T*X^9 - 6*G*T*X^8 - 5*G*X^11 + 12*G*X^10 - 19*G*X^9 + 16*G*X^8 - 25*G*X^7 + 10*G*X^6 - 2*T^2*X^11 + 2*T^2*X^10 - 6*T^2*X^9 + 4*T^2*X^8 + 2*T*X^11 - 3*T*X^10 + 5*T*X^9 - 3*T*X^8 + 2*T*X^7 + 2*X^9 - X^8 + 2*X^7) * hT + (-G*X^10 + 2*G*X^9 + G*X^8 + 2*G*X^7 - G*X^6 + T*X^9 - T*X^8 + 3*T*X^7 - 2*T*X^6 - X^9 + 2*X^8 - 4*X^7 + 4*X^6 - 5*X^5 + 2*X^4) * hG
    have hne : (-1 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero _ PowerSeries.X_ne_zero)
      intro h0
      have h1 := congrArg PowerSeries.constantCoeff h0
      have h2 : PowerSeries.constantCoeff (-1 : PowerSeries ℚ) = -1 := by simpa using map_natCast (PowerSeries.constantCoeff (R := ℚ)) -1
      rw [h2] at h1
      norm_num at h1
    have h3 := (mul_eq_zero.1 hx).resolve_left hne
    linear_combination h3
  have h := OMA.S_oeis_a171851.rec_a G hP k
  simp only [show k + 9 - 1 = k + 8 from by omega, show k + 9 - 2 = k + 7 from by omega, show k + 9 - 3 = k + 6 from by omega, show k + 9 - 4 = k + 5 from by omega, show k + 9 - 5 = k + 4 from by omega, show k + 9 - 6 = k + 3 from by omega, show k + 9 - 7 = k + 2 from by omega, show k + 9 - 8 = k + 1 from by omega, show k + 9 - 9 = k + 0 from by omega]
  push_cast at h ⊢
  linear_combination h
