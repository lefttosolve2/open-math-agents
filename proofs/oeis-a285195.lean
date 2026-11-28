import OMAStatements.S_oeis_a285195
import Mathlib

namespace OMA.S_oeis_a285195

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
@[simp] lemma dn16 : derivative ℚ (16 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 16
@[simp] lemma cc16 : constantCoeff (16 : PowerSeries ℚ) = 16 := by simpa using map_natCast (constantCoeff (R := ℚ)) 16
lemma cm16 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((16 : PowerSeries ℚ) * F) = 16 * coeff m F := by
  have e : (16 : PowerSeries ℚ) = C (16 : ℚ) := (map_ofNat C 16).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18 : derivative ℚ (18 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18
@[simp] lemma cc18 : constantCoeff (18 : PowerSeries ℚ) = 18 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18
lemma cm18 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18 : PowerSeries ℚ) * F) = 18 * coeff m F := by
  have e : (18 : PowerSeries ℚ) = C (18 : ℚ) := (map_ofNat C 18).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24 : derivative ℚ (24 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24
@[simp] lemma cc24 : constantCoeff (24 : PowerSeries ℚ) = 24 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24
lemma cm24 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24 : PowerSeries ℚ) * F) = 24 * coeff m F := by
  have e : (24 : PowerSeries ℚ) = C (24 : ℚ) := (map_ofNat C 24).symm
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
@[simp] lemma dn33 : derivative ℚ (33 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 33
@[simp] lemma cc33 : constantCoeff (33 : PowerSeries ℚ) = 33 := by simpa using map_natCast (constantCoeff (R := ℚ)) 33
lemma cm33 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((33 : PowerSeries ℚ) * F) = 33 * coeff m F := by
  have e : (33 : PowerSeries ℚ) = C (33 : ℚ) := (map_ofNat C 33).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn36 : derivative ℚ (36 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 36
@[simp] lemma cc36 : constantCoeff (36 : PowerSeries ℚ) = 36 := by simpa using map_natCast (constantCoeff (R := ℚ)) 36
lemma cm36 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((36 : PowerSeries ℚ) * F) = 36 * coeff m F := by
  have e : (36 : PowerSeries ℚ) = C (36 : ℚ) := (map_ofNat C 36).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn48 : derivative ℚ (48 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 48
@[simp] lemma cc48 : constantCoeff (48 : PowerSeries ℚ) = 48 := by simpa using map_natCast (constantCoeff (R := ℚ)) 48
lemma cm48 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((48 : PowerSeries ℚ) * F) = 48 * coeff m F := by
  have e : (48 : PowerSeries ℚ) = C (48 : ℚ) := (map_ofNat C 48).symm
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
@[simp] lemma dn72 : derivative ℚ (72 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 72
@[simp] lemma cc72 : constantCoeff (72 : PowerSeries ℚ) = 72 := by simpa using map_natCast (constantCoeff (R := ℚ)) 72
lemma cm72 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((72 : PowerSeries ℚ) * F) = 72 * coeff m F := by
  have e : (72 : PowerSeries ℚ) = C (72 : ℚ) := (map_ofNat C 72).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn96 : derivative ℚ (96 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 96
@[simp] lemma cc96 : constantCoeff (96 : PowerSeries ℚ) = 96 := by simpa using map_natCast (constantCoeff (R := ℚ)) 96
lemma cm96 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((96 : PowerSeries ℚ) * F) = 96 * coeff m F := by
  have e : (96 : PowerSeries ℚ) = C (96 : ℚ) := (map_ofNat C 96).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn108 : derivative ℚ (108 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 108
@[simp] lemma cc108 : constantCoeff (108 : PowerSeries ℚ) = 108 := by simpa using map_natCast (constantCoeff (R := ℚ)) 108
lemma cm108 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((108 : PowerSeries ℚ) * F) = 108 * coeff m F := by
  have e : (108 : PowerSeries ℚ) = C (108 : ℚ) := (map_ofNat C 108).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn112 : derivative ℚ (112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 112
@[simp] lemma cc112 : constantCoeff (112 : PowerSeries ℚ) = 112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 112
lemma cm112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((112 : PowerSeries ℚ) * F) = 112 * coeff m F := by
  have e : (112 : PowerSeries ℚ) = C (112 : ℚ) := (map_ofNat C 112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn126 : derivative ℚ (126 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 126
@[simp] lemma cc126 : constantCoeff (126 : PowerSeries ℚ) = 126 := by simpa using map_natCast (constantCoeff (R := ℚ)) 126
lemma cm126 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((126 : PowerSeries ℚ) * F) = 126 * coeff m F := by
  have e : (126 : PowerSeries ℚ) = C (126 : ℚ) := (map_ofNat C 126).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn132 : derivative ℚ (132 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 132
@[simp] lemma cc132 : constantCoeff (132 : PowerSeries ℚ) = 132 := by simpa using map_natCast (constantCoeff (R := ℚ)) 132
lemma cm132 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((132 : PowerSeries ℚ) * F) = 132 * coeff m F := by
  have e : (132 : PowerSeries ℚ) = C (132 : ℚ) := (map_ofNat C 132).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn144 : derivative ℚ (144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 144
@[simp] lemma cc144 : constantCoeff (144 : PowerSeries ℚ) = 144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 144
lemma cm144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((144 : PowerSeries ℚ) * F) = 144 * coeff m F := by
  have e : (144 : PowerSeries ℚ) = C (144 : ℚ) := (map_ofNat C 144).symm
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
@[simp] lemma dn180 : derivative ℚ (180 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 180
@[simp] lemma cc180 : constantCoeff (180 : PowerSeries ℚ) = 180 := by simpa using map_natCast (constantCoeff (R := ℚ)) 180
lemma cm180 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((180 : PowerSeries ℚ) * F) = 180 * coeff m F := by
  have e : (180 : PowerSeries ℚ) = C (180 : ℚ) := (map_ofNat C 180).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn190 : derivative ℚ (190 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 190
@[simp] lemma cc190 : constantCoeff (190 : PowerSeries ℚ) = 190 := by simpa using map_natCast (constantCoeff (R := ℚ)) 190
lemma cm190 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((190 : PowerSeries ℚ) * F) = 190 * coeff m F := by
  have e : (190 : PowerSeries ℚ) = C (190 : ℚ) := (map_ofNat C 190).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn192 : derivative ℚ (192 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 192
@[simp] lemma cc192 : constantCoeff (192 : PowerSeries ℚ) = 192 := by simpa using map_natCast (constantCoeff (R := ℚ)) 192
lemma cm192 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((192 : PowerSeries ℚ) * F) = 192 * coeff m F := by
  have e : (192 : PowerSeries ℚ) = C (192 : ℚ) := (map_ofNat C 192).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn204 : derivative ℚ (204 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 204
@[simp] lemma cc204 : constantCoeff (204 : PowerSeries ℚ) = 204 := by simpa using map_natCast (constantCoeff (R := ℚ)) 204
lemma cm204 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((204 : PowerSeries ℚ) * F) = 204 * coeff m F := by
  have e : (204 : PowerSeries ℚ) = C (204 : ℚ) := (map_ofNat C 204).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn209 : derivative ℚ (209 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 209
@[simp] lemma cc209 : constantCoeff (209 : PowerSeries ℚ) = 209 := by simpa using map_natCast (constantCoeff (R := ℚ)) 209
lemma cm209 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((209 : PowerSeries ℚ) * F) = 209 * coeff m F := by
  have e : (209 : PowerSeries ℚ) = C (209 : ℚ) := (map_ofNat C 209).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn216 : derivative ℚ (216 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 216
@[simp] lemma cc216 : constantCoeff (216 : PowerSeries ℚ) = 216 := by simpa using map_natCast (constantCoeff (R := ℚ)) 216
lemma cm216 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((216 : PowerSeries ℚ) * F) = 216 * coeff m F := by
  have e : (216 : PowerSeries ℚ) = C (216 : ℚ) := (map_ofNat C 216).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn232 : derivative ℚ (232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 232
@[simp] lemma cc232 : constantCoeff (232 : PowerSeries ℚ) = 232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 232
lemma cm232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((232 : PowerSeries ℚ) * F) = 232 * coeff m F := by
  have e : (232 : PowerSeries ℚ) = C (232 : ℚ) := (map_ofNat C 232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn240 : derivative ℚ (240 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 240
@[simp] lemma cc240 : constantCoeff (240 : PowerSeries ℚ) = 240 := by simpa using map_natCast (constantCoeff (R := ℚ)) 240
lemma cm240 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((240 : PowerSeries ℚ) * F) = 240 * coeff m F := by
  have e : (240 : PowerSeries ℚ) = C (240 : ℚ) := (map_ofNat C 240).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn252 : derivative ℚ (252 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 252
@[simp] lemma cc252 : constantCoeff (252 : PowerSeries ℚ) = 252 := by simpa using map_natCast (constantCoeff (R := ℚ)) 252
lemma cm252 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((252 : PowerSeries ℚ) * F) = 252 * coeff m F := by
  have e : (252 : PowerSeries ℚ) = C (252 : ℚ) := (map_ofNat C 252).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn270 : derivative ℚ (270 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 270
@[simp] lemma cc270 : constantCoeff (270 : PowerSeries ℚ) = 270 := by simpa using map_natCast (constantCoeff (R := ℚ)) 270
lemma cm270 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((270 : PowerSeries ℚ) * F) = 270 * coeff m F := by
  have e : (270 : PowerSeries ℚ) = C (270 : ℚ) := (map_ofNat C 270).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn282 : derivative ℚ (282 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 282
@[simp] lemma cc282 : constantCoeff (282 : PowerSeries ℚ) = 282 := by simpa using map_natCast (constantCoeff (R := ℚ)) 282
lemma cm282 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((282 : PowerSeries ℚ) * F) = 282 * coeff m F := by
  have e : (282 : PowerSeries ℚ) = C (282 : ℚ) := (map_ofNat C 282).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn288 : derivative ℚ (288 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 288
@[simp] lemma cc288 : constantCoeff (288 : PowerSeries ℚ) = 288 := by simpa using map_natCast (constantCoeff (R := ℚ)) 288
lemma cm288 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((288 : PowerSeries ℚ) * F) = 288 * coeff m F := by
  have e : (288 : PowerSeries ℚ) = C (288 : ℚ) := (map_ofNat C 288).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn294 : derivative ℚ (294 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 294
@[simp] lemma cc294 : constantCoeff (294 : PowerSeries ℚ) = 294 := by simpa using map_natCast (constantCoeff (R := ℚ)) 294
lemma cm294 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((294 : PowerSeries ℚ) * F) = 294 * coeff m F := by
  have e : (294 : PowerSeries ℚ) = C (294 : ℚ) := (map_ofNat C 294).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn312 : derivative ℚ (312 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 312
@[simp] lemma cc312 : constantCoeff (312 : PowerSeries ℚ) = 312 := by simpa using map_natCast (constantCoeff (R := ℚ)) 312
lemma cm312 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((312 : PowerSeries ℚ) * F) = 312 * coeff m F := by
  have e : (312 : PowerSeries ℚ) = C (312 : ℚ) := (map_ofNat C 312).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn324 : derivative ℚ (324 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 324
@[simp] lemma cc324 : constantCoeff (324 : PowerSeries ℚ) = 324 := by simpa using map_natCast (constantCoeff (R := ℚ)) 324
lemma cm324 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((324 : PowerSeries ℚ) * F) = 324 * coeff m F := by
  have e : (324 : PowerSeries ℚ) = C (324 : ℚ) := (map_ofNat C 324).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn360 : derivative ℚ (360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 360
@[simp] lemma cc360 : constantCoeff (360 : PowerSeries ℚ) = 360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 360
lemma cm360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((360 : PowerSeries ℚ) * F) = 360 * coeff m F := by
  have e : (360 : PowerSeries ℚ) = C (360 : ℚ) := (map_ofNat C 360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn363 : derivative ℚ (363 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 363
@[simp] lemma cc363 : constantCoeff (363 : PowerSeries ℚ) = 363 := by simpa using map_natCast (constantCoeff (R := ℚ)) 363
lemma cm363 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((363 : PowerSeries ℚ) * F) = 363 * coeff m F := by
  have e : (363 : PowerSeries ℚ) = C (363 : ℚ) := (map_ofNat C 363).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn366 : derivative ℚ (366 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 366
@[simp] lemma cc366 : constantCoeff (366 : PowerSeries ℚ) = 366 := by simpa using map_natCast (constantCoeff (R := ℚ)) 366
lemma cm366 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((366 : PowerSeries ℚ) * F) = 366 * coeff m F := by
  have e : (366 : PowerSeries ℚ) = C (366 : ℚ) := (map_ofNat C 366).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn369 : derivative ℚ (369 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 369
@[simp] lemma cc369 : constantCoeff (369 : PowerSeries ℚ) = 369 := by simpa using map_natCast (constantCoeff (R := ℚ)) 369
lemma cm369 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((369 : PowerSeries ℚ) * F) = 369 * coeff m F := by
  have e : (369 : PowerSeries ℚ) = C (369 : ℚ) := (map_ofNat C 369).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn378 : derivative ℚ (378 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 378
@[simp] lemma cc378 : constantCoeff (378 : PowerSeries ℚ) = 378 := by simpa using map_natCast (constantCoeff (R := ℚ)) 378
lemma cm378 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((378 : PowerSeries ℚ) * F) = 378 * coeff m F := by
  have e : (378 : PowerSeries ℚ) = C (378 : ℚ) := (map_ofNat C 378).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn384 : derivative ℚ (384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 384
@[simp] lemma cc384 : constantCoeff (384 : PowerSeries ℚ) = 384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 384
lemma cm384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((384 : PowerSeries ℚ) * F) = 384 * coeff m F := by
  have e : (384 : PowerSeries ℚ) = C (384 : ℚ) := (map_ofNat C 384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn397 : derivative ℚ (397 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 397
@[simp] lemma cc397 : constantCoeff (397 : PowerSeries ℚ) = 397 := by simpa using map_natCast (constantCoeff (R := ℚ)) 397
lemma cm397 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((397 : PowerSeries ℚ) * F) = 397 * coeff m F := by
  have e : (397 : PowerSeries ℚ) = C (397 : ℚ) := (map_ofNat C 397).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn432 : derivative ℚ (432 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 432
@[simp] lemma cc432 : constantCoeff (432 : PowerSeries ℚ) = 432 := by simpa using map_natCast (constantCoeff (R := ℚ)) 432
lemma cm432 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((432 : PowerSeries ℚ) * F) = 432 * coeff m F := by
  have e : (432 : PowerSeries ℚ) = C (432 : ℚ) := (map_ofNat C 432).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn448 : derivative ℚ (448 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 448
@[simp] lemma cc448 : constantCoeff (448 : PowerSeries ℚ) = 448 := by simpa using map_natCast (constantCoeff (R := ℚ)) 448
lemma cm448 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((448 : PowerSeries ℚ) * F) = 448 * coeff m F := by
  have e : (448 : PowerSeries ℚ) = C (448 : ℚ) := (map_ofNat C 448).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn528 : derivative ℚ (528 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 528
@[simp] lemma cc528 : constantCoeff (528 : PowerSeries ℚ) = 528 := by simpa using map_natCast (constantCoeff (R := ℚ)) 528
lemma cm528 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((528 : PowerSeries ℚ) * F) = 528 * coeff m F := by
  have e : (528 : PowerSeries ℚ) = C (528 : ℚ) := (map_ofNat C 528).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn558 : derivative ℚ (558 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 558
@[simp] lemma cc558 : constantCoeff (558 : PowerSeries ℚ) = 558 := by simpa using map_natCast (constantCoeff (R := ℚ)) 558
lemma cm558 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((558 : PowerSeries ℚ) * F) = 558 * coeff m F := by
  have e : (558 : PowerSeries ℚ) = C (558 : ℚ) := (map_ofNat C 558).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn576 : derivative ℚ (576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 576
@[simp] lemma cc576 : constantCoeff (576 : PowerSeries ℚ) = 576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 576
lemma cm576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((576 : PowerSeries ℚ) * F) = 576 * coeff m F := by
  have e : (576 : PowerSeries ℚ) = C (576 : ℚ) := (map_ofNat C 576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn588 : derivative ℚ (588 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 588
@[simp] lemma cc588 : constantCoeff (588 : PowerSeries ℚ) = 588 := by simpa using map_natCast (constantCoeff (R := ℚ)) 588
lemma cm588 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((588 : PowerSeries ℚ) * F) = 588 * coeff m F := by
  have e : (588 : PowerSeries ℚ) = C (588 : ℚ) := (map_ofNat C 588).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn608 : derivative ℚ (608 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 608
@[simp] lemma cc608 : constantCoeff (608 : PowerSeries ℚ) = 608 := by simpa using map_natCast (constantCoeff (R := ℚ)) 608
lemma cm608 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((608 : PowerSeries ℚ) * F) = 608 * coeff m F := by
  have e : (608 : PowerSeries ℚ) = C (608 : ℚ) := (map_ofNat C 608).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn630 : derivative ℚ (630 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 630
@[simp] lemma cc630 : constantCoeff (630 : PowerSeries ℚ) = 630 := by simpa using map_natCast (constantCoeff (R := ℚ)) 630
lemma cm630 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((630 : PowerSeries ℚ) * F) = 630 * coeff m F := by
  have e : (630 : PowerSeries ℚ) = C (630 : ℚ) := (map_ofNat C 630).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn636 : derivative ℚ (636 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 636
@[simp] lemma cc636 : constantCoeff (636 : PowerSeries ℚ) = 636 := by simpa using map_natCast (constantCoeff (R := ℚ)) 636
lemma cm636 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((636 : PowerSeries ℚ) * F) = 636 * coeff m F := by
  have e : (636 : PowerSeries ℚ) = C (636 : ℚ) := (map_ofNat C 636).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn648 : derivative ℚ (648 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 648
@[simp] lemma cc648 : constantCoeff (648 : PowerSeries ℚ) = 648 := by simpa using map_natCast (constantCoeff (R := ℚ)) 648
lemma cm648 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((648 : PowerSeries ℚ) * F) = 648 * coeff m F := by
  have e : (648 : PowerSeries ℚ) = C (648 : ℚ) := (map_ofNat C 648).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn651 : derivative ℚ (651 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 651
@[simp] lemma cc651 : constantCoeff (651 : PowerSeries ℚ) = 651 := by simpa using map_natCast (constantCoeff (R := ℚ)) 651
lemma cm651 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((651 : PowerSeries ℚ) * F) = 651 * coeff m F := by
  have e : (651 : PowerSeries ℚ) = C (651 : ℚ) := (map_ofNat C 651).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn728 : derivative ℚ (728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 728
@[simp] lemma cc728 : constantCoeff (728 : PowerSeries ℚ) = 728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 728
lemma cm728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((728 : PowerSeries ℚ) * F) = 728 * coeff m F := by
  have e : (728 : PowerSeries ℚ) = C (728 : ℚ) := (map_ofNat C 728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn732 : derivative ℚ (732 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 732
@[simp] lemma cc732 : constantCoeff (732 : PowerSeries ℚ) = 732 := by simpa using map_natCast (constantCoeff (R := ℚ)) 732
lemma cm732 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((732 : PowerSeries ℚ) * F) = 732 * coeff m F := by
  have e : (732 : PowerSeries ℚ) = C (732 : ℚ) := (map_ofNat C 732).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn784 : derivative ℚ (784 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 784
@[simp] lemma cc784 : constantCoeff (784 : PowerSeries ℚ) = 784 := by simpa using map_natCast (constantCoeff (R := ℚ)) 784
lemma cm784 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((784 : PowerSeries ℚ) * F) = 784 * coeff m F := by
  have e : (784 : PowerSeries ℚ) = C (784 : ℚ) := (map_ofNat C 784).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn798 : derivative ℚ (798 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 798
@[simp] lemma cc798 : constantCoeff (798 : PowerSeries ℚ) = 798 := by simpa using map_natCast (constantCoeff (R := ℚ)) 798
lemma cm798 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((798 : PowerSeries ℚ) * F) = 798 * coeff m F := by
  have e : (798 : PowerSeries ℚ) = C (798 : ℚ) := (map_ofNat C 798).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn846 : derivative ℚ (846 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 846
@[simp] lemma cc846 : constantCoeff (846 : PowerSeries ℚ) = 846 := by simpa using map_natCast (constantCoeff (R := ℚ)) 846
lemma cm846 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((846 : PowerSeries ℚ) * F) = 846 * coeff m F := by
  have e : (846 : PowerSeries ℚ) = C (846 : ℚ) := (map_ofNat C 846).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn924 : derivative ℚ (924 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 924
@[simp] lemma cc924 : constantCoeff (924 : PowerSeries ℚ) = 924 := by simpa using map_natCast (constantCoeff (R := ℚ)) 924
lemma cm924 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((924 : PowerSeries ℚ) * F) = 924 * coeff m F := by
  have e : (924 : PowerSeries ℚ) = C (924 : ℚ) := (map_ofNat C 924).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn928 : derivative ℚ (928 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 928
@[simp] lemma cc928 : constantCoeff (928 : PowerSeries ℚ) = 928 := by simpa using map_natCast (constantCoeff (R := ℚ)) 928
lemma cm928 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((928 : PowerSeries ℚ) * F) = 928 * coeff m F := by
  have e : (928 : PowerSeries ℚ) = C (928 : ℚ) := (map_ofNat C 928).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn936 : derivative ℚ (936 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 936
@[simp] lemma cc936 : constantCoeff (936 : PowerSeries ℚ) = 936 := by simpa using map_natCast (constantCoeff (R := ℚ)) 936
lemma cm936 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((936 : PowerSeries ℚ) * F) = 936 * coeff m F := by
  have e : (936 : PowerSeries ℚ) = C (936 : ℚ) := (map_ofNat C 936).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn976 : derivative ℚ (976 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 976
@[simp] lemma cc976 : constantCoeff (976 : PowerSeries ℚ) = 976 := by simpa using map_natCast (constantCoeff (R := ℚ)) 976
lemma cm976 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((976 : PowerSeries ℚ) * F) = 976 * coeff m F := by
  have e : (976 : PowerSeries ℚ) = C (976 : ℚ) := (map_ofNat C 976).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn992 : derivative ℚ (992 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 992
@[simp] lemma cc992 : constantCoeff (992 : PowerSeries ℚ) = 992 := by simpa using map_natCast (constantCoeff (R := ℚ)) 992
lemma cm992 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((992 : PowerSeries ℚ) * F) = 992 * coeff m F := by
  have e : (992 : PowerSeries ℚ) = C (992 : ℚ) := (map_ofNat C 992).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1024 : derivative ℚ (1024 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1024
@[simp] lemma cc1024 : constantCoeff (1024 : PowerSeries ℚ) = 1024 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1024
lemma cm1024 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1024 : PowerSeries ℚ) * F) = 1024 * coeff m F := by
  have e : (1024 : PowerSeries ℚ) = C (1024 : ℚ) := (map_ofNat C 1024).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1056 : derivative ℚ (1056 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1056
@[simp] lemma cc1056 : constantCoeff (1056 : PowerSeries ℚ) = 1056 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1056
lemma cm1056 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1056 : PowerSeries ℚ) * F) = 1056 * coeff m F := by
  have e : (1056 : PowerSeries ℚ) = C (1056 : ℚ) := (map_ofNat C 1056).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1107 : derivative ℚ (1107 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1107
@[simp] lemma cc1107 : constantCoeff (1107 : PowerSeries ℚ) = 1107 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1107
lemma cm1107 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1107 : PowerSeries ℚ) * F) = 1107 * coeff m F := by
  have e : (1107 : PowerSeries ℚ) = C (1107 : ℚ) := (map_ofNat C 1107).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1116 : derivative ℚ (1116 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1116
@[simp] lemma cc1116 : constantCoeff (1116 : PowerSeries ℚ) = 1116 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1116
lemma cm1116 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1116 : PowerSeries ℚ) * F) = 1116 * coeff m F := by
  have e : (1116 : PowerSeries ℚ) = C (1116 : ℚ) := (map_ofNat C 1116).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1152 : derivative ℚ (1152 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1152
@[simp] lemma cc1152 : constantCoeff (1152 : PowerSeries ℚ) = 1152 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1152
lemma cm1152 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1152 : PowerSeries ℚ) * F) = 1152 * coeff m F := by
  have e : (1152 : PowerSeries ℚ) = C (1152 : ℚ) := (map_ofNat C 1152).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1236 : derivative ℚ (1236 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1236
@[simp] lemma cc1236 : constantCoeff (1236 : PowerSeries ℚ) = 1236 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1236
lemma cm1236 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1236 : PowerSeries ℚ) * F) = 1236 * coeff m F := by
  have e : (1236 : PowerSeries ℚ) = C (1236 : ℚ) := (map_ofNat C 1236).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1296 : derivative ℚ (1296 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1296
@[simp] lemma cc1296 : constantCoeff (1296 : PowerSeries ℚ) = 1296 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1296
lemma cm1296 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1296 : PowerSeries ℚ) * F) = 1296 * coeff m F := by
  have e : (1296 : PowerSeries ℚ) = C (1296 : ℚ) := (map_ofNat C 1296).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1308 : derivative ℚ (1308 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1308
@[simp] lemma cc1308 : constantCoeff (1308 : PowerSeries ℚ) = 1308 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1308
lemma cm1308 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1308 : PowerSeries ℚ) * F) = 1308 * coeff m F := by
  have e : (1308 : PowerSeries ℚ) = C (1308 : ℚ) := (map_ofNat C 1308).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1398 : derivative ℚ (1398 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1398
@[simp] lemma cc1398 : constantCoeff (1398 : PowerSeries ℚ) = 1398 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1398
lemma cm1398 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1398 : PowerSeries ℚ) * F) = 1398 * coeff m F := by
  have e : (1398 : PowerSeries ℚ) = C (1398 : ℚ) := (map_ofNat C 1398).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1422 : derivative ℚ (1422 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1422
@[simp] lemma cc1422 : constantCoeff (1422 : PowerSeries ℚ) = 1422 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1422
lemma cm1422 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1422 : PowerSeries ℚ) * F) = 1422 * coeff m F := by
  have e : (1422 : PowerSeries ℚ) = C (1422 : ℚ) := (map_ofNat C 1422).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1424 : derivative ℚ (1424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1424
@[simp] lemma cc1424 : constantCoeff (1424 : PowerSeries ℚ) = 1424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1424
lemma cm1424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1424 : PowerSeries ℚ) * F) = 1424 * coeff m F := by
  have e : (1424 : PowerSeries ℚ) = C (1424 : ℚ) := (map_ofNat C 1424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1436 : derivative ℚ (1436 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1436
@[simp] lemma cc1436 : constantCoeff (1436 : PowerSeries ℚ) = 1436 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1436
lemma cm1436 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1436 : PowerSeries ℚ) * F) = 1436 * coeff m F := by
  have e : (1436 : PowerSeries ℚ) = C (1436 : ℚ) := (map_ofNat C 1436).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1458 : derivative ℚ (1458 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1458
@[simp] lemma cc1458 : constantCoeff (1458 : PowerSeries ℚ) = 1458 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1458
lemma cm1458 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1458 : PowerSeries ℚ) * F) = 1458 * coeff m F := by
  have e : (1458 : PowerSeries ℚ) = C (1458 : ℚ) := (map_ofNat C 1458).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1512 : derivative ℚ (1512 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1512
@[simp] lemma cc1512 : constantCoeff (1512 : PowerSeries ℚ) = 1512 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1512
lemma cm1512 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1512 : PowerSeries ℚ) * F) = 1512 * coeff m F := by
  have e : (1512 : PowerSeries ℚ) = C (1512 : ℚ) := (map_ofNat C 1512).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1560 : derivative ℚ (1560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1560
@[simp] lemma cc1560 : constantCoeff (1560 : PowerSeries ℚ) = 1560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1560
lemma cm1560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1560 : PowerSeries ℚ) * F) = 1560 * coeff m F := by
  have e : (1560 : PowerSeries ℚ) = C (1560 : ℚ) := (map_ofNat C 1560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1584 : derivative ℚ (1584 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1584
@[simp] lemma cc1584 : constantCoeff (1584 : PowerSeries ℚ) = 1584 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1584
lemma cm1584 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1584 : PowerSeries ℚ) * F) = 1584 * coeff m F := by
  have e : (1584 : PowerSeries ℚ) = C (1584 : ℚ) := (map_ofNat C 1584).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1596 : derivative ℚ (1596 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1596
@[simp] lemma cc1596 : constantCoeff (1596 : PowerSeries ℚ) = 1596 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1596
lemma cm1596 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1596 : PowerSeries ℚ) * F) = 1596 * coeff m F := by
  have e : (1596 : PowerSeries ℚ) = C (1596 : ℚ) := (map_ofNat C 1596).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1632 : derivative ℚ (1632 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1632
@[simp] lemma cc1632 : constantCoeff (1632 : PowerSeries ℚ) = 1632 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1632
lemma cm1632 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1632 : PowerSeries ℚ) * F) = 1632 * coeff m F := by
  have e : (1632 : PowerSeries ℚ) = C (1632 : ℚ) := (map_ofNat C 1632).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1680 : derivative ℚ (1680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1680
@[simp] lemma cc1680 : constantCoeff (1680 : PowerSeries ℚ) = 1680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1680
lemma cm1680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1680 : PowerSeries ℚ) * F) = 1680 * coeff m F := by
  have e : (1680 : PowerSeries ℚ) = C (1680 : ℚ) := (map_ofNat C 1680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1728 : derivative ℚ (1728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1728
@[simp] lemma cc1728 : constantCoeff (1728 : PowerSeries ℚ) = 1728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1728
lemma cm1728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1728 : PowerSeries ℚ) * F) = 1728 * coeff m F := by
  have e : (1728 : PowerSeries ℚ) = C (1728 : ℚ) := (map_ofNat C 1728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1748 : derivative ℚ (1748 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1748
@[simp] lemma cc1748 : constantCoeff (1748 : PowerSeries ℚ) = 1748 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1748
lemma cm1748 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1748 : PowerSeries ℚ) * F) = 1748 * coeff m F := by
  have e : (1748 : PowerSeries ℚ) = C (1748 : ℚ) := (map_ofNat C 1748).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1820 : derivative ℚ (1820 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1820
@[simp] lemma cc1820 : constantCoeff (1820 : PowerSeries ℚ) = 1820 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1820
lemma cm1820 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1820 : PowerSeries ℚ) * F) = 1820 * coeff m F := by
  have e : (1820 : PowerSeries ℚ) = C (1820 : ℚ) := (map_ofNat C 1820).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1824 : derivative ℚ (1824 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1824
@[simp] lemma cc1824 : constantCoeff (1824 : PowerSeries ℚ) = 1824 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1824
lemma cm1824 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1824 : PowerSeries ℚ) * F) = 1824 * coeff m F := by
  have e : (1824 : PowerSeries ℚ) = C (1824 : ℚ) := (map_ofNat C 1824).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1944 : derivative ℚ (1944 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1944
@[simp] lemma cc1944 : constantCoeff (1944 : PowerSeries ℚ) = 1944 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1944
lemma cm1944 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1944 : PowerSeries ℚ) * F) = 1944 * coeff m F := by
  have e : (1944 : PowerSeries ℚ) = C (1944 : ℚ) := (map_ofNat C 1944).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1956 : derivative ℚ (1956 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1956
@[simp] lemma cc1956 : constantCoeff (1956 : PowerSeries ℚ) = 1956 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1956
lemma cm1956 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1956 : PowerSeries ℚ) * F) = 1956 * coeff m F := by
  have e : (1956 : PowerSeries ℚ) = C (1956 : ℚ) := (map_ofNat C 1956).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2063 : derivative ℚ (2063 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2063
@[simp] lemma cc2063 : constantCoeff (2063 : PowerSeries ℚ) = 2063 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2063
lemma cm2063 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2063 : PowerSeries ℚ) * F) = 2063 * coeff m F := by
  have e : (2063 : PowerSeries ℚ) = C (2063 : ℚ) := (map_ofNat C 2063).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2064 : derivative ℚ (2064 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2064
@[simp] lemma cc2064 : constantCoeff (2064 : PowerSeries ℚ) = 2064 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2064
lemma cm2064 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2064 : PowerSeries ℚ) * F) = 2064 * coeff m F := by
  have e : (2064 : PowerSeries ℚ) = C (2064 : ℚ) := (map_ofNat C 2064).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2070 : derivative ℚ (2070 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2070
@[simp] lemma cc2070 : constantCoeff (2070 : PowerSeries ℚ) = 2070 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2070
lemma cm2070 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2070 : PowerSeries ℚ) * F) = 2070 * coeff m F := by
  have e : (2070 : PowerSeries ℚ) = C (2070 : ℚ) := (map_ofNat C 2070).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2073 : derivative ℚ (2073 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2073
@[simp] lemma cc2073 : constantCoeff (2073 : PowerSeries ℚ) = 2073 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2073
lemma cm2073 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2073 : PowerSeries ℚ) * F) = 2073 * coeff m F := by
  have e : (2073 : PowerSeries ℚ) = C (2073 : ℚ) := (map_ofNat C 2073).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2304 : derivative ℚ (2304 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2304
@[simp] lemma cc2304 : constantCoeff (2304 : PowerSeries ℚ) = 2304 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2304
lemma cm2304 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2304 : PowerSeries ℚ) * F) = 2304 * coeff m F := by
  have e : (2304 : PowerSeries ℚ) = C (2304 : ℚ) := (map_ofNat C 2304).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2384 : derivative ℚ (2384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2384
@[simp] lemma cc2384 : constantCoeff (2384 : PowerSeries ℚ) = 2384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2384
lemma cm2384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2384 : PowerSeries ℚ) * F) = 2384 * coeff m F := by
  have e : (2384 : PowerSeries ℚ) = C (2384 : ℚ) := (map_ofNat C 2384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2436 : derivative ℚ (2436 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2436
@[simp] lemma cc2436 : constantCoeff (2436 : PowerSeries ℚ) = 2436 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2436
lemma cm2436 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2436 : PowerSeries ℚ) * F) = 2436 * coeff m F := by
  have e : (2436 : PowerSeries ℚ) = C (2436 : ℚ) := (map_ofNat C 2436).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2536 : derivative ℚ (2536 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2536
@[simp] lemma cc2536 : constantCoeff (2536 : PowerSeries ℚ) = 2536 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2536
lemma cm2536 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2536 : PowerSeries ℚ) * F) = 2536 * coeff m F := by
  have e : (2536 : PowerSeries ℚ) = C (2536 : ℚ) := (map_ofNat C 2536).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2592 : derivative ℚ (2592 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2592
@[simp] lemma cc2592 : constantCoeff (2592 : PowerSeries ℚ) = 2592 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2592
lemma cm2592 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2592 : PowerSeries ℚ) * F) = 2592 * coeff m F := by
  have e : (2592 : PowerSeries ℚ) = C (2592 : ℚ) := (map_ofNat C 2592).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2640 : derivative ℚ (2640 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2640
@[simp] lemma cc2640 : constantCoeff (2640 : PowerSeries ℚ) = 2640 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2640
lemma cm2640 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2640 : PowerSeries ℚ) * F) = 2640 * coeff m F := by
  have e : (2640 : PowerSeries ℚ) = C (2640 : ℚ) := (map_ofNat C 2640).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2688 : derivative ℚ (2688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2688
@[simp] lemma cc2688 : constantCoeff (2688 : PowerSeries ℚ) = 2688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2688
lemma cm2688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2688 : PowerSeries ℚ) * F) = 2688 * coeff m F := by
  have e : (2688 : PowerSeries ℚ) = C (2688 : ℚ) := (map_ofNat C 2688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2742 : derivative ℚ (2742 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2742
@[simp] lemma cc2742 : constantCoeff (2742 : PowerSeries ℚ) = 2742 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2742
lemma cm2742 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2742 : PowerSeries ℚ) * F) = 2742 * coeff m F := by
  have e : (2742 : PowerSeries ℚ) = C (2742 : ℚ) := (map_ofNat C 2742).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2796 : derivative ℚ (2796 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2796
@[simp] lemma cc2796 : constantCoeff (2796 : PowerSeries ℚ) = 2796 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2796
lemma cm2796 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2796 : PowerSeries ℚ) * F) = 2796 * coeff m F := by
  have e : (2796 : PowerSeries ℚ) = C (2796 : ℚ) := (map_ofNat C 2796).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2880 : derivative ℚ (2880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2880
@[simp] lemma cc2880 : constantCoeff (2880 : PowerSeries ℚ) = 2880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2880
lemma cm2880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2880 : PowerSeries ℚ) * F) = 2880 * coeff m F := by
  have e : (2880 : PowerSeries ℚ) = C (2880 : ℚ) := (map_ofNat C 2880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2912 : derivative ℚ (2912 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2912
@[simp] lemma cc2912 : constantCoeff (2912 : PowerSeries ℚ) = 2912 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2912
lemma cm2912 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2912 : PowerSeries ℚ) * F) = 2912 * coeff m F := by
  have e : (2912 : PowerSeries ℚ) = C (2912 : ℚ) := (map_ofNat C 2912).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2923 : derivative ℚ (2923 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2923
@[simp] lemma cc2923 : constantCoeff (2923 : PowerSeries ℚ) = 2923 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2923
lemma cm2923 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2923 : PowerSeries ℚ) * F) = 2923 * coeff m F := by
  have e : (2923 : PowerSeries ℚ) = C (2923 : ℚ) := (map_ofNat C 2923).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3072 : derivative ℚ (3072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3072
@[simp] lemma cc3072 : constantCoeff (3072 : PowerSeries ℚ) = 3072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3072
lemma cm3072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3072 : PowerSeries ℚ) * F) = 3072 * coeff m F := by
  have e : (3072 : PowerSeries ℚ) = C (3072 : ℚ) := (map_ofNat C 3072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3111 : derivative ℚ (3111 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3111
@[simp] lemma cc3111 : constantCoeff (3111 : PowerSeries ℚ) = 3111 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3111
lemma cm3111 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3111 : PowerSeries ℚ) * F) = 3111 * coeff m F := by
  have e : (3111 : PowerSeries ℚ) = C (3111 : ℚ) := (map_ofNat C 3111).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3120 : derivative ℚ (3120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3120
@[simp] lemma cc3120 : constantCoeff (3120 : PowerSeries ℚ) = 3120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3120
lemma cm3120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3120 : PowerSeries ℚ) * F) = 3120 * coeff m F := by
  have e : (3120 : PowerSeries ℚ) = C (3120 : ℚ) := (map_ofNat C 3120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3216 : derivative ℚ (3216 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3216
@[simp] lemma cc3216 : constantCoeff (3216 : PowerSeries ℚ) = 3216 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3216
lemma cm3216 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3216 : PowerSeries ℚ) * F) = 3216 * coeff m F := by
  have e : (3216 : PowerSeries ℚ) = C (3216 : ℚ) := (map_ofNat C 3216).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3264 : derivative ℚ (3264 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3264
@[simp] lemma cc3264 : constantCoeff (3264 : PowerSeries ℚ) = 3264 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3264
lemma cm3264 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3264 : PowerSeries ℚ) * F) = 3264 * coeff m F := by
  have e : (3264 : PowerSeries ℚ) = C (3264 : ℚ) := (map_ofNat C 3264).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3360 : derivative ℚ (3360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3360
@[simp] lemma cc3360 : constantCoeff (3360 : PowerSeries ℚ) = 3360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3360
lemma cm3360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3360 : PowerSeries ℚ) * F) = 3360 * coeff m F := by
  have e : (3360 : PowerSeries ℚ) = C (3360 : ℚ) := (map_ofNat C 3360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3384 : derivative ℚ (3384 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3384
@[simp] lemma cc3384 : constantCoeff (3384 : PowerSeries ℚ) = 3384 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3384
lemma cm3384 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3384 : PowerSeries ℚ) * F) = 3384 * coeff m F := by
  have e : (3384 : PowerSeries ℚ) = C (3384 : ℚ) := (map_ofNat C 3384).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3456 : derivative ℚ (3456 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3456
@[simp] lemma cc3456 : constantCoeff (3456 : PowerSeries ℚ) = 3456 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3456
lemma cm3456 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3456 : PowerSeries ℚ) * F) = 3456 * coeff m F := by
  have e : (3456 : PowerSeries ℚ) = C (3456 : ℚ) := (map_ofNat C 3456).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3812 : derivative ℚ (3812 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3812
@[simp] lemma cc3812 : constantCoeff (3812 : PowerSeries ℚ) = 3812 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3812
lemma cm3812 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3812 : PowerSeries ℚ) * F) = 3812 * coeff m F := by
  have e : (3812 : PowerSeries ℚ) = C (3812 : ℚ) := (map_ofNat C 3812).symm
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
@[simp] lemma dn4144 : derivative ℚ (4144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4144
@[simp] lemma cc4144 : constantCoeff (4144 : PowerSeries ℚ) = 4144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4144
lemma cm4144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4144 : PowerSeries ℚ) * F) = 4144 * coeff m F := by
  have e : (4144 : PowerSeries ℚ) = C (4144 : ℚ) := (map_ofNat C 4144).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4224 : derivative ℚ (4224 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4224
@[simp] lemma cc4224 : constantCoeff (4224 : PowerSeries ℚ) = 4224 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4224
lemma cm4224 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4224 : PowerSeries ℚ) * F) = 4224 * coeff m F := by
  have e : (4224 : PowerSeries ℚ) = C (4224 : ℚ) := (map_ofNat C 4224).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4360 : derivative ℚ (4360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4360
@[simp] lemma cc4360 : constantCoeff (4360 : PowerSeries ℚ) = 4360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4360
lemma cm4360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4360 : PowerSeries ℚ) * F) = 4360 * coeff m F := by
  have e : (4360 : PowerSeries ℚ) = C (4360 : ℚ) := (map_ofNat C 4360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4410 : derivative ℚ (4410 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4410
@[simp] lemma cc4410 : constantCoeff (4410 : PowerSeries ℚ) = 4410 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4410
lemma cm4410 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4410 : PowerSeries ℚ) * F) = 4410 * coeff m F := by
  have e : (4410 : PowerSeries ℚ) = C (4410 : ℚ) := (map_ofNat C 4410).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4636 : derivative ℚ (4636 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4636
@[simp] lemma cc4636 : constantCoeff (4636 : PowerSeries ℚ) = 4636 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4636
lemma cm4636 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4636 : PowerSeries ℚ) * F) = 4636 * coeff m F := by
  have e : (4636 : PowerSeries ℚ) = C (4636 : ℚ) := (map_ofNat C 4636).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4656 : derivative ℚ (4656 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4656
@[simp] lemma cc4656 : constantCoeff (4656 : PowerSeries ℚ) = 4656 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4656
lemma cm4656 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4656 : PowerSeries ℚ) * F) = 4656 * coeff m F := by
  have e : (4656 : PowerSeries ℚ) = C (4656 : ℚ) := (map_ofNat C 4656).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4772 : derivative ℚ (4772 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4772
@[simp] lemma cc4772 : constantCoeff (4772 : PowerSeries ℚ) = 4772 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4772
lemma cm4772 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4772 : PowerSeries ℚ) * F) = 4772 * coeff m F := by
  have e : (4772 : PowerSeries ℚ) = C (4772 : ℚ) := (map_ofNat C 4772).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4896 : derivative ℚ (4896 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4896
@[simp] lemma cc4896 : constantCoeff (4896 : PowerSeries ℚ) = 4896 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4896
lemma cm4896 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4896 : PowerSeries ℚ) * F) = 4896 * coeff m F := by
  have e : (4896 : PowerSeries ℚ) = C (4896 : ℚ) := (map_ofNat C 4896).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4914 : derivative ℚ (4914 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4914
@[simp] lemma cc4914 : constantCoeff (4914 : PowerSeries ℚ) = 4914 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4914
lemma cm4914 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4914 : PowerSeries ℚ) * F) = 4914 * coeff m F := by
  have e : (4914 : PowerSeries ℚ) = C (4914 : ℚ) := (map_ofNat C 4914).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5130 : derivative ℚ (5130 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5130
@[simp] lemma cc5130 : constantCoeff (5130 : PowerSeries ℚ) = 5130 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5130
lemma cm5130 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5130 : PowerSeries ℚ) * F) = 5130 * coeff m F := by
  have e : (5130 : PowerSeries ℚ) = C (5130 : ℚ) := (map_ofNat C 5130).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5148 : derivative ℚ (5148 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5148
@[simp] lemma cc5148 : constantCoeff (5148 : PowerSeries ℚ) = 5148 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5148
lemma cm5148 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5148 : PowerSeries ℚ) * F) = 5148 * coeff m F := by
  have e : (5148 : PowerSeries ℚ) = C (5148 : ℚ) := (map_ofNat C 5148).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5184 : derivative ℚ (5184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5184
@[simp] lemma cc5184 : constantCoeff (5184 : PowerSeries ℚ) = 5184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5184
lemma cm5184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5184 : PowerSeries ℚ) * F) = 5184 * coeff m F := by
  have e : (5184 : PowerSeries ℚ) = C (5184 : ℚ) := (map_ofNat C 5184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5232 : derivative ℚ (5232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5232
@[simp] lemma cc5232 : constantCoeff (5232 : PowerSeries ℚ) = 5232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5232
lemma cm5232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5232 : PowerSeries ℚ) * F) = 5232 * coeff m F := by
  have e : (5232 : PowerSeries ℚ) = C (5232 : ℚ) := (map_ofNat C 5232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5376 : derivative ℚ (5376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5376
@[simp] lemma cc5376 : constantCoeff (5376 : PowerSeries ℚ) = 5376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5376
lemma cm5376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5376 : PowerSeries ℚ) * F) = 5376 * coeff m F := by
  have e : (5376 : PowerSeries ℚ) = C (5376 : ℚ) := (map_ofNat C 5376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5592 : derivative ℚ (5592 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5592
@[simp] lemma cc5592 : constantCoeff (5592 : PowerSeries ℚ) = 5592 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5592
lemma cm5592 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5592 : PowerSeries ℚ) * F) = 5592 * coeff m F := by
  have e : (5592 : PowerSeries ℚ) = C (5592 : ℚ) := (map_ofNat C 5592).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5616 : derivative ℚ (5616 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5616
@[simp] lemma cc5616 : constantCoeff (5616 : PowerSeries ℚ) = 5616 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5616
lemma cm5616 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5616 : PowerSeries ℚ) * F) = 5616 * coeff m F := by
  have e : (5616 : PowerSeries ℚ) = C (5616 : ℚ) := (map_ofNat C 5616).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5696 : derivative ℚ (5696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5696
@[simp] lemma cc5696 : constantCoeff (5696 : PowerSeries ℚ) = 5696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5696
lemma cm5696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5696 : PowerSeries ℚ) * F) = 5696 * coeff m F := by
  have e : (5696 : PowerSeries ℚ) = C (5696 : ℚ) := (map_ofNat C 5696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5832 : derivative ℚ (5832 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5832
@[simp] lemma cc5832 : constantCoeff (5832 : PowerSeries ℚ) = 5832 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5832
lemma cm5832 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5832 : PowerSeries ℚ) * F) = 5832 * coeff m F := by
  have e : (5832 : PowerSeries ℚ) = C (5832 : ℚ) := (map_ofNat C 5832).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5904 : derivative ℚ (5904 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5904
@[simp] lemma cc5904 : constantCoeff (5904 : PowerSeries ℚ) = 5904 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5904
lemma cm5904 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5904 : PowerSeries ℚ) * F) = 5904 * coeff m F := by
  have e : (5904 : PowerSeries ℚ) = C (5904 : ℚ) := (map_ofNat C 5904).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5988 : derivative ℚ (5988 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5988
@[simp] lemma cc5988 : constantCoeff (5988 : PowerSeries ℚ) = 5988 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5988
lemma cm5988 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5988 : PowerSeries ℚ) * F) = 5988 * coeff m F := by
  have e : (5988 : PowerSeries ℚ) = C (5988 : ℚ) := (map_ofNat C 5988).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6210 : derivative ℚ (6210 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6210
@[simp] lemma cc6210 : constantCoeff (6210 : PowerSeries ℚ) = 6210 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6210
lemma cm6210 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6210 : PowerSeries ℚ) * F) = 6210 * coeff m F := by
  have e : (6210 : PowerSeries ℚ) = C (6210 : ℚ) := (map_ofNat C 6210).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6432 : derivative ℚ (6432 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6432
@[simp] lemma cc6432 : constantCoeff (6432 : PowerSeries ℚ) = 6432 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6432
lemma cm6432 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6432 : PowerSeries ℚ) * F) = 6432 * coeff m F := by
  have e : (6432 : PowerSeries ℚ) = C (6432 : ℚ) := (map_ofNat C 6432).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6768 : derivative ℚ (6768 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6768
@[simp] lemma cc6768 : constantCoeff (6768 : PowerSeries ℚ) = 6768 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6768
lemma cm6768 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6768 : PowerSeries ℚ) * F) = 6768 * coeff m F := by
  have e : (6768 : PowerSeries ℚ) = C (6768 : ℚ) := (map_ofNat C 6768).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6772 : derivative ℚ (6772 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6772
@[simp] lemma cc6772 : constantCoeff (6772 : PowerSeries ℚ) = 6772 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6772
lemma cm6772 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6772 : PowerSeries ℚ) * F) = 6772 * coeff m F := by
  have e : (6772 : PowerSeries ℚ) = C (6772 : ℚ) := (map_ofNat C 6772).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6912 : derivative ℚ (6912 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6912
@[simp] lemma cc6912 : constantCoeff (6912 : PowerSeries ℚ) = 6912 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6912
lemma cm6912 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6912 : PowerSeries ℚ) * F) = 6912 * coeff m F := by
  have e : (6912 : PowerSeries ℚ) = C (6912 : ℚ) := (map_ofNat C 6912).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7033 : derivative ℚ (7033 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7033
@[simp] lemma cc7033 : constantCoeff (7033 : PowerSeries ℚ) = 7033 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7033
lemma cm7033 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7033 : PowerSeries ℚ) * F) = 7033 * coeff m F := by
  have e : (7033 : PowerSeries ℚ) = C (7033 : ℚ) := (map_ofNat C 7033).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7092 : derivative ℚ (7092 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7092
@[simp] lemma cc7092 : constantCoeff (7092 : PowerSeries ℚ) = 7092 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7092
lemma cm7092 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7092 : PowerSeries ℚ) * F) = 7092 * coeff m F := by
  have e : (7092 : PowerSeries ℚ) = C (7092 : ℚ) := (map_ofNat C 7092).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7200 : derivative ℚ (7200 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7200
@[simp] lemma cc7200 : constantCoeff (7200 : PowerSeries ℚ) = 7200 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7200
lemma cm7200 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7200 : PowerSeries ℚ) * F) = 7200 * coeff m F := by
  have e : (7200 : PowerSeries ℚ) = C (7200 : ℚ) := (map_ofNat C 7200).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7254 : derivative ℚ (7254 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7254
@[simp] lemma cc7254 : constantCoeff (7254 : PowerSeries ℚ) = 7254 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7254
lemma cm7254 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7254 : PowerSeries ℚ) * F) = 7254 * coeff m F := by
  have e : (7254 : PowerSeries ℚ) = C (7254 : ℚ) := (map_ofNat C 7254).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7662 : derivative ℚ (7662 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7662
@[simp] lemma cc7662 : constantCoeff (7662 : PowerSeries ℚ) = 7662 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7662
lemma cm7662 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7662 : PowerSeries ℚ) * F) = 7662 * coeff m F := by
  have e : (7662 : PowerSeries ℚ) = C (7662 : ℚ) := (map_ofNat C 7662).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7680 : derivative ℚ (7680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7680
@[simp] lemma cc7680 : constantCoeff (7680 : PowerSeries ℚ) = 7680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7680
lemma cm7680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7680 : PowerSeries ℚ) * F) = 7680 * coeff m F := by
  have e : (7680 : PowerSeries ℚ) = C (7680 : ℚ) := (map_ofNat C 7680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7728 : derivative ℚ (7728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7728
@[simp] lemma cc7728 : constantCoeff (7728 : PowerSeries ℚ) = 7728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7728
lemma cm7728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7728 : PowerSeries ℚ) * F) = 7728 * coeff m F := by
  have e : (7728 : PowerSeries ℚ) = C (7728 : ℚ) := (map_ofNat C 7728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8352 : derivative ℚ (8352 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8352
@[simp] lemma cc8352 : constantCoeff (8352 : PowerSeries ℚ) = 8352 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8352
lemma cm8352 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8352 : PowerSeries ℚ) * F) = 8352 * coeff m F := by
  have e : (8352 : PowerSeries ℚ) = C (8352 : ℚ) := (map_ofNat C 8352).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9100 : derivative ℚ (9100 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9100
@[simp] lemma cc9100 : constantCoeff (9100 : PowerSeries ℚ) = 9100 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9100
lemma cm9100 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9100 : PowerSeries ℚ) * F) = 9100 * coeff m F := by
  have e : (9100 : PowerSeries ℚ) = C (9100 : ℚ) := (map_ofNat C 9100).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9459 : derivative ℚ (9459 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9459
@[simp] lemma cc9459 : constantCoeff (9459 : PowerSeries ℚ) = 9459 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9459
lemma cm9459 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9459 : PowerSeries ℚ) * F) = 9459 * coeff m F := by
  have e : (9459 : PowerSeries ℚ) = C (9459 : ℚ) := (map_ofNat C 9459).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn9828 : derivative ℚ (9828 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 9828
@[simp] lemma cc9828 : constantCoeff (9828 : PowerSeries ℚ) = 9828 := by simpa using map_natCast (constantCoeff (R := ℚ)) 9828
lemma cm9828 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((9828 : PowerSeries ℚ) * F) = 9828 * coeff m F := by
  have e : (9828 : PowerSeries ℚ) = C (9828 : ℚ) := (map_ofNat C 9828).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10080 : derivative ℚ (10080 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10080
@[simp] lemma cc10080 : constantCoeff (10080 : PowerSeries ℚ) = 10080 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10080
lemma cm10080 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10080 : PowerSeries ℚ) * F) = 10080 * coeff m F := by
  have e : (10080 : PowerSeries ℚ) = C (10080 : ℚ) := (map_ofNat C 10080).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10152 : derivative ℚ (10152 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10152
@[simp] lemma cc10152 : constantCoeff (10152 : PowerSeries ℚ) = 10152 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10152
lemma cm10152 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10152 : PowerSeries ℚ) * F) = 10152 * coeff m F := by
  have e : (10152 : PowerSeries ℚ) = C (10152 : ℚ) := (map_ofNat C 10152).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10408 : derivative ℚ (10408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10408
@[simp] lemma cc10408 : constantCoeff (10408 : PowerSeries ℚ) = 10408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10408
lemma cm10408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10408 : PowerSeries ℚ) * F) = 10408 * coeff m F := by
  have e : (10408 : PowerSeries ℚ) = C (10408 : ℚ) := (map_ofNat C 10408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn10800 : derivative ℚ (10800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 10800
@[simp] lemma cc10800 : constantCoeff (10800 : PowerSeries ℚ) = 10800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 10800
lemma cm10800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((10800 : PowerSeries ℚ) * F) = 10800 * coeff m F := by
  have e : (10800 : PowerSeries ℚ) = C (10800 : ℚ) := (map_ofNat C 10800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11040 : derivative ℚ (11040 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11040
@[simp] lemma cc11040 : constantCoeff (11040 : PowerSeries ℚ) = 11040 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11040
lemma cm11040 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11040 : PowerSeries ℚ) * F) = 11040 * coeff m F := by
  have e : (11040 : PowerSeries ℚ) = C (11040 : ℚ) := (map_ofNat C 11040).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11145 : derivative ℚ (11145 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11145
@[simp] lemma cc11145 : constantCoeff (11145 : PowerSeries ℚ) = 11145 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11145
lemma cm11145 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11145 : PowerSeries ℚ) * F) = 11145 * coeff m F := by
  have e : (11145 : PowerSeries ℚ) = C (11145 : ℚ) := (map_ofNat C 11145).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11232 : derivative ℚ (11232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11232
@[simp] lemma cc11232 : constantCoeff (11232 : PowerSeries ℚ) = 11232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11232
lemma cm11232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11232 : PowerSeries ℚ) * F) = 11232 * coeff m F := by
  have e : (11232 : PowerSeries ℚ) = C (11232 : ℚ) := (map_ofNat C 11232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11500 : derivative ℚ (11500 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11500
@[simp] lemma cc11500 : constantCoeff (11500 : PowerSeries ℚ) = 11500 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11500
lemma cm11500 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11500 : PowerSeries ℚ) * F) = 11500 * coeff m F := by
  have e : (11500 : PowerSeries ℚ) = C (11500 : ℚ) := (map_ofNat C 11500).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11520 : derivative ℚ (11520 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11520
@[simp] lemma cc11520 : constantCoeff (11520 : PowerSeries ℚ) = 11520 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11520
lemma cm11520 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11520 : PowerSeries ℚ) * F) = 11520 * coeff m F := by
  have e : (11520 : PowerSeries ℚ) = C (11520 : ℚ) := (map_ofNat C 11520).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11664 : derivative ℚ (11664 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11664
@[simp] lemma cc11664 : constantCoeff (11664 : PowerSeries ℚ) = 11664 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11664
lemma cm11664 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11664 : PowerSeries ℚ) * F) = 11664 * coeff m F := by
  have e : (11664 : PowerSeries ℚ) = C (11664 : ℚ) := (map_ofNat C 11664).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12023 : derivative ℚ (12023 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12023
@[simp] lemma cc12023 : constantCoeff (12023 : PowerSeries ℚ) = 12023 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12023
lemma cm12023 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12023 : PowerSeries ℚ) * F) = 12023 * coeff m F := by
  have e : (12023 : PowerSeries ℚ) = C (12023 : ℚ) := (map_ofNat C 12023).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12096 : derivative ℚ (12096 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12096
@[simp] lemma cc12096 : constantCoeff (12096 : PowerSeries ℚ) = 12096 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12096
lemma cm12096 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12096 : PowerSeries ℚ) * F) = 12096 * coeff m F := by
  have e : (12096 : PowerSeries ℚ) = C (12096 : ℚ) := (map_ofNat C 12096).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12480 : derivative ℚ (12480 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12480
@[simp] lemma cc12480 : constantCoeff (12480 : PowerSeries ℚ) = 12480 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12480
lemma cm12480 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12480 : PowerSeries ℚ) * F) = 12480 * coeff m F := by
  have e : (12480 : PowerSeries ℚ) = C (12480 : ℚ) := (map_ofNat C 12480).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn12964 : derivative ℚ (12964 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 12964
@[simp] lemma cc12964 : constantCoeff (12964 : PowerSeries ℚ) = 12964 := by simpa using map_natCast (constantCoeff (R := ℚ)) 12964
lemma cm12964 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((12964 : PowerSeries ℚ) * F) = 12964 * coeff m F := by
  have e : (12964 : PowerSeries ℚ) = C (12964 : ℚ) := (map_ofNat C 12964).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13056 : derivative ℚ (13056 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13056
@[simp] lemma cc13056 : constantCoeff (13056 : PowerSeries ℚ) = 13056 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13056
lemma cm13056 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13056 : PowerSeries ℚ) * F) = 13056 * coeff m F := by
  have e : (13056 : PowerSeries ℚ) = C (13056 : ℚ) := (map_ofNat C 13056).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13224 : derivative ℚ (13224 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13224
@[simp] lemma cc13224 : constantCoeff (13224 : PowerSeries ℚ) = 13224 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13224
lemma cm13224 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13224 : PowerSeries ℚ) * F) = 13224 * coeff m F := by
  have e : (13224 : PowerSeries ℚ) = C (13224 : ℚ) := (map_ofNat C 13224).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13230 : derivative ℚ (13230 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13230
@[simp] lemma cc13230 : constantCoeff (13230 : PowerSeries ℚ) = 13230 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13230
lemma cm13230 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13230 : PowerSeries ℚ) * F) = 13230 * coeff m F := by
  have e : (13230 : PowerSeries ℚ) = C (13230 : ℚ) := (map_ofNat C 13230).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13744 : derivative ℚ (13744 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13744
@[simp] lemma cc13744 : constantCoeff (13744 : PowerSeries ℚ) = 13744 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13744
lemma cm13744 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13744 : PowerSeries ℚ) * F) = 13744 * coeff m F := by
  have e : (13744 : PowerSeries ℚ) = C (13744 : ℚ) := (map_ofNat C 13744).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn13843 : derivative ℚ (13843 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 13843
@[simp] lemma cc13843 : constantCoeff (13843 : PowerSeries ℚ) = 13843 := by simpa using map_natCast (constantCoeff (R := ℚ)) 13843
lemma cm13843 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((13843 : PowerSeries ℚ) * F) = 13843 * coeff m F := by
  have e : (13843 : PowerSeries ℚ) = C (13843 : ℚ) := (map_ofNat C 13843).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14184 : derivative ℚ (14184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14184
@[simp] lemma cc14184 : constantCoeff (14184 : PowerSeries ℚ) = 14184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14184
lemma cm14184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14184 : PowerSeries ℚ) * F) = 14184 * coeff m F := by
  have e : (14184 : PowerSeries ℚ) = C (14184 : ℚ) := (map_ofNat C 14184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14742 : derivative ℚ (14742 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14742
@[simp] lemma cc14742 : constantCoeff (14742 : PowerSeries ℚ) = 14742 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14742
lemma cm14742 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14742 : PowerSeries ℚ) * F) = 14742 * coeff m F := by
  have e : (14742 : PowerSeries ℚ) = C (14742 : ℚ) := (map_ofNat C 14742).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15000 : derivative ℚ (15000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15000
@[simp] lemma cc15000 : constantCoeff (15000 : PowerSeries ℚ) = 15000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15000
lemma cm15000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15000 : PowerSeries ℚ) * F) = 15000 * coeff m F := by
  have e : (15000 : PowerSeries ℚ) = C (15000 : ℚ) := (map_ofNat C 15000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15024 : derivative ℚ (15024 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15024
@[simp] lemma cc15024 : constantCoeff (15024 : PowerSeries ℚ) = 15024 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15024
lemma cm15024 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15024 : PowerSeries ℚ) * F) = 15024 * coeff m F := by
  have e : (15024 : PowerSeries ℚ) = C (15024 : ℚ) := (map_ofNat C 15024).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15324 : derivative ℚ (15324 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15324
@[simp] lemma cc15324 : constantCoeff (15324 : PowerSeries ℚ) = 15324 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15324
lemma cm15324 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15324 : PowerSeries ℚ) * F) = 15324 * coeff m F := by
  have e : (15324 : PowerSeries ℚ) = C (15324 : ℚ) := (map_ofNat C 15324).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15696 : derivative ℚ (15696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15696
@[simp] lemma cc15696 : constantCoeff (15696 : PowerSeries ℚ) = 15696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15696
lemma cm15696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15696 : PowerSeries ℚ) * F) = 15696 * coeff m F := by
  have e : (15696 : PowerSeries ℚ) = C (15696 : ℚ) := (map_ofNat C 15696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn16576 : derivative ℚ (16576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 16576
@[simp] lemma cc16576 : constantCoeff (16576 : PowerSeries ℚ) = 16576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 16576
lemma cm16576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((16576 : PowerSeries ℚ) * F) = 16576 * coeff m F := by
  have e : (16576 : PowerSeries ℚ) = C (16576 : ℚ) := (map_ofNat C 16576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn16896 : derivative ℚ (16896 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 16896
@[simp] lemma cc16896 : constantCoeff (16896 : PowerSeries ℚ) = 16896 := by simpa using map_natCast (constantCoeff (R := ℚ)) 16896
lemma cm16896 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((16896 : PowerSeries ℚ) * F) = 16896 * coeff m F := by
  have e : (16896 : PowerSeries ℚ) = C (16896 : ℚ) := (map_ofNat C 16896).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17496 : derivative ℚ (17496 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17496
@[simp] lemma cc17496 : constantCoeff (17496 : PowerSeries ℚ) = 17496 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17496
lemma cm17496 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17496 : PowerSeries ℚ) * F) = 17496 * coeff m F := by
  have e : (17496 : PowerSeries ℚ) = C (17496 : ℚ) := (map_ofNat C 17496).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17640 : derivative ℚ (17640 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17640
@[simp] lemma cc17640 : constantCoeff (17640 : PowerSeries ℚ) = 17640 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17640
lemma cm17640 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17640 : PowerSeries ℚ) * F) = 17640 * coeff m F := by
  have e : (17640 : PowerSeries ℚ) = C (17640 : ℚ) := (map_ofNat C 17640).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18888 : derivative ℚ (18888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18888
@[simp] lemma cc18888 : constantCoeff (18888 : PowerSeries ℚ) = 18888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18888
lemma cm18888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18888 : PowerSeries ℚ) * F) = 18888 * coeff m F := by
  have e : (18888 : PowerSeries ℚ) = C (18888 : ℚ) := (map_ofNat C 18888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19452 : derivative ℚ (19452 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19452
@[simp] lemma cc19452 : constantCoeff (19452 : PowerSeries ℚ) = 19452 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19452
lemma cm19452 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19452 : PowerSeries ℚ) * F) = 19452 * coeff m F := by
  have e : (19452 : PowerSeries ℚ) = C (19452 : ℚ) := (map_ofNat C 19452).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19944 : derivative ℚ (19944 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19944
@[simp] lemma cc19944 : constantCoeff (19944 : PowerSeries ℚ) = 19944 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19944
lemma cm19944 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19944 : PowerSeries ℚ) * F) = 19944 * coeff m F := by
  have e : (19944 : PowerSeries ℚ) = C (19944 : ℚ) := (map_ofNat C 19944).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn20304 : derivative ℚ (20304 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 20304
@[simp] lemma cc20304 : constantCoeff (20304 : PowerSeries ℚ) = 20304 := by simpa using map_natCast (constantCoeff (R := ℚ)) 20304
lemma cm20304 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((20304 : PowerSeries ℚ) * F) = 20304 * coeff m F := by
  have e : (20304 : PowerSeries ℚ) = C (20304 : ℚ) := (map_ofNat C 20304).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn21099 : derivative ℚ (21099 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 21099
@[simp] lemma cc21099 : constantCoeff (21099 : PowerSeries ℚ) = 21099 := by simpa using map_natCast (constantCoeff (R := ℚ)) 21099
lemma cm21099 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((21099 : PowerSeries ℚ) * F) = 21099 * coeff m F := by
  have e : (21099 : PowerSeries ℚ) = C (21099 : ℚ) := (map_ofNat C 21099).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn21888 : derivative ℚ (21888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 21888
@[simp] lemma cc21888 : constantCoeff (21888 : PowerSeries ℚ) = 21888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 21888
lemma cm21888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((21888 : PowerSeries ℚ) * F) = 21888 * coeff m F := by
  have e : (21888 : PowerSeries ℚ) = C (21888 : ℚ) := (map_ofNat C 21888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn23862 : derivative ℚ (23862 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 23862
@[simp] lemma cc23862 : constantCoeff (23862 : PowerSeries ℚ) = 23862 := by simpa using map_natCast (constantCoeff (R := ℚ)) 23862
lemma cm23862 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((23862 : PowerSeries ℚ) * F) = 23862 * coeff m F := by
  have e : (23862 : PowerSeries ℚ) = C (23862 : ℚ) := (map_ofNat C 23862).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn24012 : derivative ℚ (24012 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 24012
@[simp] lemma cc24012 : constantCoeff (24012 : PowerSeries ℚ) = 24012 := by simpa using map_natCast (constantCoeff (R := ℚ)) 24012
lemma cm24012 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((24012 : PowerSeries ℚ) * F) = 24012 * coeff m F := by
  have e : (24012 : PowerSeries ℚ) = C (24012 : ℚ) := (map_ofNat C 24012).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25778 : derivative ℚ (25778 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25778
@[simp] lemma cc25778 : constantCoeff (25778 : PowerSeries ℚ) = 25778 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25778
lemma cm25778 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25778 : PowerSeries ℚ) * F) = 25778 * coeff m F := by
  have e : (25778 : PowerSeries ℚ) = C (25778 : ℚ) := (map_ofNat C 25778).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26860 : derivative ℚ (26860 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26860
@[simp] lemma cc26860 : constantCoeff (26860 : PowerSeries ℚ) = 26860 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26860
lemma cm26860 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26860 : PowerSeries ℚ) * F) = 26860 * coeff m F := by
  have e : (26860 : PowerSeries ℚ) = C (26860 : ℚ) := (map_ofNat C 26860).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn26880 : derivative ℚ (26880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 26880
@[simp] lemma cc26880 : constantCoeff (26880 : PowerSeries ℚ) = 26880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 26880
lemma cm26880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((26880 : PowerSeries ℚ) * F) = 26880 * coeff m F := by
  have e : (26880 : PowerSeries ℚ) = C (26880 : ℚ) := (map_ofNat C 26880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27000 : derivative ℚ (27000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27000
@[simp] lemma cc27000 : constantCoeff (27000 : PowerSeries ℚ) = 27000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27000
lemma cm27000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27000 : PowerSeries ℚ) * F) = 27000 * coeff m F := by
  have e : (27000 : PowerSeries ℚ) = C (27000 : ℚ) := (map_ofNat C 27000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn27848 : derivative ℚ (27848 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 27848
@[simp] lemma cc27848 : constantCoeff (27848 : PowerSeries ℚ) = 27848 := by simpa using map_natCast (constantCoeff (R := ℚ)) 27848
lemma cm27848 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((27848 : PowerSeries ℚ) * F) = 27848 * coeff m F := by
  have e : (27848 : PowerSeries ℚ) = C (27848 : ℚ) := (map_ofNat C 27848).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28260 : derivative ℚ (28260 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28260
@[simp] lemma cc28260 : constantCoeff (28260 : PowerSeries ℚ) = 28260 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28260
lemma cm28260 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28260 : PowerSeries ℚ) * F) = 28260 * coeff m F := by
  have e : (28260 : PowerSeries ℚ) = C (28260 : ℚ) := (map_ofNat C 28260).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28377 : derivative ℚ (28377 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28377
@[simp] lemma cc28377 : constantCoeff (28377 : PowerSeries ℚ) = 28377 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28377
lemma cm28377 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28377 : PowerSeries ℚ) * F) = 28377 * coeff m F := by
  have e : (28377 : PowerSeries ℚ) = C (28377 : ℚ) := (map_ofNat C 28377).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28672 : derivative ℚ (28672 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28672
@[simp] lemma cc28672 : constantCoeff (28672 : PowerSeries ℚ) = 28672 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28672
lemma cm28672 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28672 : PowerSeries ℚ) * F) = 28672 * coeff m F := by
  have e : (28672 : PowerSeries ℚ) = C (28672 : ℚ) := (map_ofNat C 28672).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29312 : derivative ℚ (29312 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29312
@[simp] lemma cc29312 : constantCoeff (29312 : PowerSeries ℚ) = 29312 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29312
lemma cm29312 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29312 : PowerSeries ℚ) * F) = 29312 * coeff m F := by
  have e : (29312 : PowerSeries ℚ) = C (29312 : ℚ) := (map_ofNat C 29312).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30456 : derivative ℚ (30456 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30456
@[simp] lemma cc30456 : constantCoeff (30456 : PowerSeries ℚ) = 30456 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30456
lemma cm30456 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30456 : PowerSeries ℚ) * F) = 30456 * coeff m F := by
  have e : (30456 : PowerSeries ℚ) = C (30456 : ℚ) := (map_ofNat C 30456).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30636 : derivative ℚ (30636 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30636
@[simp] lemma cc30636 : constantCoeff (30636 : PowerSeries ℚ) = 30636 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30636
lemma cm30636 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30636 : PowerSeries ℚ) * F) = 30636 * coeff m F := by
  have e : (30636 : PowerSeries ℚ) = C (30636 : ℚ) := (map_ofNat C 30636).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn30856 : derivative ℚ (30856 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 30856
@[simp] lemma cc30856 : constantCoeff (30856 : PowerSeries ℚ) = 30856 := by simpa using map_natCast (constantCoeff (R := ℚ)) 30856
lemma cm30856 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((30856 : PowerSeries ℚ) * F) = 30856 * coeff m F := by
  have e : (30856 : PowerSeries ℚ) = C (30856 : ℚ) := (map_ofNat C 30856).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn34560 : derivative ℚ (34560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 34560
@[simp] lemma cc34560 : constantCoeff (34560 : PowerSeries ℚ) = 34560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 34560
lemma cm34560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((34560 : PowerSeries ℚ) * F) = 34560 * coeff m F := by
  have e : (34560 : PowerSeries ℚ) = C (34560 : ℚ) := (map_ofNat C 34560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn35992 : derivative ℚ (35992 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 35992
@[simp] lemma cc35992 : constantCoeff (35992 : PowerSeries ℚ) = 35992 := by simpa using map_natCast (constantCoeff (R := ℚ)) 35992
lemma cm35992 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((35992 : PowerSeries ℚ) * F) = 35992 * coeff m F := by
  have e : (35992 : PowerSeries ℚ) = C (35992 : ℚ) := (map_ofNat C 35992).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37008 : derivative ℚ (37008 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37008
@[simp] lemma cc37008 : constantCoeff (37008 : PowerSeries ℚ) = 37008 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37008
lemma cm37008 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37008 : PowerSeries ℚ) * F) = 37008 * coeff m F := by
  have e : (37008 : PowerSeries ℚ) = C (37008 : ℚ) := (map_ofNat C 37008).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn38880 : derivative ℚ (38880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 38880
@[simp] lemma cc38880 : constantCoeff (38880 : PowerSeries ℚ) = 38880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 38880
lemma cm38880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((38880 : PowerSeries ℚ) * F) = 38880 * coeff m F := by
  have e : (38880 : PowerSeries ℚ) = C (38880 : ℚ) := (map_ofNat C 38880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn38904 : derivative ℚ (38904 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 38904
@[simp] lemma cc38904 : constantCoeff (38904 : PowerSeries ℚ) = 38904 := by simpa using map_natCast (constantCoeff (R := ℚ)) 38904
lemma cm38904 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((38904 : PowerSeries ℚ) * F) = 38904 * coeff m F := by
  have e : (38904 : PowerSeries ℚ) = C (38904 : ℚ) := (map_ofNat C 38904).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn39672 : derivative ℚ (39672 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 39672
@[simp] lemma cc39672 : constantCoeff (39672 : PowerSeries ℚ) = 39672 := by simpa using map_natCast (constantCoeff (R := ℚ)) 39672
lemma cm39672 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((39672 : PowerSeries ℚ) * F) = 39672 * coeff m F := by
  have e : (39672 : PowerSeries ℚ) = C (39672 : ℚ) := (map_ofNat C 39672).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn39696 : derivative ℚ (39696 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 39696
@[simp] lemma cc39696 : constantCoeff (39696 : PowerSeries ℚ) = 39696 := by simpa using map_natCast (constantCoeff (R := ℚ)) 39696
lemma cm39696 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((39696 : PowerSeries ℚ) * F) = 39696 * coeff m F := by
  have e : (39696 : PowerSeries ℚ) = C (39696 : ℚ) := (map_ofNat C 39696).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn39888 : derivative ℚ (39888 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 39888
@[simp] lemma cc39888 : constantCoeff (39888 : PowerSeries ℚ) = 39888 := by simpa using map_natCast (constantCoeff (R := ℚ)) 39888
lemma cm39888 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((39888 : PowerSeries ℚ) * F) = 39888 * coeff m F := by
  have e : (39888 : PowerSeries ℚ) = C (39888 : ℚ) := (map_ofNat C 39888).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn40152 : derivative ℚ (40152 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 40152
@[simp] lemma cc40152 : constantCoeff (40152 : PowerSeries ℚ) = 40152 := by simpa using map_natCast (constantCoeff (R := ℚ)) 40152
lemma cm40152 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((40152 : PowerSeries ℚ) * F) = 40152 * coeff m F := by
  have e : (40152 : PowerSeries ℚ) = C (40152 : ℚ) := (map_ofNat C 40152).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn41040 : derivative ℚ (41040 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 41040
@[simp] lemma cc41040 : constantCoeff (41040 : PowerSeries ℚ) = 41040 := by simpa using map_natCast (constantCoeff (R := ℚ)) 41040
lemma cm41040 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((41040 : PowerSeries ℚ) * F) = 41040 * coeff m F := by
  have e : (41040 : PowerSeries ℚ) = C (41040 : ℚ) := (map_ofNat C 41040).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn43604 : derivative ℚ (43604 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 43604
@[simp] lemma cc43604 : constantCoeff (43604 : PowerSeries ℚ) = 43604 := by simpa using map_natCast (constantCoeff (R := ℚ)) 43604
lemma cm43604 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((43604 : PowerSeries ℚ) * F) = 43604 * coeff m F := by
  have e : (43604 : PowerSeries ℚ) = C (43604 : ℚ) := (map_ofNat C 43604).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn43776 : derivative ℚ (43776 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 43776
@[simp] lemma cc43776 : constantCoeff (43776 : PowerSeries ℚ) = 43776 := by simpa using map_natCast (constantCoeff (R := ℚ)) 43776
lemma cm43776 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((43776 : PowerSeries ℚ) * F) = 43776 * coeff m F := by
  have e : (43776 : PowerSeries ℚ) = C (43776 : ℚ) := (map_ofNat C 43776).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn44940 : derivative ℚ (44940 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 44940
@[simp] lemma cc44940 : constantCoeff (44940 : PowerSeries ℚ) = 44940 := by simpa using map_natCast (constantCoeff (R := ℚ)) 44940
lemma cm44940 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((44940 : PowerSeries ℚ) * F) = 44940 * coeff m F := by
  have e : (44940 : PowerSeries ℚ) = C (44940 : ℚ) := (map_ofNat C 44940).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn45000 : derivative ℚ (45000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 45000
@[simp] lemma cc45000 : constantCoeff (45000 : PowerSeries ℚ) = 45000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 45000
lemma cm45000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((45000 : PowerSeries ℚ) * F) = 45000 * coeff m F := by
  have e : (45000 : PowerSeries ℚ) = C (45000 : ℚ) := (map_ofNat C 45000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn46554 : derivative ℚ (46554 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 46554
@[simp] lemma cc46554 : constantCoeff (46554 : PowerSeries ℚ) = 46554 := by simpa using map_natCast (constantCoeff (R := ℚ)) 46554
lemma cm46554 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((46554 : PowerSeries ℚ) * F) = 46554 * coeff m F := by
  have e : (46554 : PowerSeries ℚ) = C (46554 : ℚ) := (map_ofNat C 46554).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn46688 : derivative ℚ (46688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 46688
@[simp] lemma cc46688 : constantCoeff (46688 : PowerSeries ℚ) = 46688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 46688
lemma cm46688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((46688 : PowerSeries ℚ) * F) = 46688 * coeff m F := by
  have e : (46688 : PowerSeries ℚ) = C (46688 : ℚ) := (map_ofNat C 46688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn47736 : derivative ℚ (47736 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 47736
@[simp] lemma cc47736 : constantCoeff (47736 : PowerSeries ℚ) = 47736 := by simpa using map_natCast (constantCoeff (R := ℚ)) 47736
lemma cm47736 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((47736 : PowerSeries ℚ) * F) = 47736 * coeff m F := by
  have e : (47736 : PowerSeries ℚ) = C (47736 : ℚ) := (map_ofNat C 47736).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn48135 : derivative ℚ (48135 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 48135
@[simp] lemma cc48135 : constantCoeff (48135 : PowerSeries ℚ) = 48135 := by simpa using map_natCast (constantCoeff (R := ℚ)) 48135
lemma cm48135 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((48135 : PowerSeries ℚ) * F) = 48135 * coeff m F := by
  have e : (48135 : PowerSeries ℚ) = C (48135 : ℚ) := (map_ofNat C 48135).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn49920 : derivative ℚ (49920 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 49920
@[simp] lemma cc49920 : constantCoeff (49920 : PowerSeries ℚ) = 49920 := by simpa using map_natCast (constantCoeff (R := ℚ)) 49920
lemma cm49920 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((49920 : PowerSeries ℚ) * F) = 49920 * coeff m F := by
  have e : (49920 : PowerSeries ℚ) = C (49920 : ℚ) := (map_ofNat C 49920).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn50112 : derivative ℚ (50112 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 50112
@[simp] lemma cc50112 : constantCoeff (50112 : PowerSeries ℚ) = 50112 := by simpa using map_natCast (constantCoeff (R := ℚ)) 50112
lemma cm50112 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((50112 : PowerSeries ℚ) * F) = 50112 * coeff m F := by
  have e : (50112 : PowerSeries ℚ) = C (50112 : ℚ) := (map_ofNat C 50112).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn50872 : derivative ℚ (50872 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 50872
@[simp] lemma cc50872 : constantCoeff (50872 : PowerSeries ℚ) = 50872 := by simpa using map_natCast (constantCoeff (R := ℚ)) 50872
lemma cm50872 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((50872 : PowerSeries ℚ) * F) = 50872 * coeff m F := by
  have e : (50872 : PowerSeries ℚ) = C (50872 : ℚ) := (map_ofNat C 50872).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn56664 : derivative ℚ (56664 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 56664
@[simp] lemma cc56664 : constantCoeff (56664 : PowerSeries ℚ) = 56664 := by simpa using map_natCast (constantCoeff (R := ℚ)) 56664
lemma cm56664 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((56664 : PowerSeries ℚ) * F) = 56664 * coeff m F := by
  have e : (56664 : PowerSeries ℚ) = C (56664 : ℚ) := (map_ofNat C 56664).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60072 : derivative ℚ (60072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60072
@[simp] lemma cc60072 : constantCoeff (60072 : PowerSeries ℚ) = 60072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60072
lemma cm60072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60072 : PowerSeries ℚ) * F) = 60072 * coeff m F := by
  have e : (60072 : PowerSeries ℚ) = C (60072 : ℚ) := (map_ofNat C 60072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60264 : derivative ℚ (60264 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60264
@[simp] lemma cc60264 : constantCoeff (60264 : PowerSeries ℚ) = 60264 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60264
lemma cm60264 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60264 : PowerSeries ℚ) * F) = 60264 * coeff m F := by
  have e : (60264 : PowerSeries ℚ) = C (60264 : ℚ) := (map_ofNat C 60264).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn60928 : derivative ℚ (60928 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 60928
@[simp] lemma cc60928 : constantCoeff (60928 : PowerSeries ℚ) = 60928 := by simpa using map_natCast (constantCoeff (R := ℚ)) 60928
lemma cm60928 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((60928 : PowerSeries ℚ) * F) = 60928 * coeff m F := by
  have e : (60928 : PowerSeries ℚ) = C (60928 : ℚ) := (map_ofNat C 60928).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn61272 : derivative ℚ (61272 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 61272
@[simp] lemma cc61272 : constantCoeff (61272 : PowerSeries ℚ) = 61272 := by simpa using map_natCast (constantCoeff (R := ℚ)) 61272
lemma cm61272 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((61272 : PowerSeries ℚ) * F) = 61272 * coeff m F := by
  have e : (61272 : PowerSeries ℚ) = C (61272 : ℚ) := (map_ofNat C 61272).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn62208 : derivative ℚ (62208 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 62208
@[simp] lemma cc62208 : constantCoeff (62208 : PowerSeries ℚ) = 62208 := by simpa using map_natCast (constantCoeff (R := ℚ)) 62208
lemma cm62208 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((62208 : PowerSeries ℚ) * F) = 62208 * coeff m F := by
  have e : (62208 : PowerSeries ℚ) = C (62208 : ℚ) := (map_ofNat C 62208).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64800 : derivative ℚ (64800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64800
@[simp] lemma cc64800 : constantCoeff (64800 : PowerSeries ℚ) = 64800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64800
lemma cm64800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64800 : PowerSeries ℚ) * F) = 64800 * coeff m F := by
  have e : (64800 : PowerSeries ℚ) = C (64800 : ℚ) := (map_ofNat C 64800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn64831 : derivative ℚ (64831 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 64831
@[simp] lemma cc64831 : constantCoeff (64831 : PowerSeries ℚ) = 64831 := by simpa using map_natCast (constantCoeff (R := ℚ)) 64831
lemma cm64831 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((64831 : PowerSeries ℚ) * F) = 64831 * coeff m F := by
  have e : (64831 : PowerSeries ℚ) = C (64831 : ℚ) := (map_ofNat C 64831).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn67728 : derivative ℚ (67728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 67728
@[simp] lemma cc67728 : constantCoeff (67728 : PowerSeries ℚ) = 67728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 67728
lemma cm67728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((67728 : PowerSeries ℚ) * F) = 67728 * coeff m F := by
  have e : (67728 : PowerSeries ℚ) = C (67728 : ℚ) := (map_ofNat C 67728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn69120 : derivative ℚ (69120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 69120
@[simp] lemma cc69120 : constantCoeff (69120 : PowerSeries ℚ) = 69120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 69120
lemma cm69120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((69120 : PowerSeries ℚ) * F) = 69120 * coeff m F := by
  have e : (69120 : PowerSeries ℚ) = C (69120 : ℚ) := (map_ofNat C 69120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn70094 : derivative ℚ (70094 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 70094
@[simp] lemma cc70094 : constantCoeff (70094 : PowerSeries ℚ) = 70094 := by simpa using map_natCast (constantCoeff (R := ℚ)) 70094
lemma cm70094 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((70094 : PowerSeries ℚ) * F) = 70094 * coeff m F := by
  have e : (70094 : PowerSeries ℚ) = C (70094 : ℚ) := (map_ofNat C 70094).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn71952 : derivative ℚ (71952 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 71952
@[simp] lemma cc71952 : constantCoeff (71952 : PowerSeries ℚ) = 71952 := by simpa using map_natCast (constantCoeff (R := ℚ)) 71952
lemma cm71952 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((71952 : PowerSeries ℚ) * F) = 71952 * coeff m F := by
  have e : (71952 : PowerSeries ℚ) = C (71952 : ℚ) := (map_ofNat C 71952).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn73012 : derivative ℚ (73012 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 73012
@[simp] lemma cc73012 : constantCoeff (73012 : PowerSeries ℚ) = 73012 := by simpa using map_natCast (constantCoeff (R := ℚ)) 73012
lemma cm73012 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((73012 : PowerSeries ℚ) * F) = 73012 * coeff m F := by
  have e : (73012 : PowerSeries ℚ) = C (73012 : ℚ) := (map_ofNat C 73012).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn75000 : derivative ℚ (75000 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 75000
@[simp] lemma cc75000 : constantCoeff (75000 : PowerSeries ℚ) = 75000 := by simpa using map_natCast (constantCoeff (R := ℚ)) 75000
lemma cm75000 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((75000 : PowerSeries ℚ) * F) = 75000 * coeff m F := by
  have e : (75000 : PowerSeries ℚ) = C (75000 : ℚ) := (map_ofNat C 75000).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn77808 : derivative ℚ (77808 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 77808
@[simp] lemma cc77808 : constantCoeff (77808 : PowerSeries ℚ) = 77808 := by simpa using map_natCast (constantCoeff (R := ℚ)) 77808
lemma cm77808 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((77808 : PowerSeries ℚ) * F) = 77808 * coeff m F := by
  have e : (77808 : PowerSeries ℚ) = C (77808 : ℚ) := (map_ofNat C 77808).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn79356 : derivative ℚ (79356 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 79356
@[simp] lemma cc79356 : constantCoeff (79356 : PowerSeries ℚ) = 79356 := by simpa using map_natCast (constantCoeff (R := ℚ)) 79356
lemma cm79356 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((79356 : PowerSeries ℚ) * F) = 79356 * coeff m F := by
  have e : (79356 : PowerSeries ℚ) = C (79356 : ℚ) := (map_ofNat C 79356).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn81060 : derivative ℚ (81060 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 81060
@[simp] lemma cc81060 : constantCoeff (81060 : PowerSeries ℚ) = 81060 := by simpa using map_natCast (constantCoeff (R := ℚ)) 81060
lemma cm81060 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((81060 : PowerSeries ℚ) * F) = 81060 * coeff m F := by
  have e : (81060 : PowerSeries ℚ) = C (81060 : ℚ) := (map_ofNat C 81060).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn89880 : derivative ℚ (89880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 89880
@[simp] lemma cc89880 : constantCoeff (89880 : PowerSeries ℚ) = 89880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 89880
lemma cm89880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((89880 : PowerSeries ℚ) * F) = 89880 * coeff m F := by
  have e : (89880 : PowerSeries ℚ) = C (89880 : ℚ) := (map_ofNat C 89880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn93312 : derivative ℚ (93312 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 93312
@[simp] lemma cc93312 : constantCoeff (93312 : PowerSeries ℚ) = 93312 := by simpa using map_natCast (constantCoeff (R := ℚ)) 93312
lemma cm93312 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((93312 : PowerSeries ℚ) * F) = 93312 * coeff m F := by
  have e : (93312 : PowerSeries ℚ) = C (93312 : ℚ) := (map_ofNat C 93312).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn95785 : derivative ℚ (95785 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 95785
@[simp] lemma cc95785 : constantCoeff (95785 : PowerSeries ℚ) = 95785 := by simpa using map_natCast (constantCoeff (R := ℚ)) 95785
lemma cm95785 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((95785 : PowerSeries ℚ) * F) = 95785 * coeff m F := by
  have e : (95785 : PowerSeries ℚ) = C (95785 : ℚ) := (map_ofNat C 95785).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn102072 : derivative ℚ (102072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 102072
@[simp] lemma cc102072 : constantCoeff (102072 : PowerSeries ℚ) = 102072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 102072
lemma cm102072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((102072 : PowerSeries ℚ) * F) = 102072 * coeff m F := by
  have e : (102072 : PowerSeries ℚ) = C (102072 : ℚ) := (map_ofNat C 102072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn103680 : derivative ℚ (103680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 103680
@[simp] lemma cc103680 : constantCoeff (103680 : PowerSeries ℚ) = 103680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 103680
lemma cm103680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((103680 : PowerSeries ℚ) * F) = 103680 * coeff m F := by
  have e : (103680 : PowerSeries ℚ) = C (103680 : ℚ) := (map_ofNat C 103680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn104706 : derivative ℚ (104706 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 104706
@[simp] lemma cc104706 : constantCoeff (104706 : PowerSeries ℚ) = 104706 := by simpa using map_natCast (constantCoeff (R := ℚ)) 104706
lemma cm104706 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((104706 : PowerSeries ℚ) * F) = 104706 * coeff m F := by
  have e : (104706 : PowerSeries ℚ) = C (104706 : ℚ) := (map_ofNat C 104706).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn108096 : derivative ℚ (108096 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 108096
@[simp] lemma cc108096 : constantCoeff (108096 : PowerSeries ℚ) = 108096 := by simpa using map_natCast (constantCoeff (R := ℚ)) 108096
lemma cm108096 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((108096 : PowerSeries ℚ) * F) = 108096 * coeff m F := by
  have e : (108096 : PowerSeries ℚ) = C (108096 : ℚ) := (map_ofNat C 108096).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn109440 : derivative ℚ (109440 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 109440
@[simp] lemma cc109440 : constantCoeff (109440 : PowerSeries ℚ) = 109440 := by simpa using map_natCast (constantCoeff (R := ℚ)) 109440
lemma cm109440 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((109440 : PowerSeries ℚ) * F) = 109440 * coeff m F := by
  have e : (109440 : PowerSeries ℚ) = C (109440 : ℚ) := (map_ofNat C 109440).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn111360 : derivative ℚ (111360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 111360
@[simp] lemma cc111360 : constantCoeff (111360 : PowerSeries ℚ) = 111360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 111360
lemma cm111360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((111360 : PowerSeries ℚ) * F) = 111360 * coeff m F := by
  have e : (111360 : PowerSeries ℚ) = C (111360 : ℚ) := (map_ofNat C 111360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn115244 : derivative ℚ (115244 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 115244
@[simp] lemma cc115244 : constantCoeff (115244 : PowerSeries ℚ) = 115244 := by simpa using map_natCast (constantCoeff (R := ℚ)) 115244
lemma cm115244 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((115244 : PowerSeries ℚ) * F) = 115244 * coeff m F := by
  have e : (115244 : PowerSeries ℚ) = C (115244 : ℚ) := (map_ofNat C 115244).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn120456 : derivative ℚ (120456 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 120456
@[simp] lemma cc120456 : constantCoeff (120456 : PowerSeries ℚ) = 120456 := by simpa using map_natCast (constantCoeff (R := ℚ)) 120456
lemma cm120456 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((120456 : PowerSeries ℚ) * F) = 120456 * coeff m F := by
  have e : (120456 : PowerSeries ℚ) = C (120456 : ℚ) := (map_ofNat C 120456).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn121396 : derivative ℚ (121396 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 121396
@[simp] lemma cc121396 : constantCoeff (121396 : PowerSeries ℚ) = 121396 := by simpa using map_natCast (constantCoeff (R := ℚ)) 121396
lemma cm121396 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((121396 : PowerSeries ℚ) * F) = 121396 * coeff m F := by
  have e : (121396 : PowerSeries ℚ) = C (121396 : ℚ) := (map_ofNat C 121396).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn123424 : derivative ℚ (123424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 123424
@[simp] lemma cc123424 : constantCoeff (123424 : PowerSeries ℚ) = 123424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 123424
lemma cm123424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((123424 : PowerSeries ℚ) * F) = 123424 * coeff m F := by
  have e : (123424 : PowerSeries ℚ) = C (123424 : ℚ) := (map_ofNat C 123424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn127679 : derivative ℚ (127679 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 127679
@[simp] lemma cc127679 : constantCoeff (127679 : PowerSeries ℚ) = 127679 := by simpa using map_natCast (constantCoeff (R := ℚ)) 127679
lemma cm127679 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((127679 : PowerSeries ℚ) * F) = 127679 * coeff m F := by
  have e : (127679 : PowerSeries ℚ) = C (127679 : ℚ) := (map_ofNat C 127679).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn127800 : derivative ℚ (127800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 127800
@[simp] lemma cc127800 : constantCoeff (127800 : PowerSeries ℚ) = 127800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 127800
lemma cm127800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((127800 : PowerSeries ℚ) * F) = 127800 * coeff m F := by
  have e : (127800 : PowerSeries ℚ) = C (127800 : ℚ) := (map_ofNat C 127800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn134820 : derivative ℚ (134820 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 134820
@[simp] lemma cc134820 : constantCoeff (134820 : PowerSeries ℚ) = 134820 := by simpa using map_natCast (constantCoeff (R := ℚ)) 134820
lemma cm134820 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((134820 : PowerSeries ℚ) * F) = 134820 * coeff m F := by
  have e : (134820 : PowerSeries ℚ) = C (134820 : ℚ) := (map_ofNat C 134820).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn143544 : derivative ℚ (143544 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 143544
@[simp] lemma cc143544 : constantCoeff (143544 : PowerSeries ℚ) = 143544 := by simpa using map_natCast (constantCoeff (R := ℚ)) 143544
lemma cm143544 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((143544 : PowerSeries ℚ) * F) = 143544 * coeff m F := by
  have e : (143544 : PowerSeries ℚ) = C (143544 : ℚ) := (map_ofNat C 143544).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn146772 : derivative ℚ (146772 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 146772
@[simp] lemma cc146772 : constantCoeff (146772 : PowerSeries ℚ) = 146772 := by simpa using map_natCast (constantCoeff (R := ℚ)) 146772
lemma cm146772 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((146772 : PowerSeries ℚ) * F) = 146772 * coeff m F := by
  have e : (146772 : PowerSeries ℚ) = C (146772 : ℚ) := (map_ofNat C 146772).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn149544 : derivative ℚ (149544 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 149544
@[simp] lemma cc149544 : constantCoeff (149544 : PowerSeries ℚ) = 149544 := by simpa using map_natCast (constantCoeff (R := ℚ)) 149544
lemma cm149544 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((149544 : PowerSeries ℚ) * F) = 149544 * coeff m F := by
  have e : (149544 : PowerSeries ℚ) = C (149544 : ℚ) := (map_ofNat C 149544).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn160608 : derivative ℚ (160608 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 160608
@[simp] lemma cc160608 : constantCoeff (160608 : PowerSeries ℚ) = 160608 := by simpa using map_natCast (constantCoeff (R := ℚ)) 160608
lemma cm160608 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((160608 : PowerSeries ℚ) * F) = 160608 * coeff m F := by
  have e : (160608 : PowerSeries ℚ) = C (160608 : ℚ) := (map_ofNat C 160608).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn175200 : derivative ℚ (175200 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 175200
@[simp] lemma cc175200 : constantCoeff (175200 : PowerSeries ℚ) = 175200 := by simpa using map_natCast (constantCoeff (R := ℚ)) 175200
lemma cm175200 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((175200 : PowerSeries ℚ) * F) = 175200 * coeff m F := by
  have e : (175200 : PowerSeries ℚ) = C (175200 : ℚ) := (map_ofNat C 175200).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn178686 : derivative ℚ (178686 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 178686
@[simp] lemma cc178686 : constantCoeff (178686 : PowerSeries ℚ) = 178686 := by simpa using map_natCast (constantCoeff (R := ℚ)) 178686
lemma cm178686 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((178686 : PowerSeries ℚ) * F) = 178686 * coeff m F := by
  have e : (178686 : PowerSeries ℚ) = C (178686 : ℚ) := (map_ofNat C 178686).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn181434 : derivative ℚ (181434 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 181434
@[simp] lemma cc181434 : constantCoeff (181434 : PowerSeries ℚ) = 181434 := by simpa using map_natCast (constantCoeff (R := ℚ)) 181434
lemma cm181434 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((181434 : PowerSeries ℚ) * F) = 181434 * coeff m F := by
  have e : (181434 : PowerSeries ℚ) = C (181434 : ℚ) := (map_ofNat C 181434).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn187940 : derivative ℚ (187940 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 187940
@[simp] lemma cc187940 : constantCoeff (187940 : PowerSeries ℚ) = 187940 := by simpa using map_natCast (constantCoeff (R := ℚ)) 187940
lemma cm187940 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((187940 : PowerSeries ℚ) * F) = 187940 * coeff m F := by
  have e : (187940 : PowerSeries ℚ) = C (187940 : ℚ) := (map_ofNat C 187940).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn226948 : derivative ℚ (226948 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 226948
@[simp] lemma cc226948 : constantCoeff (226948 : PowerSeries ℚ) = 226948 := by simpa using map_natCast (constantCoeff (R := ℚ)) 226948
lemma cm226948 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((226948 : PowerSeries ℚ) * F) = 226948 * coeff m F := by
  have e : (226948 : PowerSeries ℚ) = C (226948 : ℚ) := (map_ofNat C 226948).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn232416 : derivative ℚ (232416 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 232416
@[simp] lemma cc232416 : constantCoeff (232416 : PowerSeries ℚ) = 232416 := by simpa using map_natCast (constantCoeff (R := ℚ)) 232416
lemma cm232416 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((232416 : PowerSeries ℚ) * F) = 232416 * coeff m F := by
  have e : (232416 : PowerSeries ℚ) = C (232416 : ℚ) := (map_ofNat C 232416).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn238068 : derivative ℚ (238068 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 238068
@[simp] lemma cc238068 : constantCoeff (238068 : PowerSeries ℚ) = 238068 := by simpa using map_natCast (constantCoeff (R := ℚ)) 238068
lemma cm238068 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((238068 : PowerSeries ℚ) * F) = 238068 * coeff m F := by
  have e : (238068 : PowerSeries ℚ) = C (238068 : ℚ) := (map_ofNat C 238068).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn248953 : derivative ℚ (248953 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 248953
@[simp] lemma cc248953 : constantCoeff (248953 : PowerSeries ℚ) = 248953 := by simpa using map_natCast (constantCoeff (R := ℚ)) 248953
lemma cm248953 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((248953 : PowerSeries ℚ) * F) = 248953 * coeff m F := by
  have e : (248953 : PowerSeries ℚ) = C (248953 : ℚ) := (map_ofNat C 248953).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn252360 : derivative ℚ (252360 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 252360
@[simp] lemma cc252360 : constantCoeff (252360 : PowerSeries ℚ) = 252360 := by simpa using map_natCast (constantCoeff (R := ℚ)) 252360
lemma cm252360 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((252360 : PowerSeries ℚ) * F) = 252360 * coeff m F := by
  have e : (252360 : PowerSeries ℚ) = C (252360 : ℚ) := (map_ofNat C 252360).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn262144 : derivative ℚ (262144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 262144
@[simp] lemma cc262144 : constantCoeff (262144 : PowerSeries ℚ) = 262144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 262144
lemma cm262144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((262144 : PowerSeries ℚ) * F) = 262144 * coeff m F := by
  have e : (262144 : PowerSeries ℚ) = C (262144 : ℚ) := (map_ofNat C 262144).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn271080 : derivative ℚ (271080 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 271080
@[simp] lemma cc271080 : constantCoeff (271080 : PowerSeries ℚ) = 271080 := by simpa using map_natCast (constantCoeff (R := ℚ)) 271080
lemma cm271080 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((271080 : PowerSeries ℚ) * F) = 271080 * coeff m F := by
  have e : (271080 : PowerSeries ℚ) = C (271080 : ℚ) := (map_ofNat C 271080).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn287808 : derivative ℚ (287808 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 287808
@[simp] lemma cc287808 : constantCoeff (287808 : PowerSeries ℚ) = 287808 := by simpa using map_natCast (constantCoeff (R := ℚ)) 287808
lemma cm287808 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((287808 : PowerSeries ℚ) * F) = 287808 * coeff m F := by
  have e : (287808 : PowerSeries ℚ) = C (287808 : ℚ) := (map_ofNat C 287808).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn289656 : derivative ℚ (289656 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 289656
@[simp] lemma cc289656 : constantCoeff (289656 : PowerSeries ℚ) = 289656 := by simpa using map_natCast (constantCoeff (R := ℚ)) 289656
lemma cm289656 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((289656 : PowerSeries ℚ) * F) = 289656 * coeff m F := by
  have e : (289656 : PowerSeries ℚ) = C (289656 : ℚ) := (map_ofNat C 289656).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn293544 : derivative ℚ (293544 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 293544
@[simp] lemma cc293544 : constantCoeff (293544 : PowerSeries ℚ) = 293544 := by simpa using map_natCast (constantCoeff (R := ℚ)) 293544
lemma cm293544 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((293544 : PowerSeries ℚ) * F) = 293544 * coeff m F := by
  have e : (293544 : PowerSeries ℚ) = C (293544 : ℚ) := (map_ofNat C 293544).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn301560 : derivative ℚ (301560 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 301560
@[simp] lemma cc301560 : constantCoeff (301560 : PowerSeries ℚ) = 301560 := by simpa using map_natCast (constantCoeff (R := ℚ)) 301560
lemma cm301560 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((301560 : PowerSeries ℚ) * F) = 301560 * coeff m F := by
  have e : (301560 : PowerSeries ℚ) = C (301560 : ℚ) := (map_ofNat C 301560).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn301896 : derivative ℚ (301896 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 301896
@[simp] lemma cc301896 : constantCoeff (301896 : PowerSeries ℚ) = 301896 := by simpa using map_natCast (constantCoeff (R := ℚ)) 301896
lemma cm301896 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((301896 : PowerSeries ℚ) * F) = 301896 * coeff m F := by
  have e : (301896 : PowerSeries ℚ) = C (301896 : ℚ) := (map_ofNat C 301896).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn329832 : derivative ℚ (329832 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 329832
@[simp] lemma cc329832 : constantCoeff (329832 : PowerSeries ℚ) = 329832 := by simpa using map_natCast (constantCoeff (R := ℚ)) 329832
lemma cm329832 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((329832 : PowerSeries ℚ) * F) = 329832 * coeff m F := by
  have e : (329832 : PowerSeries ℚ) = C (329832 : ℚ) := (map_ofNat C 329832).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn338640 : derivative ℚ (338640 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 338640
@[simp] lemma cc338640 : constantCoeff (338640 : PowerSeries ℚ) = 338640 := by simpa using map_natCast (constantCoeff (R := ℚ)) 338640
lemma cm338640 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((338640 : PowerSeries ℚ) * F) = 338640 * coeff m F := by
  have e : (338640 : PowerSeries ℚ) = C (338640 : ℚ) := (map_ofNat C 338640).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn339012 : derivative ℚ (339012 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 339012
@[simp] lemma cc339012 : constantCoeff (339012 : PowerSeries ℚ) = 339012 := by simpa using map_natCast (constantCoeff (R := ℚ)) 339012
lemma cm339012 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((339012 : PowerSeries ℚ) * F) = 339012 * coeff m F := by
  have e : (339012 : PowerSeries ℚ) = C (339012 : ℚ) := (map_ofNat C 339012).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn352356 : derivative ℚ (352356 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 352356
@[simp] lemma cc352356 : constantCoeff (352356 : PowerSeries ℚ) = 352356 := by simpa using map_natCast (constantCoeff (R := ℚ)) 352356
lemma cm352356 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((352356 : PowerSeries ℚ) * F) = 352356 * coeff m F := by
  have e : (352356 : PowerSeries ℚ) = C (352356 : ℚ) := (map_ofNat C 352356).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn353732 : derivative ℚ (353732 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 353732
@[simp] lemma cc353732 : constantCoeff (353732 : PowerSeries ℚ) = 353732 := by simpa using map_natCast (constantCoeff (R := ℚ)) 353732
lemma cm353732 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((353732 : PowerSeries ℚ) * F) = 353732 * coeff m F := by
  have e : (353732 : PowerSeries ℚ) = C (353732 : ℚ) := (map_ofNat C 353732).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn355104 : derivative ℚ (355104 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 355104
@[simp] lemma cc355104 : constantCoeff (355104 : PowerSeries ℚ) = 355104 := by simpa using map_natCast (constantCoeff (R := ℚ)) 355104
lemma cm355104 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((355104 : PowerSeries ℚ) * F) = 355104 * coeff m F := by
  have e : (355104 : PowerSeries ℚ) = C (355104 : ℚ) := (map_ofNat C 355104).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn357572 : derivative ℚ (357572 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 357572
@[simp] lemma cc357572 : constantCoeff (357572 : PowerSeries ℚ) = 357572 := by simpa using map_natCast (constantCoeff (R := ℚ)) 357572
lemma cm357572 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((357572 : PowerSeries ℚ) * F) = 357572 * coeff m F := by
  have e : (357572 : PowerSeries ℚ) = C (357572 : ℚ) := (map_ofNat C 357572).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn362880 : derivative ℚ (362880 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 362880
@[simp] lemma cc362880 : constantCoeff (362880 : PowerSeries ℚ) = 362880 := by simpa using map_natCast (constantCoeff (R := ℚ)) 362880
lemma cm362880 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((362880 : PowerSeries ℚ) * F) = 362880 * coeff m F := by
  have e : (362880 : PowerSeries ℚ) = C (362880 : ℚ) := (map_ofNat C 362880).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn365568 : derivative ℚ (365568 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 365568
@[simp] lemma cc365568 : constantCoeff (365568 : PowerSeries ℚ) = 365568 := by simpa using map_natCast (constantCoeff (R := ℚ)) 365568
lemma cm365568 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((365568 : PowerSeries ℚ) * F) = 365568 * coeff m F := by
  have e : (365568 : PowerSeries ℚ) = C (365568 : ℚ) := (map_ofNat C 365568).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn373376 : derivative ℚ (373376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 373376
@[simp] lemma cc373376 : constantCoeff (373376 : PowerSeries ℚ) = 373376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 373376
lemma cm373376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((373376 : PowerSeries ℚ) * F) = 373376 * coeff m F := by
  have e : (373376 : PowerSeries ℚ) = C (373376 : ℚ) := (map_ofNat C 373376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn428756 : derivative ℚ (428756 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 428756
@[simp] lemma cc428756 : constantCoeff (428756 : PowerSeries ℚ) = 428756 := by simpa using map_natCast (constantCoeff (R := ℚ)) 428756
lemma cm428756 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((428756 : PowerSeries ℚ) * F) = 428756 * coeff m F := by
  have e : (428756 : PowerSeries ℚ) = C (428756 : ℚ) := (map_ofNat C 428756).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn440992 : derivative ℚ (440992 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 440992
@[simp] lemma cc440992 : constantCoeff (440992 : PowerSeries ℚ) = 440992 := by simpa using map_natCast (constantCoeff (R := ℚ)) 440992
lemma cm440992 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((440992 : PowerSeries ℚ) * F) = 440992 * coeff m F := by
  have e : (440992 : PowerSeries ℚ) = C (440992 : ℚ) := (map_ofNat C 440992).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn442854 : derivative ℚ (442854 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 442854
@[simp] lemma cc442854 : constantCoeff (442854 : PowerSeries ℚ) = 442854 := by simpa using map_natCast (constantCoeff (R := ℚ)) 442854
lemma cm442854 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((442854 : PowerSeries ℚ) * F) = 442854 * coeff m F := by
  have e : (442854 : PowerSeries ℚ) = C (442854 : ℚ) := (map_ofNat C 442854).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn445500 : derivative ℚ (445500 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 445500
@[simp] lemma cc445500 : constantCoeff (445500 : PowerSeries ℚ) = 445500 := by simpa using map_natCast (constantCoeff (R := ℚ)) 445500
lemma cm445500 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((445500 : PowerSeries ℚ) * F) = 445500 * coeff m F := by
  have e : (445500 : PowerSeries ℚ) = C (445500 : ℚ) := (map_ofNat C 445500).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn451980 : derivative ℚ (451980 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 451980
@[simp] lemma cc451980 : constantCoeff (451980 : PowerSeries ℚ) = 451980 := by simpa using map_natCast (constantCoeff (R := ℚ)) 451980
lemma cm451980 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((451980 : PowerSeries ℚ) * F) = 451980 * coeff m F := by
  have e : (451980 : PowerSeries ℚ) = C (451980 : ℚ) := (map_ofNat C 451980).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn496440 : derivative ℚ (496440 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 496440
@[simp] lemma cc496440 : constantCoeff (496440 : PowerSeries ℚ) = 496440 := by simpa using map_natCast (constantCoeff (R := ℚ)) 496440
lemma cm496440 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((496440 : PowerSeries ℚ) * F) = 496440 * coeff m F := by
  have e : (496440 : PowerSeries ℚ) = C (496440 : ℚ) := (map_ofNat C 496440).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn499392 : derivative ℚ (499392 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 499392
@[simp] lemma cc499392 : constantCoeff (499392 : PowerSeries ℚ) = 499392 := by simpa using map_natCast (constantCoeff (R := ℚ)) 499392
lemma cm499392 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((499392 : PowerSeries ℚ) * F) = 499392 * coeff m F := by
  have e : (499392 : PowerSeries ℚ) = C (499392 : ℚ) := (map_ofNat C 499392).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn537120 : derivative ℚ (537120 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 537120
@[simp] lemma cc537120 : constantCoeff (537120 : PowerSeries ℚ) = 537120 := by simpa using map_natCast (constantCoeff (R := ℚ)) 537120
lemma cm537120 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((537120 : PowerSeries ℚ) * F) = 537120 * coeff m F := by
  have e : (537120 : PowerSeries ℚ) = C (537120 : ℚ) := (map_ofNat C 537120).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn586232 : derivative ℚ (586232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 586232
@[simp] lemma cc586232 : constantCoeff (586232 : PowerSeries ℚ) = 586232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 586232
lemma cm586232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((586232 : PowerSeries ℚ) * F) = 586232 * coeff m F := by
  have e : (586232 : PowerSeries ℚ) = C (586232 : ℚ) := (map_ofNat C 586232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn624972 : derivative ℚ (624972 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 624972
@[simp] lemma cc624972 : constantCoeff (624972 : PowerSeries ℚ) = 624972 := by simpa using map_natCast (constantCoeff (R := ℚ)) 624972
lemma cm624972 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((624972 : PowerSeries ℚ) * F) = 624972 * coeff m F := by
  have e : (624972 : PowerSeries ℚ) = C (624972 : ℚ) := (map_ofNat C 624972).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn640452 : derivative ℚ (640452 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 640452
@[simp] lemma cc640452 : constantCoeff (640452 : PowerSeries ℚ) = 640452 := by simpa using map_natCast (constantCoeff (R := ℚ)) 640452
lemma cm640452 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((640452 : PowerSeries ℚ) * F) = 640452 * coeff m F := by
  have e : (640452 : PowerSeries ℚ) = C (640452 : ℚ) := (map_ofNat C 640452).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn665184 : derivative ℚ (665184 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 665184
@[simp] lemma cc665184 : constantCoeff (665184 : PowerSeries ℚ) = 665184 := by simpa using map_natCast (constantCoeff (R := ℚ)) 665184
lemma cm665184 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((665184 : PowerSeries ℚ) * F) = 665184 * coeff m F := by
  have e : (665184 : PowerSeries ℚ) = C (665184 : ℚ) := (map_ofNat C 665184).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn666072 : derivative ℚ (666072 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 666072
@[simp] lemma cc666072 : constantCoeff (666072 : PowerSeries ℚ) = 666072 := by simpa using map_natCast (constantCoeff (R := ℚ)) 666072
lemma cm666072 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((666072 : PowerSeries ℚ) * F) = 666072 * coeff m F := by
  have e : (666072 : PowerSeries ℚ) = C (666072 : ℚ) := (map_ofNat C 666072).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn716688 : derivative ℚ (716688 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 716688
@[simp] lemma cc716688 : constantCoeff (716688 : PowerSeries ℚ) = 716688 := by simpa using map_natCast (constantCoeff (R := ℚ)) 716688
lemma cm716688 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((716688 : PowerSeries ℚ) * F) = 716688 * coeff m F := by
  have e : (716688 : PowerSeries ℚ) = C (716688 : ℚ) := (map_ofNat C 716688).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn861840 : derivative ℚ (861840 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 861840
@[simp] lemma cc861840 : constantCoeff (861840 : PowerSeries ℚ) = 861840 := by simpa using map_natCast (constantCoeff (R := ℚ)) 861840
lemma cm861840 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((861840 : PowerSeries ℚ) * F) = 861840 * coeff m F := by
  have e : (861840 : PowerSeries ℚ) = C (861840 : ℚ) := (map_ofNat C 861840).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn940032 : derivative ℚ (940032 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 940032
@[simp] lemma cc940032 : constantCoeff (940032 : PowerSeries ℚ) = 940032 := by simpa using map_natCast (constantCoeff (R := ℚ)) 940032
lemma cm940032 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((940032 : PowerSeries ℚ) * F) = 940032 * coeff m F := by
  have e : (940032 : PowerSeries ℚ) = C (940032 : ℚ) := (map_ofNat C 940032).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn946176 : derivative ℚ (946176 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 946176
@[simp] lemma cc946176 : constantCoeff (946176 : PowerSeries ℚ) = 946176 := by simpa using map_natCast (constantCoeff (R := ℚ)) 946176
lemma cm946176 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((946176 : PowerSeries ℚ) * F) = 946176 * coeff m F := by
  have e : (946176 : PowerSeries ℚ) = C (946176 : ℚ) := (map_ofNat C 946176).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1036800 : derivative ℚ (1036800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1036800
@[simp] lemma cc1036800 : constantCoeff (1036800 : PowerSeries ℚ) = 1036800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1036800
lemma cm1036800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1036800 : PowerSeries ℚ) * F) = 1036800 * coeff m F := by
  have e : (1036800 : PowerSeries ℚ) = C (1036800 : ℚ) := (map_ofNat C 1036800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1126548 : derivative ℚ (1126548 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1126548
@[simp] lemma cc1126548 : constantCoeff (1126548 : PowerSeries ℚ) = 1126548 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1126548
lemma cm1126548 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1126548 : PowerSeries ℚ) * F) = 1126548 * coeff m F := by
  have e : (1126548 : PowerSeries ℚ) = C (1126548 : ℚ) := (map_ofNat C 1126548).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1175652 : derivative ℚ (1175652 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1175652
@[simp] lemma cc1175652 : constantCoeff (1175652 : PowerSeries ℚ) = 1175652 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1175652
lemma cm1175652 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1175652 : PowerSeries ℚ) * F) = 1175652 * coeff m F := by
  have e : (1175652 : PowerSeries ℚ) = C (1175652 : ℚ) := (map_ofNat C 1175652).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1427772 : derivative ℚ (1427772 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1427772
@[simp] lemma cc1427772 : constantCoeff (1427772 : PowerSeries ℚ) = 1427772 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1427772
lemma cm1427772 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1427772 : PowerSeries ℚ) * F) = 1427772 * coeff m F := by
  have e : (1427772 : PowerSeries ℚ) = C (1427772 : ℚ) := (map_ofNat C 1427772).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1440666 : derivative ℚ (1440666 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1440666
@[simp] lemma cc1440666 : constantCoeff (1440666 : PowerSeries ℚ) = 1440666 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1440666
lemma cm1440666 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1440666 : PowerSeries ℚ) * F) = 1440666 * coeff m F := by
  have e : (1440666 : PowerSeries ℚ) = C (1440666 : ℚ) := (map_ofNat C 1440666).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1535136 : derivative ℚ (1535136 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1535136
@[simp] lemma cc1535136 : constantCoeff (1535136 : PowerSeries ℚ) = 1535136 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1535136
lemma cm1535136 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1535136 : PowerSeries ℚ) * F) = 1535136 * coeff m F := by
  have e : (1535136 : PowerSeries ℚ) = C (1535136 : ℚ) := (map_ofNat C 1535136).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1567296 : derivative ℚ (1567296 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1567296
@[simp] lemma cc1567296 : constantCoeff (1567296 : PowerSeries ℚ) = 1567296 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1567296
lemma cm1567296 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1567296 : PowerSeries ℚ) * F) = 1567296 * coeff m F := by
  have e : (1567296 : PowerSeries ℚ) = C (1567296 : ℚ) := (map_ofNat C 1567296).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1692576 : derivative ℚ (1692576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1692576
@[simp] lemma cc1692576 : constantCoeff (1692576 : PowerSeries ℚ) = 1692576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1692576
lemma cm1692576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1692576 : PowerSeries ℚ) * F) = 1692576 * coeff m F := by
  have e : (1692576 : PowerSeries ℚ) = C (1692576 : ℚ) := (map_ofNat C 1692576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1809216 : derivative ℚ (1809216 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1809216
@[simp] lemma cc1809216 : constantCoeff (1809216 : PowerSeries ℚ) = 1809216 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1809216
lemma cm1809216 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1809216 : PowerSeries ℚ) * F) = 1809216 * coeff m F := by
  have e : (1809216 : PowerSeries ℚ) = C (1809216 : ℚ) := (map_ofNat C 1809216).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1889172 : derivative ℚ (1889172 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1889172
@[simp] lemma cc1889172 : constantCoeff (1889172 : PowerSeries ℚ) = 1889172 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1889172
lemma cm1889172 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1889172 : PowerSeries ℚ) * F) = 1889172 * coeff m F := by
  have e : (1889172 : PowerSeries ℚ) = C (1889172 : ℚ) := (map_ofNat C 1889172).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1997637 : derivative ℚ (1997637 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1997637
@[simp] lemma cc1997637 : constantCoeff (1997637 : PowerSeries ℚ) = 1997637 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1997637
lemma cm1997637 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1997637 : PowerSeries ℚ) * F) = 1997637 * coeff m F := by
  have e : (1997637 : PowerSeries ℚ) = C (1997637 : ℚ) := (map_ofNat C 1997637).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2005824 : derivative ℚ (2005824 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2005824
@[simp] lemma cc2005824 : constantCoeff (2005824 : PowerSeries ℚ) = 2005824 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2005824
lemma cm2005824 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2005824 : PowerSeries ℚ) * F) = 2005824 * coeff m F := by
  have e : (2005824 : PowerSeries ℚ) = C (2005824 : ℚ) := (map_ofNat C 2005824).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2073600 : derivative ℚ (2073600 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2073600
@[simp] lemma cc2073600 : constantCoeff (2073600 : PowerSeries ℚ) = 2073600 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2073600
lemma cm2073600 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2073600 : PowerSeries ℚ) * F) = 2073600 * coeff m F := by
  have e : (2073600 : PowerSeries ℚ) = C (2073600 : ℚ) := (map_ofNat C 2073600).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2244204 : derivative ℚ (2244204 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2244204
@[simp] lemma cc2244204 : constantCoeff (2244204 : PowerSeries ℚ) = 2244204 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2244204
lemma cm2244204 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2244204 : PowerSeries ℚ) * F) = 2244204 * coeff m F := by
  have e : (2244204 : PowerSeries ℚ) = C (2244204 : ℚ) := (map_ofNat C 2244204).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2441216 : derivative ℚ (2441216 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2441216
@[simp] lemma cc2441216 : constantCoeff (2441216 : PowerSeries ℚ) = 2441216 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2441216
lemma cm2441216 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2441216 : PowerSeries ℚ) * F) = 2441216 * coeff m F := by
  have e : (2441216 : PowerSeries ℚ) = C (2441216 : ℚ) := (map_ofNat C 2441216).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2519424 : derivative ℚ (2519424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2519424
@[simp] lemma cc2519424 : constantCoeff (2519424 : PowerSeries ℚ) = 2519424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2519424
lemma cm2519424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2519424 : PowerSeries ℚ) * F) = 2519424 * coeff m F := by
  have e : (2519424 : PowerSeries ℚ) = C (2519424 : ℚ) := (map_ofNat C 2519424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2718720 : derivative ℚ (2718720 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2718720
@[simp] lemma cc2718720 : constantCoeff (2718720 : PowerSeries ℚ) = 2718720 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2718720
lemma cm2718720 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2718720 : PowerSeries ℚ) * F) = 2718720 * coeff m F := by
  have e : (2718720 : PowerSeries ℚ) = C (2718720 : ℚ) := (map_ofNat C 2718720).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2807424 : derivative ℚ (2807424 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2807424
@[simp] lemma cc2807424 : constantCoeff (2807424 : PowerSeries ℚ) = 2807424 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2807424
lemma cm2807424 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2807424 : PowerSeries ℚ) * F) = 2807424 * coeff m F := by
  have e : (2807424 : PowerSeries ℚ) = C (2807424 : ℚ) := (map_ofNat C 2807424).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2881980 : derivative ℚ (2881980 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2881980
@[simp] lemma cc2881980 : constantCoeff (2881980 : PowerSeries ℚ) = 2881980 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2881980
lemma cm2881980 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2881980 : PowerSeries ℚ) * F) = 2881980 * coeff m F := by
  have e : (2881980 : PowerSeries ℚ) = C (2881980 : ℚ) := (map_ofNat C 2881980).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn2974644 : derivative ℚ (2974644 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 2974644
@[simp] lemma cc2974644 : constantCoeff (2974644 : PowerSeries ℚ) = 2974644 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2974644
lemma cm2974644 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((2974644 : PowerSeries ℚ) * F) = 2974644 * coeff m F := by
  have e : (2974644 : PowerSeries ℚ) = C (2974644 : ℚ) := (map_ofNat C 2974644).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn3176512 : derivative ℚ (3176512 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 3176512
@[simp] lemma cc3176512 : constantCoeff (3176512 : PowerSeries ℚ) = 3176512 := by simpa using map_natCast (constantCoeff (R := ℚ)) 3176512
lemma cm3176512 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((3176512 : PowerSeries ℚ) * F) = 3176512 * coeff m F := by
  have e : (3176512 : PowerSeries ℚ) = C (3176512 : ℚ) := (map_ofNat C 3176512).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4701078 : derivative ℚ (4701078 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4701078
@[simp] lemma cc4701078 : constantCoeff (4701078 : PowerSeries ℚ) = 4701078 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4701078
lemma cm4701078 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4701078 : PowerSeries ℚ) * F) = 4701078 * coeff m F := by
  have e : (4701078 : PowerSeries ℚ) = C (4701078 : ℚ) := (map_ofNat C 4701078).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4750848 : derivative ℚ (4750848 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4750848
@[simp] lemma cc4750848 : constantCoeff (4750848 : PowerSeries ℚ) = 4750848 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4750848
lemma cm4750848 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4750848 : PowerSeries ℚ) * F) = 4750848 * coeff m F := by
  have e : (4750848 : PowerSeries ℚ) = C (4750848 : ℚ) := (map_ofNat C 4750848).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5073936 : derivative ℚ (5073936 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5073936
@[simp] lemma cc5073936 : constantCoeff (5073936 : PowerSeries ℚ) = 5073936 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5073936
lemma cm5073936 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5073936 : PowerSeries ℚ) * F) = 5073936 * coeff m F := by
  have e : (5073936 : PowerSeries ℚ) = C (5073936 : ℚ) := (map_ofNat C 5073936).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn5460480 : derivative ℚ (5460480 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 5460480
@[simp] lemma cc5460480 : constantCoeff (5460480 : PowerSeries ℚ) = 5460480 := by simpa using map_natCast (constantCoeff (R := ℚ)) 5460480
lemma cm5460480 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((5460480 : PowerSeries ℚ) * F) = 5460480 * coeff m F := by
  have e : (5460480 : PowerSeries ℚ) = C (5460480 : ℚ) := (map_ofNat C 5460480).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn6997320 : derivative ℚ (6997320 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 6997320
@[simp] lemma cc6997320 : constantCoeff (6997320 : PowerSeries ℚ) = 6997320 := by simpa using map_natCast (constantCoeff (R := ℚ)) 6997320
lemma cm6997320 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((6997320 : PowerSeries ℚ) * F) = 6997320 * coeff m F := by
  have e : (6997320 : PowerSeries ℚ) = C (6997320 : ℚ) := (map_ofNat C 6997320).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn7603968 : derivative ℚ (7603968 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 7603968
@[simp] lemma cc7603968 : constantCoeff (7603968 : PowerSeries ℚ) = 7603968 := by simpa using map_natCast (constantCoeff (R := ℚ)) 7603968
lemma cm7603968 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((7603968 : PowerSeries ℚ) * F) = 7603968 * coeff m F := by
  have e : (7603968 : PowerSeries ℚ) = C (7603968 : ℚ) := (map_ofNat C 7603968).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8319936 : derivative ℚ (8319936 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8319936
@[simp] lemma cc8319936 : constantCoeff (8319936 : PowerSeries ℚ) = 8319936 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8319936
lemma cm8319936 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8319936 : PowerSeries ℚ) * F) = 8319936 * coeff m F := by
  have e : (8319936 : PowerSeries ℚ) = C (8319936 : ℚ) := (map_ofNat C 8319936).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8763020 : derivative ℚ (8763020 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8763020
@[simp] lemma cc8763020 : constantCoeff (8763020 : PowerSeries ℚ) = 8763020 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8763020
lemma cm8763020 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8763020 : PowerSeries ℚ) * F) = 8763020 * coeff m F := by
  have e : (8763020 : PowerSeries ℚ) = C (8763020 : ℚ) := (map_ofNat C 8763020).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn11059200 : derivative ℚ (11059200 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 11059200
@[simp] lemma cc11059200 : constantCoeff (11059200 : PowerSeries ℚ) = 11059200 := by simpa using map_natCast (constantCoeff (R := ℚ)) 11059200
lemma cm11059200 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((11059200 : PowerSeries ℚ) * F) = 11059200 * coeff m F := by
  have e : (11059200 : PowerSeries ℚ) = C (11059200 : ℚ) := (map_ofNat C 11059200).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn14530752 : derivative ℚ (14530752 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 14530752
@[simp] lemma cc14530752 : constantCoeff (14530752 : PowerSeries ℚ) = 14530752 := by simpa using map_natCast (constantCoeff (R := ℚ)) 14530752
lemma cm14530752 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((14530752 : PowerSeries ℚ) * F) = 14530752 * coeff m F := by
  have e : (14530752 : PowerSeries ℚ) = C (14530752 : ℚ) := (map_ofNat C 14530752).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15399180 : derivative ℚ (15399180 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15399180
@[simp] lemma cc15399180 : constantCoeff (15399180 : PowerSeries ℚ) = 15399180 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15399180
lemma cm15399180 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15399180 : PowerSeries ℚ) * F) = 15399180 * coeff m F := by
  have e : (15399180 : PowerSeries ℚ) = C (15399180 : ℚ) := (map_ofNat C 15399180).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn15547680 : derivative ℚ (15547680 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 15547680
@[simp] lemma cc15547680 : constantCoeff (15547680 : PowerSeries ℚ) = 15547680 := by simpa using map_natCast (constantCoeff (R := ℚ)) 15547680
lemma cm15547680 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((15547680 : PowerSeries ℚ) * F) = 15547680 * coeff m F := by
  have e : (15547680 : PowerSeries ℚ) = C (15547680 : ℚ) := (map_ofNat C 15547680).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17016768 : derivative ℚ (17016768 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17016768
@[simp] lemma cc17016768 : constantCoeff (17016768 : PowerSeries ℚ) = 17016768 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17016768
lemma cm17016768 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17016768 : PowerSeries ℚ) * F) = 17016768 * coeff m F := by
  have e : (17016768 : PowerSeries ℚ) = C (17016768 : ℚ) := (map_ofNat C 17016768).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn17047764 : derivative ℚ (17047764 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 17047764
@[simp] lemma cc17047764 : constantCoeff (17047764 : PowerSeries ℚ) = 17047764 := by simpa using map_natCast (constantCoeff (R := ℚ)) 17047764
lemma cm17047764 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((17047764 : PowerSeries ℚ) * F) = 17047764 * coeff m F := by
  have e : (17047764 : PowerSeries ℚ) = C (17047764 : ℚ) := (map_ofNat C 17047764).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn18031616 : derivative ℚ (18031616 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 18031616
@[simp] lemma cc18031616 : constantCoeff (18031616 : PowerSeries ℚ) = 18031616 := by simpa using map_natCast (constantCoeff (R := ℚ)) 18031616
lemma cm18031616 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((18031616 : PowerSeries ℚ) * F) = 18031616 * coeff m F := by
  have e : (18031616 : PowerSeries ℚ) = C (18031616 : ℚ) := (map_ofNat C 18031616).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn19586016 : derivative ℚ (19586016 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 19586016
@[simp] lemma cc19586016 : constantCoeff (19586016 : PowerSeries ℚ) = 19586016 := by simpa using map_natCast (constantCoeff (R := ℚ)) 19586016
lemma cm19586016 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((19586016 : PowerSeries ℚ) * F) = 19586016 * coeff m F := by
  have e : (19586016 : PowerSeries ℚ) = C (19586016 : ℚ) := (map_ofNat C 19586016).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22133088 : derivative ℚ (22133088 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22133088
@[simp] lemma cc22133088 : constantCoeff (22133088 : PowerSeries ℚ) = 22133088 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22133088
lemma cm22133088 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22133088 : PowerSeries ℚ) * F) = 22133088 * coeff m F := by
  have e : (22133088 : PowerSeries ℚ) = C (22133088 : ℚ) := (map_ofNat C 22133088).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn22806448 : derivative ℚ (22806448 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 22806448
@[simp] lemma cc22806448 : constantCoeff (22806448 : PowerSeries ℚ) = 22806448 := by simpa using map_natCast (constantCoeff (R := ℚ)) 22806448
lemma cm22806448 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((22806448 : PowerSeries ℚ) * F) = 22806448 * coeff m F := by
  have e : (22806448 : PowerSeries ℚ) = C (22806448 : ℚ) := (map_ofNat C 22806448).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn25255800 : derivative ℚ (25255800 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 25255800
@[simp] lemma cc25255800 : constantCoeff (25255800 : PowerSeries ℚ) = 25255800 := by simpa using map_natCast (constantCoeff (R := ℚ)) 25255800
lemma cm25255800 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((25255800 : PowerSeries ℚ) * F) = 25255800 * coeff m F := by
  have e : (25255800 : PowerSeries ℚ) = C (25255800 : ℚ) := (map_ofNat C 25255800).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn28118016 : derivative ℚ (28118016 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 28118016
@[simp] lemma cc28118016 : constantCoeff (28118016 : PowerSeries ℚ) = 28118016 := by simpa using map_natCast (constantCoeff (R := ℚ)) 28118016
lemma cm28118016 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((28118016 : PowerSeries ℚ) * F) = 28118016 * coeff m F := by
  have e : (28118016 : PowerSeries ℚ) = C (28118016 : ℚ) := (map_ofNat C 28118016).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn29130408 : derivative ℚ (29130408 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 29130408
@[simp] lemma cc29130408 : constantCoeff (29130408 : PowerSeries ℚ) = 29130408 := by simpa using map_natCast (constantCoeff (R := ℚ)) 29130408
lemma cm29130408 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((29130408 : PowerSeries ℚ) * F) = 29130408 * coeff m F := by
  have e : (29130408 : PowerSeries ℚ) = C (29130408 : ℚ) := (map_ofNat C 29130408).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn32263232 : derivative ℚ (32263232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 32263232
@[simp] lemma cc32263232 : constantCoeff (32263232 : PowerSeries ℚ) = 32263232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 32263232
lemma cm32263232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((32263232 : PowerSeries ℚ) * F) = 32263232 * coeff m F := by
  have e : (32263232 : PowerSeries ℚ) = C (32263232 : ℚ) := (map_ofNat C 32263232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn37700064 : derivative ℚ (37700064 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 37700064
@[simp] lemma cc37700064 : constantCoeff (37700064 : PowerSeries ℚ) = 37700064 := by simpa using map_natCast (constantCoeff (R := ℚ)) 37700064
lemma cm37700064 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((37700064 : PowerSeries ℚ) * F) = 37700064 * coeff m F := by
  have e : (37700064 : PowerSeries ℚ) = C (37700064 : ℚ) := (map_ofNat C 37700064).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn41600988 : derivative ℚ (41600988 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 41600988
@[simp] lemma cc41600988 : constantCoeff (41600988 : PowerSeries ℚ) = 41600988 := by simpa using map_natCast (constantCoeff (R := ℚ)) 41600988
lemma cm41600988 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((41600988 : PowerSeries ℚ) * F) = 41600988 * coeff m F := by
  have e : (41600988 : PowerSeries ℚ) = C (41600988 : ℚ) := (map_ofNat C 41600988).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn41678376 : derivative ℚ (41678376 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 41678376
@[simp] lemma cc41678376 : constantCoeff (41678376 : PowerSeries ℚ) = 41678376 := by simpa using map_natCast (constantCoeff (R := ℚ)) 41678376
lemma cm41678376 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((41678376 : PowerSeries ℚ) * F) = 41678376 * coeff m F := by
  have e : (41678376 : PowerSeries ℚ) = C (41678376 : ℚ) := (map_ofNat C 41678376).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn49251924 : derivative ℚ (49251924 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 49251924
@[simp] lemma cc49251924 : constantCoeff (49251924 : PowerSeries ℚ) = 49251924 := by simpa using map_natCast (constantCoeff (R := ℚ)) 49251924
lemma cm49251924 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((49251924 : PowerSeries ℚ) * F) = 49251924 * coeff m F := by
  have e : (49251924 : PowerSeries ℚ) = C (49251924 : ℚ) := (map_ofNat C 49251924).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn49368528 : derivative ℚ (49368528 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 49368528
@[simp] lemma cc49368528 : constantCoeff (49368528 : PowerSeries ℚ) = 49368528 := by simpa using map_natCast (constantCoeff (R := ℚ)) 49368528
lemma cm49368528 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((49368528 : PowerSeries ℚ) * F) = 49368528 * coeff m F := by
  have e : (49368528 : PowerSeries ℚ) = C (49368528 : ℚ) := (map_ofNat C 49368528).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn53925600 : derivative ℚ (53925600 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 53925600
@[simp] lemma cc53925600 : constantCoeff (53925600 : PowerSeries ℚ) = 53925600 := by simpa using map_natCast (constantCoeff (R := ℚ)) 53925600
lemma cm53925600 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((53925600 : PowerSeries ℚ) * F) = 53925600 * coeff m F := by
  have e : (53925600 : PowerSeries ℚ) = C (53925600 : ℚ) := (map_ofNat C 53925600).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn73445508 : derivative ℚ (73445508 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 73445508
@[simp] lemma cc73445508 : constantCoeff (73445508 : PowerSeries ℚ) = 73445508 := by simpa using map_natCast (constantCoeff (R := ℚ)) 73445508
lemma cm73445508 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((73445508 : PowerSeries ℚ) * F) = 73445508 * coeff m F := by
  have e : (73445508 : PowerSeries ℚ) = C (73445508 : ℚ) := (map_ofNat C 73445508).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn92069712 : derivative ℚ (92069712 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 92069712
@[simp] lemma cc92069712 : constantCoeff (92069712 : PowerSeries ℚ) = 92069712 := by simpa using map_natCast (constantCoeff (R := ℚ)) 92069712
lemma cm92069712 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((92069712 : PowerSeries ℚ) * F) = 92069712 * coeff m F := by
  have e : (92069712 : PowerSeries ℚ) = C (92069712 : ℚ) := (map_ofNat C 92069712).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn106784712 : derivative ℚ (106784712 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 106784712
@[simp] lemma cc106784712 : constantCoeff (106784712 : PowerSeries ℚ) = 106784712 := by simpa using map_natCast (constantCoeff (R := ℚ)) 106784712
lemma cm106784712 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((106784712 : PowerSeries ℚ) * F) = 106784712 * coeff m F := by
  have e : (106784712 : PowerSeries ℚ) = C (106784712 : ℚ) := (map_ofNat C 106784712).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn146837232 : derivative ℚ (146837232 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 146837232
@[simp] lemma cc146837232 : constantCoeff (146837232 : PowerSeries ℚ) = 146837232 := by simpa using map_natCast (constantCoeff (R := ℚ)) 146837232
lemma cm146837232 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((146837232 : PowerSeries ℚ) * F) = 146837232 * coeff m F := by
  have e : (146837232 : PowerSeries ℚ) = C (146837232 : ℚ) := (map_ofNat C 146837232).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn165794256 : derivative ℚ (165794256 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 165794256
@[simp] lemma cc165794256 : constantCoeff (165794256 : PowerSeries ℚ) = 165794256 := by simpa using map_natCast (constantCoeff (R := ℚ)) 165794256
lemma cm165794256 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((165794256 : PowerSeries ℚ) * F) = 165794256 * coeff m F := by
  have e : (165794256 : PowerSeries ℚ) = C (165794256 : ℚ) := (map_ofNat C 165794256).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn183396960 : derivative ℚ (183396960 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 183396960
@[simp] lemma cc183396960 : constantCoeff (183396960 : PowerSeries ℚ) = 183396960 := by simpa using map_natCast (constantCoeff (R := ℚ)) 183396960
lemma cm183396960 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((183396960 : PowerSeries ℚ) * F) = 183396960 * coeff m F := by
  have e : (183396960 : PowerSeries ℚ) = C (183396960 : ℚ) := (map_ofNat C 183396960).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn206198208 : derivative ℚ (206198208 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 206198208
@[simp] lemma cc206198208 : constantCoeff (206198208 : PowerSeries ℚ) = 206198208 := by simpa using map_natCast (constantCoeff (R := ℚ)) 206198208
lemma cm206198208 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((206198208 : PowerSeries ℚ) * F) = 206198208 * coeff m F := by
  have e : (206198208 : PowerSeries ℚ) = C (206198208 : ℚ) := (map_ofNat C 206198208).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn266778216 : derivative ℚ (266778216 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 266778216
@[simp] lemma cc266778216 : constantCoeff (266778216 : PowerSeries ℚ) = 266778216 := by simpa using map_natCast (constantCoeff (R := ℚ)) 266778216
lemma cm266778216 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((266778216 : PowerSeries ℚ) * F) = 266778216 * coeff m F := by
  have e : (266778216 : PowerSeries ℚ) = C (266778216 : ℚ) := (map_ofNat C 266778216).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn301185024 : derivative ℚ (301185024 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 301185024
@[simp] lemma cc301185024 : constantCoeff (301185024 : PowerSeries ℚ) = 301185024 := by simpa using map_natCast (constantCoeff (R := ℚ)) 301185024
lemma cm301185024 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((301185024 : PowerSeries ℚ) * F) = 301185024 * coeff m F := by
  have e : (301185024 : PowerSeries ℚ) = C (301185024 : ℚ) := (map_ofNat C 301185024).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn504234144 : derivative ℚ (504234144 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 504234144
@[simp] lemma cc504234144 : constantCoeff (504234144 : PowerSeries ℚ) = 504234144 := by simpa using map_natCast (constantCoeff (R := ℚ)) 504234144
lemma cm504234144 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((504234144 : PowerSeries ℚ) * F) = 504234144 * coeff m F := by
  have e : (504234144 : PowerSeries ℚ) = C (504234144 : ℚ) := (map_ofNat C 504234144).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn543958416 : derivative ℚ (543958416 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 543958416
@[simp] lemma cc543958416 : constantCoeff (543958416 : PowerSeries ℚ) = 543958416 := by simpa using map_natCast (constantCoeff (R := ℚ)) 543958416
lemma cm543958416 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((543958416 : PowerSeries ℚ) * F) = 543958416 * coeff m F := by
  have e : (543958416 : PowerSeries ℚ) = C (543958416 : ℚ) := (map_ofNat C 543958416).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn565453728 : derivative ℚ (565453728 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 565453728
@[simp] lemma cc565453728 : constantCoeff (565453728 : PowerSeries ℚ) = 565453728 := by simpa using map_natCast (constantCoeff (R := ℚ)) 565453728
lemma cm565453728 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((565453728 : PowerSeries ℚ) * F) = 565453728 * coeff m F := by
  have e : (565453728 : PowerSeries ℚ) = C (565453728 : ℚ) := (map_ofNat C 565453728).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn679721328 : derivative ℚ (679721328 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 679721328
@[simp] lemma cc679721328 : constantCoeff (679721328 : PowerSeries ℚ) = 679721328 := by simpa using map_natCast (constantCoeff (R := ℚ)) 679721328
lemma cm679721328 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((679721328 : PowerSeries ℚ) * F) = 679721328 * coeff m F := by
  have e : (679721328 : PowerSeries ℚ) = C (679721328 : ℚ) := (map_ofNat C 679721328).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn943178256 : derivative ℚ (943178256 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 943178256
@[simp] lemma cc943178256 : constantCoeff (943178256 : PowerSeries ℚ) = 943178256 := by simpa using map_natCast (constantCoeff (R := ℚ)) 943178256
lemma cm943178256 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((943178256 : PowerSeries ℚ) * F) = 943178256 * coeff m F := by
  have e : (943178256 : PowerSeries ℚ) = C (943178256 : ℚ) := (map_ofNat C 943178256).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1244755440 : derivative ℚ (1244755440 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1244755440
@[simp] lemma cc1244755440 : constantCoeff (1244755440 : PowerSeries ℚ) = 1244755440 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1244755440
lemma cm1244755440 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1244755440 : PowerSeries ℚ) * F) = 1244755440 * coeff m F := by
  have e : (1244755440 : PowerSeries ℚ) = C (1244755440 : ℚ) := (map_ofNat C 1244755440).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1398841344 : derivative ℚ (1398841344 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1398841344
@[simp] lemma cc1398841344 : constantCoeff (1398841344 : PowerSeries ℚ) = 1398841344 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1398841344
lemma cm1398841344 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1398841344 : PowerSeries ℚ) * F) = 1398841344 * coeff m F := by
  have e : (1398841344 : PowerSeries ℚ) = C (1398841344 : ℚ) := (map_ofNat C 1398841344).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1430859792 : derivative ℚ (1430859792 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1430859792
@[simp] lemma cc1430859792 : constantCoeff (1430859792 : PowerSeries ℚ) = 1430859792 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1430859792
lemma cm1430859792 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1430859792 : PowerSeries ℚ) * F) = 1430859792 * coeff m F := by
  have e : (1430859792 : PowerSeries ℚ) = C (1430859792 : ℚ) := (map_ofNat C 1430859792).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1437899886 : derivative ℚ (1437899886 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1437899886
@[simp] lemma cc1437899886 : constantCoeff (1437899886 : PowerSeries ℚ) = 1437899886 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1437899886
lemma cm1437899886 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1437899886 : PowerSeries ℚ) * F) = 1437899886 * coeff m F := by
  have e : (1437899886 : PowerSeries ℚ) = C (1437899886 : ℚ) := (map_ofNat C 1437899886).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn1986066624 : derivative ℚ (1986066624 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 1986066624
@[simp] lemma cc1986066624 : constantCoeff (1986066624 : PowerSeries ℚ) = 1986066624 := by simpa using map_natCast (constantCoeff (R := ℚ)) 1986066624
lemma cm1986066624 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((1986066624 : PowerSeries ℚ) * F) = 1986066624 * coeff m F := by
  have e : (1986066624 : PowerSeries ℚ) = C (1986066624 : ℚ) := (map_ofNat C 1986066624).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn4668182040 : derivative ℚ (4668182040 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 4668182040
@[simp] lemma cc4668182040 : constantCoeff (4668182040 : PowerSeries ℚ) = 4668182040 := by simpa using map_natCast (constantCoeff (R := ℚ)) 4668182040
lemma cm4668182040 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((4668182040 : PowerSeries ℚ) * F) = 4668182040 * coeff m F := by
  have e : (4668182040 : PowerSeries ℚ) = C (4668182040 : ℚ) := (map_ofNat C 4668182040).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8118444576 : derivative ℚ (8118444576 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8118444576
@[simp] lemma cc8118444576 : constantCoeff (8118444576 : PowerSeries ℚ) = 8118444576 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8118444576
lemma cm8118444576 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8118444576 : PowerSeries ℚ) * F) = 8118444576 * coeff m F := by
  have e : (8118444576 : PowerSeries ℚ) = C (8118444576 : ℚ) := (map_ofNat C 8118444576).symm
  rw [e, coeff_C_mul]
@[simp] lemma dn8767012524 : derivative ℚ (8767012524 : PowerSeries ℚ) = 0 := by simpa using Derivation.map_natCast (derivative ℚ) 8767012524
@[simp] lemma cc8767012524 : constantCoeff (8767012524 : PowerSeries ℚ) = 8767012524 := by simpa using map_natCast (constantCoeff (R := ℚ)) 8767012524
lemma cm8767012524 (F : PowerSeries ℚ) (m : ℕ) : coeff m ((8767012524 : PowerSeries ℚ) * F) = 8767012524 * coeff m F := by
  have e : (8767012524 : PowerSeries ℚ) = C (8767012524 : ℚ) := (map_ofNat C 8767012524).symm
  rw [e, coeff_C_mul]

set_option maxHeartbeats 8000000 in
lemma ode_G (G : PowerSeries ℚ) (hP : ((1) * X ^ 0 + (-3) * G ^ 1 + (2) * G ^ 2 + (6) * X ^ 1 * G ^ 2 + (-6) * X ^ 1 * G ^ 3 + (-6) * X ^ 2 * G ^ 3 + (6) * X ^ 2 * G ^ 4 + (1) * X ^ 3 * G ^ 4 : PowerSeries ℚ) = 0) : ((378) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (-2070) * X ^ 2 * (derivative ℚ G) + (-270) * X ^ 2 * G ^ 1 + (126) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-7254) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (23862) * X ^ 3 * (derivative ℚ G) + (5904) * X ^ 3 * G ^ 1 + (-2073) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (48135) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-81060) * X ^ 4 * (derivative ℚ G) + (-24012) * X ^ 4 * G ^ 1 + (12023) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-121396) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (43604) * X ^ 5 * (derivative ℚ G) + (15024) * X ^ 5 * G ^ 1 + (-25778) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (35992) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (108096) * X ^ 6 * (derivative ℚ G) + (10800) * X ^ 6 * G ^ 1 + (-992) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (175200) * X ^ 7 * (derivative ℚ (derivative ℚ G)) + (64800) * X ^ 7 * (derivative ℚ G) + (46688) * X ^ 8 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (49920) * X ^ 8 * (derivative ℚ (derivative ℚ G)) + (7680) * X ^ 9 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = ((-270) * X ^ 2 + (2880) * X ^ 3 + (-7200) * X ^ 4 + (-360) * X ^ 5 : PowerSeries ℚ) := by
  have d1 : ((-3) * (derivative ℚ G) + (4) * G ^ 1 * (derivative ℚ G) + (6) * G ^ 2 + (-6) * G ^ 3 + (12) * X ^ 1 * G ^ 1 * (derivative ℚ G) + (-18) * X ^ 1 * G ^ 2 * (derivative ℚ G) + (-12) * X ^ 1 * G ^ 3 + (12) * X ^ 1 * G ^ 4 + (-18) * X ^ 2 * G ^ 2 * (derivative ℚ G) + (24) * X ^ 2 * G ^ 3 * (derivative ℚ G) + (3) * X ^ 2 * G ^ 4 + (4) * X ^ 3 * G ^ 3 * (derivative ℚ G) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L1 : ((48) * (derivative ℚ G) + (-784) * X ^ 1 * (derivative ℚ G) + (4772) * X ^ 2 * (derivative ℚ G) + (-12964) * X ^ 3 * (derivative ℚ G) + (13843) * X ^ 4 * (derivative ℚ G) + (-1820) * X ^ 5 * (derivative ℚ G) + (64) * X ^ 6 * (derivative ℚ G) : PowerSeries ℚ) = ((144) * G ^ 1 + (-144) * G ^ 2 + (132) * X ^ 1 + (-1956) * X ^ 1 * G ^ 1 + (1680) * X ^ 1 * G ^ 2 + (144) * X ^ 1 * G ^ 3 + (-558) * X ^ 2 + (7662) * X ^ 2 * G ^ 1 + (-5616) * X ^ 2 * G ^ 2 + (-1632) * X ^ 2 * G ^ 3 + (369) * X ^ 3 + (-9459) * X ^ 3 * G ^ 1 + (4914) * X ^ 3 * G ^ 2 + (5232) * X ^ 3 * G ^ 3 + (-24) * X ^ 4 + (1308) * X ^ 4 * G ^ 1 + (1398) * X ^ 4 * G ^ 2 + (-4410) * X ^ 4 * G ^ 3 + (-48) * X ^ 5 * G ^ 1 + (-126) * X ^ 5 * G ^ 2 + (-528) * X ^ 5 * G ^ 3 + (60) * X ^ 6 * G ^ 3 : PowerSeries ℚ) := by
    linear_combination (((-144) * X ^ 0 + (192) * G ^ 1 + (1056) * X ^ 1 + (-976) * X ^ 1 * G ^ 1 + (-576) * X ^ 1 * G ^ 2 + (-2436) * X ^ 2 + (152) * X ^ 2 * G ^ 1 + (3216) * X ^ 2 * G ^ 2 + (576) * X ^ 2 * G ^ 3 + (2064) * X ^ 3 + (3812) * X ^ 3 * G ^ 1 + (-3360) * X ^ 3 * G ^ 2 + (-3264) * X ^ 3 * G ^ 3 + (-33) * X ^ 4 + (-4636) * X ^ 4 * G ^ 1 + (-1296) * X ^ 4 * G ^ 2 + (4144) * X ^ 4 * G ^ 3 + (24) * X ^ 5 + (608) * X ^ 5 * G ^ 1 + (1422) * X ^ 5 * G ^ 2 + (-1424) * X ^ 5 * G ^ 3 + (-16) * X ^ 6 * G ^ 1 + (126) * X ^ 6 * G ^ 2 + (-728) * X ^ 6 * G ^ 3 + (-60) * X ^ 7 * G ^ 3 : PowerSeries ℚ)) * d1 + (((-384) * (derivative ℚ G) + (-144) * G ^ 1 + (576) * G ^ 2 + (-132) * X ^ 1 + (2384) * X ^ 1 * (derivative ℚ G) + (1560) * X ^ 1 * G ^ 1 + (1728) * X ^ 1 * G ^ 1 * (derivative ℚ G) + (-3072) * X ^ 1 * G ^ 2 + (-1152) * X ^ 1 * G ^ 3 + (558) * X ^ 2 + (-2536) * X ^ 2 * (derivative ℚ G) + (-5988) * X ^ 2 * G ^ 1 + (-10080) * X ^ 2 * G ^ 1 * (derivative ℚ G) + (1944) * X ^ 2 * G ^ 2 + (-2304) * X ^ 2 * G ^ 2 * (derivative ℚ G) + (6432) * X ^ 2 * G ^ 3 + (-369) * X ^ 3 + (-6772) * X ^ 3 * (derivative ℚ G) + (8352) * X ^ 3 * G ^ 1 + (12096) * X ^ 3 * G ^ 1 * (derivative ℚ G) + (5148) * X ^ 3 * G ^ 2 + (13056) * X ^ 3 * G ^ 2 * (derivative ℚ G) + (-7728) * X ^ 3 * G ^ 3 + (24) * X ^ 4 + (13744) * X ^ 4 * (derivative ℚ G) + (-1236) * X ^ 4 * G ^ 1 + (2688) * X ^ 4 * G ^ 1 * (derivative ℚ G) + (-2742) * X ^ 4 * G ^ 2 + (-16576) * X ^ 4 * G ^ 2 * (derivative ℚ G) + (2064) * X ^ 4 * G ^ 3 + (-1748) * X ^ 5 * (derivative ℚ G) + (48) * X ^ 5 * G ^ 1 + (-3120) * X ^ 5 * G ^ 1 * (derivative ℚ G) + (-18) * X ^ 5 * G ^ 2 + (5696) * X ^ 5 * G ^ 2 * (derivative ℚ G) + (1824) * X ^ 5 * G ^ 3 + (64) * X ^ 6 * (derivative ℚ G) + (-144) * X ^ 6 * G ^ 1 * (derivative ℚ G) + (2912) * X ^ 6 * G ^ 2 * (derivative ℚ G) + (180) * X ^ 6 * G ^ 3 + (240) * X ^ 7 * G ^ 2 * (derivative ℚ G) : PowerSeries ℚ)) * hP
  have e2 : ((-132) * X ^ 0 + (48) * (derivative ℚ (derivative ℚ G)) + (-928) * (derivative ℚ G) + (1956) * G ^ 1 + (288) * G ^ 1 * (derivative ℚ G) + (-1680) * G ^ 2 + (-144) * G ^ 3 + (1116) * X ^ 1 + (-784) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (11500) * X ^ 1 * (derivative ℚ G) + (-15324) * X ^ 1 * G ^ 1 + (-3360) * X ^ 1 * G ^ 1 * (derivative ℚ G) + (11232) * X ^ 1 * G ^ 2 + (-432) * X ^ 1 * G ^ 2 * (derivative ℚ G) + (3264) * X ^ 1 * G ^ 3 + (-1107) * X ^ 2 + (4772) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (-46554) * X ^ 2 * (derivative ℚ G) + (28377) * X ^ 2 * G ^ 1 + (11232) * X ^ 2 * G ^ 1 * (derivative ℚ G) + (-14742) * X ^ 2 * G ^ 2 + (4896) * X ^ 2 * G ^ 2 * (derivative ℚ G) + (-15696) * X ^ 2 * G ^ 3 + (96) * X ^ 3 + (-12964) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (64831) * X ^ 3 * (derivative ℚ G) + (-5232) * X ^ 3 * G ^ 1 + (-9828) * X ^ 3 * G ^ 1 * (derivative ℚ G) + (-5592) * X ^ 3 * G ^ 2 + (-15696) * X ^ 3 * G ^ 2 * (derivative ℚ G) + (17640) * X ^ 3 * G ^ 3 + (13843) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (-10408) * X ^ 4 * (derivative ℚ G) + (240) * X ^ 4 * G ^ 1 + (-2796) * X ^ 4 * G ^ 1 * (derivative ℚ G) + (630) * X ^ 4 * G ^ 2 + (13230) * X ^ 4 * G ^ 2 * (derivative ℚ G) + (2640) * X ^ 4 * G ^ 3 + (-1820) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (432) * X ^ 5 * (derivative ℚ G) + (252) * X ^ 5 * G ^ 1 * (derivative ℚ G) + (1584) * X ^ 5 * G ^ 2 * (derivative ℚ G) + (-360) * X ^ 5 * G ^ 3 + (64) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (-180) * X ^ 6 * G ^ 2 * (derivative ℚ G) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) L1
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L2 : ((36) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (-798) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (7033) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (-30856) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (67728) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-60928) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (4096) * X ^ 7 * (derivative ℚ (derivative ℚ G)) : PowerSeries ℚ) = ((108) * X ^ 0 + (-324) * G ^ 1 + (216) * G ^ 2 + (-1458) * X ^ 1 + (5130) * X ^ 1 * G ^ 1 + (-3456) * X ^ 1 * G ^ 2 + (-216) * X ^ 1 * G ^ 3 + (7092) * X ^ 2 + (-30636) * X ^ 2 * G ^ 1 + (19944) * X ^ 2 * G ^ 2 + (3384) * X ^ 2 * G ^ 3 + (-13224) * X ^ 3 + (79356) * X ^ 3 * G ^ 1 + (-44940) * X ^ 3 * G ^ 2 + (-18888) * X ^ 3 * G ^ 3 + (4224) * X ^ 4 + (-71952) * X ^ 4 * G ^ 1 + (19452) * X ^ 4 * G ^ 2 + (40152) * X ^ 4 * G ^ 3 + (5376) * X ^ 5 * G ^ 1 + (21888) * X ^ 5 * G ^ 2 + (-15000) * X ^ 5 * G ^ 3 + (-11520) * X ^ 6 * G ^ 3 : PowerSeries ℚ) := by
    have hm : ((16) * X ^ 0 + (-112) * X ^ 1 + (204) * X ^ 2 + (-28) * X ^ 3 + (1) * X ^ 4 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((16) * X ^ 0 + (-112) * X ^ 1 + (204) * X ^ 2 + (-28) * X ^ 3 + (1) * X ^ 4 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
    apply mul_left_cancel₀ hm
    linear_combination (((12) * X ^ 1 + (-154) * X ^ 2 + (651) * X ^ 3 + (-924) * X ^ 4 + (64) * X ^ 5 : PowerSeries ℚ)) * e2 + (((232) * X ^ 1 + (-72) * X ^ 1 * G ^ 1 + (-2063) * X ^ 2 + (588) * X ^ 2 * G ^ 1 + (108) * X ^ 2 * G ^ 2 + (4360) * X ^ 3 + (-732) * X ^ 3 * G ^ 1 + (-846) * X ^ 3 * G ^ 2 + (-432) * X ^ 4 + (-252) * X ^ 4 * G ^ 1 + (936) * X ^ 4 * G ^ 2 + (180) * X ^ 5 * G ^ 2 : PowerSeries ℚ)) * L1 + (((-1728) * X ^ 0 + (37008) * X ^ 1 + (2592) * X ^ 1 * G ^ 1 + (-301896) * X ^ 2 + (-50112) * X ^ 2 * G ^ 1 + (1175652) * X ^ 3 + (355104) * X ^ 3 * G ^ 1 + (-2244204) * X ^ 4 + (-1126548) * X ^ 4 * G ^ 1 + (1889172) * X ^ 5 + (1567296) * X ^ 5 * G ^ 1 + (-496440) * X ^ 6 + (-716688) * X ^ 6 * G ^ 1 + (27000) * X ^ 7 + (-103680) * X ^ 7 * G ^ 1 + (10800) * X ^ 8 * G ^ 1 : PowerSeries ℚ)) * hP
  have e3 : ((1458) * X ^ 0 + (36) * (derivative ℚ (derivative ℚ G)) + (324) * (derivative ℚ G) + (-5130) * G ^ 1 + (-432) * G ^ 1 * (derivative ℚ G) + (3456) * G ^ 2 + (216) * G ^ 3 + (-14184) * X ^ 1 + (36) * X ^ 1 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-1596) * X ^ 1 * (derivative ℚ (derivative ℚ G)) + (-5130) * X ^ 1 * (derivative ℚ G) + (61272) * X ^ 1 * G ^ 1 + (6912) * X ^ 1 * G ^ 1 * (derivative ℚ G) + (-39888) * X ^ 1 * G ^ 2 + (648) * X ^ 1 * G ^ 2 * (derivative ℚ G) + (-6768) * X ^ 1 * G ^ 3 + (39672) * X ^ 2 + (-798) * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (21099) * X ^ 2 * (derivative ℚ (derivative ℚ G)) + (30636) * X ^ 2 * (derivative ℚ G) + (-238068) * X ^ 2 * G ^ 1 + (-39888) * X ^ 2 * G ^ 1 * (derivative ℚ G) + (134820) * X ^ 2 * G ^ 2 + (-10152) * X ^ 2 * G ^ 2 * (derivative ℚ G) + (56664) * X ^ 2 * G ^ 3 + (-16896) * X ^ 3 + (7033) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-123424) * X ^ 3 * (derivative ℚ (derivative ℚ G)) + (-79356) * X ^ 3 * (derivative ℚ G) + (287808) * X ^ 3 * G ^ 1 + (89880) * X ^ 3 * G ^ 1 * (derivative ℚ G) + (-77808) * X ^ 3 * G ^ 2 + (56664) * X ^ 3 * G ^ 2 * (derivative ℚ G) + (-160608) * X ^ 3 * G ^ 3 + (-30856) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (338640) * X ^ 4 * (derivative ℚ (derivative ℚ G)) + (71952) * X ^ 4 * (derivative ℚ G) + (-26880) * X ^ 4 * G ^ 1 + (-38904) * X ^ 4 * G ^ 1 * (derivative ℚ G) + (-109440) * X ^ 4 * G ^ 2 + (-120456) * X ^ 4 * G ^ 2 * (derivative ℚ G) + (75000) * X ^ 4 * G ^ 3 + (67728) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-365568) * X ^ 5 * (derivative ℚ (derivative ℚ G)) + (-5376) * X ^ 5 * (derivative ℚ G) + (-43776) * X ^ 5 * G ^ 1 * (derivative ℚ G) + (45000) * X ^ 5 * G ^ 2 * (derivative ℚ G) + (69120) * X ^ 5 * G ^ 3 + (-60928) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (28672) * X ^ 6 * (derivative ℚ (derivative ℚ G)) + (34560) * X ^ 6 * G ^ 2 * (derivative ℚ G) + (4096) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = 0 := by
    have h := congrArg (derivative ℚ) L2
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h
    linear_combination h
  have L3 : ((648) * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-20304) * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (271080) * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-1997637) * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (8763020) * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-22806448) * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (32263232) * X ^ 8 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-18031616) * X ^ 9 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-2441216) * X ^ 10 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (262144) * X ^ 11 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : PowerSeries ℚ) = ((-5832) * X ^ 0 + (17496) * G ^ 1 + (-11664) * G ^ 2 + (146772) * X ^ 1 + (-451980) * X ^ 1 * G ^ 1 + (293544) * X ^ 1 * G ^ 2 + (11664) * X ^ 1 * G ^ 3 + (-1440666) * X ^ 2 + (4701078) * X ^ 2 * G ^ 1 + (-2974644) * X ^ 2 * G ^ 2 + (-289656) * X ^ 2 * G ^ 3 + (6997320) * X ^ 3 + (-25255800) * X ^ 3 * G ^ 1 + (15399180) * X ^ 3 * G ^ 2 + (2881980) * X ^ 3 * G ^ 3 + (-17047764) * X ^ 4 + (73445508) * X ^ 4 * G ^ 1 + (-41600988) * X ^ 4 * G ^ 2 + (-14530752) * X ^ 4 * G ^ 3 + (17016768) * X ^ 5 + (-106784712) * X ^ 5 * G ^ 1 + (49251924) * X ^ 5 * G ^ 2 + (37700064) * X ^ 5 * G ^ 3 + (-362880) * X ^ 6 + (53925600) * X ^ 6 * G ^ 1 + (-2807424) * X ^ 6 * G ^ 2 + (-41678376) * X ^ 6 * G ^ 3 + (-940032) * X ^ 7 + (7603968) * X ^ 7 * G ^ 1 + (-19586016) * X ^ 7 * G ^ 2 + (2005824) * X ^ 7 * G ^ 3 + (-946176) * X ^ 8 * G ^ 1 + (-4750848) * X ^ 8 * G ^ 2 + (8319936) * X ^ 8 * G ^ 3 + (2718720) * X ^ 9 * G ^ 3 : PowerSeries ℚ) := by
    have hm : ((16) * X ^ 0 + (-112) * X ^ 1 + (204) * X ^ 2 + (-28) * X ^ 3 + (1) * X ^ 4 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((16) * X ^ 0 + (-112) * X ^ 1 + (204) * X ^ 2 + (-28) * X ^ 3 + (1) * X ^ 4 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
    apply mul_left_cancel₀ hm
    linear_combination (((288) * X ^ 1 + (-4656) * X ^ 2 + (27848) * X ^ 3 + (-73012) * X ^ 4 + (70094) * X ^ 5 + (2923) * X ^ 6 + (-1436) * X ^ 7 + (64) * X ^ 8 : PowerSeries ℚ)) * e3 + (((-288) * X ^ 0 + (11040) * X ^ 1 + (-102072) * X ^ 2 + (357572) * X ^ 3 + (-428756) * X ^ 4 + (-11145) * X ^ 5 + (9100) * X ^ 6 + (-448) * X ^ 7 : PowerSeries ℚ)) * L2 + (((-1944) * X ^ 1 + (2592) * X ^ 1 * G ^ 1 + (30456) * X ^ 2 + (-41040) * X ^ 2 * G ^ 1 + (-3888) * X ^ 2 * G ^ 2 + (-178686) * X ^ 3 + (232416) * X ^ 3 * G ^ 1 + (60264) * X ^ 3 * G ^ 2 + (445500) * X ^ 4 + (-499392) * X ^ 4 * G ^ 1 + (-329832) * X ^ 4 * G ^ 2 + (-352356) * X ^ 5 + (143544) * X ^ 5 * G ^ 1 + (666072) * X ^ 5 * G ^ 2 + (-39696) * X ^ 6 + (301560) * X ^ 6 * G ^ 1 + (-149544) * X ^ 6 * G ^ 2 + (5376) * X ^ 7 + (43776) * X ^ 7 * G ^ 1 + (-252360) * X ^ 7 * G ^ 2 + (-34560) * X ^ 8 * G ^ 2 : PowerSeries ℚ)) * L1 + (((62208) * X ^ 0 + (-1809216) * X ^ 1 + (-93312) * X ^ 1 * G ^ 1 + (22133088) * X ^ 2 + (2519424) * X ^ 2 * G ^ 1 + (-146837232) * X ^ 3 + (-28118016) * X ^ 3 * G ^ 1 + (565453728) * X ^ 4 + (165794256) * X ^ 4 * G ^ 1 + (-1244755440) * X ^ 5 + (-543958416) * X ^ 5 * G ^ 1 + (1398841344) * X ^ 6 + (943178256) * X ^ 6 * G ^ 1 + (-504234144) * X ^ 7 + (-679721328) * X ^ 7 * G ^ 1 + (-206198208) * X ^ 8 + (-49368528) * X ^ 8 * G ^ 1 + (92069712) * X ^ 9 + (183396960) * X ^ 9 * G ^ 1 + (-5460480) * X ^ 10 + (15547680) * X ^ 10 * G ^ 1 + (-2073600) * X ^ 11 * G ^ 1 : PowerSeries ℚ)) * hP
  have hm : ((-144) * X ^ 0 + (3120) * X ^ 1 + (-26860) * X ^ 2 + (115244) * X ^ 3 + (-248953) * X ^ 4 + (226948) * X ^ 5 + (-29312) * X ^ 6 + (1024) * X ^ 7 : PowerSeries ℚ) ≠ 0 := ne_zero_of _ (((-144) * X ^ 0 + (3120) * X ^ 1 + (-26860) * X ^ 2 + (115244) * X ^ 3 + (-248953) * X ^ 4 + (226948) * X ^ 5 + (-29312) * X ^ 6 + (1024) * X ^ 7 : PowerSeries ℚ)) 0 (by ring) (by simp <;> norm_num)
  apply mul_left_cancel₀ hm
  linear_combination (((6210) * X ^ 2 + (-104706) * X ^ 3 + (624972) * X ^ 4 + (-1427772) * X ^ 5 + (373376) * X ^ 6 + (1535136) * X ^ 7 + (1036800) * X ^ 8 : PowerSeries ℚ)) * L1 + (((-1512) * X ^ 1 + (28260) * X ^ 2 + (-181434) * X ^ 3 + (440992) * X ^ 4 + (-127679) * X ^ 5 + (-586232) * X ^ 6 + (-127800) * X ^ 7 + (12480) * X ^ 8 : PowerSeries ℚ)) * L2 + (((-28) * X ^ 1 + (190) * X ^ 2 + (-209) * X ^ 3 + (-397) * X ^ 4 + (30) * X ^ 5 : PowerSeries ℚ)) * L3 + ((0 : PowerSeries ℚ)) * hP

set_option maxHeartbeats 4000000 in
lemma rec_a (G : PowerSeries ℚ) (hP : ((1) * X ^ 0 + (-3) * G ^ 1 + (2) * G ^ 2 + (6) * X ^ 1 * G ^ 2 + (-6) * X ^ 1 * G ^ 3 + (-6) * X ^ 2 * G ^ 3 + (6) * X ^ 2 * G ^ 4 + (1) * X ^ 3 * G ^ 4 : PowerSeries ℚ) = 0) (k : ℕ) : (126*((k + 6 : ℕ) : ℚ)^3 - 126*((k + 6 : ℕ) : ℚ)) * coeff (k + 6) G + (-2073*((k + 6 : ℕ) : ℚ)^3 + 5184*((k + 6 : ℕ) : ℚ)^2 - 3111*((k + 6 : ℕ) : ℚ)) * coeff (k + 5) G + (12023*((k + 6 : ℕ) : ℚ)^3 - 60072*((k + 6 : ℕ) : ℚ)^2 + 95785*((k + 6 : ℕ) : ℚ) - 47736) * coeff (k + 4) G + (-25778*((k + 6 : ℕ) : ℚ)^3 + 187940*((k + 6 : ℕ) : ℚ)^2 - 442854*((k + 6 : ℕ) : ℚ) + 339012) * coeff (k + 3) G + (-992*((k + 6 : ℕ) : ℚ)^3 + 50872*((k + 6 : ℕ) : ℚ)^2 - 353732*((k + 6 : ℕ) : ℚ) + 640452) * coeff (k + 2) G + (46688*((k + 6 : ℕ) : ℚ)^3 - 665184*((k + 6 : ℕ) : ℚ)^2 + 3176512*((k + 6 : ℕ) : ℚ) - 5073936) * coeff (k + 1) G + (7680*((k + 6 : ℕ) : ℚ)^3 - 111360*((k + 6 : ℕ) : ℚ)^2 + 537120*((k + 6 : ℕ) : ℚ) - 861840) * coeff (k + 0) G = 0 := by
  have h := congrArg (coeff (k + 6)) (ode_G G hP)
  rcases k with _ | _ | _ | k
  all_goals
    simp only [add_mul, sub_mul, neg_mul, one_mul, map_add, map_sub, map_neg, mul_assoc, cm2, cm3, cm4, cm5, cm6, cm7, cm8, cm9, cm10, cm11, cm12, cm13, cm16, cm18, cm24, cm28, cm30, cm33, cm36, cm48, cm60, cm64, cm72, cm96, cm108, cm112, cm126, cm132, cm144, cm152, cm154, cm180, cm190, cm192, cm204, cm209, cm216, cm232, cm240, cm252, cm270, cm282, cm288, cm294, cm312, cm324, cm360, cm363, cm366, cm369, cm378, cm384, cm397, cm432, cm448, cm528, cm558, cm576, cm588, cm608, cm630, cm636, cm648, cm651, cm728, cm732, cm784, cm798, cm846, cm924, cm928, cm936, cm976, cm992, cm1024, cm1056, cm1107, cm1116, cm1152, cm1236, cm1296, cm1308, cm1398, cm1422, cm1424, cm1436, cm1458, cm1512, cm1560, cm1584, cm1596, cm1632, cm1680, cm1728, cm1748, cm1820, cm1824, cm1944, cm1956, cm2063, cm2064, cm2070, cm2073, cm2304, cm2384, cm2436, cm2536, cm2592, cm2640, cm2688, cm2742, cm2796, cm2880, cm2912, cm2923, cm3072, cm3111, cm3120, cm3216, cm3264, cm3360, cm3384, cm3456, cm3812, cm3888, cm4096, cm4144, cm4224, cm4360, cm4410, cm4636, cm4656, cm4772, cm4896, cm4914, cm5130, cm5148, cm5184, cm5232, cm5376, cm5592, cm5616, cm5696, cm5832, cm5904, cm5988, cm6210, cm6432, cm6768, cm6772, cm6912, cm7033, cm7092, cm7200, cm7254, cm7662, cm7680, cm7728, cm8352, cm9100, cm9459, cm9828, cm10080, cm10152, cm10408, cm10800, cm11040, cm11145, cm11232, cm11500, cm11520, cm11664, cm12023, cm12096, cm12480, cm12964, cm13056, cm13224, cm13230, cm13744, cm13843, cm14184, cm14742, cm15000, cm15024, cm15324, cm15696, cm16576, cm16896, cm17496, cm17640, cm18888, cm19452, cm19944, cm20304, cm21099, cm21888, cm23862, cm24012, cm25778, cm26860, cm26880, cm27000, cm27848, cm28260, cm28377, cm28672, cm29312, cm30456, cm30636, cm30856, cm34560, cm35992, cm37008, cm38880, cm38904, cm39672, cm39696, cm39888, cm40152, cm41040, cm43604, cm43776, cm44940, cm45000, cm46554, cm46688, cm47736, cm48135, cm49920, cm50112, cm50872, cm56664, cm60072, cm60264, cm60928, cm61272, cm62208, cm64800, cm64831, cm67728, cm69120, cm70094, cm71952, cm73012, cm75000, cm77808, cm79356, cm81060, cm89880, cm93312, cm95785, cm102072, cm103680, cm104706, cm108096, cm109440, cm111360, cm115244, cm120456, cm121396, cm123424, cm127679, cm127800, cm134820, cm143544, cm146772, cm149544, cm160608, cm175200, cm178686, cm181434, cm187940, cm226948, cm232416, cm238068, cm248953, cm252360, cm262144, cm271080, cm287808, cm289656, cm293544, cm301560, cm301896, cm329832, cm338640, cm339012, cm352356, cm353732, cm355104, cm357572, cm362880, cm365568, cm373376, cm428756, cm440992, cm442854, cm445500, cm451980, cm496440, cm499392, cm537120, cm586232, cm624972, cm640452, cm665184, cm666072, cm716688, cm861840, cm940032, cm946176, cm1036800, cm1126548, cm1175652, cm1427772, cm1440666, cm1535136, cm1567296, cm1692576, cm1809216, cm1889172, cm1997637, cm2005824, cm2073600, cm2244204, cm2441216, cm2519424, cm2718720, cm2807424, cm2881980, cm2974644, cm3176512, cm4701078, cm4750848, cm5073936, cm5460480, cm6997320, cm7603968, cm8319936, cm8763020, cm11059200, cm14530752, cm15399180, cm15547680, cm17016768, cm17047764, cm18031616, cm19586016, cm22133088, cm22806448, cm25255800, cm28118016, cm29130408, cm32263232, cm37700064, cm41600988, cm41678376, cm49251924, cm49368528, cm53925600, cm73445508, cm92069712, cm106784712, cm146837232, cm165794256, cm183396960, cm206198208, cm266778216, cm301185024, cm504234144, cm543958416, cm565453728, cm679721328, cm943178256, cm1244755440, cm1398841344, cm1430859792, cm1437899886, cm1986066624, cm4668182040, cm8118444576, cm8767012524, coeff_X_pow_mul', coeff_derivative] at h
    simp [PowerSeries.coeff_X] at h
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at h ⊢
    push_cast at h ⊢
    try simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
    linear_combination h

end OMA.S_oeis_a285195

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a285195.main := by
  intro T U V G hT hT0 hU hV hV0 hG hG0 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have hP : ((1) * X ^ 0 + (-3) * G ^ 1 + (2) * G ^ 2 + (6) * X ^ 1 * G ^ 2 + (-6) * X ^ 1 * G ^ 3 + (-6) * X ^ 2 * G ^ 3 + (6) * X ^ 2 * G ^ 4 + (1) * X ^ 3 * G ^ 4 : PowerSeries ℚ) = 0 := by
    have hx : (256 * X ^ 2 : PowerSeries ℚ) * (X^3*G^4 + 6*X^2*G^4 - 6*X^2*G^3 - 6*X*G^3 + 6*X*G^2 + 2*G^2 - 3*G + 1) = 0 := by
      linear_combination (64*G^4*X^4 - 384*G^3*X^3 + 64*G^2*U*X^3 + 512*G^2*X^2 - 192*G*U*X^2 - 192*G*X + 64*U*X + 64*X) * hT + (-64*G^4*T*X^4 + 128*G^4*U*X^5 - 64*G^4*X^4 + 384*G^3*T*X^3 - 768*G^3*U*X^4 + 384*G^3*X^3 - 64*G^2*T*U*X^3 - 512*G^2*T*X^2 + 128*G^2*U^2*X^4 + 960*G^2*U*X^3 - 512*G^2*X^2 + 192*G*T*U*X^2 + 192*G*T*X - 384*G*U^2*X^3 - 192*G*U*X^2 + 192*G*X - 64*T*U*X - 64*T*X + 128*U^2*X^2 + 128*U*X^2 - 64*U*X - 64*X) * hU + (-64*G^4*U*X^5 + 192*G^4*X^4 + 192*G^3*U*X^4 - 192*G^3*X^3 - 64*G^2*U*X^3 - 64*G^2*X^3 + 64*G^2*X^2) * hV + (-64*G^3*U*V*X^5 - 192*G^3*U*X^5 + 192*G^3*V*X^4 + 576*G^3*X^4 + 128*G^2*U^2*X^5 + 192*G^2*U*V*X^4 + 192*G^2*U*X^4 - 192*G^2*V*X^3 - 576*G^2*X^3 - 384*G*U^2*X^4 - 64*G*U*V*X^3 + 192*G*U*X^3 - 64*G*V*X^3 + 64*G*V*X^2 - 192*G*X^3 + 192*G*X^2 + 128*U^2*X^3 + 128*U*X^3 - 128*U*X^2) * hG
    have hne : (256 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero _ PowerSeries.X_ne_zero)
      intro h0
      have h1 := congrArg PowerSeries.constantCoeff h0
      have h2 : PowerSeries.constantCoeff (256 : PowerSeries ℚ) = 256 := by simpa using map_natCast (PowerSeries.constantCoeff (R := ℚ)) 256
      rw [h2] at h1
      norm_num at h1
    have h3 := (mul_eq_zero.1 hx).resolve_left hne
    linear_combination h3
  have h := OMA.S_oeis_a285195.rec_a G hP k
  simp only [show k + 6 - 1 = k + 5 from by omega, show k + 6 - 2 = k + 4 from by omega, show k + 6 - 3 = k + 3 from by omega, show k + 6 - 4 = k + 2 from by omega, show k + 6 - 5 = k + 1 from by omega, show k + 6 - 6 = k + 0 from by omega]
  push_cast at h ⊢
  linear_combination h
