import OMAStatements.S_mo_401265
import Mathlib

open scoped LaurentSeries

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _ K x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x)
    hp.out.pos
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (HahnSeries.C : k →+* K) p, CharP.cast_eq_zero k p, map_zero]
  have hpL : (p : L) = 0 := by
    rw [← map_natCast (algebraMap K L) p, hpK, map_zero]
  obtain ⟨a', ha'⟩ : ∃ a' : L, (a' : AlgebraicClosure K) = a :=
    ⟨⟨a, IntermediateField.mem_adjoin_simple_self K a⟩, rfl⟩
  have hx : algebraMap K L x = a' ^ p := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, ha', ha]
    rfl
  have h1 := hD x
  rw [hx, Derivation.leibniz_pow, nsmul_eq_mul, hpL, zero_mul] at h1
  have h2 : LaurentSeries.hasseDeriv k 1 x = 0 :=
    (map_eq_zero (algebraMap K L)).mp h1.symm
  have h3 : (LaurentSeries.hasseDeriv k 1 x).coeff 0 = 0 := by rw [h2]; rfl
  have hxdef : x = HahnSeries.single 1 1 := rfl
  rw [LaurentSeries.hasseDeriv_coeff, hxdef] at h3
  simp at h3
