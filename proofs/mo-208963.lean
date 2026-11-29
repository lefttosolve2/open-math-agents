import OMAStatements.S_mo_208963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208963.main := by
  intro p hp S _ _ R _ _
  let A := MvPolynomial (Set R) ℚ
  let K := FractionRing A
  have hczK : CharZero K := by
    have hinj : Function.Injective (fun q : ℚ => algebraMap A K (MvPolynomial.C q)) :=
      (IsFractionRing.injective A K).comp (MvPolynomial.C_injective (Set R) ℚ)
    exact ⟨fun a b h => Nat.cast_injective (hinj (by simpa [map_natCast] using h))⟩
  refine ⟨K × S, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨fun a b h => Nat.cast_injective (congrArg Prod.fst h)⟩
  · refine ⟨RingHom.snd K S, fun s => ⟨(0, s), rfl⟩, ?_⟩
    ext ⟨k, s⟩
    simp only [RingHom.mem_ker, RingHom.coe_snd, Ideal.mem_span_singleton]
    constructor
    · intro hs
      subst hs
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
      refine ⟨(k * (p : K)⁻¹, 0), ?_⟩
      ext
      · change k = (p : K) * (k * (p : K)⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ hpK, mul_one]
      · simp
    · rintro ⟨⟨a, b⟩, h⟩
      have hs : s = (p : S) * b := congrArg Prod.snd h
      simpa [CharP.cast_eq_zero S p] using hs
  · refine ⟨fun φ => ?_⟩
    have h10 : φ (1, 0) ≠ 0 := by
      intro h0
      have h01 : φ (0, 1) = 1 := by
        have hsum : (1, 0) + (0, 1) = (1 : K × S) := by ext <;> simp
        have := congrArg φ hsum
        rw [map_add, map_one, h0, zero_add] at this
        exact this
      have hp01 : (p : K × S) * (0, 1) = 0 := by
        ext
        · simp
        · simp
      have hpR : (p : R) = 0 := by
        calc
          (p : R) = φ (p : K × S) * φ (0, 1) := by rw [map_natCast, h01, mul_one]
          _ = φ ((p : K × S) * (0, 1)) := (map_mul φ _ _).symm
          _ = 0 := by rw [hp01, map_zero]
      exact Nat.ne_of_gt hp (Nat.cast_eq_zero.mp hpR)
    let f : Set R → R := fun U =>
      φ (algebraMap A K (MvPolynomial.X U), 0)
    have hf : Function.Injective f := by
      intro U V hUV
      by_contra hne
      have hX : (MvPolynomial.X U : A) ≠ MvPolynomial.X V := fun h =>
        hne (MvPolynomial.X_injective (R := ℚ) h)
      have hab : algebraMap A K (MvPolynomial.X U) - algebraMap A K (MvPolynomial.X V) ≠ 0 :=
        sub_ne_zero.mpr fun h => hX (IsFractionRing.injective A K h)
      have hsub : φ (algebraMap A K (MvPolynomial.X U) - algebraMap A K (MvPolynomial.X V), 0) = 0 := by
        have hpair : (algebraMap A K (MvPolynomial.X U) - algebraMap A K (MvPolynomial.X V), (0 : S)) =
            (algebraMap A K (MvPolynomial.X U), 0) - (algebraMap A K (MvPolynomial.X V), 0) := by
          ext <;> simp
        rw [hpair, map_sub]
        exact sub_eq_zero.mpr hUV
      have hmul : (algebraMap A K (MvPolynomial.X U) - algebraMap A K (MvPolynomial.X V), (0 : S)) *
          ((algebraMap A K (MvPolynomial.X U) - algebraMap A K (MvPolynomial.X V))⁻¹, 0) = (1, 0) := by
        ext
        · exact mul_inv_cancel₀ hab
        · simp
      apply h10
      rw [← hmul, map_mul, hsub, zero_mul]
    let D : Set R := {r | ∃ U, f U = r ∧ r ∉ U}
    have hD : f D ∈ D ↔ f D ∉ D := by
      constructor
      · rintro ⟨U, hU, hnot⟩
        rwa [hf hU] at hnot
      · intro hnot
        exact ⟨D, rfl, hnot⟩
    tauto
