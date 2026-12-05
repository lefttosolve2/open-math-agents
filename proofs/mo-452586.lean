import OMAStatements.S_mo_452586
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_452586

theorem OMA.solution : type_of% @OMA.S_mo_452586.main := by
  intro B _ A hA
  obtain ⟨s, hs, t, ht, hss, htt, hst⟩ := hA
  let E := (StarAlgebra.adjoin ℂ (innerOrbit A)).topologicalClosure
  have horbit {x : B} (hx : x ∈ innerOrbit A) : x ∈ E :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.mem_adjoin_of_mem ℂ hx)
  have hsubset {x : B} (hx : x ∈ A) : x ∈ E := by
    apply horbit
    exact ⟨1, x, hx, by simp⟩
  let q : B := 1 - s * star s
  have hqstar : star q = q := by simp [q, star_mul]
  have hqs : q * s = 0 := by
    dsimp [q]
    rw [sub_mul, one_mul, mul_assoc, hss, mul_one, sub_self]
  have hsq : star s * q = 0 := by
    simpa [star_mul, hqstar] using congrArg star hqs
  have hqq : q * q = q := by
    change q * (1 - s * star s) = q
    rw [mul_sub, mul_one, ← mul_assoc, hqs, zero_mul, sub_zero]
  have hblock (a b : B) :
      (s * a * star s + q) * (s * b * star s + q) =
        s * (a * b) * star s + q := by
    have hleft : (s * a * star s) * q = 0 := by
      rw [mul_assoc, hsq, mul_zero]
    have hright : q * (s * b * star s) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hqs, zero_mul, zero_mul]
    have hdiag :
        (s * a * star s) * (s * b * star s) = s * (a * b) * star s := by
      calc
        _ = s * a * (star s * s) * b * star s := by noncomm_ring
        _ = _ := by simp [hss, mul_assoc]
    rw [add_mul, mul_add, mul_add, hleft, hright, hdiag, hqq, add_zero, zero_add]
  have hunits : (unitary B : Set B) ⊆ E.toSubalgebra.toSubmodule := by
    intro u hu
    let w : B := s * u * star s + q
    have hwstar : star w = s * star u * star s + q := by
      simp [w, star_mul, hqstar, mul_assoc]
    have hw : w ∈ unitary B := by
      apply Unitary.mem_iff.mpr
      constructor
      · rw [hwstar, show w = s * u * star s + q from rfl, hblock,
          Unitary.star_mul_self_of_mem hu, mul_one]
        simp [q]
      · rw [hwstar, show w = s * u * star s + q from rfl, hblock,
          Unitary.mul_star_self_of_mem hu, mul_one]
        simp [q]
    have hwt : w * t = t := by
      have hqt : q * t = t := by
        dsimp [q]
        rw [sub_mul, one_mul, mul_assoc, hst, mul_zero, sub_zero]
      dsimp [w]
      rw [add_mul, mul_assoc, hst, mul_zero, zero_add, hqt]
    have htw : star t * star w = star t := by
      simpa [star_mul] using congrArg star hwt
    have hsw : star s * (w * s) = u := by
      dsimp [w]
      rw [add_mul, mul_assoc, hss, mul_one, hqs, add_zero, ← mul_assoc, hss, one_mul]
    have hx : w * (s * star t) * star w ∈ E :=
      horbit ⟨⟨w, hw⟩, s * star t, A.mul_mem hs (star_mem (s := A) ht), by simp⟩
    have hmem : star s * (w * (s * star t) * star w) * t ∈ E :=
      E.mul_mem (E.mul_mem (star_mem (s := E) (hsubset hs)) hx) (hsubset ht)
    have heq : star s * (w * (s * star t) * star w) * t = u := by
      calc
        _ = (star s * (w * s)) * (star t * star w) * t := by noncomm_ring
        _ = _ := by rw [hsw, htw, mul_assoc, htt, mul_one]
    change u ∈ E
    exact heq ▸ hmem
  have hspan := Submodule.span_le.mpr hunits
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  rw [CStarAlgebra.span_unitary B] at hspan
  change E = ⊤
  apply top_unique
  intro x _
  exact hspan (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ B))
