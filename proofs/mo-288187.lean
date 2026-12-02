import OMAStatements.S_mo_288187

open MvPolynomial OMA.S_mo_288187

namespace OMA.X_mo_288187

private noncomputable def asPoly (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →+* Polynomial K :=
  eval₂Hom Polynomial.C ![0, Polynomial.X ^ 3, Polynomial.X ^ 2]

private theorem coeff_one_asPoly (K : Type*) [Field K] (p : MvPolynomial (Fin 3) K) :
    (asPoly K p).coeff 1 = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [asPoly, Polynomial.coeff_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    rw [map_mul]
    fin_cases i
    · simp [asPoly]
    · change ((asPoly K p) * (asPoly K (X 1))).coeff 1 = 0
      have he : asPoly K (X 1) = Polynomial.X ^ 3 := by simp [asPoly]
      rw [he, Polynomial.coeff_mul_X_pow']
      simp
    · change ((asPoly K p) * (asPoly K (X 2))).coeff 1 = 0
      have he : asPoly K (X 2) = Polynomial.X ^ 2 := by simp [asPoly]
      rw [he, Polynomial.coeff_mul_X_pow']
      simp

end OMA.X_mo_288187

open OMA.X_mo_288187

theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  have hsub : X' K ⊆ OMA.S_mo_288187.X K := by
    intro v hv
    obtain ⟨h1,h2⟩ := hv
    change v 1 ^ 2 = v 2 ^ 3
    rw [h1,h2]
    ring
  have horbit (v w : Fin 3 → K) :
      (∃ t : K, w = act t v) ↔ w 1 = v 1 ∧ w 2 = v 2 := by
    constructor
    · rintro ⟨t,rfl⟩
      simp [act]
    · rintro ⟨h1,h2⟩
      refine ⟨w 0 - v 0, ?_⟩
      funext i
      fin_cases i <;> simp [act, h1, h2]
  refine ⟨hsub, ?_, horbit, ?_, ?_⟩
  · intro t v hv
    change (act t v) 1 ^ 2 = (act t v) 2 ^ 3
    exact hv
  · intro v hv
    change v 1 ^ 2 = v 2 ^ 3 at hv
    let s := v 1 / v 2
    have hs : v 1 = s ^ 3 ∧ v 2 = s ^ 2 := by
      by_cases hz : v 2 = 0
      · have hy : v 1 = 0 := by rw [hz, zero_pow (by decide)] at hv; exact eq_zero_of_pow_eq_zero hv
        simp [s, hy, hz]
      · have h2 : s ^ 2 = v 2 := by
          dsimp [s]
          rw [div_pow, hv]
          field_simp
        refine ⟨?_, h2.symm⟩
        rw [pow_succ, h2]
        dsimp [s]
        field_simp
    let w : Fin 3 → K := ![s,v 1,v 2]
    refine ⟨w, ⟨hs, (horbit _ _).mpr ⟨rfl,rfl⟩⟩, ?_⟩
    intro w' hw'
    obtain ⟨h1,h2⟩ := (horbit _ _).mp hw'.2
    obtain ⟨h3,h4⟩ := hw'.1
    have h5 : w' 0 = s := by
      by_cases hz : v 2 = 0
      · have hw00 : w' 0 = 0 := eq_zero_of_pow_eq_zero (h4.symm.trans (h2.trans hz))
        have hs0 : s = 0 := eq_zero_of_pow_eq_zero (hs.2.symm.trans hz)
        exact hw00.trans hs0.symm
      · apply mul_right_cancel₀ hz
        calc w' 0 * v 2 = (w' 0) ^ 3 := by rw [← h2, h4]; ring
          _ = v 1 := h3.symm.trans h1
          _ = s * v 2 := by dsimp [s]; field_simp
    funext i
    fin_cases i <;> simpa [w] using (by first | exact h5 | exact h1 | exact h2)
  · rintro ⟨P, hP, hrestr⟩
    have hEq : asPoly K P = Polynomial.X := by
      apply Polynomial.funext
      intro r
      let w : Fin 3 → K := ![r,r^3,r^2]
      have hw : w ∈ X' K := ⟨rfl,rfl⟩
      have hw0 : act (-r) w = ![0,r^3,r^2] := by
        funext i
        fin_cases i <;> simp [act, w]
      have hval := (hP (-r) w (hsub hw)).trans (hrestr w hw)
      rw [hw0] at hval
      have he : (asPoly K P).eval r = MvPolynomial.eval ![0,r^3,r^2] P := by
        let ψ := Polynomial.evalRingHom r
        change ψ (eval₂Hom Polynomial.C ![0, Polynomial.X ^ 3, Polynomial.X ^ 2] P) = _
        rw [map_eval₂Hom]
        have hcomp : ψ.comp Polynomial.C = RingHom.id K := by ext a; simp [ψ]
        rw [hcomp, show (fun i : Fin 3 => ψ (![0, Polynomial.X ^ 3, Polynomial.X ^ 2] i)) =
          ![0,r^3,r^2] by funext i; fin_cases i <;> simp [ψ]]
        rfl
      simpa [he, w] using hval
    have hcoeff := coeff_one_asPoly K P
    rw [hEq, Polynomial.coeff_X_one] at hcoeff
    exact one_ne_zero hcoeff
