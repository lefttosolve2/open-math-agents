import OMAStatements.S_mo_273693
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  let A := PowerSeries ℚ
  let K := FractionRing A
  let x : A := PowerSeries.X
  let f : MvPolynomial (Fin 1) A →+* K := MvPolynomial.eval₂Hom (algebraMap A K) (fun _ => (algebraMap A K x)⁻¹)
  have hx : algebraMap A K x ≠ 0 := fun e => PowerSeries.X_ne_zero ((IsFractionRing.injective A K) (by simpa using e))
  have hf : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨N, _, hirr⟩ := h ℚ 1 (RingHom.ker f) hf
  obtain ⟨p, hp, hpow⟩ := hirr.nonempty
  change (MvPolynomial.C x) ^ N ∈ p.asIdeal at hpow
  have hxp : MvPolynomial.C x ∈ p.asIdeal := p.isPrime.mem_of_pow_mem N hpow
  have hk : MvPolynomial.C x * MvPolynomial.X (0 : Fin 1) - 1 ∈ RingHom.ker f := by
    simp [f]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hx)
  have ho := p.asIdeal.sub_mem (p.asIdeal.mul_mem_right (MvPolynomial.X (0 : Fin 1)) hxp) (hp hk)
  have hone : (1 : MvPolynomial (Fin 1) A) ∈ p.asIdeal := by convert ho using 1 <;> ring
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)
