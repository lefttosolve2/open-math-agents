import OMAStatements.S_mo_409925
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_409925.main := by
  intro R k _ _ q π hπ P I
  have hPdef : P = Ideal.span ({C π} : Set (PowerSeries R)) := rfl
  have hIdef : I = Ideal.span ({C π, X} : Set (PowerSeries R)) := rfl
  have hXI : (X : PowerSeries R) ∈ I := by
    rw [hIdef]
    exact Ideal.subset_span (by simp)
  constructor
  · intro n hle
    have hX : (X : PowerSeries R) ^ n ∈ I ^ n := Ideal.pow_mem_pow hXI n
    have h2 : (X : PowerSeries R) ^ n ∈ P := hle hX
    rw [hPdef, Ideal.mem_span_singleton] at h2
    obtain ⟨g, hg⟩ := h2
    have h3 := congrArg (PowerSeries.coeff n) hg
    rw [PowerSeries.coeff_X_pow_self, PowerSeries.coeff_C_mul] at h3
    have h4 := congrArg q h3
    rw [map_one, map_mul, hπ, zero_mul] at h4
    exact one_ne_zero h4
  · intro hred
    have hI : ∀ f ∈ I, q (PowerSeries.constantCoeff f) = 0 := by
      have hle : I ≤ RingHom.ker (q.comp (PowerSeries.constantCoeff (R := R))) := by
        rw [hIdef, Ideal.span_le]
        rintro f (rfl | rfl)
        · simp [hπ]
        · simp
      intro f hf
      exact hle hf
    have hI2 : ∀ f ∈ I ^ 2, q (PowerSeries.coeff 1 f) = 0 := by
      intro f hf
      rw [sq] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro m hm n hn
        have e : PowerSeries.coeff 1 (m * n) =
            PowerSeries.constantCoeff m * PowerSeries.coeff 1 n +
              PowerSeries.coeff 1 m * PowerSeries.constantCoeff n := by
          rw [PowerSeries.coeff_mul]
          simp [Finset.Nat.antidiagonal_succ]
        rw [e, map_add, map_mul, map_mul, hI m hm, hI n hn]
        simp
      · intro x y hx hy
        rw [map_add, map_add, hx, hy, add_zero]
    have hP : ∀ f ∈ P, q (PowerSeries.coeff 1 f) = 0 := by
      intro f hf
      rw [hPdef, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [PowerSeries.coeff_C_mul, map_mul, hπ, zero_mul]
    have hsup : ∀ f ∈ P ⊔ I ^ 2, q (PowerSeries.coeff 1 f) = 0 := by
      intro f hf
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
      rw [map_add, map_add, hP a ha, hI2 b hb, add_zero]
    have hXnot : (X : PowerSeries R) ∉ P ⊔ I ^ 2 := by
      intro h
      have := hsup _ h
      rw [PowerSeries.coeff_one_X, map_one] at this
      exact one_ne_zero this
    have hnil : IsNilpotent (Ideal.Quotient.mk (P ⊔ I ^ 2) (X : PowerSeries R)) := by
      refine ⟨2, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.pow_mem_pow hXI 2)
    have h0 := hred.eq_zero _ hnil
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact hXnot h0
