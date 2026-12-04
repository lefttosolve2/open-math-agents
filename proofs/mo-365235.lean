import OMAStatements.S_mo_365235

open Finset Multiplicative

namespace OMA.X_mo_365235

private theorem fixed {k ι A : Type*} [Field k] [DecidableEq ι] [Semiring A] [Algebra k A]
    (coef : (ι →₀ ℕ) → A → k) (c : Multiplicative (ι →₀ ℕ) →* k)
    (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ)))
    (hadd : ∀ a u v, coef a (u+v) = coef a u+coef a v)
    (hmul : ∀ a u v, coef a (u*v) = ∑ p ∈ antidiagonal a, coef p.1 u*coef p.2 v)
    (halg : ∀ a r, coef a (algebraMap k A r) = if a=0 then r else 0) :
    ∃ S : Subalgebra k A, ∀ f : A, f ∈ S ↔
      ∀ e ∈ E, ∀ a, c (ofAdd a)*coef a f = c (ofAdd (e a))*coef (e a) f := by
  let C (a : ι →₀ ℕ) := c (ofAdd a)
  let W (f : A) := ∀ e ∈ E, ∀ a, C a * coef a f = C (e a) * coef (e a) f
  have hC (a b : ι →₀ ℕ) : C (a+b) = C a*C b := c.map_mul (ofAdd a) (ofAdd b)
  have hA (r : k) : W (algebraMap k A r) := by
    intro e he a
    rw [halg,halg]
    by_cases ha : a=0
    · subst a
      rw [map_zero]
    · have hh : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
      simp [ha,hh]
  let S : Subalgebra k A :=
    { carrier := {f | W f}
      zero_mem' := by change W 0; simpa only [map_zero] using hA 0
      one_mem' := by change W 1; simpa only [map_one] using hA 1
      algebraMap_mem' := hA
      add_mem' := by
        intro u v hu hv e he a
        rw [hadd,hadd,mul_add,mul_add,hu e he,hv e he]
      mul_mem' := by
        intro u v hu hv e he a
        let P := e.toEquiv.prodCongr e.toEquiv
        have hP : (antidiagonal a).map P.toEmbedding = antidiagonal (e a) := by
          ext q
          rw [mem_map_equiv,HasAntidiagonal.mem_antidiagonal,HasAntidiagonal.mem_antidiagonal]
          change e.symm q.1 + e.symm q.2 = a ↔ q.1+q.2 = e a
          rw [← map_add]
          exact e.symm_apply_eq
        rw [hmul,hmul,← hP,sum_map,mul_sum,mul_sum]
        apply sum_congr rfl
        intro p hp
        have ht := HasAntidiagonal.mem_antidiagonal.mp hp
        have h₁ : C a = C p.1*C p.2 := ht ▸ hC _ _
        have h₂ : C (e a) = C (e p.1)*C (e p.2) := by
          rw [← hC,← map_add,ht]
        change C a * (coef p.1 u*coef p.2 v) =
          C (e a) * (coef (e p.1) u*coef (e p.2) v)
        rw [h₁,h₂]
        calc
          _ = (C p.1*coef p.1 u)*(C p.2*coef p.2 v) := by ring
          _ = (C (e p.1)*coef (e p.1) u)*(C (e p.2)*coef (e p.2) v) := by rw [hu e he,hv e he]
          _ = _ := by ring }
  exact ⟨S,fun _ => Iff.rfl⟩

end OMA.X_mo_365235

open OMA.X_mo_365235

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  classical
  intro k _ ι c E
  constructor
  · apply fixed MvPolynomial.coeff c E
    · intro a u v
      exact MvPolynomial.coeff_add a u v
    · intro a u v
      exact MvPolynomial.coeff_mul u v a
    · intro a r
      change MvPolynomial.coeff a (MvPolynomial.C r) = _
      by_cases ha : a=0
      · simp [ha]
      · simp [ha,Ne.symm ha]
  · apply fixed (fun a x => MvPowerSeries.coeff a x) c E
    · intro a u v
      exact map_add (MvPowerSeries.coeff a) u v
    · intro a u v
      exact MvPowerSeries.coeff_mul a u v
    · intro a r
      exact MvPowerSeries.coeff_C a r
