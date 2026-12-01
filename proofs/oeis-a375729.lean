import OMAStatements.S_oeis_a375729

-- Problem: A375729: Irregular triangular array read by rows. T(n,k) is the number of monic irreducible polynomials of degree n in F_2[x] that are k-no
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a375729.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Polynomial OMA.S_oeis_a375729
open scoped BigOperators Polynomial IntermediateField

namespace A375729

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

omit [Fintype E] in
theorem frob_iter (d : ℕ) (x : E) :
    (FiniteField.frobeniusAlgHom F E ^ d) x = x ^ (Fintype.card F ^ d) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    change (FiniteField.frobeniusAlgHom F E ^ d) (x ^ Fintype.card F) = _
    rw [ih, ← pow_mul, ← pow_succ']

theorem frob_mod {n : ℕ} (hfin : Module.finrank F E = n) (m : ℕ) (x : E) :
    x ^ (Fintype.card F ^ m) = x ^ (Fintype.card F ^ (m % n)) := by
  have hc : Fintype.card E = Fintype.card F ^ n := (Module.card_eq_pow_finrank (K := F)).trans (by rw [hfin])
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul (Fintype.card F), ← hc, pow_mul, FiniteField.pow_card_pow]

theorem basis_shift {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n) (θ : E)
    (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (d : ℕ) (i : Fin n) :
    (FiniteField.frobeniusAlgHom F E ^ d) (b i) =
      b ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ := by
  rw [frob_iter, hb, ← pow_mul, ← pow_add, frob_mod hfin, hb]

theorem shift_fixed {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n) (θ : E)
    (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (w : Fin n → F) (d : ℕ) :
    (∀ i : Fin n, w ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ = w i) ↔
      (FiniteField.frobeniusAlgHom F E ^ d) (normalElemOfWord b w) = normalElemOfWord b w := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let e := Equiv.addRight (⟨d % n, Nat.mod_lt _ hn⟩ : Fin n)
  have he (i : Fin n) : e i = ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    change (i.val + d % n) % n = (i.val + d) % n
    exact Nat.add_mod_mod _ _ _
  have hsum : (FiniteField.frobeniusAlgHom F E ^ d) (normalElemOfWord b w) =
        b.equivFun.symm (fun j => w (e.symm j)) := by
    rw [normalElemOfWord, map_sum, b.equivFun_symm_apply]
    rw [← Equiv.sum_comp e (fun j => w (e.symm j) • b j)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [e.symm_apply_apply, he, map_smul, basis_shift hn hfin θ b hb]
  rw [hsum, normalElemOfWord, ← b.equivFun_symm_apply, b.equivFun.symm.injective.eq_iff]
  constructor
  · intro h
    funext j
    simpa only [← he, e.apply_symm_apply] using (h (e.symm j)).symm
  · intro h i
    simpa only [← he, e.symm_apply_apply] using (congrFun h (e i)).symm

theorem primitive_moves {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n)
    (θ : E) (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (x : E) (hx : (minpoly F x).natDegree = n) {d : ℕ} (hd : 0 < d) (hdn : d < n) :
    (FiniteField.frobeniusAlgHom F E ^ d) x ≠ x := by
  let : Module.Finite F E := Module.finite_of_finrank_pos (hfin.trans_gt hn)
  intro h
  have hgen : IntermediateField.adjoin F {x} = ⊤ :=
    (Field.primitive_element_iff_minpoly_natDegree_eq F x).2 (hx.trans hfin.symm)
  have hgen' : Algebra.adjoin F {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite F x).isAlgebraic, hgen]
    rfl
  have hid : (FiniteField.frobeniusAlgHom F E ^ d) = AlgHom.id F E := by
    apply AlgHom.ext_of_adjoin_eq_top hgen'
    intro a ha
    obtain rfl : a = x := ha
    exact h
  have ht := DFunLike.congr_fun hid θ
  rw [frob_iter] at ht
  have eqb : b ⟨d, hdn⟩ = b ⟨0, hn⟩ := by
    simpa [hb] using ht
  have := congrArg Fin.val (b.injective eqb)
  exact (Nat.ne_of_gt hd) this

theorem degree_fixes (x : E) :
    (FiniteField.frobeniusAlgHom F E ^ (minpoly F x).natDegree) x = x := by
  let K := IntermediateField.adjoin F ({x} : Set E)
  let : Fintype K := Fintype.ofFinite _
  let y : K := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have hK : Module.finrank F K = (minpoly F x).natDegree :=
    IntermediateField.adjoin.finrank (IsIntegral.of_finite F x)
  have hc : Fintype.card K = Fintype.card F ^ (minpoly F x).natDegree :=
    (Module.card_eq_pow_finrank (K := F)).trans (by rw [hK])
  rw [frob_iter, ← hc]
  exact congrArg (fun z : K => (z : E)) (FiniteField.pow_card y)

theorem degree_period {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n)
    (θ : E) (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (w : Fin n → F) :
    (minpoly F (normalElemOfWord b w)).natDegree = n ↔ HasPeriod hn w n := by
  let : Module.Finite F E := Module.finite_of_finrank_pos (hfin.trans_gt hn)
  let x := normalElemOfWord b w
  constructor
  · intro hx
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · intro i
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt i.isLt]
    · intro d hd
      by_contra! h
      exact primitive_moves hn hfin θ b hb x hx hd.1 h ((shift_fixed hn hfin θ b hb w d).1 hd.2)
  · intro h
    have hl := minpoly.natDegree_le (A := F) x
    rw [hfin] at hl
    exact le_antisymm hl (h.2 ⟨minpoly.natDegree_pos (IsIntegral.of_finite F x),
      (shift_fixed hn hfin θ b hb w _).2 (degree_fixes x)⟩)

end A375729

namespace A375729

section OrbitDimension

variable (F : Type) {E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]

noncomputable def orbEnd : Module.End F E :=
  (FiniteField.frobeniusAlgHom F E).toLinearMap

theorem orbEnd_pow (x : E) (j : ℕ) :
    ((orbEnd F : Module.End F E) ^ j) x = x ^ (Fintype.card F ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change (x ^ Fintype.card F) ^ (Fintype.card F ^ j) = _
    rw [← pow_mul, ← pow_succ']

noncomputable def orbEval (x : E) : F[X] →ₗ[F] E :=
  (LinearMap.applyₗ (R := F) x).comp (aeval (orbEnd F : Module.End F E)).toLinearMap

theorem orbEval_mul (x : E) (f p : F[X]) :
    orbEval F x (f * p) = (aeval (orbEnd F : Module.End F E) f) (orbEval F x p) := by
  change (aeval (orbEnd F : Module.End F E) (f * p)) x = _
  rw [map_mul]
  rfl

theorem orbEval_X_pow (x : E) (j : ℕ) :
    orbEval F x (X ^ j) = x ^ (Fintype.card F ^ j) := by
  change (aeval (orbEnd F : Module.End F E) ((X : F[X]) ^ j)) x = _
  rw [aeval_X_pow, orbEnd_pow]

theorem orbEval_monomial (x : E) (j : ℕ) (c : F) :
    orbEval F x (monomial j c) = c • x ^ (Fintype.card F ^ j) := by
  change (aeval (orbEnd F : Module.End F E) (monomial j c)) x = _
  rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, orbEnd_pow]

variable {F} {n : ℕ}

theorem orbEval_word (θ : E) (b : Module.Basis (Fin n) F E)
    (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ))) (w : Fin n → F) :
    orbEval F θ (polyOfWord w) = normalElemOfWord b w := by
  unfold polyOfWord normalElemOfWord
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial, hb]
  exact orbEval_monomial F θ _ _

theorem orbEval_cycle [Fintype E] (hfin : Module.finrank F E = n) (x : E)
    (p : F[X]) : orbEval F x ((X ^ n - 1) * p) = 0 := by
  rw [orbEval_mul, map_sub, aeval_X_pow, map_one, LinearMap.sub_apply, orbEnd_pow]
  have hc : Fintype.card E = Fintype.card F ^ n := by
    rw [Module.card_eq_pow_finrank (K := F), hfin]
  rw [← hc, FiniteField.pow_card]
  simp

theorem orbEval_normal_ker [Fintype E] (hn : 0 < n) (hfin : Module.finrank F E = n)
    (θ : E) (b : Module.Basis (Fin n) F E)
    (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ))) (f : F[X]) :
    orbEval F θ f = 0 ↔ (X ^ n - 1) ∣ f := by
  classical
  let M : F[X] := X ^ n - 1
  have hM : M.Monic := by simpa [M] using (monic_X_pow_sub_C (1 : F) hn.ne')
  have hdeg : M.natDegree = n := by simpa [M] using (natDegree_X_pow_sub_C (r := (1 : F)) (n := n))
  have hne : M ≠ 1 := fun h => by simp [h] at hdeg; omega
  change _ ↔ M ∣ f
  constructor
  · intro hf
    let r := f %ₘ M
    have hr : r.natDegree < n := hdeg ▸ natDegree_modByMonic_lt f hM hne
    have hr0 : orbEval F θ r = 0 := by
      have he := congrArg (orbEval F θ) (modByMonic_add_div f M)
      rw [map_add, orbEval_cycle hfin, add_zero, hf] at he
      exact he
    have hsum : ∑ i : Fin n, r.coeff i • b i = 0 := calc
      _ = ∑ i ∈ Finset.range n, r.coeff i • θ ^ (Fintype.card F ^ i) := by
        simp only [hb]
        exact Fin.sum_univ_eq_sum_range (fun j => r.coeff j • θ ^ (Fintype.card F ^ j)) n
      _ = orbEval F θ r := by
        conv_rhs => rw [r.as_sum_range' n hr, map_sum]
        simp only [orbEval_monomial]
      _ = 0 := hr0
    have hc := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i : Fin n => r.coeff i) hsum
    apply (modByMonic_eq_zero_iff_dvd hM).mp
    change r = 0
    ext j
    rw [coeff_zero]
    by_cases hj : j < n
    · exact hc ⟨j, hj⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨p, rfl⟩
    exact orbEval_cycle hfin θ p

omit [Fintype F] in
theorem gcd_cofactor_dvd [DecidableEq F] (a M h : F[X])
    (hM : M = EuclideanDomain.gcd a M * h) (hne : M ≠ 0) (f : F[X]) :
    M ∣ f * a ↔ h ∣ f := by
  let g := EuclideanDomain.gcd a M
  have hg : g ≠ 0 := fun h0 => hne (by simpa [g] using hM.trans (show g * h = 0 by rw [h0, zero_mul]))
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a M
  constructor
  · intro hd
    have hgf : M ∣ g * f := by
      calc
        M ∣ (f * a) * EuclideanDomain.gcdA a M + M * (EuclideanDomain.gcdB a M * f) :=
          dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
        _ = g * f := by
          dsimp [g]
          rw [EuclideanDomain.gcd_eq_gcd_ab a M]
          ring
    exact (mul_dvd_mul_iff_left hg).mp (hM ▸ hgf)
  · rintro ⟨c, rfl⟩
    exact ⟨c * a', calc
      h * c * a = h * c * (g * a') := congrArg _ ha'
      _ = (g * h) * (c * a') := by ring
      _ = M * (c * a') := congrArg (· * _) hM.symm⟩

omit [Fintype F] in
theorem range_dim_of_dvd_ker (T : F[X] →ₗ[F] E) (h : F[X])
    (hker : ∀ f, T f = 0 ↔ h ∣ f) :
    Module.finrank F (LinearMap.range T) = h.natDegree := by
  let I : Ideal F[X] := Ideal.span {h}
  have he : LinearMap.ker T = I.restrictScalars F := by
    ext f
    exact (hker f).trans Ideal.mem_span_singleton.symm
  exact ((T.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ he)).trans
    (Submodule.Quotient.restrictScalarsEquiv F I)).finrank_eq.trans finrank_quotient_span_eq_natDegree

theorem wordRange_dim [Fintype E] [DecidableEq F] (hn : 0 < n)
    (hfin : Module.finrank F E = n) (θ : E) (b : Module.Basis (Fin n) F E)
    (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ))) (w : Fin n → F) :
    Module.finrank F (LinearMap.range (orbEval F (normalElemOfWord b w))) +
      (EuclideanDomain.gcd (polyOfWord w) (X ^ n - 1)).natDegree = n := by
  let M : F[X] := X ^ n - 1
  let a := polyOfWord w
  let g := EuclideanDomain.gcd a M
  have hdeg : M.natDegree = n := by
    simpa [M] using (natDegree_X_pow_sub_C (r := (1 : F)) (n := n))
  have hne : M ≠ 0 := fun hz => by simp [hz] at hdeg; omega
  obtain ⟨h, hM⟩ := EuclideanDomain.gcd_dvd_right a M
  have hprod : g * h ≠ 0 := hM ▸ hne
  have hgh := (mul_ne_zero_iff.mp hprod)
  have hdim := range_dim_of_dvd_ker (orbEval F (normalElemOfWord b w)) h (by
    intro f
    rw [← orbEval_word θ b hb w]
    change (aeval (orbEnd F : Module.End F E) f) (orbEval F θ a) = 0 ↔ h ∣ f
    rw [← orbEval_mul]
    exact (orbEval_normal_ker hn hfin θ b hb _).trans (gcd_cofactor_dvd a M h hM hne f))
  change _ + g.natDegree = n
  rw [hdim, add_comm, ← natDegree_mul hgh.1 hgh.2, ← hM, hdeg]

end OrbitDimension
end A375729

namespace A375729

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

theorem orbit_roots {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n)
    (θ : E) (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (x : E) (hx : (minpoly F x).natDegree = n) :
    Set.range (fun j : Fin n => (FiniteField.frobeniusAlgHom F E ^ (j : ℕ)) x) =
      {r : E | aeval r (minpoly F x) = 0} := by
  classical
  let σ := FiniteField.frobeniusAlgHom F E
  let v (i : Fin n) := (σ ^ (i : ℕ)) x
  have hr (m : ℕ) : aeval ((σ ^ m) x) (minpoly F x) = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hp := minpoly.ne_zero (IsIntegral.of_finite F x)
  have hsub : Set.range v ⊆ (minpoly F x).rootSet E := by
    rintro _ ⟨i, rfl⟩
    exact Polynomial.mem_rootSet.mpr ⟨hp, hr _⟩
  have hlt {i j : Fin n} (hij : i < j) : v i ≠ v j := by
    intro heq
    have hd : i.val + (j.val - i.val) = j.val := by have h : i.val < j.val := hij; omega
    have hcomp : (σ ^ i.val) ((σ ^ (j.val - i.val)) x) = (σ ^ j.val) x := by
      change ((σ ^ i.val) * (σ ^ (j.val - i.val))) x = _
      rw [← pow_add, hd]
    have hfix := (σ ^ i.val).injective (hcomp.trans heq.symm)
    exact primitive_moves hn hfin θ b hb x hx (by omega)
      (by have := j.isLt; omega) hfix
  have hi : Function.Injective v := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hlt hij h).elim
    · exact hij
    · exact (hlt hij h.symm).elim
  have hcard : (Set.range v).ncard = n := by simp [Set.ncard_range_of_injective hi]
  have hsame := Set.eq_of_subset_of_ncard_le hsub (by
    rw [hcard, ← hx]
    exact Polynomial.ncard_rootSet_le _ _)
  change Set.range v = _
  rw [hsame]
  ext r
  exact Polynomial.mem_rootSet_of_ne hp

theorem span_orbit_range {n : ℕ} (hn : 0 < n) (hfin : Module.finrank F E = n)
    (θ : E) (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (x : E) (hx : (minpoly F x).natDegree = n)
    (T : F[X] →ₗ[F] E)
    (hpow : ∀ j : ℕ, T (X ^ j) = x ^ (Fintype.card F ^ j))
    (hmono : ∀ (j : ℕ) (c : F), T (monomial j c) = c • x ^ (Fintype.card F ^ j)) :
    Submodule.span F {r : E | aeval r (minpoly F x) = 0} = LinearMap.range T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro r hr
    rw [← orbit_roots hn hfin θ b hb x hx] at hr
    obtain ⟨i, rfl⟩ := hr
    exact ⟨X ^ i.val, (hpow _).trans (frob_iter _ _).symm⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | monomial j c =>
      rw [hmono]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      change aeval (x ^ (Fintype.card F ^ j)) (minpoly F x) = 0
      rw [← frob_iter, aeval_algHom_apply, minpoly.aeval, map_zero]

end A375729

open A375729 OMA.S_oeis_a375729 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a375729.main := by
  intro F E _ _ _ _ _ _ n hn hfin θ b hb w k
  let : Module.Finite F E := Module.finite_of_finrank_pos (hfin.trans_gt hn)
  let x := normalElemOfWord b w
  let g := EuclideanDomain.gcd (polyOfWord w) (X ^ n - 1)
  have hp : (minpoly F x).natDegree = n ↔ HasPeriod hn w n :=
    degree_period hn hfin θ b hb w
  have hdim (hd : (minpoly F x).natDegree = n) :
      Module.finrank F (Submodule.span F {r : E | aeval r (minpoly F x) = 0}) +
        g.natDegree = n := by
    rw [span_orbit_range hn hfin θ b hb x hd (orbEval F x)
      (orbEval_X_pow F x) (orbEval_monomial F x)]
    exact wordRange_dim hn hfin θ b hb w
  constructor
  · rintro ⟨P, ⟨hm, hi, hd, hk⟩, hr⟩
    change aeval x P = 0 at hr
    obtain rfl : P = minpoly F x := minpoly.eq_of_irreducible_of_monic hi hr hm
    refine ⟨hp.mp hd, ?_⟩
    change g.natDegree = k
    exact Nat.add_left_cancel (hk.trans (hdim hd).symm).symm
  · rintro ⟨hper, hk⟩
    have hd := hp.mpr hper
    have hint := IsIntegral.of_finite F x
    refine ⟨minpoly F x, ⟨minpoly.monic hint, minpoly.irreducible hint, hd, ?_⟩, minpoly.aeval F x⟩
    exact hk ▸ hdim hd
