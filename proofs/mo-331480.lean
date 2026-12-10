import OMAStatements.S_mo_331480
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA.P_mo_331480

open OMA.S_mo_331480

private theorem weight_one_fin3 (e : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype e (fun i c => c • (1 : Fin 3 → ℕ) i) (fun _ => zero_smul _ _), Fin.sum_univ_three]
  simp


/-! ## Helper A: Pure Cholesky / Gram-Matrix Reduction -/

private theorem gram_reduce : ∀ (k N : ℕ) (v : Fin N → Fin k → ℝ),
    ∃ w : Fin k → Fin k → ℝ,
      ∀ r s : Fin k, ∑ i : Fin N, v i r * v i s = ∑ j : Fin k, w j r * w j s
  | 0, _, _ => ⟨fun i => i.elim0, fun r => r.elim0⟩
  | k + 1, N, v => by
    let c : ℝ := ∑ i : Fin N, (v i 0) ^ 2
    have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun i _ => sq_nonneg (v i 0)
    by_cases hc0 : c = 0
    · have hv0 : ∀ i : Fin N, v i 0 = 0 := by
        intro i
        have hsq : (v i 0) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j 0))).mp hc0 i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      rcases gram_reduce k N (fun i r => v i r.succ) with ⟨w', hw'⟩
      refine ⟨Fin.cons (fun _ => 0) (fun j => Fin.cons 0 (w' j)), fun r s => ?_⟩
      cases r using Fin.cases with
      | zero =>
        simp [hv0, Fin.sum_univ_succ]
      | succ r' =>
        cases s using Fin.cases with
        | zero =>
          simp [hv0, Fin.sum_univ_succ]
        | succ s' =>
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
          exact hw' r' s'
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      let s : ℝ := Real.sqrt c
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_sq : s * s = c := Real.mul_self_sqrt hc_nonneg
      let w0 : Fin (k + 1) → ℝ := fun r => (∑ i : Fin N, v i 0 * v i r) / s
      have hw0_zero : w0 0 = s := by
        dsimp only [w0]
        have hsum : ∑ i : Fin N, v i 0 * v i 0 = c := by
          simp only [c, sq]
        rw [hsum, ← hs_sq, mul_div_cancel_right₀ s hs_ne]
      have hw0_mul : ∀ r : Fin (k + 1), s * w0 r = ∑ i : Fin N, v i 0 * v i r := by
        intro r
        dsimp only [w0]
        exact mul_div_cancel₀ _ hs_ne
      let u : Fin N → Fin k → ℝ := fun i r => v i r.succ - (v i 0 / s) * w0 r.succ
      rcases gram_reduce k N u with ⟨w', hw'⟩
      refine ⟨Fin.cons w0 (fun j => Fin.cons 0 (w' j)), fun r s' => ?_⟩
      cases r using Fin.cases with
      | zero =>
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero,
          add_zero, hw0_zero]
        exact (hw0_mul s').symm
      | succ r' =>
        cases s' using Fin.cases with
        | zero =>
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
            Finset.sum_const_zero, add_zero, hw0_zero, mul_comm (w0 r'.succ) s]
          rw [hw0_mul r'.succ]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        | succ t' =>
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [← hw' r' t']
          have hu_sum : ∑ i : Fin N, u i r' * u i t' =
              (∑ i : Fin N, v i r'.succ * v i t'.succ) - w0 r'.succ * w0 t'.succ := by
            have hexp : ∀ i : Fin N, u i r' * u i t' =
                v i r'.succ * v i t'.succ
                  - (w0 t'.succ / s) * (v i 0 * v i r'.succ)
                  - (w0 r'.succ / s) * (v i 0 * v i t'.succ)
                  + (w0 r'.succ * w0 t'.succ / (s * s)) * (v i 0 * v i 0) := by
              intro i
              dsimp only [u]
              field_simp [hs_ne]
              ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [← hw0_mul r'.succ, ← hw0_mul t'.succ]
            have hsum0 : ∑ i : Fin N, v i 0 * v i 0 = s * s := by
              rw [hs_sq]; simp only [c, sq]
            rw [hsum0]
            field_simp [hs_ne]
            ring
          rw [hu_sum]
          ring

/-! ## Helper B: Spanning Family & Dimension of `homogeneousSubmodule (Fin 3) ℝ d` -/

private theorem pythagorasBound_of_spanning_family
    (F : MvPolynomial (Fin 3) ℝ) (d k : ℕ)
    (e : Fin k → MvPolynomial (Fin 3) ℝ)
    (he_hom : ∀ r, (e r).IsHomogeneous d)
    (he_span : ∀ f : MvPolynomial (Fin 3) ℝ, f.IsHomogeneous d →
      ∃ c : Fin k → ℝ,
        Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ))) f =
          ∑ r : Fin k,
            Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ)))
              (MvPolynomial.C (c r) * e r)) :
    PythagorasBound F d k := by
  let I := Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ))
  let mk : MvPolynomial (Fin 3) ℝ →+* PlaneCoordRing F := Ideal.Quotient.mk I
  intro h ⟨N, f, hf_hom, hh⟩
  choose c hc using fun i => he_span (f i) (hf_hom i)
  rcases gram_reduce k N c with ⟨w, hw⟩
  let g : Fin k → MvPolynomial (Fin 3) ℝ :=
    fun j => ∑ r : Fin k, MvPolynomial.C (w j r) * e r
  have hg_hom : ∀ j, (g j).IsHomogeneous d := by
    intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro r _
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (w j r)).mul (he_hom r)
  refine ⟨g, hg_hom, ?_⟩
  rw [hh]
  have hL : ∑ i : Fin N, (mk (f i)) ^ 2 =
      ∑ r : Fin k, ∑ s : Fin k,
        mk (MvPolynomial.C (∑ i : Fin N, c i r * c i s)) * (mk (e r) * mk (e s)) := by
    calc ∑ i : Fin N, (mk (f i)) ^ 2
        = ∑ i : Fin N, (∑ r : Fin k, mk (MvPolynomial.C (c i r)) * mk (e r)) *
                       (∑ s : Fin k, mk (MvPolynomial.C (c i s)) * mk (e s)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, hc i]
            simp only [map_mul, mk, I]
      _ = ∑ i : Fin N, ∑ r : Fin k, ∑ s : Fin k,
            mk (MvPolynomial.C (c i r * c i s)) * (mk (e r) * mk (e s)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [map_mul]
            ring
      _ = ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin N,
            mk (MvPolynomial.C (c i r * c i s)) * (mk (e r) * mk (e s)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ s : Fin k,
            mk (MvPolynomial.C (∑ i : Fin N, c i r * c i s)) * (mk (e r) * mk (e s)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_mul, ← map_sum, ← map_sum]
  have hR : ∑ j : Fin k, (mk (g j)) ^ 2 =
      ∑ r : Fin k, ∑ s : Fin k,
        mk (MvPolynomial.C (∑ j : Fin k, w j r * w j s)) * (mk (e r) * mk (e s)) := by
    calc ∑ j : Fin k, (mk (g j)) ^ 2
        = ∑ j : Fin k, (∑ r : Fin k, mk (MvPolynomial.C (w j r)) * mk (e r)) *
                       (∑ s : Fin k, mk (MvPolynomial.C (w j s)) * mk (e s)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq]
            simp only [g, map_sum, map_mul]
      _ = ∑ j : Fin k, ∑ r : Fin k, ∑ s : Fin k,
            mk (MvPolynomial.C (w j r * w j s)) * (mk (e r) * mk (e s)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [map_mul]
            ring
      _ = ∑ r : Fin k, ∑ s : Fin k, ∑ j : Fin k,
            mk (MvPolynomial.C (w j r * w j s)) * (mk (e r) * mk (e s)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ s : Fin k,
            mk (MvPolynomial.C (∑ j : Fin k, w j r * w j s)) * (mk (e r) * mk (e s)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_mul, ← map_sum, ← map_sum]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hw r s]

private def degTripleFinset (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)

private theorem card_degTripleFinset : ∀ d : ℕ, (degTripleFinset d).card = Nat.choose (d + 2) 2
  | 0 => by decide
  | d + 1 => by
    let diag : Finset (ℕ × ℕ) := (Finset.range (d + 2)).image (fun a => (a, d + 1 - a))
    have hdisj : Disjoint (degTripleFinset d) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [degTripleFinset, Finset.mem_filter] at hp1
      simp only [diag, Finset.mem_image, Finset.mem_range] at hp2
      rcases hp2 with ⟨a, ha, rfl⟩
      omega
    have hunion : degTripleFinset (d + 1) = degTripleFinset d ∪ diag := by
      ext ⟨a, b⟩
      simp only [degTripleFinset, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ d
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · cases heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdiag_card : diag.card = d + 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a₁ _ a₂ _ h
        exact congrArg Prod.fst h
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_degTripleFinset d, hdiag_card]
    rw [Nat.choose_succ_succ (d + 2) 1, Nat.choose_one_right]
    ring

private noncomputable def expOfPair (d : ℕ) (p : ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2 + Finsupp.single 2 (d - p.1 - p.2)

private theorem expOfPair_weight (d : ℕ) {p : ℕ × ℕ} (hp : p ∈ degTripleFinset d) :
    Finsupp.weight (1 : Fin 3 → ℕ) (expOfPair d p) = d := by
  simp only [degTripleFinset, Finset.mem_filter] at hp
  rw [weight_one_fin3]
  simp only [expOfPair, Finsupp.add_apply, Finsupp.single_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte, add_zero, zero_add]
  omega

private theorem expOfPair_injOn (d : ℕ) : Set.InjOn (expOfPair d) (degTripleFinset d) := by
  intro p₁ _ p₂ _ h
  have h0 : expOfPair d p₁ 0 = expOfPair d p₂ 0 := congrArg (fun f => f 0) h
  have h1 : expOfPair d p₁ 1 = expOfPair d p₂ 1 := congrArg (fun f => f 1) h
  simp [expOfPair] at h0 h1
  exact Prod.ext h0 h1

private theorem deg_eq_expOfPair (d : ℕ) {e : Fin 3 →₀ ℕ}
    (he : Finsupp.weight (1 : Fin 3 → ℕ) e = d) :
    ∃ p ∈ degTripleFinset d, expOfPair d p = e := by
  have hsum : e 0 + e 1 + e 2 = d := by
    rwa [weight_one_fin3] at he
  refine ⟨(e 0, e 1), ?_, ?_⟩
  · simp only [degTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · ext i
    fin_cases i
    · simp [expOfPair]
    · simp [expOfPair]
    · change expOfPair d (e 0, e 1) 2 = e 2
      simp only [expOfPair, Finsupp.add_apply, Finsupp.single_apply]
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [h02, h12, ↓reduceIte, zero_add]
      omega

private theorem finrank_homogeneousSubmodule_fin3 (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) = Nat.choose (d + 2) 2 := by
  let S := degTripleFinset d
  let m : S → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d :=
    fun p => ⟨MvPolynomial.monomial (expOfPair d p.1) (1 : ℝ), by
      intro e he
      rw [MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h; exact expOfPair_weight d p.2
      · exact (he rfl).elim⟩
  have hli : LinearIndependent ℝ m := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hcoeff := congrArg (fun x : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d =>
      MvPolynomial.coeff (expOfPair d p.1) x.1) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      smul_eq_mul, m, MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single p] at hcoeff
    · simpa using hcoeff
    · intro q _ hqp
      have hne : expOfPair d q.1 ≠ expOfPair d p.1 :=
        fun heq => hqp (Subtype.ext (expOfPair_injOn d q.2 p.2 heq))
      simp [hne]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range m) := by
    intro ⟨f, hf⟩ _
    have hf_eq : f = ∑ p : S, MvPolynomial.coeff (expOfPair d p.1) f • (m p).1 := by
      ext e
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, m,
        MvPolynomial.coeff_monomial]
      by_cases he : Finsupp.weight (1 : Fin 3 → ℕ) e = d
      · rcases deg_eq_expOfPair d he with ⟨p0, hp0, rfl⟩
        rw [Finset.sum_eq_single (⟨p0, hp0⟩ : S)]
        · simp
        · intro q _ hqp
          have hne : expOfPair d q.1 ≠ expOfPair d p0 :=
            fun heq => hqp (Subtype.ext (expOfPair_injOn d q.2 hp0 heq))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hf0 : MvPolynomial.coeff e f = 0 := by
          by_contra hne
          exact he (hf hne)
        rw [hf0]
        symm
        apply Finset.sum_eq_zero
        intro q _
        have hne : expOfPair d q.1 ≠ e := by
          intro heq
          exact he (heq ▸ expOfPair_weight d q.2)
        simp [hne]
    have hsub_eq : (⟨f, hf⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) =
        ∑ p : S, MvPolynomial.coeff (expOfPair d p.1) f • m p := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hf_eq
    rw [hsub_eq]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b : Module.Basis S ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, card_degTripleFinset d]

private theorem finiteDimensional_homogeneousSubmodule_fin3 (d : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) := by
  apply Module.finite_of_finrank_pos
  rw [finrank_homogeneousSubmodule_fin3 d]
  exact Nat.choose_pos (by omega)

/-! ## Part 1: Universal Gram-Matrix Upper Bound -/

private theorem part1_proof : part1_ambient_pythagoras_upper_bound := by
  intro F d _
  have : FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) :=
    finiteDimensional_homogeneousSubmodule_fin3 d
  let b := Module.finBasisOfFinrankEq ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d)
    (finrank_homogeneousSubmodule_fin3 d)
  apply pythagorasBound_of_spanning_family F d (Nat.choose (d + 2) 2)
    (fun r => (b r).1) (fun r => (b r).2)
  intro f hf
  let f' : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d := ⟨f, hf⟩
  refine ⟨fun r => b.repr f' r, ?_⟩
  have hsum : f = ∑ r : Fin (Nat.choose (d + 2) 2),
      MvPolynomial.C (b.repr f' r) * (b r).1 := by
    have hval := congrArg Subtype.val (b.sum_repr f').symm
    change f = (∑ r : Fin (Nat.choose (d + 2) 2), b.repr f' r • b r).1 at hval
    rw [Submodule.coe_sum] at hval
    simpa [MvPolynomial.smul_eq_C_mul] using hval
  conv_lhs => rw [hsum]
  rw [map_sum]

/-! ## Part 2: Hilbert-Function Upper Bound for `d ≥ deg(C)` -/

private theorem part2_proof : part2_curve_hilbert_pythagoras_upper_bound := by
  intro F m d hF_ne hF_hom _ hmd
  have : FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) :=
    finiteDimensional_homogeneousSubmodule_fin3 d
  have : FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (d - m)) :=
    finiteDimensional_homogeneousSubmodule_fin3 (d - m)
  let Vd := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d
  let Vdm := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (d - m)
  let μ : Vdm →ₗ[ℝ] Vd :=
    { toFun := fun g => ⟨F * g.1, by
        have hmul := hF_hom.mul g.2
        rwa [Nat.add_sub_of_le hmd] at hmul⟩
      map_add' := fun g₁ g₂ => by apply Subtype.ext; simp [mul_add]
      map_smul' := fun c g => by apply Subtype.ext; simp }
  have hμ_inj : Function.Injective μ := by
    intro g₁ g₂ h
    apply Subtype.ext
    have hval : F * g₁.1 = F * g₂.1 := congrArg Subtype.val h
    exact mul_left_cancel₀ hF_ne hval
  let Q := Vd ⧸ LinearMap.range μ
  have hfin_Q : Module.finrank ℝ Q = Nat.choose (d + 2) 2 - Nat.choose (d - m + 2) 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range μ)
    have hrange : Module.finrank ℝ (LinearMap.range μ) = Module.finrank ℝ Vdm :=
      LinearMap.finrank_range_of_inj hμ_inj
    have hVd : Module.finrank ℝ Vd = Nat.choose (d + 2) 2 :=
      finrank_homogeneousSubmodule_fin3 d
    have hVdm : Module.finrank ℝ Vdm = Nat.choose (d - m + 2) 2 :=
      finrank_homogeneousSubmodule_fin3 (d - m)
    change Module.finrank ℝ Q + Module.finrank ℝ (LinearMap.range μ) = Module.finrank ℝ Vd at hadd
    rw [hrange, hVd, hVdm] at hadd
    omega
  let b := Module.finBasisOfFinrankEq ℝ Q hfin_Q
  choose lift hlift using fun r => Submodule.Quotient.mk_surjective (LinearMap.range μ) (b r)
  apply pythagorasBound_of_spanning_family F d
    (Nat.choose (d + 2) 2 - Nat.choose (d - m + 2) 2)
    (fun r => (lift r).1) (fun r => (lift r).2)
  intro f hf
  let f' : Vd := ⟨f, hf⟩
  let q : Q := Submodule.Quotient.mk f'
  refine ⟨fun r => b.repr q r, ?_⟩
  have hq : q = ∑ r, b.repr q r • Submodule.Quotient.mk (lift r) := by
    conv_lhs => rw [← b.sum_repr q]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hlift r]
  have hdiff_mem : f' - ∑ r, b.repr q r • lift r ∈ LinearMap.range μ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (LinearMap.range μ).mkQ (f' - ∑ r, b.repr q r • lift r) = 0
    rw [map_sub, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hq
  rcases hdiff_mem with ⟨g, hg⟩
  have hval : F * g.1 = f - ∑ r, MvPolynomial.C (b.repr q r) * (lift r).1 := by
    have h1 := congrArg Subtype.val hg
    simpa [μ, f', Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul] using h1
  have hsub_mem : f - ∑ r, MvPolynomial.C (b.repr q r) * (lift r).1 ∈
      Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ)) := by
    rw [← hval, Ideal.mem_span_singleton]
    exact ⟨g.1, rfl⟩
  rw [← map_sum]
  exact Ideal.Quotient.eq.mpr hsub_mem

/-! ## Part 3: Ambient Exactness `p(1) = 3` in `ℝ[x, y, z]` -/

private theorem part3_proof : part3_ambient_deg1_exact_three := by
  refine ⟨?_, ?_⟩
  · simpa using part1_proof 0 1 (le_refl 1)
  · intro hbound
    let I0 := Ideal.span ({(0 : MvPolynomial (Fin 3) ℝ)} : Set (MvPolynomial (Fin 3) ℝ))
    let mk0 := Ideal.Quotient.mk I0
    let h : PlaneCoordRing 0 :=
      ∑ i : Fin 3, (mk0 (MvPolynomial.X i)) ^ 2
    have h_sos : IsSumOfSquares 0 1 h :=
      ⟨3, fun i => MvPolynomial.X i, fun i => MvPolynomial.isHomogeneous_X ℝ i, rfl⟩
    rcases hbound h h_sos with ⟨f, hf_hom, hfeq⟩
    have hpoly_eq : ∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2 =
        ∑ j : Fin 2, (f j) ^ 2 := by
      have hmem : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2) -
          (∑ j : Fin 2, (f j) ^ 2) ∈ I0 := by
        rw [← Ideal.Quotient.eq]
        simpa [h, mk0, map_sum, map_pow] using hfeq
      dsimp only [I0] at hmem
      rw [Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    have hf_lin : ∀ (j : Fin 2) (v : Fin 3 → ℝ),
        MvPolynomial.eval v (f j) =
          ∑ i : Fin 3, MvPolynomial.coeff (Finsupp.single i 1) (f j) * v i := by
      intro j v
      have hdecomp : f j = ∑ i : Fin 3,
          MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) (f j)) * MvPolynomial.X i := by
        ext e
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases he : Finsupp.weight (1 : Fin 3 → ℕ) e = 1
        · have hsum : e 0 + e 1 + e 2 = 1 := by
            rwa [weight_one_fin3] at he
          have hex : ∃ i₀ : Fin 3, e = Finsupp.single i₀ 1 := by
            by_cases h0 : e 0 = 1
            · refine ⟨0, ?_⟩
              ext k; fin_cases k <;> simp <;> omega
            · by_cases h1 : e 1 = 1
              · refine ⟨1, ?_⟩
                ext k; fin_cases k <;> simp <;> omega
              · refine ⟨2, ?_⟩
                ext k; fin_cases k <;> simp <;> omega
          rcases hex with ⟨i₀, rfl⟩
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi
            have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single i₀ 1 := by
              intro heq
              have := congrArg (fun g => g i) heq
              simp [hi] at this
            simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
        · have hf0 : MvPolynomial.coeff e (f j) = 0 := by
            by_contra hne
            exact he (hf_hom j hne)
          rw [hf0]
          symm
          apply Finset.sum_eq_zero
          intro i _
          have hne : Finsupp.single i (1 : ℕ) ≠ e := by
            intro heq
            apply he
            rw [← heq, weight_one_fin3]
            fin_cases i <;> simp
          simp [hne]
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_mul]
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v j => ∑ i : Fin 3, MvPolynomial.coeff (Finsupp.single i 1) (f j) * v i
        map_add' := fun v₁ v₂ => by
          ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          ext j; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
    have hker : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ L v = 0 := by
      by_contra hno
      apply hnot_inj
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      exact hno ⟨v, hv0, hv⟩
    rcases hker with ⟨v, hv_ne, hv_ker⟩
    have hev := congrArg (MvPolynomial.eval v) hpoly_eq
    simp only [map_sum, map_pow, MvPolynomial.eval_X] at hev
    have hR0 : ∑ j : Fin 2, (MvPolynomial.eval v (f j)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hf_lin j v]
      have hj : L v j = 0 := congrArg (fun g => g j) hv_ker
      simp [L] at hj
      rw [hj, zero_pow (by decide)]
    rw [hR0] at hev
    apply hv_ne
    ext i
    have hsq : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp hev i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq

/-! ## Part 4: Projective Line `C = V(z)` Exactness `p(d) = 2` -/

private theorem nonneg_poly_sum_two_sq :
    ∀ (n : ℕ) (g : Polynomial ℝ), g.natDegree ≤ n →
      (∀ t : ℝ, 0 ≤ g.eval t) →
      ∃ u v : Polynomial ℝ, g = u ^ 2 + v ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hdeg hnn
    by_cases hg0 : g = 0
    · exact ⟨0, 0, by simp [hg0]⟩
    · by_cases hdeg0 : g.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have hc : 0 ≤ g.coeff 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          exact hnn 0
        refine ⟨Polynomial.C (Real.sqrt (g.coeff 0)), 0, ?_⟩
        rw [zero_pow (by decide), add_zero, sq, ← map_mul, Real.mul_self_sqrt hc]
      · have hpos : 0 < (g.map (algebraMap ℝ ℂ)).degree := by
          rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
            Polynomial.degree_eq_natDegree hg0]
          exact_mod_cast (Nat.pos_of_ne_zero hdeg0)
        rcases Complex.exists_root hpos with ⟨α, hα⟩
        by_cases him : α.im = 0
        · let r : ℝ := α.re
          have hαr : α = (r : ℂ) := Complex.ext rfl (by simp [him])
          have hr_root : g.eval r = 0 := by
            have h1 := Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := g) (x := r)
            rw [Complex.coe_algebraMap, ← hαr, hα] at h1
            exact Complex.ofReal_eq_zero.mp h1.symm
          have hdvd1 : Polynomial.X - Polynomial.C r ∣ g :=
            Polynomial.dvd_iff_isRoot.mpr hr_root
          rcases hdvd1 with ⟨q, hq⟩
          have hqr0 : q.eval r = 0 := by
            by_contra hqr_ne
            have hcont : Continuous (fun t : ℝ => q.eval t) := q.continuous
            rcases lt_or_gt_of_ne hqr_ne with hneg | hposq
            · have hopen : IsOpen {t : ℝ | q.eval t < 0} := isOpen_lt hcont continuous_const
              rcases Metric.isOpen_iff.mp hopen r hneg with ⟨ε, hε, hball⟩
              let t := r + ε / 2
              have ht_mem : t ∈ Metric.ball r ε := by
                rw [Metric.mem_ball, Real.dist_eq]
                simp only [t, add_sub_cancel_left, abs_of_pos (half_pos hε)]
                linarith
              have hqt : q.eval t < 0 := hball ht_mem
              have hgt : g.eval t < 0 := by
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                have htr : 0 < t - r := by simp [t]; linarith
                exact mul_neg_of_pos_of_neg htr hqt
              linarith [hnn t]
            · have hopen : IsOpen {t : ℝ | 0 < q.eval t} := isOpen_lt continuous_const hcont
              rcases Metric.isOpen_iff.mp hopen r hposq with ⟨ε, hε, hball⟩
              let t := r - ε / 2
              have ht_mem : t ∈ Metric.ball r ε := by
                rw [Metric.mem_ball, Real.dist_eq]
                simp only [t, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
                linarith
              have hqt : 0 < q.eval t := hball ht_mem
              have hgt : g.eval t < 0 := by
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                have htr : t - r < 0 := by simp [t]; linarith
                exact mul_neg_of_neg_of_pos htr hqt
              linarith [hnn t]
          rcases Polynomial.dvd_iff_isRoot.mpr hqr0 with ⟨h, hh⟩
          have hgh : g = (Polynomial.X - Polynomial.C r) ^ 2 * h := by
            rw [hq, hh]; ring
          have hh_ne : h ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hgh; exact hg0 hgh
          have hh_deg : h.natDegree < g.natDegree := by
            have hlin_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
            rw [hgh, Polynomial.natDegree_mul hlin_ne hh_ne,
              Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
            omega
          have hh_nn : ∀ t : ℝ, 0 ≤ h.eval t := by
            intro t
            by_cases htr : t = r
            · subst htr
              by_contra hnot
              have hlt : h.eval r < 0 := lt_of_not_ge hnot
              have hopen : IsOpen {s : ℝ | h.eval s < 0} :=
                isOpen_lt h.continuous continuous_const
              rcases Metric.isOpen_iff.mp hopen r hlt with ⟨ε, hε, hball⟩
              let s := r + ε / 2
              have hs_mem : s ∈ Metric.ball r ε := by
                rw [Metric.mem_ball, Real.dist_eq]
                simp only [s, add_sub_cancel_left, abs_of_pos (half_pos hε)]
                linarith
              have hhs : h.eval s < 0 := hball hs_mem
              have hgs : g.eval s < 0 := by
                rw [hgh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C]
                have hsr : 0 < (s - r) ^ 2 := sq_pos_of_pos (by simp [s]; linarith)
                exact mul_neg_of_pos_of_neg hsr hhs
              linarith [hnn s]
            · have hpos_sq : 0 < (t - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htr)
              have hgt : 0 ≤ (t - r) ^ 2 * h.eval t := by
                have := hnn t
                rwa [hgh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at this
              exact nonneg_of_mul_nonneg_right hgt hpos_sq
          rcases ih h.natDegree (lt_of_lt_of_le hh_deg hdeg) h (le_refl _) hh_nn with ⟨u, v, huv⟩
          refine ⟨(Polynomial.X - Polynomial.C r) * u, (Polynomial.X - Polynomial.C r) * v, ?_⟩
          rw [hgh, huv]
          ring
        · let a : ℝ := α.re
          let b : ℝ := α.im
          let q : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
          have hq_monic : q.Monic := by
            have h1 : ((Polynomial.X - Polynomial.C a) ^ 2).Monic :=
              (Polynomial.monic_X_sub_C a).pow 2
            have h2 : (Polynomial.C (b ^ 2)).degree < ((Polynomial.X - Polynomial.C a) ^ 2).degree := by
              rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a)),
                Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
              exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
            exact h1.add_of_left h2
          have hq_deg : q.natDegree = 2 := by
            have h1 : ((Polynomial.X - Polynomial.C a) ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
            have h2 : (Polynomial.C (b ^ 2)).natDegree < ((Polynomial.X - Polynomial.C a) ^ 2).natDegree := by
              rw [Polynomial.natDegree_C, h1]; decide
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
          have hq_root : (q.map (algebraMap ℝ ℂ)).eval α = 0 := by
            simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
            apply Complex.ext
            · simp [a, b, sq]
            · simp [a, b, sq]
          have hmod : g %ₘ q = 0 := by
            have hdiv := Polynomial.modByMonic_add_div g q
            have hrem_root : ((g %ₘ q).map (algebraMap ℝ ℂ)).eval α = 0 := by
              have h1 := congrArg (fun p : Polynomial ℝ => (p.map (algebraMap ℝ ℂ)).eval α) hdiv
              simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
                Polynomial.eval_mul] at h1
              rw [hq_root, zero_mul, add_zero] at h1
              rw [h1, hα]
            have hrem_deg : (g %ₘ q).natDegree < 2 := by
              by_cases hr0 : g %ₘ q = 0
              · rw [hr0, Polynomial.natDegree_zero]; decide
              · have hlt := Polynomial.degree_modByMonic_lt g hq_monic
                rw [Polynomial.degree_eq_natDegree hr0,
                  Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_deg] at hlt
                exact_mod_cast hlt
            have hrem_eq : g %ₘ q =
                Polynomial.C ((g %ₘ q).coeff 0) + Polynomial.C ((g %ₘ q).coeff 1) * Polynomial.X := by
              ext k
              match k with
              | 0 => simp
              | 1 => simp
              | k + 2 =>
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                simp
            rw [hrem_eq] at hrem_root
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              Complex.coe_algebraMap] at hrem_root
            have him0 : (g %ₘ q).coeff 1 * b = 0 := by
              have := congrArg Complex.im hrem_root
              simpa [b] using this
            have hc1 : (g %ₘ q).coeff 1 = 0 := (mul_eq_zero.mp him0).resolve_right him
            have hre0 : (g %ₘ q).coeff 0 = 0 := by
              have := congrArg Complex.re hrem_root
              simpa [hc1] using this
            rw [hrem_eq, hc1, hre0]
            simp
          let h : Polynomial ℝ := g /ₘ q
          have hgh : g = q * h := by
            have hdiv := Polynomial.modByMonic_add_div g q
            rw [hmod, zero_add] at hdiv
            exact hdiv.symm
          have hh_ne : h ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hgh; exact hg0 hgh
          have hh_deg : h.natDegree < g.natDegree := by
            rw [hgh, Polynomial.natDegree_mul hq_monic.ne_zero hh_ne, hq_deg]
            omega
          have hh_nn : ∀ t : ℝ, 0 ≤ h.eval t := by
            intro t
            have hqt : 0 < q.eval t := by
              simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C]
              have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero him
              linarith [sq_nonneg (t - a)]
            have hgt : 0 ≤ q.eval t * h.eval t := by
              have := hnn t
              rwa [hgh, Polynomial.eval_mul] at this
            exact nonneg_of_mul_nonneg_right hgt hqt
          rcases ih h.natDegree (lt_of_lt_of_le hh_deg hdeg) h (le_refl _) hh_nn with ⟨u, v, huv⟩
          refine ⟨(Polynomial.X - Polynomial.C a) * u - Polynomial.C b * v,
                  (Polynomial.X - Polynomial.C a) * v + Polynomial.C b * u, ?_⟩
          rw [hgh, huv]
          dsimp only [q]
          rw [map_pow]
          ring

private theorem natDegree_le_of_sq_add_sq {u v : Polynomial ℝ} {d : ℕ}
    (h : (u ^ 2 + v ^ 2).natDegree ≤ 2 * d) :
    u.natDegree ≤ d ∧ v.natDegree ≤ d := by
  have hbound : ∀ p q : Polynomial ℝ, (p ^ 2 + q ^ 2).natDegree ≤ 2 * d → p.natDegree ≤ d := by
    intro p q hpq
    by_contra hgt
    have hp_ne : p ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
    let k := max p.natDegree q.natDegree
    have hk : d < k := lt_of_lt_of_le (Nat.lt_of_not_ge hgt) (le_max_left _ _)
    have hcoeff_ne : (p ^ 2 + q ^ 2).coeff (2 * k) ≠ 0 := by
      rw [Polynomial.coeff_add]
      have hsq_coeff : ∀ r : Polynomial ℝ, r.natDegree ≤ k →
          (r ^ 2).coeff (2 * k) = (r.coeff k) ^ 2 := by
        intro r hr
        rw [sq, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (k, k)]
        · exact (sq (r.coeff k)).symm
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : k < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
          · have h2 : k < x.2 := by
              have : x.1 ≠ k := fun h => hne (Prod.ext h (by omega))
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
        · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr (by omega))).elim
      rw [hsq_coeff p (le_max_left _ _), hsq_coeff q (le_max_right _ _)]
      have hpos : 0 < (p.coeff k) ^ 2 + (q.coeff k) ^ 2 := by
        by_cases hp_eq : p.natDegree = k
        · have hlead : p.coeff k ≠ 0 := by
            rw [← hp_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
          linarith [sq_pos_of_ne_zero hlead, sq_nonneg (q.coeff k)]
        · have hq_eq : q.natDegree = k := by omega
          have hq_ne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hq_eq; omega
          have hlead : q.coeff k ≠ 0 := by
            rw [← hq_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
          linarith [sq_pos_of_ne_zero hlead, sq_nonneg (p.coeff k)]
      exact ne_of_gt hpos
    exact hcoeff_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  exact ⟨hbound u v h, hbound v u (by rwa [add_comm])⟩

private noncomputable def homog2 (d : ℕ) (u : Polynomial ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C (u.coeff k) * (MvPolynomial.X 0) ^ k * (MvPolynomial.X 1) ^ (d - k)

private theorem homog2_isHomogeneous (d : ℕ) (u : Polynomial ℝ) :
    (homog2 d u).IsHomogeneous d := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  rw [Finset.mem_range] at hk
  have h1 : (MvPolynomial.C (u.coeff k) * (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ k).IsHomogeneous k := by
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin 3) (u.coeff k)).mul
        ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow k)
  have h2 := h1.mul ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow (d - k))
  simpa [one_mul, Nat.add_sub_of_le (show k ≤ d by omega)] using h2

private theorem dehomog_homog2 (d : ℕ) (u : Polynomial ℝ) (hu : u.natDegree ≤ d) :
    MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ)
      (homog2 d u) = u := by
  simp only [homog2, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (Polynomial.as_sum_range_C_mul_X_pow' u (Nat.lt_succ_of_le hu)).symm

private theorem eq_mod_X2_of_homog_dehomog_eq (m : ℕ) {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m)
    (hdehom : MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ) P =
      MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ) Q) :
    Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) ℝ))) P =
      Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) ℝ))) Q := by
  let I := Ideal.span ({MvPolynomial.X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) ℝ))
  let R := P - Q
  have hR_hom : R.IsHomogeneous m := hP.sub hQ
  have hR_dehom : MvPolynomial.aeval
      (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ) R = 0 := by
    rw [map_sub, hdehom, sub_self]
  rw [Ideal.Quotient.eq]
  change R ∈ I
  rw [MvPolynomial.as_sum R]
  apply Ideal.sum_mem I
  intro e he
  by_cases he2 : e 2 = 0
  · have hcoeff0 : MvPolynomial.coeff e R = 0 := by
      have hsum : e 0 + e 1 = m := by
        have htot := hR_hom (MvPolynomial.mem_support_iff.mp he)
        rw [weight_one_fin3, he2, add_zero] at htot
        exact htot
      have hval := congrArg (fun p : Polynomial ℝ => p.coeff (e 0)) hR_dehom
      rw [Polynomial.coeff_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hval
      rw [Polynomial.finsetSum_coeff] at hval
      rw [Finset.sum_eq_single e] at hval
      · rw [Fin.prod_univ_three] at hval
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
          he2, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_self] at hval
        exact hval
      · intro e' he' hne
        by_cases he'2 : e' 2 = 0
        · have hsum' : e' 0 + e' 1 = m := by
            have htot' := hR_hom (MvPolynomial.mem_support_iff.mp he')
            rw [weight_one_fin3, he'2, add_zero] at htot'
            exact htot'
          have hne0 : e' 0 ≠ e 0 := by
            intro h0
            apply hne
            ext i
            fin_cases i
            · exact h0
            · change e' 1 = e 1; omega
            · change e' 2 = e 2; rw [he'2, he2]
          rw [Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
            he'2, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, if_neg (Ne.symm hne0), mul_zero]
        · rw [Fin.prod_univ_three]
          simp [zero_pow he'2]
      · intro hnot; exact (hnot he).elim
    rw [hcoeff0, map_zero]
    exact I.zero_mem
  · have hdvd : MvPolynomial.X (2 : Fin 3) ∣ MvPolynomial.monomial e (MvPolynomial.coeff e R) := by
      have hge : 1 ≤ e 2 := Nat.pos_of_ne_zero he2
      have he_eq : e = Finsupp.single (2 : Fin 3) 1 + (e - Finsupp.single (2 : Fin 3) 1) := by
        ext i
        fin_cases i
        · simp
        · simp
        · change e 2 = (Finsupp.single (2 : Fin 3) 1) 2 + (e 2 - (Finsupp.single (2 : Fin 3) 1) 2)
          rw [Finsupp.single_eq_same]
          omega
      refine ⟨MvPolynomial.monomial (e - Finsupp.single (2 : Fin 3) 1) (MvPolynomial.coeff e R), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← he_eq]
    exact Ideal.mem_span_singleton.mpr hdvd

private theorem part4_proof : part4_line_exact_two := by
  intro d hd
  let F : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (2 : Fin 3)
  let I := Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ))
  let mk := Ideal.Quotient.mk I
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ)
  refine ⟨?_, ?_⟩
  · intro h ⟨N, f, hf_hom, hh⟩
    let g : Polynomial ℝ := ∑ i : Fin N, (φ (f i)) ^ 2
    have hg_nn : ∀ t : ℝ, 0 ≤ g.eval t := by
      intro t
      simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_pow]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have hg_deg : g.natDegree ≤ 2 * d := by
      have hfi_deg : ∀ i : Fin N, (φ (f i)).natDegree ≤ d := by
        intro i
        rw [MvPolynomial.as_sum (f i), map_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le d, fun e he => ?_⟩
        have htot := hf_hom i (MvPolynomial.mem_support_iff.mp he)
        rw [weight_one_fin3] at htot
        dsimp only [Function.comp_apply, φ]
        rw [MvPolynomial.aeval_monomial]
        by_cases he2 : e 2 = 0
        · have hprod : (e.prod fun j k =>
              (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ) j ^ k) =
              Polynomial.X ^ (e 0) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
            simp [he2]
          rw [hprod]
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            (by rw [Polynomial.natDegree_X_pow]; omega)
        · have hprod : (e.prod fun j k =>
              (![Polynomial.X, (1 : Polynomial ℝ), 0] : Fin 3 → Polynomial ℝ) j ^ k) = 0 := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
            simp [zero_pow he2]
          rw [hprod, mul_zero, Polynomial.natDegree_zero]
          exact Nat.zero_le d
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      exact (Polynomial.natDegree_pow_le).trans (by have := hfi_deg i; omega)
    rcases nonneg_poly_sum_two_sq g.natDegree g (le_refl _) hg_nn with ⟨u, v, huv⟩
    have ⟨hu_deg, hv_deg⟩ := natDegree_le_of_sq_add_sq (huv ▸ hg_deg)
    let U := homog2 d u
    let V := homog2 d v
    refine ⟨![U, V], fun i => by fin_cases i <;> exact homog2_isHomogeneous d _, ?_⟩
    rw [hh]
    have hP_hom : (∑ i : Fin N, (f i) ^ 2).IsHomogeneous (2 * d) := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      simpa [mul_comm d 2] using (hf_hom i).pow 2
    have hQ_hom : (U ^ 2 + V ^ 2).IsHomogeneous (2 * d) := by
      apply MvPolynomial.IsHomogeneous.add
      · simpa [mul_comm d 2] using (homog2_isHomogeneous d u).pow 2
      · simpa [mul_comm d 2] using (homog2_isHomogeneous d v).pow 2
    have hdehom : φ (∑ i : Fin N, (f i) ^ 2) = φ (U ^ 2 + V ^ 2) := by
      simp only [map_sum, map_add, map_pow]
      change g = φ U ^ 2 + φ V ^ 2
      dsimp only [φ, U, V]
      rw [dehomog_homog2 d u hu_deg, dehomog_homog2 d v hv_deg]
      exact huv
    have heq := eq_mod_X2_of_homog_dehomog_eq (2 * d) hP_hom hQ_hom hdehom
    simpa [mk, I, F, Fin.sum_univ_two, map_sum, map_add, map_pow] using heq
  · intro hbound
    let h : PlaneCoordRing F :=
      (mk ((MvPolynomial.X (0 : Fin 3)) ^ d)) ^ 2 + (mk ((MvPolynomial.X (1 : Fin 3)) ^ d)) ^ 2
    have h_sos : IsSumOfSquares F d h := by
      refine ⟨2, ![(MvPolynomial.X (0 : Fin 3)) ^ d, (MvPolynomial.X (1 : Fin 3)) ^ d], ?_, ?_⟩
      · intro i
        fin_cases i
        · simpa using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow d
        · simpa using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow d
      · simp [h, mk, I, F, Fin.sum_univ_two]
    rcases hbound h h_sos with ⟨f, _, hfeq⟩
    simp only [Fin.sum_univ_one] at hfeq
    have hmem : ((MvPolynomial.X (0 : Fin 3)) ^ d) ^ 2 + ((MvPolynomial.X (1 : Fin 3)) ^ d) ^ 2 -
        (f 0) ^ 2 ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa [h, mk, map_add, map_pow] using hfeq
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    let p : Polynomial ℝ := φ (f 0)
    have hpeq : Polynomial.X ^ (2 * d) + 1 = p ^ 2 := by
      have h1 := congrArg φ hq
      have hF0 : φ F = 0 := by simp [φ, F]
      rw [map_mul, hF0, zero_mul, map_sub, map_add, map_pow, map_pow, map_pow,
        map_pow, map_pow] at h1
      have hX0 : φ (MvPolynomial.X (0 : Fin 3)) = Polynomial.X := by simp [φ]
      have hX1 : φ (MvPolynomial.X (1 : Fin 3)) = 1 := by simp [φ]
      rw [hX0, hX1, one_pow, one_pow, ← pow_mul, mul_comm d 2] at h1
      exact sub_eq_zero.mp h1
    have hderiv := congrArg Polynomial.derivative hpeq
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, add_zero,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one] at hderiv
    have hmul : Polynomial.C (d : ℝ) * Polynomial.X ^ (2 * d - 1) = p * Polynomial.derivative p := by
      have h2 : Polynomial.C (2 : ℝ) * (Polynomial.C (d : ℝ) * Polynomial.X ^ (2 * d - 1)) =
          Polynomial.C (2 : ℝ) * (p * Polynomial.derivative p) := by
        have hcast : Polynomial.C ((2 * d : ℕ) : ℝ) = Polynomial.C (2 : ℝ) * Polynomial.C (d : ℝ) := by
          rw [← map_mul]; push_cast; rfl
        have hp1 : p ^ (2 - 1) = p := pow_one p
        rw [hp1, hcast] at hderiv
        calc Polynomial.C (2 : ℝ) * (Polynomial.C (d : ℝ) * Polynomial.X ^ (2 * d - 1))
            = Polynomial.C (2 : ℝ) * Polynomial.C (d : ℝ) * Polynomial.X ^ (2 * d - 1) := by ring
          _ = Polynomial.C (2 : ℝ) * p * Polynomial.derivative p := by
                simpa using hderiv
          _ = Polynomial.C (2 : ℝ) * (p * Polynomial.derivative p) := by ring
      exact mul_left_cancel₀ (by simp : (Polynomial.C (2 : ℝ) : Polynomial ℝ) ≠ 0) h2
    have hp_dvd : p ∣ Polynomial.X ^ (2 * d - 1) := by
      refine ⟨Polynomial.C ((d : ℝ)⁻¹) * Polynomial.derivative p, ?_⟩
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      calc Polynomial.X ^ (2 * d - 1)
          = Polynomial.C ((d : ℝ)⁻¹) * (Polynomial.C (d : ℝ) * Polynomial.X ^ (2 * d - 1)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
        _ = Polynomial.C ((d : ℝ)⁻¹) * (p * Polynomial.derivative p) := by rw [hmul]
        _ = p * (Polynomial.C ((d : ℝ)⁻¹) * Polynomial.derivative p) := by ring
    have hp0 : p.eval 0 ≠ 0 := by
      intro h0
      have hev := congrArg (fun r : Polynomial ℝ => r.eval 0) hpeq
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        zero_pow (show 2 * d ≠ 0 by omega), zero_add, h0] at hev
      norm_num at hev
    have hnot_dvd : ¬ Polynomial.X ∣ p := by
      intro hdvd
      rw [show (Polynomial.X : Polynomial ℝ) = Polynomial.X - Polynomial.C 0 by simp] at hdvd
      exact hp0 (Polynomial.dvd_iff_isRoot.mp hdvd)
    have hp_dvd_one : ∀ k : ℕ, p ∣ Polynomial.X ^ k → p ∣ 1 := by
      intro k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro hk
        rcases hk with ⟨r, hr⟩
        have hX_dvd : Polynomial.X ∣ p * r := by
          rw [← hr, pow_succ]
          exact dvd_mul_left _ _
        rcases Polynomial.prime_X.dvd_or_dvd hX_dvd with hXp | hXr
        · exact (hnot_dvd hXp).elim
        · rcases hXr with ⟨r', rfl⟩
          apply ih
          refine ⟨r', ?_⟩
          apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ))
          calc Polynomial.X * Polynomial.X ^ k
              = Polynomial.X ^ (k + 1) := by rw [pow_succ']
            _ = p * (Polynomial.X * r') := hr
            _ = Polynomial.X * (p * r') := by ring
    have hp_unit : IsUnit p := isUnit_of_dvd_one (hp_dvd_one (2 * d - 1) hp_dvd)
    have hp_deg : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hp_unit
    have hdeg_eq := congrArg Polynomial.natDegree hpeq
    rw [Polynomial.natDegree_pow, hp_deg, mul_zero] at hdeg_eq
    have hdeg_lhs : (Polynomial.X ^ (2 * d) + (1 : Polynomial ℝ)).natDegree = 2 * d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (2 * d)
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        omega
    rw [hdeg_lhs] at hdeg_eq
    omega

end OMA.P_mo_331480

theorem OMA.solution : type_of% @OMA.S_mo_331480.main :=
  ⟨OMA.P_mo_331480.part1_proof,
   OMA.P_mo_331480.part2_proof,
   OMA.P_mo_331480.part3_proof,
   OMA.P_mo_331480.part4_proof⟩
