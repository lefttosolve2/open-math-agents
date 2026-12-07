import OMAStatements.S_mo_159418
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Affirmative solution to MathOverflow 159418 (Can discrepancy change after pseudo-isomorphisms?).

Start from the smooth projective threefold Atiyah flop `X_0 ⇢ Y_0` given by the two small
toric resolutions with primitive rays `u_1 = (1, 0, 0)`, `v_1 = (0, 1, 0)`, `u_2 = (0, 1, 1)`,
`v_2 = (1, 0, 1)`, `w = (-1, -1, -1)` (with `u_1 + u_2 = v_1 + v_2 = -w`), and blow up the
smooth torus-invariant curve `V(u_1, v_1)` (inserting ray `r_D = u_1 + v_1 = (1, 1, 0)`) on
both sides to obtain smooth irreducible projective threefolds `X, Y ⊆ ℙ^22(ℂ)`. The induced
birational map `f : X ⇢ Y` is a pseudo-isomorphism restricting to a regular isomorphism
`U ≃ V` on the union of the five `w`-charts, with `X \ U = V_X(u_1, u_2) ∪ V_X(r_D, u_2)` and
`Y \ V = V_Y(v_1, v_2) ∪ V_Y(r_D, v_2)` each a union of two smooth projective rational curves.

On the common smooth projective toric blow-up `Z ⊆ ℙ^56(ℂ)` obtained by inserting the
primitive rays `r_E = (1, 1, 1)`, `r_{E'} = (1, 2, 1)`, and `r_{E''} = (2, 1, 1)`, with
regular birational morphisms `p : Z → X` and `q : Z → Y` satisfying `q = f ∘ p` on `p⁻¹(U)`,
the prime divisor `E = V_Z(r_{E'})` satisfies `r_{E'} = r_D + u_2` in the fan of `X` and
`r_{E'} = 2 v_1 + v_2` in the fan of `Y`. In local algebraic coordinates `(y_0, y_1, y_2)` on
`Z` with `E = {y_0 = 0}`, the morphism `p` is `(y_0 y_1, y_2, y_0 y_2)` with Jacobian
determinant `y_0 · y_2` (discrepancy `a_1 = 1`), whereas `q` is `(y_1, y_0^2 y_2, y_0 y_2)`
with Jacobian determinant `-y_0^2 · y_2` (discrepancy `a_2 = 2 ≠ 1`).
-/

noncomputable section

open scoped Classical
open OMA.S_mo_159418 MvPolynomial Filter

namespace Mo159418

/-! ### Section 1: Projective Space and Zariski Topology Helpers -/

lemma units_val_prod {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) :
    (((∏ i ∈ s, f i : ℂˣ) : ℂ)) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod (Units.coeHom ℂ) f s

lemma units_prod_zpow_sum {ι : Type*} (s : Finset ι) (u : ℂˣ) (e : ι → ℤ) :
    ∏ i ∈ s, u ^ e i = u ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

lemma units_prod_zpow {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) (n : ℤ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, f i ^ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]

lemma chartVec_ne_zero {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) : chartVec i z ≠ 0 :=
  fun h => one_ne_zero
    ((Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z).symm.trans (congr_fun h i))

lemma mk_eq_mk_iff_unit {N : ℕ} {u v : Fin (N + 1) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv ↔ ∃ c : ℂˣ, v = c • u := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩,
    fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [hc, inv_smul_smul]⟩⟩

lemma mk_eq_of_cross {N : ℕ} {u v : Fin (N + 1) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (i₀ j₀ : Fin (N + 1)) (hui : u i₀ ≠ 0) (hvj : v j₀ ≠ 0)
    (hcr : ∀ a b : Fin (N + 1), u a * v b = u b * v a) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv := by
  rw [mk_eq_mk_iff_unit]
  have hvi : v i₀ ≠ 0 := fun h0 => by
    have h := hcr i₀ j₀; rw [h0, mul_zero] at h
    exact mul_ne_zero hui hvj h
  refine ⟨Units.mk0 (v i₀ / u i₀) (div_ne_zero hvi hui), funext fun a => ?_⟩
  change v a = v i₀ / u i₀ * u a
  have h := hcr a i₀
  field_simp [hui]
  linear_combination -h

lemma cross_of_mk_eq {N : ℕ} {u v : Fin (N + 1) → ℂ} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv) (a b : Fin (N + 1)) :
    u a * v b = u b * v a := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit hu hv).mp h
  have ha := congr_fun hc a
  have hb := congr_fun hc b
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at ha hb
  rw [ha, hb]; ring

lemma chartToProj_injective {N : ℕ} (i : Fin (N + 1)) :
    Function.Injective (chartToProj (N := N) i) := by
  intro z₁ z₂ h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff_unit _ _).mp h
  have hci : (1 : ℂ) = (c : ℂ) * 1 := by
    simpa [chartVec, Units.smul_def] using congr_fun hc i
  have hc1 : (c : ℂ) = 1 := by linear_combination -hci
  ext r
  have hr := congr_fun hc (i.succAbove r)
  simp only [chartVec, Fin.insertNth_apply_succAbove, Pi.smul_apply, Units.smul_def,
    smul_eq_mul, hc1, one_mul] at hr
  exact hr.symm

lemma eq_chartToProj_of_ne_zero {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0)
    {i : Fin (N + 1)} (hvi : v i ≠ 0) :
    Projectivization.mk ℂ v hv = chartToProj i (fun r => v (i.succAbove r) / v i) := by
  rw [chartToProj, mk_eq_mk_iff_unit]
  refine ⟨Units.mk0 (v i)⁻¹ (inv_ne_zero hvi), funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp [chartVec, Units.smul_def, inv_mul_cancel₀ hvi]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [chartVec, Units.smul_def, div_eq_mul_inv, mul_comm]

lemma eval_smul_homog {σ : Type*} {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : f.IsHomogeneous k) (c : ℂ) (v : σ → ℂ) :
    eval (c • v) f = c ^ k * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma mem_homogZeroLocus_mk {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k)
    {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ homogZeroLocus S ↔ ∀ f ∈ S, eval v f = 0 := by
  refine ⟨fun h f hf => h f hf v hv rfl, fun h f hf w hw hmk => ?_⟩
  obtain ⟨c, rfl⟩ := (mk_eq_mk_iff_unit hv hw).mp hmk.symm
  obtain ⟨k, hfk⟩ := hS f hf
  change eval ((c : ℂ) • v) f = 0
  rw [eval_smul_homog hfk, h f hf, mul_zero]

lemma isProjZariskiClosed_inter {N : ℕ} {Z₁ Z₂ : Set (ProjSpace N)}
    (h₁ : IsProjZariskiClosed Z₁) (h₂ : IsProjZariskiClosed Z₂) :
    IsProjZariskiClosed (Z₁ ∩ Z₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  have hU : ∀ f ∈ S₁ ∪ S₂, ∃ k : ℕ, f.IsHomogeneous k := fun f hf => hf.elim (hS₁ f) (hS₂ f)
  refine ⟨S₁ ∪ S₂, hU, ?_⟩
  ext x
  induction x using Projectivization.ind with | h v hv =>
  simp only [Set.mem_inter_iff, mem_homogZeroLocus_mk hS₁ hv, mem_homogZeroLocus_mk hS₂ hv,
    mem_homogZeroLocus_mk hU hv, Set.mem_union]
  exact ⟨fun ⟨a, b⟩ f hf => hf.elim (a f) (b f),
    fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩

lemma isProjZariskiClosed_union {N : ℕ} {Z₁ Z₂ : Set (ProjSpace N)}
    (h₁ : IsProjZariskiClosed Z₁) (h₂ : IsProjZariskiClosed Z₂) :
    IsProjZariskiClosed (Z₁ ∪ Z₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {f | ∃ f₁ ∈ S₁, ∃ f₂ ∈ S₂, f = f₁ * f₂}
  have hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hS₁ f₁ hf₁
    obtain ⟨k₂, hk₂⟩ := hS₂ f₂ hf₂
    exact ⟨k₁ + k₂, hk₁.mul hk₂⟩
  refine ⟨S, hS, ?_⟩
  ext x
  induction x using Projectivization.ind with | h v hv =>
  simp only [Set.mem_union, mem_homogZeroLocus_mk hS₁ hv, mem_homogZeroLocus_mk hS₂ hv,
    mem_homogZeroLocus_mk hS hv]
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [map_mul]
    exact h.elim (fun a => by rw [a f₁ hf₁, zero_mul]) (fun b => by rw [b f₂ hf₂, mul_zero])
  · by_cases h1 : ∀ f₁ ∈ S₁, eval v f₁ = 0
    · exact Or.inl h1
    · push Not at h1
      rcases h1 with ⟨f₁, hf₁, hne⟩
      refine Or.inr fun f₂ hf₂ => ?_
      have hm := h (f₁ * f₂) ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      rw [map_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hne

lemma isProjZariskiClosed_empty (N : ℕ) : IsProjZariskiClosed (∅ : Set (ProjSpace N)) := by
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) := Set.range fun i : Fin (N + 1) => X i
  have hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨i, rfl⟩; exact ⟨1, isHomogeneous_X ℂ i⟩
  refine ⟨S, hS, ?_⟩
  ext x
  induction x using Projectivization.ind with | h v hv =>
  simp only [Set.mem_empty_iff_false, mem_homogZeroLocus_mk hS hv, S, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, eval_X, false_iff]
  exact fun hall => hv (funext hall)

lemma isProjZariskiClosed_singleton {N : ℕ} (x : ProjSpace N) :
    IsProjZariskiClosed ({x} : Set (ProjSpace N)) := by
  induction x using Projectivization.ind with | h u hu =>
  obtain ⟨i₀, hui⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {f | ∃ a b : Fin (N + 1), f = C (u a) * X b - C (u b) * X a}
  have hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨1, ?_⟩
    have ha : (C (u a) * X b : MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin (N + 1)) (u a)).mul (isHomogeneous_X ℂ b)
    have hb : (C (u b) * X a : MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin (N + 1)) (u b)).mul (isHomogeneous_X ℂ a)
    exact ha.sub hb
  refine ⟨S, hS, ?_⟩
  ext y
  induction y using Projectivization.ind with | h v hv =>
  simp only [Set.mem_singleton_iff, mem_homogZeroLocus_mk hS hv]
  refine ⟨?_, fun h => ?_⟩
  · rintro heq _ ⟨a, b, rfl⟩
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff_unit hu hv).mp heq.symm
    simp only [map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  · obtain ⟨j₀, hvj⟩ : ∃ j₀, v j₀ ≠ 0 := Function.ne_iff.mp hv
    exact (mk_eq_of_cross hu hv i₀ j₀ hui hvj fun a b => by
      have hab := h _ ⟨a, b, rfl⟩
      simp only [map_sub, map_mul, eval_C, eval_X] at hab
      exact sub_eq_zero.mp hab).symm

lemma isProjZariskiClosed_finite {N : ℕ} {F : Set (ProjSpace N)} (hF : F.Finite) :
    IsProjZariskiClosed F := by
  refine Set.Finite.induction_on_subset F hF (isProjZariskiClosed_empty N) fun {a _} _ _ _ hs => ?_
  rw [Set.insert_eq]; exact isProjZariskiClosed_union (isProjZariskiClosed_singleton a) hs

lemma isProjSubvariety_singleton {N : ℕ} (x : ProjSpace N) :
    IsProjSubvariety ({x} : Set (ProjSpace N)) :=
  ⟨isProjZariskiClosed_singleton x, Set.singleton_nonempty x, fun Z₁ Z₂ _ _ h => by
    rcases h (Set.mem_singleton x) with h1 | h2
    · exact Or.inl (Set.singleton_subset_iff.mpr h1)
    · exact Or.inr (Set.singleton_subset_iff.mpr h2)⟩

lemma finite_subvariety_eq_singleton {N : ℕ} {Z : Set (ProjSpace N)}
    (hZ : IsProjSubvariety Z) (hfin : Z.Finite) : ∃ x : ProjSpace N, Z = {x} := by
  obtain ⟨x, hx⟩ := hZ.2.1
  refine ⟨x, Set.Subset.antisymm (fun y hy => ?_) (Set.singleton_subset_iff.mpr hx)⟩
  by_contra hyx
  have hcov : Z ⊆ {x} ∪ (Z \ {x}) := fun z hz =>
    if hzx : z = x then Or.inl hzx else Or.inr ⟨hz, hzx⟩
  rcases hZ.2.2 {x} (Z \ {x}) (isProjZariskiClosed_singleton x)
      (isProjZariskiClosed_finite hfin.sdiff) hcov with h1 | h2
  · exact hyx (h1 hy)
  · exact (h2 hx).2 rfl

lemma isProjCurve_of_p1_param {N : ℕ} {D : Set (ProjSpace N)} (hDcl : IsProjZariskiClosed D)
    (γ : ℂ → ProjSpace N) (pInf : ProjSpace N)
    (hD : D = Set.range γ ∪ {pInf}) (hinj : Function.Injective γ)
    (hdich : ∀ W : Set (ProjSpace N), IsProjZariskiClosed W → D ⊆ W ∨ (D ∩ W).Finite) :
    IsProjCurve D := by
  have hinf : D.Infinite := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rw [hD]; exact Set.subset_union_left
  have hsub : IsProjSubvariety D := by
    refine ⟨hDcl, ⟨pInf, by rw [hD]; exact Or.inr rfl⟩, fun Z₁ Z₂ hZ₁ hZ₂ hcov => ?_⟩
    rcases hdich Z₁ hZ₁ with h1 | hf1
    · exact Or.inl h1
    · rcases hdich Z₂ hZ₂ with h2 | hf2
      · exact Or.inr h2
      · exfalso
        refine hinf ((hf1.union hf2).subset fun x hx => ?_)
        exact (hcov hx).elim (fun a => Or.inl ⟨hx, a⟩) (fun b => Or.inr ⟨hx, b⟩)
  refine ⟨hsub, ?_, ?_⟩
  · refine ⟨![{pInf}, D], ?_, ?_⟩
    · intro k; fin_cases k
      · exact ⟨isProjSubvariety_singleton pInf,
          Set.singleton_subset_iff.mpr (by rw [hD]; exact Or.inr rfl)⟩
      · exact ⟨hsub, Set.Subset.rfl⟩
    · intro k; fin_cases k
      refine Set.ssubset_iff_subset_ne.mpr
        ⟨Set.singleton_subset_iff.mpr (by rw [hD]; exact Or.inr rfl), fun heq => ?_⟩
      have heq' : ({pInf} : Set (ProjSpace N)) = D := heq
      exact hinf (by rw [← heq']; exact Set.finite_singleton pInf)
  · rintro ⟨K, hK, hss⟩
    have h01 : K 0 ⊂ K 1 := hss 0
    have h12 : K 1 ⊂ K 2 := hss 1
    have h1D : K 1 ⊂ D := lt_of_lt_of_le h12 (hK 2).2
    have hfin1 : (K 1).Finite := by
      rcases hdich (K 1) (hK 1).1.1 with hle | hf
      · exact absurd (Set.Subset.antisymm (hK 1).2 hle) h1D.ne
      · simpa [Set.inter_eq_right.mpr (hK 1).2] using hf
    obtain ⟨x, hx⟩ := finite_subvariety_eq_singleton (hK 1).1 hfin1
    obtain ⟨y, hy⟩ := (hK 0).1.2.1
    have hyx : y = x := by have := h01.1 hy; rwa [hx, Set.mem_singleton_iff] at this
    subst hyx
    exact h01.ne (Set.Subset.antisymm h01.1 (by rw [hx, Set.singleton_subset_iff]; exact hy))

lemma tendsto_inv_succ_complex :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (nhds 0) := by
  have hR : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hC : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hR
  exact hC.congr fun n => by simp

def epsUnit (n : ℕ) : ℂˣ :=
  Units.mk0 ((n : ℂ) + 1)⁻¹ (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))

lemma tendsto_epsUnit : Tendsto (fun n : ℕ => (epsUnit n : ℂ)) atTop (nhds 0) :=
  tendsto_inv_succ_complex

lemma exists_units_tendsto {k : ℕ} (t : Fin k → ℂ) :
    ∃ u : ℕ → Fin k → ℂˣ,
      Tendsto (fun n : ℕ => fun j : Fin k => (u n j : ℂ)) atTop (nhds t) := by
  refine ⟨fun n j => if hj : t j = 0 then epsUnit n else Units.mk0 (t j) hj,
    tendsto_pi_nhds.mpr fun j => ?_⟩
  by_cases hj : t j = 0
  · simpa [hj] using tendsto_epsUnit
  · simp [hj]

lemma continuous_eval_mvPoly {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ => eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simpa using continuous_const
  | add _ _ hp hq => exact (hp.add hq).congr fun _ => (map_add _ _ _).symm
  | mul_X _ j hp => exact (hp.mul (continuous_apply j)).congr fun _ => by simp

lemma continuous_chartVec {N : ℕ} (i : Fin (N + 1)) :
    Continuous (chartVec (N := N) i) :=
  continuous_pi fun j => by
    by_cases hj : j = i
    · subst hj; simpa [chartVec] using continuous_const
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [chartVec] using continuous_apply r

/-! ### Section 2: General Smooth Projective Toric Threefold Engine -/

def dot3 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def lex3 (u : Fin 3 → ℤ) : ℤ :=
  100 * u 0 + 10 * u 1 + u 2

def swap01 (u : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1, u 0, u 2]

lemma swap01_swap01 (u : Fin 3 → ℤ) : swap01 (swap01 u) = u := by
  ext k; fin_cases k <;> rfl

lemma dot3_swap01 (u v : Fin 3 → ℤ) : dot3 (swap01 u) (swap01 v) = dot3 u v := by
  simp only [dot3, swap01, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

lemma dot3_add_left (u₁ u₂ v : Fin 3 → ℤ) :
    dot3 (u₁ + u₂) v = dot3 u₁ v + dot3 u₂ v := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_sub_left (u₁ u₂ v : Fin 3 → ℤ) :
    dot3 (u₁ - u₂) v = dot3 u₁ v - dot3 u₂ v := by
  simp only [dot3, Pi.sub_apply]; ring

lemma dot3_smul_left (c : ℤ) (u v : Fin 3 → ℤ) :
    dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℤ) (v : Fin 3 → ℤ) :
    dot3 (∑ i ∈ s, f i) v = ∑ i ∈ s, dot3 (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [dot3]
  | insert a s ha ih => rw [Finset.sum_insert ha, dot3_add_left, ih, Finset.sum_insert ha]

lemma dot3_comm (u v : Fin 3 → ℤ) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma score_inj_of_lex_step {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ)
    (hstep : ∀ k : Fin N, lex3 (pts k.castSucc) + 1 ≤ lex3 (pts k.succ)) :
    Function.Injective (fun i : Fin (N + 1) => dot3 ![100, 10, 1] (pts i)) := by
  have heq : ∀ u : Fin 3 → ℤ, dot3 ![100, 10, 1] u = lex3 u := fun u => by simp [dot3, lex3]
  simp_rw [heq]
  have hlt : ∀ {a b : ℕ} (ha : a < N + 1) (hb : b < N + 1), a < b →
      lex3 (pts ⟨a, ha⟩) < lex3 (pts ⟨b, hb⟩) := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ m ih =>
      have hs := hstep ⟨m, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
      · exact lt_of_lt_of_le (ih (by omega) h) (by omega)
      · omega
  intro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
  dsimp only at hij
  rcases lt_trichotomy iv jv with h | rfl | h
  · exact absurd hij (ne_of_lt (hlt hi hj h))
  · rfl
  · exact absurd hij (ne_of_gt (hlt hj hi h))

def MidSpec {N c : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (vertIdx : Fin c → Fin (N + 1))
    (w : Fin c ⊕ (Fin (N + 1) × Fin (N + 1))) (i : Fin (N + 1)) : Prop :=
  match w with
  | Sum.inl α => i = vertIdx α
  | Sum.inr p => p.1 ≠ i ∧ (2 : ℤ) • pts i = pts p.1 + pts p.2

def BinomRel {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ)
    (a b : Fin (N + 1) → ℕ) : Prop :=
  (∑ i : Fin (N + 1), a i = ∑ i : Fin (N + 1), b i) ∧
  (∑ i : Fin (N + 1), (a i : ℤ) • pts i = ∑ i : Fin (N + 1), (b i : ℤ) • pts i)

noncomputable def binomPoly {N : ℕ} (a b : Fin (N + 1) → ℕ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  (∏ i : Fin (N + 1), (X i : MvPolynomial (Fin (N + 1)) ℂ) ^ a i) -
  (∏ i : Fin (N + 1), (X i : MvPolynomial (Fin (N + 1)) ℂ) ^ b i)

lemma isHomogeneous_monomProd {σ : Type*} [Fintype σ] (a : σ → ℕ) :
    (∏ i : σ, (X i : MvPolynomial σ ℂ) ^ a i).IsHomogeneous (∑ i : σ, a i) := by
  suffices ∀ s : Finset σ,
      (∏ i ∈ s, (X i : MvPolynomial σ ℂ) ^ a i).IsHomogeneous (∑ i ∈ s, a i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one σ ℂ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hxi : ((X i : MvPolynomial σ ℂ) ^ a i).IsHomogeneous (a i) := by
      simpa using (isHomogeneous_X ℂ i).pow (a i)
    exact hxi.mul ih

lemma isHomogeneous_binomPoly {N : ℕ} {a b : Fin (N + 1) → ℕ}
    (hdeg : ∑ i : Fin (N + 1), a i = ∑ i : Fin (N + 1), b i) :
    (binomPoly a b).IsHomogeneous (∑ i : Fin (N + 1), a i) :=
  (isHomogeneous_monomProd a).sub (hdeg ▸ isHomogeneous_monomProd b)

def toricIdealSet {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) :
    Set (MvPolynomial (Fin (N + 1)) ℂ) :=
  {f | ∃ a b : Fin (N + 1) → ℕ, BinomRel pts a b ∧ f = binomPoly a b}

lemma toricIdealSet_homog {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) :
    ∀ f ∈ toricIdealSet pts, ∃ k : ℕ, f.IsHomogeneous k := by
  rintro _ ⟨a, b, ⟨hdeg, _⟩, rfl⟩
  exact ⟨_, isHomogeneous_binomPoly hdeg⟩

def toricVar {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) : Set (ProjSpace N) :=
  homogZeroLocus (toricIdealSet pts)

def InToricCone {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (v : Fin (N + 1) → ℂ) : Prop :=
  ∀ a b : Fin (N + 1) → ℕ, BinomRel pts a b →
    ∏ i : Fin (N + 1), v i ^ a i = ∏ i : Fin (N + 1), v i ^ b i

lemma mem_toricVar_mk {N : ℕ} {pts : Fin (N + 1) → Fin 3 → ℤ}
    {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ toricVar pts ↔ InToricCone pts v := by
  rw [toricVar, mem_homogZeroLocus_mk (toricIdealSet_homog pts) hv]
  refine ⟨fun h a b hab => ?_, ?_⟩
  · have := h (binomPoly a b) ⟨a, b, hab, rfl⟩
    simp only [binomPoly, map_sub, map_prod, map_pow, eval_X] at this
    exact sub_eq_zero.mp this
  · rintro h _ ⟨a, b, hab, rfl⟩
    simp only [binomPoly, map_sub, map_prod, map_pow, eval_X, h a b hab, sub_self]

def torusVec {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (τ : Fin 3 → ℂˣ) :
    Fin (N + 1) → ℂ :=
  fun i => ∏ l : Fin 3, ((τ l ^ pts i l : ℂˣ) : ℂ)

lemma torusVec_coord_ne_zero {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (τ : Fin 3 → ℂˣ)
    (i : Fin (N + 1)) : torusVec pts τ i ≠ 0 := by
  simp only [torusVec, Fin.prod_univ_three]
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _)

lemma torusVec_ne_zero {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (τ : Fin 3 → ℂˣ) :
    torusVec pts τ ≠ 0 :=
  fun h => torusVec_coord_ne_zero pts τ 0 (congr_fun h 0)

noncomputable def torusPt {N : ℕ} (pts : Fin (N + 1) → Fin 3 → ℤ) (τ : Fin 3 → ℂˣ) :
    ProjSpace N :=
  Projectivization.mk ℂ (torusVec pts τ) (torusVec_ne_zero pts τ)

lemma mul_right_inv_fin3 {D R : Matrix (Fin 3) (Fin 3) ℤ} (hDR : D * R = 1) : R * D = 1 :=
  mul_eq_one_comm.mp hDR

structure SmoothToric3 (N r c : ℕ) where
  hN : 3 ≤ N
  hc : 0 < c
  pts : Fin (N + 1) → Fin 3 → ℤ
  ray : Fin r → Fin 3 → ℤ
  bound : Fin r → ℤ
  cone : Fin c → Fin 3 → Fin r
  dual : Fin c → Fin 3 → Fin 3 → ℤ
  vertIdx : Fin c → Fin (N + 1)
  edgeIdx : Fin c → Fin 3 → Fin (N + 1)
  mid : Fin (N + 1) → Fin c ⊕ (Fin (N + 1) × Fin (N + 1))
  score : Fin 3 → ℤ
  pts_in : ∀ (i : Fin (N + 1)) (s : Fin r), -bound s ≤ dot3 (pts i) (ray s)
  score_inj : Function.Injective (fun i : Fin (N + 1) => dot3 score (pts i))
  dual_spec : ∀ (α : Fin c) (k l : Fin 3),
    dot3 (dual α k) (ray (cone α l)) = if k = l then 1 else 0
  vert_on : ∀ (α : Fin c) (k : Fin 3),
    dot3 (pts (vertIdx α)) (ray (cone α k)) = -bound (cone α k)
  vert_strict : ∀ (α : Fin c) (s : Fin r),
    (∀ k : Fin 3, s ≠ cone α k) → -bound s + 1 ≤ dot3 (pts (vertIdx α)) (ray s)
  edge_spec : ∀ (α : Fin c) (k : Fin 3),
    pts (edgeIdx α k) = pts (vertIdx α) + dual α k
  mid_spec : ∀ i : Fin (N + 1), MidSpec pts vertIdx (mid i) i

namespace SmoothToric3

variable {N r c : ℕ} (T : SmoothToric3 N r c)

def variety : Set (ProjSpace N) := toricVar T.pts

def swap (T : SmoothToric3 N r c) : SmoothToric3 N r c where
  hN := T.hN
  hc := T.hc
  pts := fun i => swap01 (T.pts i)
  ray := fun s => swap01 (T.ray s)
  bound := T.bound
  cone := T.cone
  dual := fun α k => swap01 (T.dual α k)
  vertIdx := T.vertIdx
  edgeIdx := T.edgeIdx
  mid := T.mid
  score := swap01 T.score
  pts_in := fun i s => by rw [dot3_swap01]; exact T.pts_in i s
  score_inj := fun i j h => T.score_inj (by simpa only [dot3_swap01] using h)
  dual_spec := fun α k l => by rw [dot3_swap01]; exact T.dual_spec α k l
  vert_on := fun α k => by rw [dot3_swap01]; exact T.vert_on α k
  vert_strict := fun α s hs => by rw [dot3_swap01]; exact T.vert_strict α s hs
  edge_spec := fun α k => by
    have h := T.edge_spec α k
    ext l; fin_cases l <;> simp [swap01, h]
  mid_spec := fun i => by
    have hm := T.mid_spec i
    cases h : T.mid i with
    | inl α => rw [h] at hm; exact hm
    | inr p =>
      rw [h] at hm
      refine ⟨hm.1, funext fun l => ?_⟩
      have h0 := congr_fun hm.2 0; have h1 := congr_fun hm.2 1; have h2 := congr_fun hm.2 2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h0 h1 h2
      fin_cases l <;> simp [swap01, h0, h1, h2]

lemma isProjZariskiClosed : IsProjZariskiClosed T.variety :=
  ⟨toricIdealSet T.pts, toricIdealSet_homog T.pts, rfl⟩

lemma dual_decomp (α : Fin c) (m : Fin 3 → ℤ) :
    m = ∑ k : Fin 3, dot3 m (T.ray (T.cone α k)) • T.dual α k := by
  let D : Matrix (Fin 3) (Fin 3) ℤ := fun k a => T.dual α k a
  let R : Matrix (Fin 3) (Fin 3) ℤ := fun a l => T.ray (T.cone α l) a
  have hDR : D * R = 1 := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simpa only [D, R, dot3, add_assoc] using T.dual_spec α k l
  have hRD : R * D = 1 := mul_right_inv_fin3 hDR
  ext a
  calc m a = ∑ b : Fin 3, m b * (1 : Matrix (Fin 3) (Fin 3) ℤ) b a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
    _ = ∑ b : Fin 3, m b * (∑ k : Fin 3, R b k * D k a) := by
        simp_rw [← hRD, Matrix.mul_apply]
    _ = ∑ k : Fin 3, (∑ b : Fin 3, m b * R b k) * D k a := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = (∑ k : Fin 3, dot3 m (T.ray (T.cone α k)) • T.dual α k) a := by
        simp [dot3, Fin.sum_univ_three, D, R]

lemma exists_vert_ne_zero {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hT : InToricCone T.pts v) :
    ∃ α : Fin c, v (T.vertIdx α) ≠ 0 := by
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun i => v i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => dot3 T.score (T.pts i)) hSne
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have hms := T.mid_spec i₀
  cases hm : T.mid i₀ with
  | inl α =>
    rw [hm] at hms
    exact ⟨α, hms ▸ hvi₀⟩
  | inr p =>
    rw [hm] at hms
    rcases p with ⟨j₁, j₂⟩
    rcases hms with ⟨hjne, h2⟩
    let a : Fin (N + 1) → ℕ := fun i => if i = i₀ then 2 else 0
    let b : Fin (N + 1) → ℕ := fun i => (if i = j₁ then 1 else 0) + (if i = j₂ then 1 else 0)
    have hrel : BinomRel T.pts a b := by
      refine ⟨by simp [a, b, Finset.sum_add_distrib], ?_⟩
      simp only [a, b, Nat.cast_add, add_smul, Finset.sum_add_distrib]
      have hs : ∀ (k : Fin (N + 1)) (m : ℕ),
          (∑ i : Fin (N + 1), ((if i = k then m else 0 : ℕ) : ℤ) • T.pts i) =
            (m : ℤ) • T.pts k := by
        intro k m
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 : ∀ j : Fin (N + 1), T.pts j =
          ∑ i : Fin (N + 1), ((if i = j then 1 else 0 : ℕ) : ℤ) • T.pts i := fun j => by
        have := hs j 1; rw [Nat.cast_one, one_smul] at this; exact this.symm
      exact (hs i₀ 2).trans (h2.trans (congr_arg₂ (· + ·) (h1 j₁) (h1 j₂)))
    have hprod := hT a b hrel
    have hL : ∏ i : Fin (N + 1), v i ^ a i = v i₀ ^ 2 := by
      rw [Finset.prod_eq_single i₀]
      · simp [a]
      · intro i _ hi; simp [a, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hR : ∏ i : Fin (N + 1), v i ^ b i = v j₁ * v j₂ := by
      simp only [b, pow_add, Finset.prod_mul_distrib]
      have hp : ∀ k : Fin (N + 1),
          (∏ i : Fin (N + 1), v i ^ (if i = k then 1 else 0)) = v k := by
        intro k; rw [Finset.prod_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hp j₁, hp j₂]
    rw [hL, hR] at hprod
    have hvne : v j₁ * v j₂ ≠ 0 := hprod ▸ pow_ne_zero 2 hvi₀
    have hm1 : dot3 T.score (T.pts j₁) ≤ dot3 T.score (T.pts i₀) :=
      hmax j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hvne⟩)
    have hm2 : dot3 T.score (T.pts j₂) ≤ dot3 T.score (T.pts i₀) :=
      hmax j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hvne⟩)
    have hsc : 2 * dot3 T.score (T.pts i₀) =
        dot3 T.score (T.pts j₁) + dot3 T.score (T.pts j₂) := by
      rw [dot3_comm T.score (T.pts i₀), ← dot3_smul_left, h2, dot3_add_left,
        dot3_comm (T.pts j₁), dot3_comm (T.pts j₂)]
    exact absurd
      (T.score_inj (show dot3 T.score (T.pts j₁) = dot3 T.score (T.pts i₀) by omega)) hjne

def expNat (α : Fin c) (i : Fin (N + 1)) (k : Fin 3) : ℕ :=
  (dot3 (T.pts i - T.pts (T.vertIdx α)) (T.ray (T.cone α k))).toNat

lemma expNat_cast (α : Fin c) (i : Fin (N + 1)) (k : Fin 3) :
    (T.expNat α i k : ℤ) = dot3 (T.pts i - T.pts (T.vertIdx α)) (T.ray (T.cone α k)) := by
  refine Int.toNat_of_nonneg ?_
  rw [dot3_sub_left, T.vert_on α k]
  have := T.pts_in i (T.cone α k)
  omega

lemma expNat_vert (α : Fin c) (k : Fin 3) : T.expNat α (T.vertIdx α) k = 0 := by
  have h := T.expNat_cast α (T.vertIdx α) k
  rw [dot3_sub_left, sub_self] at h
  omega

lemma expNat_edge (α : Fin c) (k l : Fin 3) :
    T.expNat α (T.edgeIdx α k) l = if k = l then 1 else 0 := by
  have h := T.expNat_cast α (T.edgeIdx α k) l
  rw [T.edge_spec α k, add_sub_cancel_left, T.dual_spec α k l] at h
  by_cases hkl : k = l <;> simp [hkl] at h ⊢ <;> omega

lemma edgeIdx_ne_vertIdx (α : Fin c) (k : Fin 3) : T.edgeIdx α k ≠ T.vertIdx α := by
  intro h
  have h1 := T.expNat_edge α k k
  rw [if_pos rfl, h, T.expNat_vert α k] at h1
  exact zero_ne_one h1

lemma edgeIdx_injective (α : Fin c) : Function.Injective (T.edgeIdx α) := by
  intro k l h
  by_contra hkl
  have h1 := T.expNat_edge α k k
  have h2 := T.expNat_edge α l k
  rw [h, if_pos rfl] at h1
  rw [if_neg (Ne.symm hkl)] at h2
  omega

noncomputable def edgePos (α : Fin c) (k : Fin 3) : Fin N :=
  (Fin.exists_succAbove_eq (T.edgeIdx_ne_vertIdx α k)).choose

lemma succAbove_edgePos (α : Fin c) (k : Fin 3) :
    (T.vertIdx α).succAbove (T.edgePos α k) = T.edgeIdx α k :=
  (Fin.exists_succAbove_eq (T.edgeIdx_ne_vertIdx α k)).choose_spec

lemma edgePos_injective (α : Fin c) : Function.Injective (T.edgePos α) := by
  intro k l h
  refine T.edgeIdx_injective α ?_
  rw [← T.succAbove_edgePos α k, ← T.succAbove_edgePos α l, h]

lemma pts_sub_vert (α : Fin c) (i : Fin (N + 1)) :
    T.pts i - T.pts (T.vertIdx α) = ∑ k : Fin 3, (T.expNat α i k : ℤ) • T.dual α k := by
  have h := T.dual_decomp α (T.pts i - T.pts (T.vertIdx α))
  simp_rw [← T.expNat_cast α i] at h
  exact h

lemma chart_binomRel (α : Fin c) (i : Fin (N + 1)) :
    let D : ℕ := ∑ k : Fin 3, T.expNat α i k
    let a : Fin (N + 1) → ℕ :=
      fun j => (if j = i then 1 else 0) + (if j = T.vertIdx α then D else 0)
    let b : Fin (N + 1) → ℕ :=
      fun j => (if j = T.vertIdx α then 1 else 0) +
        ∑ k : Fin 3, if j = T.edgeIdx α k then T.expNat α i k else 0
    BinomRel T.pts a b := by
  intro D a b
  have hs : ∀ (j₀ : Fin (N + 1)) (m : ℕ),
      (∑ j : Fin (N + 1), if j = j₀ then m else 0) = m := fun _ _ => by simp
  have hsw : ∀ (j₀ : Fin (N + 1)) (m : ℕ),
      (∑ j : Fin (N + 1), ((if j = j₀ then m else 0 : ℕ) : ℤ) • T.pts j) =
        (m : ℤ) • T.pts j₀ := by
    intro j₀ m
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  refine ⟨?_, ?_⟩
  · simp only [a, b, Finset.sum_add_distrib, hs]
    rw [Finset.sum_comm]; simp only [hs]; rfl
  · simp only [a, b, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    rw [hsw i 1, hsw (T.vertIdx α) D, hsw (T.vertIdx α) 1, Nat.cast_one, one_smul]
    have hsum3 : (∑ j : Fin (N + 1),
        ((∑ k : Fin 3, if j = T.edgeIdx α k then T.expNat α i k else 0 : ℕ) : ℤ) • T.pts j) =
        ∑ k : Fin 3, (T.expNat α i k : ℤ) • T.pts (T.edgeIdx α k) := by
      simp_rw [Nat.cast_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hsw (T.edgeIdx α k) (T.expNat α i k)
    rw [hsum3]
    simp_rw [T.edge_spec α, smul_add, Finset.sum_add_distrib, ← T.pts_sub_vert α i]
    have hD : (D : ℤ) = ∑ k : Fin 3, (T.expNat α i k : ℤ) := by simp [D]
    rw [hD]; ext l
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    ring

lemma mem_variety_chart_iff (α : Fin c) (z : Fin N → ℂ) :
    chartToProj (T.vertIdx α) z ∈ T.variety ↔
      ∀ r : Fin N, z r =
        ∏ k : Fin 3, z (T.edgePos α k) ^ T.expNat α ((T.vertIdx α).succAbove r) k := by
  rw [variety, chartToProj, mem_toricVar_mk]
  have hvi : chartVec (T.vertIdx α) z (T.vertIdx α) = 1 :=
    Fin.insertNth_apply_same (α := fun _ => ℂ) (T.vertIdx α) 1 z
  have hve : ∀ k : Fin 3, chartVec (T.vertIdx α) z (T.edgeIdx α k) = z (T.edgePos α k) := by
    intro k
    rw [← T.succAbove_edgePos α k]
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) (T.vertIdx α) 1 z (T.edgePos α k)
  refine ⟨fun hT r => ?_, fun hrel => ?_⟩
  · let i := (T.vertIdx α).succAbove r
    have hprod := hT _ _ (T.chart_binomRel α i)
    have hp : ∀ (j₀ : Fin (N + 1)) (m : ℕ),
        (∏ j : Fin (N + 1), chartVec (T.vertIdx α) z j ^ (if j = j₀ then m else 0)) =
          chartVec (T.vertIdx α) z j₀ ^ m := by
      intro j₀ m
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp only [pow_add, Finset.prod_mul_distrib, hp, hvi, one_pow, mul_one,
      one_mul] at hprod
    have hpr3 : (∏ j : Fin (N + 1), chartVec (T.vertIdx α) z j ^
        (∑ k : Fin 3, if j = T.edgeIdx α k then T.expNat α i k else 0)) =
        ∏ k : Fin 3, z (T.edgePos α k) ^ T.expNat α i k := by
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ => by rw [hp, hve]
    rw [hpr3] at hprod
    simpa [i, chartVec] using hprod
  · have hvall : ∀ i : Fin (N + 1), chartVec (T.vertIdx α) z i =
        ∏ k : Fin 3, z (T.edgePos α k) ^ T.expNat α i k := by
      intro i
      by_cases hi : i = T.vertIdx α
      · subst hi; simp [hvi, T.expNat_vert α]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [chartVec] using hrel r
    intro a b ⟨hdeg, hwt⟩
    have hside : ∀ e : Fin (N + 1) → ℕ,
        ∏ i : Fin (N + 1), chartVec (T.vertIdx α) z i ^ e i =
          ∏ k : Fin 3, z (T.edgePos α k) ^ (∑ i : Fin (N + 1), e i * T.expNat α i k) := by
      intro e
      have h1 : ∏ i : Fin (N + 1), chartVec (T.vertIdx α) z i ^ e i =
          ∏ i : Fin (N + 1), ∏ k : Fin 3, (z (T.edgePos α k) ^ T.expNat α i k) ^ e i :=
        Finset.prod_congr rfl fun i _ => by rw [hvall i, Finset.prod_pow]
      rw [h1, Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp_rw [← pow_mul, mul_comm (T.expNat α _ k)]
      exact Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin (N + 1)))
        (fun i => e i * T.expNat α i k) (z (T.edgePos α k))
    rw [hside a, hside b]
    refine Finset.prod_congr rfl fun k _ => congr_arg _ ?_
    have heqZ : (∑ i : Fin (N + 1), (a i : ℤ) * (T.expNat α i k : ℤ)) =
        ∑ i : Fin (N + 1), (b i : ℤ) * (T.expNat α i k : ℤ) := by
      have hf : ∀ e : Fin (N + 1) → ℕ,
          (∑ i : Fin (N + 1), (e i : ℤ) * (T.expNat α i k : ℤ)) =
            dot3 (∑ i : Fin (N + 1), (e i : ℤ) • T.pts i) (T.ray (T.cone α k)) -
              (∑ i : Fin (N + 1), e i : ℕ) *
                dot3 (T.pts (T.vertIdx α)) (T.ray (T.cone α k)) := by
        intro e
        simp_rw [T.expNat_cast α _ k, dot3_sub_left, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, dot3_sum_left, dot3_smul_left, Nat.cast_sum]
      rw [hf a, hf b, hwt, hdeg]
    exact_mod_cast heqZ

lemma nonEdge_card (α : Fin c) :
    Fintype.card {r : Fin N // r ∉ Set.range (T.edgePos α)} = N - 3 := by
  have hcomp : (Finset.univ.filter fun r : Fin N => r ∈ Set.range (T.edgePos α)) =
      Finset.image (T.edgePos α) Finset.univ := by ext r; simp
  have hc1 : (Finset.univ.filter fun r : Fin N => r ∈ Set.range (T.edgePos α)).card = 3 := by
    rw [hcomp, Finset.card_image_of_injective _ (T.edgePos_injective α), Finset.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun r : Fin N => r ∈ Set.range (T.edgePos α))
  rw [hc1, Finset.card_fin] at hsum
  rw [Fintype.card_subtype]; omega

noncomputable def nonEdgeEquiv (α : Fin c) :
    Fin (N - 3) ≃ {r : Fin N // r ∉ Set.range (T.edgePos α)} :=
  (Fintype.equivFinOfCardEq (T.nonEdge_card α)).symm

noncomputable def chartEq (α : Fin c) (a : Fin (N - 3)) : MvPolynomial (Fin N) ℂ :=
  let r : Fin N := (T.nonEdgeEquiv α a).1
  X r - ∏ k : Fin 3, (X (T.edgePos α k) : MvPolynomial (Fin N) ℂ) ^
    T.expNat α ((T.vertIdx α).succAbove r) k

noncomputable def coordPoly (α : Fin c) : Fin 3 → MvPolynomial (Fin N) ℂ :=
  fun k => X (T.edgePos α k)

lemma chart_cutout (α : Fin c) (z : Fin N → ℂ) :
    chartToProj (T.vertIdx α) z ∈ T.variety ↔
      ∀ a : Fin (N - 3), eval z (T.chartEq α a) = 0 := by
  rw [T.mem_variety_chart_iff α z]
  refine ⟨fun h a => ?_, fun h r => ?_⟩
  · simp only [chartEq, map_sub, map_prod, map_pow, eval_X]
    exact sub_eq_zero.mpr (h (T.nonEdgeEquiv α a).1)
  · by_cases hr : r ∈ Set.range (T.edgePos α)
    · rcases hr with ⟨k, rfl⟩
      rw [T.succAbove_edgePos α k]
      simp_rw [T.expNat_edge α k]
      rw [Finset.prod_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · have ha := h ((T.nonEdgeEquiv α).symm ⟨r, hr⟩)
      simp only [chartEq, Equiv.apply_symm_apply, map_sub, map_prod, map_pow, eval_X] at ha
      exact sub_eq_zero.mp ha

lemma pderiv_nonEdge_monom (α : Fin c) (b : Fin (N - 3)) (e : Fin 3 → ℕ) :
    pderiv (T.nonEdgeEquiv α b).1
      (∏ k : Fin 3, (X (T.edgePos α k) : MvPolynomial (Fin N) ℂ) ^ e k) = 0 := by
  have hne : ∀ k : Fin 3, T.edgePos α k ≠ (T.nonEdgeEquiv α b).1 :=
    fun k hk => (T.nonEdgeEquiv α b).2 ⟨k, hk⟩
  have hpd : ∀ k : Fin 3,
      pderiv (T.nonEdgeEquiv α b).1 ((X (T.edgePos α k) : MvPolynomial (Fin N) ℂ) ^ e k) = 0 := by
    intro k
    induction e k with
    | zero => simp
    | succ _ ih =>
      rw [pow_succ, Derivation.leibniz, ih, pderiv_X, Pi.single_eq_of_ne (hne k)]; simp
  rw [Fin.prod_univ_three, Derivation.leibniz, Derivation.leibniz, hpd 0, hpd 1, hpd 2]; simp

lemma polyJacobian_apply {M : ℕ} {ι : Type*} (f : ι → MvPolynomial (Fin M) ℂ)
    (z u : Fin M → ℂ) (idx : ι) :
    polyJacobian f z u idx = ∑ j : Fin M, eval z (pderiv j (f idx)) * u j := by
  change (Matrix.mulVec (fun a j => eval z (pderiv j (f a))) u) idx = _
  rfl

lemma bijective_coord_jacobian (α : Fin c) (z₀ : Fin N → ℂ) :
    Function.Bijective (polyJacobian (Sum.elim (T.coordPoly α) (T.chartEq α)) z₀) := by
  have hinj : Function.Injective (polyJacobian (Sum.elim (T.coordPoly α) (T.chartEq α)) z₀) := by
    intro u₁ u₂ heq
    have h0 : polyJacobian (Sum.elim (T.coordPoly α) (T.chartEq α)) z₀ (u₁ - u₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hedge : ∀ k : Fin 3, (u₁ - u₂) (T.edgePos α k) = 0 := fun k => by
      have hk := congr_fun h0 (Sum.inl k)
      rw [polyJacobian_apply] at hk
      dsimp only [Sum.elim_inl, coordPoly, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single (T.edgePos α k)] at hk
      · simpa [pderiv_X] using hk
      · intro j _ hjk; simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnon : ∀ a : Fin (N - 3), (u₁ - u₂) (T.nonEdgeEquiv α a).1 = 0 := fun a => by
      have ha := congr_fun h0 (Sum.inr a)
      rw [polyJacobian_apply] at ha
      dsimp only [Sum.elim_inr, Pi.zero_apply] at ha
      rw [Finset.sum_eq_single (T.nonEdgeEquiv α a).1] at ha
      · have h1 : eval z₀ (pderiv (T.nonEdgeEquiv α a).1 (T.chartEq α a)) = 1 := by
          simp [chartEq, pderiv_nonEdge_monom]
        simpa [h1] using ha
      · intro j _ hja
        by_cases hj : j ∈ Set.range (T.edgePos α)
        · rcases hj with ⟨k, rfl⟩; simp [hedge k]
        · let b : Fin (N - 3) := (T.nonEdgeEquiv α).symm ⟨j, hj⟩
          have hjb : (T.nonEdgeEquiv α b).1 = j := by simp [b]
          have hne : (T.nonEdgeEquiv α a).1 ≠ (T.nonEdgeEquiv α b).1 := by
            rw [hjb]; exact Ne.symm hja
          rw [← hjb]
          simp [chartEq, pderiv_nonEdge_monom, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext j
    have hsub : (u₁ - u₂) j = 0 := by
      by_cases hj : j ∈ Set.range (T.edgePos α)
      · rcases hj with ⟨k, rfl⟩; exact hedge k
      · simpa using hnon ((T.nonEdgeEquiv α).symm ⟨j, hj⟩)
    exact sub_eq_zero.mp hsub
  refine ⟨hinj, ?_⟩
  intro y
  let w₁ : Fin N → ℂ := fun j =>
    if hj : j ∈ Set.range (T.edgePos α) then y (Sum.inl hj.choose) else 0
  have hw₁_edge : ∀ k : Fin 3, w₁ (T.edgePos α k) = y (Sum.inl k) := by
    intro k
    have hk : T.edgePos α k ∈ Set.range (T.edgePos α) := ⟨k, rfl⟩
    simp only [w₁, dif_pos hk]
    rw [T.edgePos_injective α hk.choose_spec]
  let rem : Fin (N - 3) → ℂ := fun a =>
    y (Sum.inr a) - polyJacobian (T.chartEq α) z₀ w₁ a
  let w₂ : Fin N → ℂ := fun j =>
    if hj : j ∉ Set.range (T.edgePos α) then rem ((T.nonEdgeEquiv α).symm ⟨j, hj⟩) else 0
  have hw₂_edge : ∀ k : Fin 3, w₂ (T.edgePos α k) = 0 := by
    intro k
    exact dif_neg (not_not.mpr ⟨k, rfl⟩)
  have hsplit : ∀ f : MvPolynomial (Fin N) ℂ,
      polyJacobian (fun _ : Unit => f) z₀ w₂ () =
        ∑ b : Fin (N - 3), eval z₀ (pderiv (T.nonEdgeEquiv α b).1 f) * rem b := by
    intro f
    have hmul : (polyJacobian (fun _ : Unit => f) z₀ w₂) () =
        ∑ j : Fin N, eval z₀ (pderiv j f) * w₂ j :=
      polyJacobian_apply (fun _ : Unit => f) z₀ w₂ ()
    let Fn : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j ∉ Set.range (T.edgePos α)
    have hsub : ∑ j : Fin N, eval z₀ (pderiv j f) * w₂ j =
        ∑ s : {r : Fin N // r ∉ Set.range (T.edgePos α)},
          eval z₀ (pderiv s.1 f) * rem ((T.nonEdgeEquiv α).symm s) := by
      rw [← Finset.sum_subset (Finset.subset_univ Fn)]
      · exact (Finset.sum_subtype Fn (fun _ => by simp [Fn]) _).trans
          (Finset.sum_congr rfl fun s _ => by simp only [w₂, dif_pos s.2])
      · intro j _ hj
        have hjr : ¬ (j ∉ Set.range (T.edgePos α)) :=
          fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp only [w₂, dif_neg hjr, mul_zero]
    rw [hmul, hsub]
    exact (Fintype.sum_equiv (T.nonEdgeEquiv α) _ _ fun b => by simp).symm
  refine ⟨w₁ + w₂, funext fun idx => ?_⟩
  cases idx with
  | inl k =>
    rw [polyJacobian_apply]
    dsimp only [Sum.elim_inl, coordPoly]
    rw [Finset.sum_eq_single (T.edgePos α k)]
    · simp [pderiv_X, hw₁_edge k, hw₂_edge k]
    · intro j _ hjk; simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | inr a =>
    have hadd : polyJacobian (Sum.elim (T.coordPoly α) (T.chartEq α)) z₀ (w₁ + w₂) (Sum.inr a) =
        polyJacobian (T.chartEq α) z₀ w₁ a +
          polyJacobian (fun _ : Unit => T.chartEq α a) z₀ w₂ () := by
      rw [map_add]; rfl
    rw [hadd, hsplit (T.chartEq α a)]
    have hterm : ∀ b : Fin (N - 3),
        eval z₀ (pderiv (T.nonEdgeEquiv α b).1 (T.chartEq α a)) = if a = b then 1 else 0 := by
      intro b
      simp only [chartEq, map_sub, pderiv_nonEdge_monom, sub_zero, pderiv_X]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (T.nonEdgeEquiv α a).1 ≠ (T.nonEdgeEquiv α b).1 :=
          fun h => hab ((T.nonEdgeEquiv α).injective (Subtype.ext h))
        simp [hab, Pi.single_eq_of_ne hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single a]
    · simp [rem]
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h

lemma isLocalCoordSystem_chart (α : Fin c) (z₀ : Fin N → ℂ) :
    IsLocalCoordSystem 3 T.variety (chartToProj (T.vertIdx α) z₀)
      (T.vertIdx α) z₀ 1 (T.coordPoly α) :=
  ⟨T.chartEq α, rfl, by simp, fun z _ => T.chart_cutout α z, T.bijective_coord_jacobian α z₀⟩

lemma surjective_chartEq_jacobian (α : Fin c) (z₀ : Fin N → ℂ) :
    Function.Surjective (polyJacobian (T.chartEq α) z₀) := by
  intro y
  obtain ⟨w, hw⟩ := (T.bijective_coord_jacobian α z₀).2 (Sum.elim 0 y)
  exact ⟨w, funext fun a => congr_fun hw (Sum.inr a)⟩

def chartAff (α : Fin c) (t : Fin 3 → ℂ) : Fin N → ℂ :=
  fun r => ∏ k : Fin 3, t k ^ T.expNat α ((T.vertIdx α).succAbove r) k

noncomputable def chartPhi (α : Fin c) (t : Fin 3 → ℂ) : ProjSpace N :=
  chartToProj (T.vertIdx α) (T.chartAff α t)

lemma chartAff_edgePos (α : Fin c) (t : Fin 3 → ℂ) (k : Fin 3) :
    T.chartAff α t (T.edgePos α k) = t k := by
  simp only [chartAff, T.succAbove_edgePos α k]
  simp_rw [T.expNat_edge α k]
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma evalTuple_coordPoly (α : Fin c) (z : Fin N → ℂ) :
    evalTuple (T.coordPoly α) z = fun k => z (T.edgePos α k) := by
  ext k; simp [evalTuple, coordPoly]

lemma evalTuple_coordPoly_chartAff (α : Fin c) (t : Fin 3 → ℂ) :
    evalTuple (T.coordPoly α) (T.chartAff α t) = t := by
  ext k; simp [evalTuple, coordPoly, T.chartAff_edgePos α t k]

lemma continuous_chartAff (α : Fin c) : Continuous (T.chartAff α) :=
  continuous_pi fun _ => continuous_finsetProd _ fun k _ => (continuous_apply k).pow _

lemma chartVec_chartAff (α : Fin c) (t : Fin 3 → ℂ) (i : Fin (N + 1)) :
    chartVec (T.vertIdx α) (T.chartAff α t) i = ∏ k : Fin 3, t k ^ T.expNat α i k := by
  by_cases hi : i = T.vertIdx α
  · subst hi; simp [chartVec, T.expNat_vert α]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [chartVec, chartAff]

lemma tendsto_chartVec_chartAff (α : Fin c) {g : ℕ → Fin 3 → ℂ} {g₀ : Fin 3 → ℂ}
    (hg : Tendsto g atTop (nhds g₀)) (i : Fin (N + 1)) :
    Tendsto (fun n => chartVec (T.vertIdx α) (T.chartAff α (g n)) i) atTop
      (nhds (chartVec (T.vertIdx α) (T.chartAff α g₀) i)) :=
  (((continuous_apply i).comp ((continuous_chartVec (T.vertIdx α)).comp
    (T.continuous_chartAff α))).tendsto g₀).comp hg

lemma chartPhi_eq_of_tendsto {N' r' c' : ℕ} (T' : SmoothToric3 N' r' c')
    (α₁ α₂ : Fin c') {a b : ℕ → Fin 3 → ℂ} {a₀ b₀ : Fin 3 → ℂ}
    (ha : Tendsto a atTop (nhds a₀)) (hb : Tendsto b atTop (nhds b₀))
    (heq : ∀ᶠ n in atTop, T'.chartPhi α₁ (a n) = T'.chartPhi α₂ (b n)) :
    T'.chartPhi α₁ a₀ = T'.chartPhi α₂ b₀ := by
  refine mk_eq_of_cross _ _ (T'.vertIdx α₁) (T'.vertIdx α₂)
    (by simp [chartVec]) (by simp [chartVec]) fun i j => ?_
  have hL := (T'.tendsto_chartVec_chartAff α₁ ha i).mul (T'.tendsto_chartVec_chartAff α₂ hb j)
  have hR := (T'.tendsto_chartVec_chartAff α₁ ha j).mul (T'.tendsto_chartVec_chartAff α₂ hb i)
  exact tendsto_nhds_unique hL (hR.congr' (heq.mono fun _ hn => (cross_of_mk_eq hn i j).symm))

lemma chartPhi_mem (α : Fin c) (t : Fin 3 → ℂ) : T.chartPhi α t ∈ T.variety := by
  rw [chartPhi, T.mem_variety_chart_iff α]
  intro r; simp_rw [T.chartAff_edgePos α t]; rfl

lemma chartAff_coord (α : Fin c) {z : Fin N → ℂ}
    (hz : chartToProj (T.vertIdx α) z ∈ T.variety) :
    T.chartAff α (fun k => z (T.edgePos α k)) = z :=
  funext fun r => ((T.mem_variety_chart_iff α z).mp hz r).symm

lemma chartPhi_injective (α : Fin c) : Function.Injective (T.chartPhi α) := by
  intro t₁ t₂ h
  have ha := chartToProj_injective (T.vertIdx α) h
  ext k
  simpa [T.chartAff_edgePos α] using congr_fun ha (T.edgePos α k)

def cochar (α : Fin c) (u : Fin 3 → ℂˣ) : Fin 3 → ℂˣ :=
  fun l => ∏ k : Fin 3, u k ^ T.ray (T.cone α k) l

lemma torusVec_cochar (α : Fin c) (u : Fin 3 → ℂˣ) (i : Fin (N + 1)) :
    torusVec T.pts (T.cochar α u) i =
      (∏ k : Fin 3, ((u k ^ dot3 (T.pts (T.vertIdx α)) (T.ray (T.cone α k)) : ℂˣ) : ℂ)) *
        chartVec (T.vertIdx α) (T.chartAff α (fun k => (u k : ℂ))) i := by
  rw [T.chartVec_chartAff α]
  have hL : torusVec T.pts (T.cochar α u) i =
      ∏ k : Fin 3, ((u k ^ dot3 (T.pts i) (T.ray (T.cone α k)) : ℂˣ) : ℂ) := by
    simp only [torusVec, cochar]
    calc ∏ l : Fin 3, (((∏ k : Fin 3, u k ^ T.ray (T.cone α k) l) ^ T.pts i l : ℂˣ) : ℂ)
        = ∏ l : Fin 3, ∏ k : Fin 3, ((u k ^ (T.pts i l * T.ray (T.cone α k) l) : ℂˣ) : ℂ) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [units_prod_zpow _ _ _, units_val_prod _ _]
          exact Finset.prod_congr rfl fun k _ => by rw [← zpow_mul, mul_comm]
      _ = ∏ k : Fin 3, ∏ l : Fin 3, ((u k ^ (T.pts i l * T.ray (T.cone α k) l) : ℂˣ) : ℂ) :=
          Finset.prod_comm
      _ = ∏ k : Fin 3, ((u k ^ dot3 (T.pts i) (T.ray (T.cone α k)) : ℂˣ) : ℂ) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← units_val_prod _ _, units_prod_zpow_sum _ _ _]
          simp [dot3, Fin.sum_univ_three]
  rw [hL, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcast : ((u k : ℂ) ^ T.expNat α i k) = ((u k ^ (T.expNat α i k : ℤ) : ℂˣ) : ℂ) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hcast, ← Units.val_mul, ← zpow_add, T.expNat_cast α i k, dot3_sub_left, add_sub_cancel]

lemma chartPhi_units_eq_torusPt (α : Fin c) (u : Fin 3 → ℂˣ) :
    T.chartPhi α (fun k => (u k : ℂ)) = torusPt T.pts (T.cochar α u) := by
  rw [chartPhi, chartToProj, torusPt, mk_eq_mk_iff_unit]
  refine ⟨∏ k : Fin 3, u k ^ dot3 (T.pts (T.vertIdx α)) (T.ray (T.cone α k)), funext fun i => ?_⟩
  simpa [Units.smul_def, units_val_prod _ _] using T.torusVec_cochar α u i

def invCochar (α : Fin c) (τ : Fin 3 → ℂˣ) : Fin 3 → ℂˣ :=
  fun k => ∏ l : Fin 3, τ l ^ T.dual α k l

lemma invCochar_cochar_eq (α : Fin c) (ray' : Fin 3 → Fin 3 → ℤ)
    (u : Fin 3 → ℂˣ) (k : Fin 3) :
    T.invCochar α (fun l => ∏ j : Fin 3, u j ^ ray' j l) k =
      ∏ j : Fin 3, u j ^ dot3 (T.dual α k) (ray' j) := by
  simp only [invCochar]
  calc ∏ l : Fin 3, (∏ j : Fin 3, u j ^ ray' j l) ^ T.dual α k l
      = ∏ j : Fin 3, u j ^ (∑ l : Fin 3, T.dual α k l * ray' j l) := by
        simp_rw [units_prod_zpow _ _ _, ← zpow_mul]
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ => by
          rw [units_prod_zpow_sum _ _ _]
          exact congr_arg _ (Finset.sum_congr rfl fun l _ => mul_comm _ _)
    _ = ∏ j : Fin 3, u j ^ dot3 (T.dual α k) (ray' j) := by
        simp [dot3, Fin.sum_univ_three]

lemma cochar_invCochar (α : Fin c) (τ : Fin 3 → ℂˣ) :
    T.cochar α (T.invCochar α τ) = τ := by
  refine funext fun l => ?_
  simp only [cochar, invCochar]
  calc ∏ k : Fin 3, (∏ a : Fin 3, τ a ^ T.dual α k a) ^ T.ray (T.cone α k) l
      = ∏ a : Fin 3, τ a ^ (∑ k : Fin 3, T.dual α k a * T.ray (T.cone α k) l) := by
        simp_rw [units_prod_zpow _ _ _, ← zpow_mul]
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun a _ => units_prod_zpow_sum _ _ _
    _ = τ l := by
        have hRD : ∀ a : Fin 3,
            ∑ k : Fin 3, T.dual α k a * T.ray (T.cone α k) l = if l = a then 1 else 0 := by
          let D : Matrix (Fin 3) (Fin 3) ℤ := fun k a => T.dual α k a
          let R : Matrix (Fin 3) (Fin 3) ℤ := fun a m => T.ray (T.cone α m) a
          have hDR : D * R = 1 := by
            ext k m
            rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
            simpa only [D, R, dot3, add_assoc] using T.dual_spec α k m
          have h := mul_right_inv_fin3 hDR
          intro a
          have ha := congr_fun (congr_fun h l) a
          rw [Matrix.mul_apply, Matrix.one_apply] at ha
          exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans ha
        simp_rw [hRD]
        rw [Finset.prod_eq_single l]
        · simp
        · intro a _ hal; simp [Ne.symm hal]
        · intro h; exact absurd (Finset.mem_univ l) h

lemma torusPt_eq_chartPhi (α : Fin c) (τ : Fin 3 → ℂˣ) :
    torusPt T.pts τ = T.chartPhi α (fun k => (T.invCochar α τ k : ℂ)) := by
  rw [T.chartPhi_units_eq_torusPt α, T.cochar_invCochar α]

lemma exists_overlap_units (α₁ α₂ : Fin c) {t₁ t₂ : Fin 3 → ℂ}
    (heq : T.chartPhi α₁ t₁ = T.chartPhi α₂ t₂) :
    ∃ u₁ u₂ : ℕ → Fin 3 → ℂˣ,
      Tendsto (fun n => fun k => (u₁ n k : ℂ)) atTop (nhds t₁) ∧
      Tendsto (fun n => fun k => (u₂ n k : ℂ)) atTop (nhds t₂) ∧
      ∀ᶠ n in atTop, T.cochar α₁ (u₁ n) = T.cochar α₂ (u₂ n) := by
  let v₁ : (Fin 3 → ℂ) → Fin (N + 1) → ℂ := fun s => chartVec (T.vertIdx α₁) (T.chartAff α₁ s)
  obtain ⟨c₀, hc₀⟩ := (mk_eq_mk_iff_unit _ _).mp heq
  have hv₁_ne : v₁ t₁ (T.vertIdx α₂) ≠ 0 := by
    intro h0
    have h := congr_fun hc₀ (T.vertIdx α₂)
    simp only [chartVec, Fin.insertNth_apply_same, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      v₁] at h0 h
    rw [h0, mul_zero] at h
    exact one_ne_zero h
  have ht₂_eq : ∀ k : Fin 3, t₂ k = v₁ t₁ (T.edgeIdx α₂ k) / v₁ t₁ (T.vertIdx α₂) := by
    intro k
    have he := congr_fun hc₀ (T.edgeIdx α₂ k)
    have hv := congr_fun hc₀ (T.vertIdx α₂)
    have hce : chartVec (T.vertIdx α₂) (T.chartAff α₂ t₂) (T.edgeIdx α₂ k) = t₂ k := by
      rw [← T.succAbove_edgePos α₂ k, chartVec, Fin.insertNth_apply_succAbove,
        T.chartAff_edgePos α₂]
    have hcv : chartVec (T.vertIdx α₂) (T.chartAff α₂ t₂) (T.vertIdx α₂) = 1 :=
      Fin.insertNth_apply_same (α := fun _ => ℂ) (T.vertIdx α₂) 1 _
    change _ = (c₀ : ℂ) * v₁ t₁ (T.edgeIdx α₂ k) at he
    change _ = (c₀ : ℂ) * v₁ t₁ (T.vertIdx α₂) at hv
    rw [hce] at he; rw [hcv] at hv
    rw [he, eq_div_iff hv₁_ne]
    linear_combination -v₁ t₁ (T.edgeIdx α₂ k) * hv
  obtain ⟨u₁, hu₁⟩ := exists_units_tendsto t₁
  let u₂ : ℕ → Fin 3 → ℂˣ := fun n => T.invCochar α₂ (T.cochar α₁ (u₁ n))
  have hratio : ∀ (n : ℕ) (k : Fin 3),
      (u₂ n k : ℂ) = v₁ (fun j => (u₁ n j : ℂ)) (T.edgeIdx α₂ k) /
        v₁ (fun j => (u₁ n j : ℂ)) (T.vertIdx α₂) := by
    intro n k
    let τ := T.cochar α₁ (u₁ n)
    have hexp : torusVec T.pts τ (T.edgeIdx α₂ k) =
        torusVec T.pts τ (T.vertIdx α₂) * (u₂ n k : ℂ) := by
      simp only [torusVec, T.edge_spec α₂ k, Pi.add_apply, zpow_add, Units.val_mul,
        Finset.prod_mul_distrib, u₂, invCochar, τ, units_val_prod _ _]
    have h1 := T.torusVec_cochar α₁ (u₁ n) (T.edgeIdx α₂ k)
    have h2 := T.torusVec_cochar α₁ (u₁ n) (T.vertIdx α₂)
    let sc : ℂ :=
      ∏ j : Fin 3, ((u₁ n j ^ dot3 (T.pts (T.vertIdx α₁)) (T.ray (T.cone α₁ j)) : ℂˣ) : ℂ)
    have hsc : sc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Units.ne_zero _
    have hvn : v₁ (fun j => (u₁ n j : ℂ)) (T.vertIdx α₂) ≠ 0 := by
      intro h0
      have : torusVec T.pts τ (T.vertIdx α₂) = 0 := by
        change torusVec T.pts τ (T.vertIdx α₂) = sc * v₁ _ _ at h2
        rw [h2, h0, mul_zero]
      exact torusVec_coord_ne_zero _ _ _ this
    rw [eq_div_iff hvn]
    refine mul_left_cancel₀ hsc ?_
    change torusVec T.pts τ (T.edgeIdx α₂ k) = sc * v₁ _ _ at h1
    change torusVec T.pts τ (T.vertIdx α₂) = sc * v₁ _ _ at h2
    linear_combination -hexp + h1 - (u₂ n k : ℂ) * h2
  have hu₂ : Tendsto (fun n => fun k => (u₂ n k : ℂ)) atTop (nhds t₂) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    simp_rw [hratio _ k, ht₂_eq k]
    exact (T.tendsto_chartVec_chartAff α₁ hu₁ (T.edgeIdx α₂ k)).div
      (T.tendsto_chartVec_chartAff α₁ hu₁ (T.vertIdx α₂)) hv₁_ne
  exact ⟨u₁, u₂, hu₁, hu₂, Eventually.of_forall fun n => (T.cochar_invCochar α₂ _).symm⟩

lemma eval_zero_of_torus_zero {f : MvPolynomial (Fin (N + 1)) ℂ} {k : ℕ}
    (hf : f.IsHomogeneous k) (hzero : ∀ τ : Fin 3 → ℂˣ, eval (torusVec T.pts τ) f = 0)
    (α : Fin c) (t : Fin 3 → ℂ) :
    eval (chartVec (T.vertIdx α) (T.chartAff α t)) f = 0 := by
  obtain ⟨u, hu⟩ := exists_units_tendsto t
  have hcont : Continuous (fun s : Fin 3 → ℂ =>
      eval (chartVec (T.vertIdx α) (T.chartAff α s)) f) :=
    (continuous_eval_mvPoly f).comp
      ((continuous_chartVec (T.vertIdx α)).comp (T.continuous_chartAff α))
  have hev : ∀ n : ℕ,
      eval (chartVec (T.vertIdx α) (T.chartAff α (fun j => (u n j : ℂ)))) f = 0 := by
    intro n
    let c₀ : ℂˣ := ∏ j : Fin 3, u n j ^ dot3 (T.pts (T.vertIdx α)) (T.ray (T.cone α j))
    have htv : torusVec T.pts (T.cochar α (u n)) =
        (c₀ : ℂ) • chartVec (T.vertIdx α) (T.chartAff α (fun j => (u n j : ℂ))) :=
      funext fun i => by simpa [c₀, units_val_prod _ _] using T.torusVec_cochar α (u n) i
    have h0 := hzero (T.cochar α (u n))
    rw [htv, eval_smul_homog hf] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k c₀.ne_zero)
  exact tendsto_nhds_unique ((hcont.tendsto t).comp hu)
    (tendsto_const_nhds.congr fun n => (hev n).symm)

lemma exists_chart_of_mem {x : ProjSpace N} (hx : x ∈ T.variety) :
    ∃ (α : Fin c) (t : Fin 3 → ℂ), T.chartPhi α t = x := by
  induction x using Projectivization.ind with | h v hv =>
  obtain ⟨α, hvα⟩ := T.exists_vert_ne_zero hv ((mem_toricVar_mk hv).mp hx)
  have heq := eq_chartToProj_of_ne_zero hv hvα
  set z : Fin N → ℂ := fun r => v ((T.vertIdx α).succAbove r) / v (T.vertIdx α)
  have hz : chartToProj (T.vertIdx α) z ∈ T.variety := heq ▸ hx
  exact ⟨α, fun k => z (T.edgePos α k), by rw [heq, chartPhi, T.chartAff_coord α hz]⟩

lemma subset_homogZeroLocus_of_chart (α₀ : Fin c)
    {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k)
    (h : ∀ t : Fin 3 → ℂ, T.chartPhi α₀ t ∈ homogZeroLocus S) :
    T.variety ⊆ homogZeroLocus S := by
  intro x hx
  obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx
  rw [chartPhi, chartToProj, mem_homogZeroLocus_mk hS]
  intro f hf
  obtain ⟨k, hfk⟩ := hS f hf
  refine T.eval_zero_of_torus_zero hfk (fun τ => ?_) α t
  have hτ : torusPt T.pts τ ∈ homogZeroLocus S := by
    rw [T.torusPt_eq_chartPhi α₀ τ]; exact h _
  exact (mem_homogZeroLocus_mk hS _).mp hτ f hf

lemma isProjIrreducible : IsProjIrreducible T.variety := by
  let α₀ : Fin c := ⟨0, T.hc⟩
  refine ⟨⟨T.chartPhi α₀ 0, T.chartPhi_mem α₀ 0⟩, ?_⟩
  rintro Z₁ Z₂ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩ hcov
  let pull : MvPolynomial (Fin (N + 1)) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    eval₂Hom C (fun i => ∏ k : Fin 3, (X k : MvPolynomial (Fin 3) ℂ) ^ T.expNat α₀ i k)
  have hpull : ∀ (f : MvPolynomial (Fin (N + 1)) ℂ) (t : Fin 3 → ℂ),
      eval t (pull f) = eval (chartVec (T.vertIdx α₀) (T.chartAff α₀ t)) f := by
    intro f t
    induction f using MvPolynomial.induction_on with
    | C _ => simp [pull]
    | add _ _ hp hq => simp only [map_add, hp, hq]
    | mul_X _ i hp => simp only [map_mul, hp, eval_X, pull, eval₂Hom_X', map_prod, map_pow, T.chartVec_chartAff α₀ t i]
  by_contra hnot; rw [not_or] at hnot
  have hex : ∀ (S : Set (MvPolynomial (Fin (N + 1)) ℂ)),
      (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) → ¬ (T.variety ⊆ homogZeroLocus S) →
      ∃ f ∈ S, pull f ≠ 0 := by
    intro S hS hns
    by_contra hall; push Not at hall
    refine hns (T.subset_homogZeroLocus_of_chart α₀ hS fun t => ?_)
    rw [chartPhi, chartToProj, mem_homogZeroLocus_mk hS]
    intro f hf; rw [← hpull f t, hall f hf, map_zero]
  obtain ⟨f₁, hf₁, hne₁⟩ := hex S₁ hS₁ hnot.1
  obtain ⟨f₂, hf₂, hne₂⟩ := hex S₂ hS₂ hnot.2
  refine mul_ne_zero hne₁ hne₂ (MvPolynomial.funext fun t => ?_)
  simp only [map_mul, map_zero, hpull]
  rcases hcov (T.chartPhi_mem α₀ t) with h1 | h2
  · rw [(mem_homogZeroLocus_mk hS₁ _).mp h1 f₁ hf₁, zero_mul]
  · rw [(mem_homogZeroLocus_mk hS₂ _).mp h2 f₂ hf₂, mul_zero]

lemma isSmoothProjVariety : IsSmoothProjVariety 3 T.variety := by
  refine ⟨T.hN, ⟨T.isProjZariskiClosed, T.isProjIrreducible⟩, fun x hx => ?_⟩
  obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx
  exact ⟨T.vertIdx α, T.chartAff α t, 1, T.chartEq α, rfl, by simp,
    fun z _ => T.chart_cutout α z, T.surjective_chartEq_jacobian α _⟩

/-! ### Section 3: Toric Prime Divisors, Toric `ℙ^1` Curves, and Toric Morphisms -/

def divPolySet (s : Fin r) : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
  {f | ∃ i : Fin (N + 1), -T.bound s + 1 ≤ dot3 (T.pts i) (T.ray s) ∧ f = X i}

lemma divPolySet_homog (s : Fin r) :
    ∀ f ∈ T.divPolySet s, ∃ k : ℕ, f.IsHomogeneous k := by
  rintro _ ⟨i, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ i⟩

def divisor (s : Fin r) : Set (ProjSpace N) :=
  T.variety ∩ homogZeroLocus (T.divPolySet s)

lemma divisor_isClosed (s : Fin r) : IsProjZariskiClosed (T.divisor s) :=
  isProjZariskiClosed_inter T.isProjZariskiClosed ⟨T.divPolySet s, T.divPolySet_homog s, rfl⟩

lemma chart_not_mem_divisor (α : Fin c) (s : Fin r) (hs : ∀ k : Fin 3, s ≠ T.cone α k)
    (z : Fin N → ℂ) : chartToProj (T.vertIdx α) z ∉ T.divisor s := by
  intro ⟨_, hD⟩
  have h := (mem_homogZeroLocus_mk (T.divPolySet_homog s) _).mp hD
    (X (T.vertIdx α)) ⟨T.vertIdx α, T.vert_strict α s hs, rfl⟩
  simp only [eval_X, chartVec, Fin.insertNth_apply_same] at h
  exact one_ne_zero h

lemma mem_divisor_chart_of_cone (α : Fin c) (k₀ : Fin 3) (z : Fin N → ℂ) :
    chartToProj (T.vertIdx α) z ∈ T.divisor (T.cone α k₀) ↔
      chartToProj (T.vertIdx α) z ∈ T.variety ∧ z (T.edgePos α k₀) = 0 := by
  let s := T.cone α k₀
  refine ⟨fun ⟨hV, hD⟩ => ⟨hV, ?_⟩, fun ⟨hV, hz0⟩ => ⟨hV, ?_⟩⟩
  · have hstrict : -T.bound s + 1 ≤ dot3 (T.pts (T.edgeIdx α k₀)) (T.ray s) := by
      rw [T.edge_spec α k₀, dot3_add_left, T.vert_on α k₀, T.dual_spec α k₀ k₀, if_pos rfl]
    have h := (mem_homogZeroLocus_mk (T.divPolySet_homog s) _).mp hD
      (X (T.edgeIdx α k₀)) ⟨T.edgeIdx α k₀, hstrict, rfl⟩
    rw [eval_X, ← T.succAbove_edgePos α k₀, chartVec, Fin.insertNth_apply_succAbove] at h
    exact h
  · rw [chartToProj, mem_homogZeroLocus_mk (T.divPolySet_homog s)]
    rintro _ ⟨i, hi, rfl⟩
    rw [eval_X, ← T.chartAff_coord α hV, T.chartVec_chartAff α]
    have hpos : 0 < T.expNat α i k₀ := by
      have hc := T.expNat_cast α i k₀
      rw [dot3_sub_left, T.vert_on α k₀] at hc
      change (T.expNat α i k₀ : ℤ) = dot3 (T.pts i) (T.ray s) - -T.bound s at hc
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀)]
    simp [hz0, Nat.ne_of_gt hpos]

lemma chartPhi_mem_divisor_iff (α : Fin c) (k₀ : Fin 3) (t : Fin 3 → ℂ) :
    T.chartPhi α t ∈ T.divisor (T.cone α k₀) ↔ t k₀ = 0 := by
  rw [chartPhi, T.mem_divisor_chart_of_cone α k₀, T.chartAff_edgePos α t k₀]
  exact and_iff_right (T.chartPhi_mem α t)

lemma div_chart_glue (α₀ α : Fin c) (k : Fin 3)
    (hcone : T.cone α k = T.cone α₀ 0) (u : Fin 2 → ℂˣ) :
    ∃ v : Fin 2 → ℂˣ,
      T.chartPhi α (if k = 0 then ![0, (u 0 : ℂ), (u 1 : ℂ)]
        else if k = 1 then ![(u 0 : ℂ), 0, (u 1 : ℂ)]
        else ![(u 0 : ℂ), (u 1 : ℂ), 0]) =
      T.chartPhi α₀ ![0, (v 0 : ℂ), (v 1 : ℂ)] := by
  let tα : Fin 3 → ℂˣ := if k = 0 then ![1, u 0, u 1]
    else if k = 1 then ![u 0, 1, u 1] else ![u 0, u 1, 1]
  let w : Fin 3 → ℂˣ := T.invCochar α₀ (T.cochar α tα)
  refine ⟨![w 1, w 2], ?_⟩
  have hw_scale : ∀ ε : ℂˣ,
      T.invCochar α₀ (T.cochar α (Function.update tα k ε)) = ![ε * w 0, w 1, w 2] := by
    intro ε; ext m
    have hupd : ∀ l : Fin 3,
        T.cochar α (Function.update tα k ε) l = ε ^ T.ray (T.cone α k) l * T.cochar α tα l := by
      intro l; simp only [cochar]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      have heq : ∏ j ∈ Finset.univ.erase k, Function.update tα k ε j ^ T.ray (T.cone α j) l =
          ∏ j ∈ Finset.univ.erase k, tα j ^ T.ray (T.cone α j) l :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have htk : tα k = 1 := by fin_cases k <;> rfl
      rw [heq, Function.update_self, htk, one_zpow, mul_one, mul_comm]
    simp only [invCochar, hupd, mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
    rw [units_prod_zpow_sum _ _ _]
    have hdot : ∑ l : Fin 3, T.ray (T.cone α k) l * T.dual α₀ m l = if m = 0 then 1 else 0 := by
      have := T.dual_spec α₀ m 0
      rw [← hcone] at this
      simpa [dot3, Fin.sum_univ_three, mul_comm] using this
    rw [hdot]; fin_cases m <;> simp [w, invCochar]
  refine chartPhi_eq_of_tendsto T α α₀
    (a := fun n l => (Function.update tα k (epsUnit n) l : ℂ))
    (b := fun n => ![(epsUnit n : ℂ) * (w 0 : ℂ), (w 1 : ℂ), (w 2 : ℂ)]) ?_ ?_
    (Eventually.of_forall fun n => ?_)
  · refine tendsto_pi_nhds.mpr fun l => ?_
    fin_cases k <;> fin_cases l <;>
      first | (simpa using tendsto_epsUnit) | (simp [tα])
  · refine tendsto_pi_nhds.mpr fun m => ?_
    fin_cases m
    · have h0 := tendsto_epsUnit.mul_const (w 0 : ℂ)
      rw [zero_mul] at h0; exact h0
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  · rw [T.chartPhi_units_eq_torusPt α, T.torusPt_eq_chartPhi α₀, hw_scale (epsUnit n)]
    congr 1; ext m; fin_cases m <;> simp

lemma isPrimeDivisor (s : Fin r) (α₀ : Fin c) (hs₀ : T.cone α₀ 0 = s) :
    IsPrimeDivisor T.variety (T.divisor s) := by
  refine ⟨Set.inter_subset_left, ?_, ⟨T.divisor_isClosed s, ?_⟩, ?_⟩
  · intro heq
    have hmem : T.chartPhi α₀ ![1, 1, 1] ∈ T.divisor s := heq ▸ T.chartPhi_mem α₀ ![1, 1, 1]
    rw [← hs₀, T.chartPhi_mem_divisor_iff α₀ 0] at hmem
    exact one_ne_zero hmem
  · refine ⟨⟨T.chartPhi α₀ 0, by rw [← hs₀, T.chartPhi_mem_divisor_iff α₀ 0]; rfl⟩, ?_⟩
    rintro Z₁ Z₂ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩ hcov
    let emb : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun u => ![0, u 0, u 1]
    have hsub : ∀ (S : Set (MvPolynomial (Fin (N + 1)) ℂ)),
        (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) →
        (∀ u : Fin 2 → ℂ, T.chartPhi α₀ (emb u) ∈ homogZeroLocus S) →
        T.divisor s ⊆ homogZeroLocus S := by
      intro S hS hall x hx
      obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx.1
      have hexk : ∃ k : Fin 3, s = T.cone α k := by
        by_contra hno; push Not at hno
        exact T.chart_not_mem_divisor α s hno _ hx
      obtain ⟨k, hk⟩ := hexk
      have htk : t k = 0 := (T.chartPhi_mem_divisor_iff α k t).mp (hk ▸ hx)
      rw [chartPhi, chartToProj, mem_homogZeroLocus_mk hS]
      intro f hf
      let t2 : Fin 2 → ℂ :=
        if k = 0 then ![t 1, t 2] else if k = 1 then ![t 0, t 2] else ![t 0, t 1]
      obtain ⟨un, hun⟩ := exists_units_tendsto t2
      let gn : ℕ → Fin 3 → ℂ := fun n =>
        if k = 0 then ![0, (un n 0 : ℂ), (un n 1 : ℂ)]
        else if k = 1 then ![(un n 0 : ℂ), 0, (un n 1 : ℂ)]
        else ![(un n 0 : ℂ), (un n 1 : ℂ), 0]
      have hgn : Tendsto gn atTop (nhds t) := by
        refine tendsto_pi_nhds.mpr fun l => ?_
        have h0 := (tendsto_pi_nhds.mp hun) 0
        have h1 := (tendsto_pi_nhds.mp hun) 1
        have hgn_case : ∀ (hk0 : k = 0 → Tendsto (fun n => gn n l) atTop (nhds (t l)))
            (hk1 : k = 1 → Tendsto (fun n => gn n l) atTop (nhds (t l)))
            (hk2 : k = 2 → Tendsto (fun n => gn n l) atTop (nhds (t l))),
            Tendsto (fun n => gn n l) atTop (nhds (t l)) :=
          fun hk0 hk1 hk2 => by fin_cases k; exacts [hk0 rfl, hk1 rfl, hk2 rfl]
        have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds (t k)) := by
          rw [htk]; exact tendsto_const_nhds
        refine hgn_case (fun hk' => ?_) (fun hk' => ?_) (fun hk' => ?_)
        · subst hk'; fin_cases l; exacts [hzero, h0, h1]
        · subst hk'; fin_cases l; exacts [h0, hzero, h1]
        · subst hk'; fin_cases l; exacts [h0, h1, hzero]
      have hcont : Continuous (fun w : Fin 3 → ℂ =>
          eval (chartVec (T.vertIdx α) (T.chartAff α w)) f) :=
        (continuous_eval_mvPoly f).comp
          ((continuous_chartVec (T.vertIdx α)).comp (T.continuous_chartAff α))
      have hev : ∀ n : ℕ, eval (chartVec (T.vertIdx α) (T.chartAff α (gn n))) f = 0 := by
        intro n
        obtain ⟨v, hv⟩ := T.div_chart_glue α₀ α k (hk.symm.trans hs₀.symm) (un n)
        have hmem : T.chartPhi α (gn n) ∈ homogZeroLocus S := by
          rw [show T.chartPhi α (gn n) = _ from hv]; exact hall (fun j => (v j : ℂ))
        exact (mem_homogZeroLocus_mk hS _).mp hmem f hf
      exact tendsto_nhds_unique ((hcont.tendsto t).comp hgn)
        (tendsto_const_nhds.congr fun n => (hev n).symm)
    let mon : Fin (N + 1) → MvPolynomial (Fin 2) ℂ := fun i =>
      if T.expNat α₀ i 0 = 0 then
        (X 0 : MvPolynomial (Fin 2) ℂ) ^ T.expNat α₀ i 1 *
          (X 1 : MvPolynomial (Fin 2) ℂ) ^ T.expNat α₀ i 2
      else 0
    let pull : MvPolynomial (Fin (N + 1)) ℂ →+* MvPolynomial (Fin 2) ℂ := eval₂Hom C mon
    have hmon : ∀ (i : Fin (N + 1)) (u : Fin 2 → ℂ),
        eval u (mon i) = chartVec (T.vertIdx α₀) (T.chartAff α₀ (emb u)) i := by
      intro i u
      rw [T.chartVec_chartAff α₀, Fin.prod_univ_three]
      by_cases h0 : T.expNat α₀ i 0 = 0
      · simp [mon, h0, emb]
      · simp [mon, h0, emb]
    have hpull : ∀ (f : MvPolynomial (Fin (N + 1)) ℂ) (u : Fin 2 → ℂ),
        eval u (pull f) = eval (chartVec (T.vertIdx α₀) (T.chartAff α₀ (emb u))) f := by
      intro f u
      induction f using MvPolynomial.induction_on with
      | C _ => simp [pull]
      | add _ _ hp hq => simp only [map_add, hp, hq]
      | mul_X _ i hp => simp only [map_mul, hp, eval_X, pull, eval₂Hom_X', hmon i u]
    by_contra hnot; rw [not_or] at hnot
    have hex : ∀ (S : Set (MvPolynomial (Fin (N + 1)) ℂ)),
        (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) → ¬ (T.divisor s ⊆ homogZeroLocus S) →
        ∃ f ∈ S, pull f ≠ 0 := by
      intro S hS hns
      by_contra ha; push Not at ha
      refine hns (hsub S hS fun u => ?_)
      rw [chartPhi, chartToProj, mem_homogZeroLocus_mk hS]
      intro f hf; rw [← hpull f u, ha f hf, map_zero]
    obtain ⟨f₁, hf₁, hne₁⟩ := hex S₁ hS₁ hnot.1
    obtain ⟨f₂, hf₂, hne₂⟩ := hex S₂ hS₂ hnot.2
    refine mul_ne_zero hne₁ hne₂ (MvPolynomial.funext fun u => ?_)
    simp only [map_mul, map_zero, hpull]
    have hmemD : T.chartPhi α₀ (emb u) ∈ T.divisor s := by
      rw [← hs₀, T.chartPhi_mem_divisor_iff α₀ 0]; rfl
    rcases hcov hmemD with h1 | h2
    · rw [(mem_homogZeroLocus_mk hS₁ _).mp h1 f₁ hf₁, zero_mul]
    · rw [(mem_homogZeroLocus_mk hS₂ _).mp h2 f₂ hf₂, mul_zero]
  · intro x hx
    obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx.1
    have hexk : ∃ k : Fin 3, s = T.cone α k := by
      by_contra hno; push Not at hno
      exact T.chart_not_mem_divisor α s hno _ hx
    obtain ⟨k, rfl⟩ := hexk
    exact ⟨T.vertIdx α, T.chartAff α t, 1, X (T.edgePos α k), rfl, by simp,
      fun z _ => by simpa only [eval_X] using T.mem_divisor_chart_of_cone α k z⟩

def curve (s₁ s₂ : Fin r) : Set (ProjSpace N) :=
  T.divisor s₁ ∩ T.divisor s₂

lemma isProjCurve_curve {s₁ s₂ : Fin r} (α₁ α₂ : Fin c) (p₁ p₂ : Equiv.Perm (Fin 3))
    (h10 : T.cone α₁ (p₁ 0) = s₁) (h11 : T.cone α₁ (p₁ 1) = s₂)
    (h20 : T.cone α₂ (p₂ 0) = s₁) (h21 : T.cone α₂ (p₂ 1) = s₂)
    (honly : ∀ α : Fin c, (∃ k, s₁ = T.cone α k) → (∃ l, s₂ = T.cone α l) →
      α = α₁ ∨ α = α₂)
    (hinv : dot3 (T.dual α₁ (p₁ 2)) (T.ray (T.cone α₂ (p₂ 2))) = -1) :
    IsProjCurve (T.curve s₁ s₂) := by
  let γ₁ : ℂ → ProjSpace N := fun t => T.chartPhi α₁ (Function.update 0 (p₁ 2) t)
  let γ₂ : ℂ → ProjSpace N := fun t => T.chartPhi α₂ (Function.update 0 (p₂ 2) t)
  have hne : ∀ (p : Equiv.Perm (Fin 3)) {a b : Fin 3}, a ≠ b → p a ≠ p b :=
    fun p {_ _} hab h => hab (p.injective h)
  have hglue : ∀ t : ℂ, t ≠ 0 → γ₂ t = γ₁ t⁻¹ := by
    intro t ht
    let tu : ℂˣ := Units.mk0 t ht
    let u₂ : ℕ → Fin 3 → ℂˣ := fun n j => if j = p₂ 2 then tu else epsUnit n
    let c₀ : ℤ := dot3 (T.dual α₁ (p₁ 0)) (T.ray (T.cone α₂ (p₂ 2)))
    let c₁ : ℤ := dot3 (T.dual α₁ (p₁ 1)) (T.ray (T.cone α₂ (p₂ 2)))
    have hcomp : ∀ n : ℕ, T.invCochar α₁ (T.cochar α₂ (u₂ n)) = fun k =>
        if k = p₁ 0 then epsUnit n * tu ^ c₀
        else if k = p₁ 1 then epsUnit n * tu ^ c₁
        else tu⁻¹ := by
      intro n; refine funext fun k => ?_
      rw [show T.cochar α₂ (u₂ n) = fun l => ∏ j : Fin 3, u₂ n j ^ T.ray (T.cone α₂ j) l from rfl,
        T.invCochar_cochar_eq α₁ (fun j => T.ray (T.cone α₂ j)) (u₂ n) k]
      obtain ⟨a, rfl⟩ := p₁.surjective k
      have hprod : ∏ j : Fin 3, u₂ n j ^ dot3 (T.dual α₁ (p₁ a)) (T.ray (T.cone α₂ j)) =
          ∏ b : Fin 3, u₂ n (p₂ b) ^ dot3 (T.dual α₁ (p₁ a)) (T.ray (T.cone α₂ (p₂ b))) :=
        (Equiv.prod_comp p₂ _).symm
      rw [hprod, Fin.prod_univ_three]
      have hd0 : dot3 (T.dual α₁ (p₁ a)) (T.ray (T.cone α₂ (p₂ 0))) = if a = 0 then 1 else 0 := by
        rw [h20, ← h10, T.dual_spec α₁]; simp [p₁.injective.eq_iff]
      have hd1 : dot3 (T.dual α₁ (p₁ a)) (T.ray (T.cone α₂ (p₂ 1))) = if a = 1 then 1 else 0 := by
        rw [h21, ← h11, T.dual_spec α₁]; simp [p₁.injective.eq_iff]
      rw [hd0, hd1]
      have hu0 : u₂ n (p₂ 0) = epsUnit n := if_neg (hne p₂ (by omega))
      have hu1 : u₂ n (p₂ 1) = epsUnit n := if_neg (hne p₂ (by omega))
      have hu2 : u₂ n (p₂ 2) = tu := if_pos rfl
      rw [hu0, hu1, hu2]
      fin_cases a <;> simp [p₁.injective.eq_iff, c₀, c₁, hinv]
    refine chartPhi_eq_of_tendsto T α₂ α₁
      (a := fun n j => (u₂ n j : ℂ))
      (b := fun n k => (T.invCochar α₁ (T.cochar α₂ (u₂ n)) k : ℂ)) ?_ ?_
      (Eventually.of_forall fun n => by
        rw [T.chartPhi_units_eq_torusPt α₂, T.torusPt_eq_chartPhi α₁])
    · refine tendsto_pi_nhds.mpr fun j => ?_
      by_cases hj : j = p₂ 2
      · subst hj; simp [u₂, tu]
      · simpa [u₂, hj] using tendsto_epsUnit
    · refine tendsto_pi_nhds.mpr fun k => ?_
      simp_rw [hcomp]
      obtain ⟨a, rfl⟩ := p₁.surjective k
      fin_cases a
      · simpa [p₁.injective.eq_iff, Function.update_of_ne (hne p₁ (show (0:Fin 3) ≠ 2 by omega))]
          using tendsto_epsUnit.mul_const ((tu ^ c₀ : ℂˣ) : ℂ)
      · simpa [p₁.injective.eq_iff, Function.update_of_ne (hne p₁ (show (1:Fin 3) ≠ 2 by omega))]
          using tendsto_epsUnit.mul_const ((tu ^ c₁ : ℂˣ) : ℂ)
      · simp [p₁.injective.eq_iff, tu]
  have hD : T.curve s₁ s₂ = Set.range γ₁ ∪ {γ₂ 0} := by
    refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ => ?_) ?_
    · obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx1.1
      have hk : ∃ k, s₁ = T.cone α k := by
        by_contra h; push Not at h; exact T.chart_not_mem_divisor α s₁ h _ hx1
      have hl : ∃ l, s₂ = T.cone α l := by
        by_contra h; push Not at h; exact T.chart_not_mem_divisor α s₂ h _ hx2
      have hupd : ∀ (p : Equiv.Perm (Fin 3)) (w : Fin 3 → ℂ),
          w (p 0) = 0 → w (p 1) = 0 → w = Function.update (0 : Fin 3 → ℂ) (p 2) (w (p 2)) := by
        intro p w hw0 hw1; ext j
        obtain ⟨a, rfl⟩ := p.surjective j
        fin_cases a
        · change w (p 0) = Function.update (0 : Fin 3 → ℂ) (p 2) (w (p 2)) (p 0)
          rw [hw0, Function.update_of_ne (hne p (by omega))]; rfl
        · change w (p 1) = Function.update (0 : Fin 3 → ℂ) (p 2) (w (p 2)) (p 1)
          rw [hw1, Function.update_of_ne (hne p (by omega))]; rfl
        · change w (p 2) = Function.update (0 : Fin 3 → ℂ) (p 2) (w (p 2)) (p 2)
          rw [Function.update_self]
      rcases honly α hk hl with hα1 | hα2
      · rw [hα1] at hx1 hx2 ⊢
        have t0 : t (p₁ 0) = 0 := (T.chartPhi_mem_divisor_iff α₁ (p₁ 0) t).mp (h10.symm ▸ hx1)
        have t1 : t (p₁ 1) = 0 := (T.chartPhi_mem_divisor_iff α₁ (p₁ 1) t).mp (h11.symm ▸ hx2)
        exact Or.inl ⟨t (p₁ 2), by simp only [γ₁]; rw [← hupd p₁ t t0 t1]⟩
      · rw [hα2] at hx1 hx2 ⊢
        have t0 : t (p₂ 0) = 0 := (T.chartPhi_mem_divisor_iff α₂ (p₂ 0) t).mp (h20.symm ▸ hx1)
        have t1 : t (p₂ 1) = 0 := (T.chartPhi_mem_divisor_iff α₂ (p₂ 1) t).mp (h21.symm ▸ hx2)
        have hγ : T.chartPhi α₂ t = γ₂ (t (p₂ 2)) := by
          simp only [γ₂]; rw [← hupd p₂ t t0 t1]
        rw [hγ]
        by_cases ht2 : t (p₂ 2) = 0
        · rw [ht2]; exact Or.inr rfl
        · rw [hglue _ ht2]; exact Or.inl ⟨(t (p₂ 2))⁻¹, rfl⟩
    · have hmem1 : ∀ t : ℂ, γ₁ t ∈ T.curve s₁ s₂ := fun t =>
        ⟨h10 ▸ (T.chartPhi_mem_divisor_iff α₁ (p₁ 0) _).mpr
          (Function.update_of_ne (hne p₁ (by omega)) _ _),
         h11 ▸ (T.chartPhi_mem_divisor_iff α₁ (p₁ 1) _).mpr
          (Function.update_of_ne (hne p₁ (by omega)) _ _)⟩
      have hmem2 : γ₂ 0 ∈ T.curve s₁ s₂ :=
        ⟨h20 ▸ (T.chartPhi_mem_divisor_iff α₂ (p₂ 0) _).mpr
          (Function.update_of_ne (hne p₂ (by omega)) _ _),
         h21 ▸ (T.chartPhi_mem_divisor_iff α₂ (p₂ 1) _).mpr
          (Function.update_of_ne (hne p₂ (by omega)) _ _)⟩
      rintro _ (⟨t, rfl⟩ | rfl)
      exacts [hmem1 t, hmem2]
  have hinj : Function.Injective γ₁ := fun t₁ t₂ h => by
    have := congr_fun (T.chartPhi_injective α₁ h) (p₁ 2)
    simpa using this
  refine isProjCurve_of_p1_param
    (isProjZariskiClosed_inter (T.divisor_isClosed s₁) (T.divisor_isClosed s₂))
    γ₁ (γ₂ 0) hD hinj ?_
  rintro W ⟨S, hS, rfl⟩
  let mon : Fin (N + 1) → Polynomial ℂ := fun i =>
    if T.expNat α₁ i (p₁ 0) = 0 ∧ T.expNat α₁ i (p₁ 1) = 0 then
      Polynomial.X ^ T.expNat α₁ i (p₁ 2)
    else 0
  let pull : MvPolynomial (Fin (N + 1)) ℂ →+* Polynomial ℂ := eval₂Hom Polynomial.C mon
  have hmon : ∀ (i : Fin (N + 1)) (t : ℂ),
      (mon i).eval t =
        chartVec (T.vertIdx α₁) (T.chartAff α₁ (Function.update 0 (p₁ 2) t)) i := by
    intro i t
    rw [T.chartVec_chartAff α₁, ← Equiv.prod_comp p₁, Fin.prod_univ_three,
      Function.update_of_ne (hne p₁ (show (0:Fin 3) ≠ 2 by omega)),
      Function.update_of_ne (hne p₁ (show (1:Fin 3) ≠ 2 by omega)),
      Function.update_self]
    by_cases h01 : T.expNat α₁ i (p₁ 0) = 0 ∧ T.expNat α₁ i (p₁ 1) = 0
    · simp [mon, h01]
    · simp only [mon, if_neg h01, Polynomial.eval_zero, Pi.zero_apply]
      by_cases h0 : T.expNat α₁ i (p₁ 0) = 0
      · have h1 : T.expNat α₁ i (p₁ 1) ≠ 0 := fun h => h01 ⟨h0, h⟩
        simp [zero_pow h1]
      · simp [zero_pow h0]
  have hpull : ∀ (f : MvPolynomial (Fin (N + 1)) ℂ) (t : ℂ),
      (pull f).eval t =
        eval (chartVec (T.vertIdx α₁) (T.chartAff α₁ (Function.update 0 (p₁ 2) t))) f := by
    intro f t
    induction f using MvPolynomial.induction_on with
    | C _ => simp [pull]
    | add _ _ hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X _ i hp => simp only [map_mul, Polynomial.eval_mul, hp, eval_X, pull, eval₂Hom_X', hmon i t]
  by_cases hall : ∀ f ∈ S, pull f = 0
  · left
    have hγ1 : ∀ t : ℂ, γ₁ t ∈ homogZeroLocus S := fun t => by
      dsimp only [γ₁, chartPhi, chartToProj]; rw [mem_homogZeroLocus_mk hS]
      intro f hf; rw [← hpull f t, hall f hf, Polynomial.eval_zero]
    have hγ2 : γ₂ 0 ∈ homogZeroLocus S := by
      dsimp only [γ₂, chartPhi, chartToProj]; rw [mem_homogZeroLocus_mk hS]
      intro f hf
      have hcont : Continuous (fun s : ℂ =>
          eval (chartVec (T.vertIdx α₂) (T.chartAff α₂ (Function.update 0 (p₂ 2) s))) f) :=
        (continuous_eval_mvPoly f).comp
          ((continuous_chartVec (T.vertIdx α₂)).comp
            ((T.continuous_chartAff α₂).comp (continuous_const.update (p₂ 2) continuous_id)))
      have hev : ∀ n : ℕ,
          eval (chartVec (T.vertIdx α₂)
            (T.chartAff α₂ (Function.update 0 (p₂ 2) (epsUnit n : ℂ)))) f = 0 := fun n => by
        have hm : γ₂ (epsUnit n : ℂ) ∈ homogZeroLocus S := by
          rw [hglue _ (epsUnit n).ne_zero]; exact hγ1 _
        exact (mem_homogZeroLocus_mk hS _).mp hm f hf
      exact tendsto_nhds_unique ((hcont.tendsto 0).comp tendsto_epsUnit)
        (tendsto_const_nhds.congr fun n => (hev n).symm)
    rw [hD]
    rintro _ (⟨t, rfl⟩ | rfl)
    exacts [hγ1 t, hγ2]
  · right
    push Not at hall
    rcases hall with ⟨f, hf, hne_p⟩
    let R : Set ℂ := ((pull f).roots.toFinset : Set ℂ)
    have hfin : (γ₁ '' R ∪ {γ₂ 0}).Finite :=
      ((Finset.finite_toSet _).image γ₁).union (Set.finite_singleton _)
    refine hfin.subset fun x ⟨hxD, hxS⟩ => ?_
    rw [hD] at hxD
    rcases hxD with ⟨t, rfl⟩ | rfl
    · refine Or.inl ⟨t, ?_, rfl⟩
      have h0 : (pull f).eval t = 0 := by
        rw [hpull f t]; exact (mem_homogZeroLocus_mk hS _).mp hxS f hf
      simp [R, Polynomial.mem_roots hne_p, Polynomial.IsRoot, h0]
    · exact Or.inr rfl

end SmoothToric3

/-! ### General Toric Morphisms and Partial Morphisms -/

def RefinesOn {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) (A : Set (Fin c₁)) (ref : Fin c₁ → Fin c₂) : Prop :=
  ∀ α ∈ A, ∀ (k l : Fin 3), 0 ≤ dot3 (T₂.dual (ref α) k) (T₁.ray (T₁.cone α l))

def refMat {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) (ref : Fin c₁ → Fin c₂) (α : Fin c₁) (k l : Fin 3) : ℕ :=
  (dot3 (T₂.dual (ref α) k) (T₁.ray (T₁.cone α l))).toNat

def refTransition {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) (ref : Fin c₁ → Fin c₂) (α : Fin c₁)
    (t : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => ∏ l : Fin 3, t l ^ refMat T₁ T₂ ref α k l

lemma refChart_units_eq {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {A : Set (Fin c₁)} {ref : Fin c₁ → Fin c₂}
    (hRef : RefinesOn T₁ T₂ A ref) {α : Fin c₁} (hα : α ∈ A) (u : Fin 3 → ℂˣ) :
    T₂.chartPhi (ref α) (refTransition T₁ T₂ ref α (fun l => (u l : ℂ))) =
      torusPt T₂.pts (T₁.cochar α u) := by
  rw [T₂.torusPt_eq_chartPhi (ref α)]
  congr 1; ext k
  rw [show T₁.cochar α u = fun m => ∏ l : Fin 3, u l ^ T₁.ray (T₁.cone α l) m from rfl,
    T₂.invCochar_cochar_eq (ref α) (fun l => T₁.ray (T₁.cone α l)) u k, units_val_prod _ _]
  simp only [refTransition]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hc : (refMat T₁ T₂ ref α k l : ℤ) = dot3 (T₂.dual (ref α) k) (T₁.ray (T₁.cone α l)) :=
    Int.toNat_of_nonneg (hRef α hα k l)
  rw [← hc, zpow_natCast, Units.val_pow_eq_pow_val]

lemma refChart_agree {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {A : Set (Fin c₁)} {ref : Fin c₁ → Fin c₂}
    (hRef : RefinesOn T₁ T₂ A ref) {α₁ α₂ : Fin c₁} (hα₁ : α₁ ∈ A) (hα₂ : α₂ ∈ A)
    {t₁ t₂ : Fin 3 → ℂ} (heq : T₁.chartPhi α₁ t₁ = T₁.chartPhi α₂ t₂) :
    T₂.chartPhi (ref α₁) (refTransition T₁ T₂ ref α₁ t₁) =
      T₂.chartPhi (ref α₂) (refTransition T₁ T₂ ref α₂ t₂) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hco⟩ := T₁.exists_overlap_units α₁ α₂ heq
  have hcont : ∀ α : Fin c₁, Continuous (refTransition T₁ T₂ ref α) := fun α =>
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  refine SmoothToric3.chartPhi_eq_of_tendsto T₂ (ref α₁) (ref α₂)
    (((hcont α₁).tendsto t₁).comp hu₁) (((hcont α₂).tendsto t₂).comp hu₂) ?_
  refine hco.mono fun n hn => ?_
  dsimp only [Function.comp_def]
  rw [refChart_units_eq T₁ T₂ hRef hα₁ (u₁ n), refChart_units_eq T₁ T₂ hRef hα₂ (u₂ n), hn]

def openUnion {N r c : ℕ} (T : SmoothToric3 N r c) (A : Set (Fin c)) : Set (ProjSpace N) :=
  {x ∈ T.variety | ∃ (α : Fin c) (t : Fin 3 → ℂ), α ∈ A ∧ T.chartPhi α t = x}

lemma openUnion_univ {N r c : ℕ} (T : SmoothToric3 N r c) :
    openUnion T Set.univ = T.variety := by
  ext x
  refine ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
  obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hx
  exact ⟨α, t, trivial, rfl⟩

lemma isZariskiOpenIn_openUnion {N r c : ℕ} (T : SmoothToric3 N r c) (A : Set (Fin c)) :
    IsZariskiOpenIn T.variety (openUnion T A) := by
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) := {f | ∃ α ∈ A, f = X (T.vertIdx α)}
  have hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨α, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ (T.vertIdx α)⟩
  refine ⟨fun _ h => h.1, homogZeroLocus S, ⟨S, hS, rfl⟩, ?_⟩
  ext x
  refine ⟨fun ⟨hxV, α, t, hα, hxt⟩ => ⟨hxV, fun hZ => ?_⟩, fun ⟨hxV, hnotZ⟩ => ⟨hxV, ?_⟩⟩
  · subst hxt
    have h := (mem_homogZeroLocus_mk hS _).mp hZ (X (T.vertIdx α)) ⟨α, hα, rfl⟩
    simp only [eval_X, chartVec, Fin.insertNth_apply_same] at h
    exact one_ne_zero h
  · induction x using Projectivization.ind with | h v hv =>
    rw [mem_homogZeroLocus_mk hS hv] at hnotZ
    push Not at hnotZ
    rcases hnotZ with ⟨_, ⟨α, hα, rfl⟩, hvα⟩
    rw [eval_X] at hvα
    have heq := eq_chartToProj_of_ne_zero hv hvα
    set z : Fin N → ℂ := fun r => v ((T.vertIdx α).succAbove r) / v (T.vertIdx α)
    have hz : chartToProj (T.vertIdx α) z ∈ T.variety := heq ▸ hxV
    exact ⟨α, fun k => z (T.edgePos α k), hα, by rw [heq, SmoothToric3.chartPhi, T.chartAff_coord α hz]⟩

noncomputable def toricMap {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) (A : Set (Fin c₁)) (ref : Fin c₁ → Fin c₂)
    (x : ProjSpace N₁) : ProjSpace N₂ :=
  if hx : ∃ p : Fin c₁ × (Fin 3 → ℂ), p.1 ∈ A ∧ T₁.chartPhi p.1 p.2 = x then
    T₂.chartPhi (ref hx.choose.1) (refTransition T₁ T₂ ref hx.choose.1 hx.choose.2)
  else T₂.chartPhi ⟨0, T₂.hc⟩ 0

lemma toricMap_chartPhi {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {A : Set (Fin c₁)} {ref : Fin c₁ → Fin c₂}
    (hRef : RefinesOn T₁ T₂ A ref) {α : Fin c₁} (hα : α ∈ A) (t : Fin 3 → ℂ) :
    toricMap T₁ T₂ A ref (T₁.chartPhi α t) =
      T₂.chartPhi (ref α) (refTransition T₁ T₂ ref α t) := by
  have hx : ∃ p : Fin c₁ × (Fin 3 → ℂ), p.1 ∈ A ∧ T₁.chartPhi p.1 p.2 = T₁.chartPhi α t :=
    ⟨(α, t), hα, rfl⟩
  simp only [toricMap, dif_pos hx]
  exact refChart_agree T₁ T₂ hRef hx.choose_spec.1 hα hx.choose_spec.2

lemma isRegularMorphism_toricMap {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {A : Set (Fin c₁)} {B : Set (Fin c₂)}
    {ref : Fin c₁ → Fin c₂} (hRef : RefinesOn T₁ T₂ A ref) (hAB : ∀ α ∈ A, ref α ∈ B) :
    IsRegularMorphism (openUnion T₁ A) (openUnion T₂ B) (toricMap T₁ T₂ A ref) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, α, t, hα, rfl⟩
    rw [toricMap_chartPhi T₁ T₂ hRef hα t]
    exact ⟨T₂.chartPhi_mem _ _, ref α, _, hAB α hα, rfl⟩
  · rintro _ ⟨_, α, t, hα, rfl⟩
    let transP : Fin 3 → MvPolynomial (Fin N₁) ℂ := fun k =>
      ∏ l : Fin 3, (X (T₁.edgePos α l) : MvPolynomial (Fin N₁) ℂ) ^ refMat T₁ T₂ ref α k l
    let P : Fin N₂ → MvPolynomial (Fin N₁) ℂ := fun r =>
      ∏ k : Fin 3, transP k ^ T₂.expNat (ref α) ((T₂.vertIdx (ref α)).succAbove r) k
    refine ⟨T₁.vertIdx α, T₂.vertIdx (ref α), T₁.chartAff α t, P, 1, rfl, by simp,
      fun z hz _ => ?_⟩
    have heq : chartToProj (T₁.vertIdx α) z = T₁.chartPhi α (fun l => z (T₁.edgePos α l)) := by
      rw [SmoothToric3.chartPhi, T₁.chartAff_coord α hz.1]
    rw [heq, toricMap_chartPhi T₁ T₂ hRef hα]
    refine congr_arg (chartToProj (T₂.vertIdx (ref α))) (funext fun r => ?_)
    simp [SmoothToric3.chartAff, P, transP, refTransition]

lemma toricMap_left_inv {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {A : Set (Fin c₁)} {B : Set (Fin c₂)}
    {ref₁ : Fin c₁ → Fin c₂} {ref₂ : Fin c₂ → Fin c₁}
    (hR₁ : RefinesOn T₁ T₂ A ref₁) (hR₂ : RefinesOn T₂ T₁ B ref₂)
    (hAB : ∀ α ∈ A, ref₁ α ∈ B)
    {x : ProjSpace N₁} (hx : x ∈ openUnion T₁ A) :
    toricMap T₂ T₁ B ref₂ (toricMap T₁ T₂ A ref₁ x) = x := by
  rcases hx with ⟨_, α, t, hα, rfl⟩
  rw [toricMap_chartPhi T₁ T₂ hR₁ hα t, toricMap_chartPhi T₂ T₁ hR₂ (hAB α hα)]
  obtain ⟨u, hu⟩ := exists_units_tendsto t
  have hc1 : Continuous (refTransition T₁ T₂ ref₁ α) :=
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  have hc2 : Continuous (refTransition T₂ T₁ ref₂ (ref₁ α)) :=
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  refine SmoothToric3.chartPhi_eq_of_tendsto T₁ (ref₂ (ref₁ α)) α
    (((hc2.comp hc1).tendsto t).comp hu) hu (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  have hunit : refTransition T₁ T₂ ref₁ α (fun l => (u n l : ℂ)) =
      fun k => (T₂.invCochar (ref₁ α) (T₁.cochar α (u n)) k : ℂ) := by
    ext k
    rw [show T₁.cochar α (u n) = fun m => ∏ l : Fin 3, u n l ^ T₁.ray (T₁.cone α l) m from rfl,
      T₂.invCochar_cochar_eq (ref₁ α) (fun l => T₁.ray (T₁.cone α l)) (u n) k,
      units_val_prod _ _]
    refine Finset.prod_congr rfl fun l _ => ?_
    have hc : (refMat T₁ T₂ ref₁ α k l : ℤ) =
        dot3 (T₂.dual (ref₁ α) k) (T₁.ray (T₁.cone α l)) :=
      Int.toNat_of_nonneg (hR₁ α hα k l)
    rw [← hc, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hunit, refChart_units_eq T₂ T₁ hR₂ (hAB α hα), T₂.cochar_invCochar (ref₁ α),
    T₁.chartPhi_units_eq_torusPt α]

lemma isBirationalMorphism_toricMap {N₁ r₁ c₁ N₂ r₂ c₂ : ℕ} (T₁ : SmoothToric3 N₁ r₁ c₁)
    (T₂ : SmoothToric3 N₂ r₂ c₂) {ref : Fin c₁ → Fin c₂}
    (hRef : RefinesOn T₁ T₂ Set.univ ref) (α₀ : Fin c₁)
    (hiso : ∀ k : Fin 3, T₁.ray (T₁.cone α₀ k) = T₂.ray (T₂.cone (ref α₀) k)) :
    IsBirationalMorphism T₁.variety T₂.variety (toricMap T₁ T₂ Set.univ ref) := by
  have hreg : IsRegularMorphism T₁.variety T₂.variety (toricMap T₁ T₂ Set.univ ref) := by
    rw [← openUnion_univ T₁, ← openUnion_univ T₂]
    exact isRegularMorphism_toricMap T₁ T₂ hRef fun _ _ => trivial
  let β₀ : Fin c₂ := ref α₀
  let A : Set (Fin c₁) := {α₀}
  let B : Set (Fin c₂) := {β₀}
  let invRef : Fin c₂ → Fin c₁ := fun _ => α₀
  have hRA : RefinesOn T₁ T₂ A ref := fun α _ k l => hRef α trivial k l
  have hRB : RefinesOn T₂ T₁ B invRef := fun β hβ k l => by
    have hβ' : β = β₀ := hβ
    rw [hβ', show invRef β₀ = α₀ from rfl, ← hiso l, T₁.dual_spec α₀ k l]
    by_cases hkl : k = l <;> simp [hkl]
  have hAB : ∀ α ∈ A, ref α ∈ B := fun α hα => by
    have hα' : α = α₀ := hα; rw [hα']; rfl
  have hBA : ∀ β ∈ B, invRef β ∈ A := fun _ _ => rfl
  have heq_on : ∀ x ∈ openUnion T₁ A, toricMap T₁ T₂ Set.univ ref x = toricMap T₁ T₂ A ref x := by
    rintro _ ⟨_, α, t, hα, rfl⟩
    have hα' : α = α₀ := hα; subst hα'
    rw [toricMap_chartPhi T₁ T₂ hRef trivial t, toricMap_chartPhi T₁ T₂ hRA rfl t]
  refine ⟨hreg, openUnion T₁ A, openUnion T₂ B, toricMap T₂ T₁ B invRef,
    isZariskiOpenIn_openUnion T₁ A, ⟨T₁.chartPhi α₀ 0, T₁.chartPhi_mem α₀ 0, α₀, 0, rfl, rfl⟩,
    isZariskiOpenIn_openUnion T₂ B, ⟨T₂.chartPhi β₀ 0, T₂.chartPhi_mem β₀ 0, β₀, 0, rfl, rfl⟩,
    ?_, isRegularMorphism_toricMap T₂ T₁ hRB hBA,
    fun x hx => by rw [heq_on x hx]; exact toricMap_left_inv T₁ T₂ hRA hRB hAB hx,
    fun y hy => by
      have h1 := toricMap_left_inv T₂ T₁ hRB hRA hBA hy
      have hin : toricMap T₂ T₁ B invRef y ∈ openUnion T₁ A :=
        (isRegularMorphism_toricMap T₂ T₁ hRB hBA).1 y hy
      rw [heq_on _ hin]; exact h1⟩
  rcases isRegularMorphism_toricMap T₁ T₂ hRA hAB with ⟨hmap, hloc⟩
  refine ⟨fun x hx => by rw [heq_on x hx]; exact hmap x hx, fun x₀ hx₀ => ?_⟩
  obtain ⟨i, j, z₀, P, Q, hz₀, hQ, hfg⟩ := hloc x₀ hx₀
  exact ⟨i, j, z₀, P, Q, hz₀, hQ, fun z hz hQz => by rw [heq_on _ hz]; exact hfg z hz hQz⟩

/-! ### Section 4: Concrete Smooth Projective Toric Threefolds `X`, `Y`, and `Z` -/

def xPts : Fin 23 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 1]
  | ⟨2, _⟩ => ![0, 0, 2]
  | ⟨3, _⟩ => ![0, 1, -1]
  | ⟨4, _⟩ => ![0, 1, 0]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![0, 2, -1]
  | ⟨7, _⟩ => ![0, 2, 0]
  | ⟨8, _⟩ => ![0, 3, -1]
  | ⟨9, _⟩ => ![1, -1, 1]
  | ⟨10, _⟩ => ![1, -1, 2]
  | ⟨11, _⟩ => ![1, 0, 0]
  | ⟨12, _⟩ => ![1, 0, 1]
  | ⟨13, _⟩ => ![1, 1, -1]
  | ⟨14, _⟩ => ![1, 1, 0]
  | ⟨15, _⟩ => ![1, 2, -2]
  | ⟨16, _⟩ => ![1, 2, -1]
  | ⟨17, _⟩ => ![1, 3, -2]
  | ⟨18, _⟩ => ![2, -1, 1]
  | ⟨19, _⟩ => ![2, 0, 0]
  | ⟨20, _⟩ => ![2, 1, -1]
  | ⟨21, _⟩ => ![2, 2, -2]
  | ⟨22, _⟩ => ![2, 3, -3]
  | ⟨_ + 23, h⟩ => absurd h (by omega)

def xRay : Fin 6 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 1, 1]
  | ⟨3, _⟩ => ![1, 0, 1]
  | ⟨4, _⟩ => ![-1, -1, -1]
  | ⟨5, _⟩ => ![1, 1, 0]
  | ⟨_ + 6, h⟩ => absurd h (by omega)

def xBound : Fin 6 → ℤ := ![0, 1, 0, 1, 2, 0]

def xCone : Fin 8 → Fin 3 → Fin 6
  | ⟨0, _⟩ => ![5, 0, 2]
  | ⟨1, _⟩ => ![5, 2, 1]
  | ⟨2, _⟩ => ![0, 2, 3]
  | ⟨3, _⟩ => ![5, 0, 4]
  | ⟨4, _⟩ => ![5, 1, 4]
  | ⟨5, _⟩ => ![1, 2, 4]
  | ⟨6, _⟩ => ![2, 3, 4]
  | ⟨7, _⟩ => ![0, 3, 4]
  | ⟨_ + 8, h⟩ => absurd h (by omega)

def xDual : Fin 8 → Fin 3 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![![0, 1, -1], ![1, -1, 1], ![0, 0, 1]]
  | ⟨1, _⟩ => ![![1, 0, 0], ![0, 0, 1], ![-1, 1, -1]]
  | ⟨2, _⟩ => ![![1, 1, -1], ![0, 1, 0], ![0, -1, 1]]
  | ⟨3, _⟩ => ![![0, 1, -1], ![1, -1, 0], ![0, 0, -1]]
  | ⟨4, _⟩ => ![![1, 0, -1], ![-1, 1, 0], ![0, 0, -1]]
  | ⟨5, _⟩ => ![![0, 1, -1], ![-1, 0, 1], ![-1, 0, 0]]
  | ⟨6, _⟩ => ![![-1, 0, 1], ![0, -1, 1], ![-1, -1, 1]]
  | ⟨7, _⟩ => ![![1, 0, -1], ![0, -1, 1], ![0, -1, 0]]
  | ⟨_ + 8, h⟩ => absurd h (by omega)

def xVertIdx : Fin 8 → Fin 23 := ![0, 9, 3, 2, 10, 18, 22, 8]

def xEdgeIdx : Fin 8 → Fin 3 → Fin 23
  | ⟨0, _⟩ => ![3, 9, 1]
  | ⟨1, _⟩ => ![18, 10, 0]
  | ⟨2, _⟩ => ![15, 6, 0]
  | ⟨3, _⟩ => ![5, 10, 1]
  | ⟨4, _⟩ => ![18, 2, 9]
  | ⟨5, _⟩ => ![19, 10, 9]
  | ⟨6, _⟩ => ![17, 21, 15]
  | ⟨7, _⟩ => ![17, 7, 6]
  | ⟨_ + 8, h⟩ => absurd h (by omega)

def xMid : Fin 23 → Fin 8 ⊕ (Fin 23 × Fin 23)
  | ⟨0, _⟩ => Sum.inl 0
  | ⟨1, _⟩ => Sum.inr (0, 2)
  | ⟨2, _⟩ => Sum.inl 3
  | ⟨3, _⟩ => Sum.inl 2
  | ⟨4, _⟩ => Sum.inr (0, 7)
  | ⟨5, _⟩ => Sum.inr (2, 7)
  | ⟨6, _⟩ => Sum.inr (3, 8)
  | ⟨7, _⟩ => Sum.inr (5, 8)
  | ⟨8, _⟩ => Sum.inl 7
  | ⟨9, _⟩ => Sum.inl 1
  | ⟨10, _⟩ => Sum.inl 4
  | ⟨11, _⟩ => Sum.inr (0, 19)
  | ⟨12, _⟩ => Sum.inr (2, 19)
  | ⟨13, _⟩ => Sum.inr (0, 21)
  | ⟨14, _⟩ => Sum.inr (2, 21)
  | ⟨15, _⟩ => Sum.inr (3, 22)
  | ⟨16, _⟩ => Sum.inr (5, 22)
  | ⟨17, _⟩ => Sum.inr (8, 22)
  | ⟨18, _⟩ => Sum.inl 5
  | ⟨19, _⟩ => Sum.inr (18, 20)
  | ⟨20, _⟩ => Sum.inr (18, 22)
  | ⟨21, _⟩ => Sum.inr (20, 22)
  | ⟨22, _⟩ => Sum.inl 6
  | ⟨_ + 23, h⟩ => absurd h (by omega)

lemma xPts_in (i : Fin 23) (s : Fin 6) :
    -xBound s ≤ dot3 (xPts i) (xRay s) :=
  match s with
  | ⟨0, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 0 rfl | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 1 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 1 rfl | ⟨14, _⟩ => Int.le.intro 1 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 1 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 2 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 2 rfl | ⟨22, _⟩ => Int.le.intro 2 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨1, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 1 rfl | ⟨2, _⟩ => Int.le.intro 1 rfl
    | ⟨3, _⟩ => Int.le.intro 2 rfl | ⟨4, _⟩ => Int.le.intro 2 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 3 rfl | ⟨7, _⟩ => Int.le.intro 3 rfl | ⟨8, _⟩ => Int.le.intro 4 rfl
    | ⟨9, _⟩ => Int.le.intro 0 rfl | ⟨10, _⟩ => Int.le.intro 0 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 2 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 3 rfl | ⟨16, _⟩ => Int.le.intro 3 rfl | ⟨17, _⟩ => Int.le.intro 4 rfl
    | ⟨18, _⟩ => Int.le.intro 0 rfl | ⟨19, _⟩ => Int.le.intro 1 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 3 rfl | ⟨22, _⟩ => Int.le.intro 4 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨2, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 1 rfl | ⟨2, _⟩ => Int.le.intro 2 rfl
    | ⟨3, _⟩ => Int.le.intro 0 rfl | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl | ⟨8, _⟩ => Int.le.intro 2 rfl
    | ⟨9, _⟩ => Int.le.intro 0 rfl | ⟨10, _⟩ => Int.le.intro 1 rfl | ⟨11, _⟩ => Int.le.intro 0 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 0 rfl | ⟨14, _⟩ => Int.le.intro 1 rfl
    | ⟨15, _⟩ => Int.le.intro 0 rfl | ⟨16, _⟩ => Int.le.intro 1 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 0 rfl | ⟨19, _⟩ => Int.le.intro 0 rfl | ⟨20, _⟩ => Int.le.intro 0 rfl
    | ⟨21, _⟩ => Int.le.intro 0 rfl | ⟨22, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨3, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 2 rfl | ⟨2, _⟩ => Int.le.intro 3 rfl
    | ⟨3, _⟩ => Int.le.intro 0 rfl | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => Int.le.intro 1 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 3 rfl | ⟨10, _⟩ => Int.le.intro 4 rfl | ⟨11, _⟩ => Int.le.intro 2 rfl
    | ⟨12, _⟩ => Int.le.intro 3 rfl | ⟨13, _⟩ => Int.le.intro 1 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 0 rfl | ⟨16, _⟩ => Int.le.intro 1 rfl | ⟨17, _⟩ => Int.le.intro 0 rfl
    | ⟨18, _⟩ => Int.le.intro 4 rfl | ⟨19, _⟩ => Int.le.intro 3 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 1 rfl | ⟨22, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨4, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 2 rfl | ⟨1, _⟩ => Int.le.intro 1 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 2 rfl | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 0 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 0 rfl | ⟨13, _⟩ => Int.le.intro 1 rfl | ⟨14, _⟩ => Int.le.intro 0 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 0 rfl | ⟨17, _⟩ => Int.le.intro 0 rfl
    | ⟨18, _⟩ => Int.le.intro 0 rfl | ⟨19, _⟩ => Int.le.intro 0 rfl | ⟨20, _⟩ => Int.le.intro 0 rfl
    | ⟨21, _⟩ => Int.le.intro 0 rfl | ⟨22, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨5, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 1 rfl | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 2 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl | ⟨8, _⟩ => Int.le.intro 3 rfl
    | ⟨9, _⟩ => Int.le.intro 0 rfl | ⟨10, _⟩ => Int.le.intro 0 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 2 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 3 rfl | ⟨16, _⟩ => Int.le.intro 3 rfl | ⟨17, _⟩ => Int.le.intro 4 rfl
    | ⟨18, _⟩ => Int.le.intro 1 rfl | ⟨19, _⟩ => Int.le.intro 2 rfl | ⟨20, _⟩ => Int.le.intro 3 rfl
    | ⟨21, _⟩ => Int.le.intro 4 rfl | ⟨22, _⟩ => Int.le.intro 5 rfl
    | ⟨_ + 23, h⟩ => absurd h (by omega)
  | ⟨_ + 6, h⟩ => absurd h (by omega)

lemma xLex_step : ∀ k : Fin 22,
    lex3 (xPts k.castSucc) + 1 ≤ lex3 (xPts k.succ)
  | ⟨0, _⟩ => Int.le.intro 0 rfl
  | ⟨1, _⟩ => Int.le.intro 0 rfl
  | ⟨2, _⟩ => Int.le.intro 6 rfl
  | ⟨3, _⟩ => Int.le.intro 0 rfl
  | ⟨4, _⟩ => Int.le.intro 0 rfl
  | ⟨5, _⟩ => Int.le.intro 7 rfl
  | ⟨6, _⟩ => Int.le.intro 0 rfl
  | ⟨7, _⟩ => Int.le.intro 8 rfl
  | ⟨8, _⟩ => Int.le.intro 61 rfl
  | ⟨9, _⟩ => Int.le.intro 0 rfl
  | ⟨10, _⟩ => Int.le.intro 7 rfl
  | ⟨11, _⟩ => Int.le.intro 0 rfl
  | ⟨12, _⟩ => Int.le.intro 7 rfl
  | ⟨13, _⟩ => Int.le.intro 0 rfl
  | ⟨14, _⟩ => Int.le.intro 7 rfl
  | ⟨15, _⟩ => Int.le.intro 0 rfl
  | ⟨16, _⟩ => Int.le.intro 8 rfl
  | ⟨17, _⟩ => Int.le.intro 62 rfl
  | ⟨18, _⟩ => Int.le.intro 8 rfl
  | ⟨19, _⟩ => Int.le.intro 8 rfl
  | ⟨20, _⟩ => Int.le.intro 8 rfl
  | ⟨21, _⟩ => Int.le.intro 8 rfl
  | ⟨_ + 22, h⟩ => absurd h (by omega)

lemma xScore_inj : Function.Injective (fun i => dot3 ![100, 10, 1] (xPts i)) :=
  score_inj_of_lex_step xPts xLex_step

lemma xDual_spec (α : Fin 8) (k l : Fin 3) :
    dot3 (xDual α k) (xRay (xCone α l)) = if k = l then 1 else 0 :=
  match α with
  | ⟨0, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨1, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨2, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨3, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨4, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨5, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨6, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨7, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨_ + 8, h⟩ => absurd h (by omega)

lemma xVert_on (α : Fin 8) (k : Fin 3) :
    dot3 (xPts (xVertIdx α)) (xRay (xCone α k)) =
      -xBound (xCone α k) :=
  match α, k with
  | ⟨0, _⟩, 0 => rfl | ⟨0, _⟩, 1 => rfl | ⟨0, _⟩, 2 => rfl
  | ⟨1, _⟩, 0 => rfl | ⟨1, _⟩, 1 => rfl | ⟨1, _⟩, 2 => rfl
  | ⟨2, _⟩, 0 => rfl | ⟨2, _⟩, 1 => rfl | ⟨2, _⟩, 2 => rfl
  | ⟨3, _⟩, 0 => rfl | ⟨3, _⟩, 1 => rfl | ⟨3, _⟩, 2 => rfl
  | ⟨4, _⟩, 0 => rfl | ⟨4, _⟩, 1 => rfl | ⟨4, _⟩, 2 => rfl
  | ⟨5, _⟩, 0 => rfl | ⟨5, _⟩, 1 => rfl | ⟨5, _⟩, 2 => rfl
  | ⟨6, _⟩, 0 => rfl | ⟨6, _⟩, 1 => rfl | ⟨6, _⟩, 2 => rfl
  | ⟨7, _⟩, 0 => rfl | ⟨7, _⟩, 1 => rfl | ⟨7, _⟩, 2 => rfl
  | ⟨_ + 8, h⟩, _ => absurd h (by omega)

lemma xVert_strict (α : Fin 8) (s : Fin 6)
    (hs : ∀ k : Fin 3, s ≠ xCone α k) :
    -xBound s + 1 ≤ dot3 (xPts (xVertIdx α)) (xRay s) :=
  match α with
  | ⟨0, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 1) | ⟨1, _⟩ => Int.le.intro 0 rfl
    | ⟨2, _⟩ => absurd rfl (hs 2) | ⟨3, _⟩ => Int.le.intro 0 rfl
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨1, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => absurd rfl (hs 2)
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => Int.le.intro 2 rfl
    | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨2, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 0) | ⟨1, _⟩ => Int.le.intro 1 rfl
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => absurd rfl (hs 2)
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨3, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 1) | ⟨1, _⟩ => Int.le.intro 0 rfl
    | ⟨2, _⟩ => Int.le.intro 1 rfl | ⟨3, _⟩ => Int.le.intro 2 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨4, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => absurd rfl (hs 1)
    | ⟨2, _⟩ => Int.le.intro 0 rfl | ⟨3, _⟩ => Int.le.intro 3 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨5, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => absurd rfl (hs 0)
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => Int.le.intro 3 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨6, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 3 rfl
    | ⟨2, _⟩ => absurd rfl (hs 0) | ⟨3, _⟩ => absurd rfl (hs 1)
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 4 rfl
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨7, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 0) | ⟨1, _⟩ => Int.le.intro 3 rfl
    | ⟨2, _⟩ => Int.le.intro 1 rfl | ⟨3, _⟩ => absurd rfl (hs 1)
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  | ⟨_ + 8, h⟩ => absurd h (by omega)

lemma xEdge_spec (α : Fin 8) (k : Fin 3) :
    xPts (xEdgeIdx α k) = xPts (xVertIdx α) + xDual α k :=
  match α, k with
  | ⟨0, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨0, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨0, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨_ + 8, h⟩, _ => absurd h (by omega)

lemma xMid_spec (i : Fin 23) : MidSpec xPts xVertIdx (xMid i) i :=
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨5, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨6, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨7, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨12, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨13, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨14, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨15, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨16, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨17, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨20, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨21, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨22, _⟩ => rfl
  | ⟨_ + 23, h⟩ => absurd h (by omega)

def xToric : SmoothToric3 22 6 8 where
  hN := by omega
  hc := by omega
  pts := xPts
  ray := xRay
  bound := xBound
  cone := xCone
  dual := xDual
  vertIdx := xVertIdx
  edgeIdx := xEdgeIdx
  mid := xMid
  score := ![100, 10, 1]
  pts_in := xPts_in
  score_inj := xScore_inj
  dual_spec := xDual_spec
  vert_on := xVert_on
  vert_strict := xVert_strict
  edge_spec := xEdge_spec
  mid_spec := xMid_spec

def zPts : Fin 57 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![-1, 2, 2]
  | ⟨1, _⟩ => ![-1, 2, 3]
  | ⟨2, _⟩ => ![-1, 3, 1]
  | ⟨3, _⟩ => ![-1, 3, 2]
  | ⟨4, _⟩ => ![-1, 4, 1]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![0, 1, 2]
  | ⟨7, _⟩ => ![0, 1, 3]
  | ⟨8, _⟩ => ![0, 2, 0]
  | ⟨9, _⟩ => ![0, 2, 1]
  | ⟨10, _⟩ => ![0, 2, 2]
  | ⟨11, _⟩ => ![0, 3, 0]
  | ⟨12, _⟩ => ![0, 3, 1]
  | ⟨13, _⟩ => ![0, 4, 0]
  | ⟨14, _⟩ => ![1, 0, 1]
  | ⟨15, _⟩ => ![1, 0, 2]
  | ⟨16, _⟩ => ![1, 0, 3]
  | ⟨17, _⟩ => ![1, 1, 0]
  | ⟨18, _⟩ => ![1, 1, 1]
  | ⟨19, _⟩ => ![1, 1, 2]
  | ⟨20, _⟩ => ![1, 2, -1]
  | ⟨21, _⟩ => ![1, 2, 0]
  | ⟨22, _⟩ => ![1, 2, 1]
  | ⟨23, _⟩ => ![1, 3, -1]
  | ⟨24, _⟩ => ![1, 3, 0]
  | ⟨25, _⟩ => ![1, 4, -1]
  | ⟨26, _⟩ => ![2, -1, 2]
  | ⟨27, _⟩ => ![2, -1, 3]
  | ⟨28, _⟩ => ![2, 0, 0]
  | ⟨29, _⟩ => ![2, 0, 1]
  | ⟨30, _⟩ => ![2, 0, 2]
  | ⟨31, _⟩ => ![2, 1, -1]
  | ⟨32, _⟩ => ![2, 1, 0]
  | ⟨33, _⟩ => ![2, 1, 1]
  | ⟨34, _⟩ => ![2, 2, -2]
  | ⟨35, _⟩ => ![2, 2, -1]
  | ⟨36, _⟩ => ![2, 2, 0]
  | ⟨37, _⟩ => ![2, 3, -2]
  | ⟨38, _⟩ => ![2, 3, -1]
  | ⟨39, _⟩ => ![2, 4, -2]
  | ⟨40, _⟩ => ![3, -1, 1]
  | ⟨41, _⟩ => ![3, -1, 2]
  | ⟨42, _⟩ => ![3, 0, 0]
  | ⟨43, _⟩ => ![3, 0, 1]
  | ⟨44, _⟩ => ![3, 1, -1]
  | ⟨45, _⟩ => ![3, 1, 0]
  | ⟨46, _⟩ => ![3, 2, -2]
  | ⟨47, _⟩ => ![3, 2, -1]
  | ⟨48, _⟩ => ![3, 3, -3]
  | ⟨49, _⟩ => ![3, 3, -2]
  | ⟨50, _⟩ => ![3, 4, -3]
  | ⟨51, _⟩ => ![4, -1, 1]
  | ⟨52, _⟩ => ![4, 0, 0]
  | ⟨53, _⟩ => ![4, 1, -1]
  | ⟨54, _⟩ => ![4, 2, -2]
  | ⟨55, _⟩ => ![4, 3, -3]
  | ⟨56, _⟩ => ![4, 4, -4]
  | ⟨_ + 57, h⟩ => absurd h (by omega)

def zRay : Fin 9 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 1, 1]
  | ⟨3, _⟩ => ![1, 0, 1]
  | ⟨4, _⟩ => ![-1, -1, -1]
  | ⟨5, _⟩ => ![1, 1, 0]
  | ⟨6, _⟩ => ![1, 1, 1]
  | ⟨7, _⟩ => ![1, 2, 1]
  | ⟨8, _⟩ => ![2, 1, 1]
  | ⟨_ + 9, h⟩ => absurd h (by omega)

def zBound : Fin 9 → ℤ := ![1, 1, 0, 0, 4, -1, -2, -2, -2]

def zCone : Fin 14 → Fin 3 → Fin 9
  | ⟨0, _⟩ => ![7, 5, 6]
  | ⟨1, _⟩ => ![7, 5, 1]
  | ⟨2, _⟩ => ![7, 2, 1]
  | ⟨3, _⟩ => ![7, 2, 6]
  | ⟨4, _⟩ => ![8, 5, 0]
  | ⟨5, _⟩ => ![8, 5, 6]
  | ⟨6, _⟩ => ![8, 0, 3]
  | ⟨7, _⟩ => ![8, 6, 3]
  | ⟨8, _⟩ => ![2, 6, 3]
  | ⟨9, _⟩ => ![5, 0, 4]
  | ⟨10, _⟩ => ![5, 1, 4]
  | ⟨11, _⟩ => ![1, 2, 4]
  | ⟨12, _⟩ => ![2, 3, 4]
  | ⟨13, _⟩ => ![0, 3, 4]
  | ⟨_ + 14, h⟩ => absurd h (by omega)

def zDual : Fin 14 → Fin 3 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![![-1, 1, 0], ![1, 0, -1], ![1, -1, 1]]
  | ⟨1, _⟩ => ![![0, 0, 1], ![1, 0, -1], ![-1, 1, -1]]
  | ⟨2, _⟩ => ![![1, 0, 0], ![-1, 0, 1], ![-1, 1, -1]]
  | ⟨3, _⟩ => ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 1]]
  | ⟨4, _⟩ => ![![0, 0, 1], ![0, 1, -1], ![1, -1, -1]]
  | ⟨5, _⟩ => ![![1, -1, 0], ![0, 1, -1], ![-1, 1, 1]]
  | ⟨6, _⟩ => ![![0, 1, 0], ![1, -1, -1], ![0, -1, 1]]
  | ⟨7, _⟩ => ![![1, 0, -1], ![-1, 1, 1], ![0, -1, 1]]
  | ⟨8, _⟩ => ![![-1, 0, 1], ![1, 1, -1], ![0, -1, 1]]
  | ⟨9, _⟩ => ![![0, 1, -1], ![1, -1, 0], ![0, 0, -1]]
  | ⟨10, _⟩ => ![![1, 0, -1], ![-1, 1, 0], ![0, 0, -1]]
  | ⟨11, _⟩ => ![![0, 1, -1], ![-1, 0, 1], ![-1, 0, 0]]
  | ⟨12, _⟩ => ![![-1, 0, 1], ![0, -1, 1], ![-1, -1, 1]]
  | ⟨13, _⟩ => ![![1, 0, -1], ![0, -1, 1], ![0, -1, 0]]
  | ⟨_ + 14, h⟩ => absurd h (by omega)

def zVertIdx : Fin 14 → Fin 57 := ![14, 26, 40, 28, 0, 5, 2, 8, 34, 1, 27, 51, 56, 4]

def zEdgeIdx : Fin 14 → Fin 3 → Fin 57
  | ⟨0, _⟩ => ![5, 28, 26]
  | ⟨1, _⟩ => ![27, 40, 14]
  | ⟨2, _⟩ => ![51, 26, 28]
  | ⟨3, _⟩ => ![31, 14, 40]
  | ⟨4, _⟩ => ![1, 2, 5]
  | ⟨5, _⟩ => ![14, 8, 0]
  | ⟨6, _⟩ => ![4, 8, 0]
  | ⟨7, _⟩ => ![20, 2, 5]
  | ⟨8, _⟩ => ![20, 48, 31]
  | ⟨9, _⟩ => ![3, 7, 0]
  | ⟨10, _⟩ => ![41, 16, 26]
  | ⟨11, _⟩ => ![52, 41, 40]
  | ⟨12, _⟩ => ![50, 55, 48]
  | ⟨13, _⟩ => ![13, 3, 2]
  | ⟨_ + 14, h⟩ => absurd h (by omega)

def zMid : Fin 57 → Fin 14 ⊕ (Fin 57 × Fin 57)
  | ⟨0, _⟩ => Sum.inl 4
  | ⟨1, _⟩ => Sum.inl 9
  | ⟨2, _⟩ => Sum.inl 6
  | ⟨3, _⟩ => Sum.inr (1, 4)
  | ⟨4, _⟩ => Sum.inl 13
  | ⟨5, _⟩ => Sum.inl 5
  | ⟨6, _⟩ => Sum.inr (0, 15)
  | ⟨7, _⟩ => Sum.inr (1, 16)
  | ⟨8, _⟩ => Sum.inl 7
  | ⟨9, _⟩ => Sum.inr (0, 21)
  | ⟨10, _⟩ => Sum.inr (1, 22)
  | ⟨11, _⟩ => Sum.inr (2, 23)
  | ⟨12, _⟩ => Sum.inr (1, 25)
  | ⟨13, _⟩ => Sum.inr (4, 25)
  | ⟨14, _⟩ => Sum.inl 0
  | ⟨15, _⟩ => Sum.inr (5, 27)
  | ⟨16, _⟩ => Sum.inr (7, 27)
  | ⟨17, _⟩ => Sum.inr (5, 31)
  | ⟨18, _⟩ => Sum.inr (0, 42)
  | ⟨19, _⟩ => Sum.inr (1, 43)
  | ⟨20, _⟩ => Sum.inr (8, 34)
  | ⟨21, _⟩ => Sum.inr (0, 46)
  | ⟨22, _⟩ => Sum.inr (1, 47)
  | ⟨23, _⟩ => Sum.inr (2, 48)
  | ⟨24, _⟩ => Sum.inr (1, 50)
  | ⟨25, _⟩ => Sum.inr (4, 50)
  | ⟨26, _⟩ => Sum.inl 1
  | ⟨27, _⟩ => Sum.inl 10
  | ⟨28, _⟩ => Sum.inl 3
  | ⟨29, _⟩ => Sum.inr (5, 51)
  | ⟨30, _⟩ => Sum.inr (7, 51)
  | ⟨31, _⟩ => Sum.inr (28, 34)
  | ⟨32, _⟩ => Sum.inr (5, 53)
  | ⟨33, _⟩ => Sum.inr (7, 53)
  | ⟨34, _⟩ => Sum.inl 8
  | ⟨35, _⟩ => Sum.inr (5, 55)
  | ⟨36, _⟩ => Sum.inr (7, 55)
  | ⟨37, _⟩ => Sum.inr (8, 56)
  | ⟨38, _⟩ => Sum.inr (10, 56)
  | ⟨39, _⟩ => Sum.inr (13, 56)
  | ⟨40, _⟩ => Sum.inl 2
  | ⟨41, _⟩ => Sum.inr (27, 51)
  | ⟨42, _⟩ => Sum.inr (28, 52)
  | ⟨43, _⟩ => Sum.inr (27, 53)
  | ⟨44, _⟩ => Sum.inr (28, 54)
  | ⟨45, _⟩ => Sum.inr (27, 55)
  | ⟨46, _⟩ => Sum.inr (28, 56)
  | ⟨47, _⟩ => Sum.inr (30, 56)
  | ⟨48, _⟩ => Sum.inr (34, 56)
  | ⟨49, _⟩ => Sum.inr (36, 56)
  | ⟨50, _⟩ => Sum.inr (39, 56)
  | ⟨51, _⟩ => Sum.inl 11
  | ⟨52, _⟩ => Sum.inr (51, 53)
  | ⟨53, _⟩ => Sum.inr (51, 55)
  | ⟨54, _⟩ => Sum.inr (52, 56)
  | ⟨55, _⟩ => Sum.inr (54, 56)
  | ⟨56, _⟩ => Sum.inl 12
  | ⟨_ + 57, h⟩ => absurd h (by omega)

lemma zPts_in (i : Fin 57) (s : Fin 9) :
    -zBound s ≤ dot3 (zPts i) (zRay s) :=
  match s with
  | ⟨0, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 0 rfl | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 1 rfl | ⟨8, _⟩ => Int.le.intro 1 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 1 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 1 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 2 rfl | ⟨16, _⟩ => Int.le.intro 2 rfl | ⟨17, _⟩ => Int.le.intro 2 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 2 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 2 rfl | ⟨22, _⟩ => Int.le.intro 2 rfl | ⟨23, _⟩ => Int.le.intro 2 rfl
    | ⟨24, _⟩ => Int.le.intro 2 rfl | ⟨25, _⟩ => Int.le.intro 2 rfl | ⟨26, _⟩ => Int.le.intro 3 rfl
    | ⟨27, _⟩ => Int.le.intro 3 rfl | ⟨28, _⟩ => Int.le.intro 3 rfl | ⟨29, _⟩ => Int.le.intro 3 rfl
    | ⟨30, _⟩ => Int.le.intro 3 rfl | ⟨31, _⟩ => Int.le.intro 3 rfl | ⟨32, _⟩ => Int.le.intro 3 rfl
    | ⟨33, _⟩ => Int.le.intro 3 rfl | ⟨34, _⟩ => Int.le.intro 3 rfl | ⟨35, _⟩ => Int.le.intro 3 rfl
    | ⟨36, _⟩ => Int.le.intro 3 rfl | ⟨37, _⟩ => Int.le.intro 3 rfl | ⟨38, _⟩ => Int.le.intro 3 rfl
    | ⟨39, _⟩ => Int.le.intro 3 rfl | ⟨40, _⟩ => Int.le.intro 4 rfl | ⟨41, _⟩ => Int.le.intro 4 rfl
    | ⟨42, _⟩ => Int.le.intro 4 rfl | ⟨43, _⟩ => Int.le.intro 4 rfl | ⟨44, _⟩ => Int.le.intro 4 rfl
    | ⟨45, _⟩ => Int.le.intro 4 rfl | ⟨46, _⟩ => Int.le.intro 4 rfl | ⟨47, _⟩ => Int.le.intro 4 rfl
    | ⟨48, _⟩ => Int.le.intro 4 rfl | ⟨49, _⟩ => Int.le.intro 4 rfl | ⟨50, _⟩ => Int.le.intro 4 rfl
    | ⟨51, _⟩ => Int.le.intro 5 rfl | ⟨52, _⟩ => Int.le.intro 5 rfl | ⟨53, _⟩ => Int.le.intro 5 rfl
    | ⟨54, _⟩ => Int.le.intro 5 rfl | ⟨55, _⟩ => Int.le.intro 5 rfl | ⟨56, _⟩ => Int.le.intro 5 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨1, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 3 rfl | ⟨1, _⟩ => Int.le.intro 3 rfl | ⟨2, _⟩ => Int.le.intro 4 rfl
    | ⟨3, _⟩ => Int.le.intro 4 rfl | ⟨4, _⟩ => Int.le.intro 5 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 2 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl | ⟨8, _⟩ => Int.le.intro 3 rfl
    | ⟨9, _⟩ => Int.le.intro 3 rfl | ⟨10, _⟩ => Int.le.intro 3 rfl | ⟨11, _⟩ => Int.le.intro 4 rfl
    | ⟨12, _⟩ => Int.le.intro 4 rfl | ⟨13, _⟩ => Int.le.intro 5 rfl | ⟨14, _⟩ => Int.le.intro 1 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 1 rfl | ⟨17, _⟩ => Int.le.intro 2 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 2 rfl | ⟨20, _⟩ => Int.le.intro 3 rfl
    | ⟨21, _⟩ => Int.le.intro 3 rfl | ⟨22, _⟩ => Int.le.intro 3 rfl | ⟨23, _⟩ => Int.le.intro 4 rfl
    | ⟨24, _⟩ => Int.le.intro 4 rfl | ⟨25, _⟩ => Int.le.intro 5 rfl | ⟨26, _⟩ => Int.le.intro 0 rfl
    | ⟨27, _⟩ => Int.le.intro 0 rfl | ⟨28, _⟩ => Int.le.intro 1 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 1 rfl | ⟨31, _⟩ => Int.le.intro 2 rfl | ⟨32, _⟩ => Int.le.intro 2 rfl
    | ⟨33, _⟩ => Int.le.intro 2 rfl | ⟨34, _⟩ => Int.le.intro 3 rfl | ⟨35, _⟩ => Int.le.intro 3 rfl
    | ⟨36, _⟩ => Int.le.intro 3 rfl | ⟨37, _⟩ => Int.le.intro 4 rfl | ⟨38, _⟩ => Int.le.intro 4 rfl
    | ⟨39, _⟩ => Int.le.intro 5 rfl | ⟨40, _⟩ => Int.le.intro 0 rfl | ⟨41, _⟩ => Int.le.intro 0 rfl
    | ⟨42, _⟩ => Int.le.intro 1 rfl | ⟨43, _⟩ => Int.le.intro 1 rfl | ⟨44, _⟩ => Int.le.intro 2 rfl
    | ⟨45, _⟩ => Int.le.intro 2 rfl | ⟨46, _⟩ => Int.le.intro 3 rfl | ⟨47, _⟩ => Int.le.intro 3 rfl
    | ⟨48, _⟩ => Int.le.intro 4 rfl | ⟨49, _⟩ => Int.le.intro 4 rfl | ⟨50, _⟩ => Int.le.intro 5 rfl
    | ⟨51, _⟩ => Int.le.intro 0 rfl | ⟨52, _⟩ => Int.le.intro 1 rfl | ⟨53, _⟩ => Int.le.intro 2 rfl
    | ⟨54, _⟩ => Int.le.intro 3 rfl | ⟨55, _⟩ => Int.le.intro 4 rfl | ⟨56, _⟩ => Int.le.intro 5 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨2, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 4 rfl | ⟨1, _⟩ => Int.le.intro 5 rfl | ⟨2, _⟩ => Int.le.intro 4 rfl
    | ⟨3, _⟩ => Int.le.intro 5 rfl | ⟨4, _⟩ => Int.le.intro 5 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 3 rfl | ⟨7, _⟩ => Int.le.intro 4 rfl | ⟨8, _⟩ => Int.le.intro 2 rfl
    | ⟨9, _⟩ => Int.le.intro 3 rfl | ⟨10, _⟩ => Int.le.intro 4 rfl | ⟨11, _⟩ => Int.le.intro 3 rfl
    | ⟨12, _⟩ => Int.le.intro 4 rfl | ⟨13, _⟩ => Int.le.intro 4 rfl | ⟨14, _⟩ => Int.le.intro 1 rfl
    | ⟨15, _⟩ => Int.le.intro 2 rfl | ⟨16, _⟩ => Int.le.intro 3 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 3 rfl | ⟨20, _⟩ => Int.le.intro 1 rfl
    | ⟨21, _⟩ => Int.le.intro 2 rfl | ⟨22, _⟩ => Int.le.intro 3 rfl | ⟨23, _⟩ => Int.le.intro 2 rfl
    | ⟨24, _⟩ => Int.le.intro 3 rfl | ⟨25, _⟩ => Int.le.intro 3 rfl | ⟨26, _⟩ => Int.le.intro 1 rfl
    | ⟨27, _⟩ => Int.le.intro 2 rfl | ⟨28, _⟩ => Int.le.intro 0 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 2 rfl | ⟨31, _⟩ => Int.le.intro 0 rfl | ⟨32, _⟩ => Int.le.intro 1 rfl
    | ⟨33, _⟩ => Int.le.intro 2 rfl | ⟨34, _⟩ => Int.le.intro 0 rfl | ⟨35, _⟩ => Int.le.intro 1 rfl
    | ⟨36, _⟩ => Int.le.intro 2 rfl | ⟨37, _⟩ => Int.le.intro 1 rfl | ⟨38, _⟩ => Int.le.intro 2 rfl
    | ⟨39, _⟩ => Int.le.intro 2 rfl | ⟨40, _⟩ => Int.le.intro 0 rfl | ⟨41, _⟩ => Int.le.intro 1 rfl
    | ⟨42, _⟩ => Int.le.intro 0 rfl | ⟨43, _⟩ => Int.le.intro 1 rfl | ⟨44, _⟩ => Int.le.intro 0 rfl
    | ⟨45, _⟩ => Int.le.intro 1 rfl | ⟨46, _⟩ => Int.le.intro 0 rfl | ⟨47, _⟩ => Int.le.intro 1 rfl
    | ⟨48, _⟩ => Int.le.intro 0 rfl | ⟨49, _⟩ => Int.le.intro 1 rfl | ⟨50, _⟩ => Int.le.intro 1 rfl
    | ⟨51, _⟩ => Int.le.intro 0 rfl | ⟨52, _⟩ => Int.le.intro 0 rfl | ⟨53, _⟩ => Int.le.intro 0 rfl
    | ⟨54, _⟩ => Int.le.intro 0 rfl | ⟨55, _⟩ => Int.le.intro 0 rfl | ⟨56, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨3, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 2 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 1 rfl | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 2 rfl | ⟨7, _⟩ => Int.le.intro 3 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 2 rfl | ⟨11, _⟩ => Int.le.intro 0 rfl
    | ⟨12, _⟩ => Int.le.intro 1 rfl | ⟨13, _⟩ => Int.le.intro 0 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 3 rfl | ⟨16, _⟩ => Int.le.intro 4 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 3 rfl | ⟨20, _⟩ => Int.le.intro 0 rfl
    | ⟨21, _⟩ => Int.le.intro 1 rfl | ⟨22, _⟩ => Int.le.intro 2 rfl | ⟨23, _⟩ => Int.le.intro 0 rfl
    | ⟨24, _⟩ => Int.le.intro 1 rfl | ⟨25, _⟩ => Int.le.intro 0 rfl | ⟨26, _⟩ => Int.le.intro 4 rfl
    | ⟨27, _⟩ => Int.le.intro 5 rfl | ⟨28, _⟩ => Int.le.intro 2 rfl | ⟨29, _⟩ => Int.le.intro 3 rfl
    | ⟨30, _⟩ => Int.le.intro 4 rfl | ⟨31, _⟩ => Int.le.intro 1 rfl | ⟨32, _⟩ => Int.le.intro 2 rfl
    | ⟨33, _⟩ => Int.le.intro 3 rfl | ⟨34, _⟩ => Int.le.intro 0 rfl | ⟨35, _⟩ => Int.le.intro 1 rfl
    | ⟨36, _⟩ => Int.le.intro 2 rfl | ⟨37, _⟩ => Int.le.intro 0 rfl | ⟨38, _⟩ => Int.le.intro 1 rfl
    | ⟨39, _⟩ => Int.le.intro 0 rfl | ⟨40, _⟩ => Int.le.intro 4 rfl | ⟨41, _⟩ => Int.le.intro 5 rfl
    | ⟨42, _⟩ => Int.le.intro 3 rfl | ⟨43, _⟩ => Int.le.intro 4 rfl | ⟨44, _⟩ => Int.le.intro 2 rfl
    | ⟨45, _⟩ => Int.le.intro 3 rfl | ⟨46, _⟩ => Int.le.intro 1 rfl | ⟨47, _⟩ => Int.le.intro 2 rfl
    | ⟨48, _⟩ => Int.le.intro 0 rfl | ⟨49, _⟩ => Int.le.intro 1 rfl | ⟨50, _⟩ => Int.le.intro 0 rfl
    | ⟨51, _⟩ => Int.le.intro 5 rfl | ⟨52, _⟩ => Int.le.intro 4 rfl | ⟨53, _⟩ => Int.le.intro 3 rfl
    | ⟨54, _⟩ => Int.le.intro 2 rfl | ⟨55, _⟩ => Int.le.intro 1 rfl | ⟨56, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨4, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl | ⟨2, _⟩ => Int.le.intro 1 rfl
    | ⟨3, _⟩ => Int.le.intro 0 rfl | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl | ⟨8, _⟩ => Int.le.intro 2 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 0 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 0 rfl | ⟨13, _⟩ => Int.le.intro 0 rfl | ⟨14, _⟩ => Int.le.intro 2 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 0 rfl | ⟨17, _⟩ => Int.le.intro 2 rfl
    | ⟨18, _⟩ => Int.le.intro 1 rfl | ⟨19, _⟩ => Int.le.intro 0 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 1 rfl | ⟨22, _⟩ => Int.le.intro 0 rfl | ⟨23, _⟩ => Int.le.intro 1 rfl
    | ⟨24, _⟩ => Int.le.intro 0 rfl | ⟨25, _⟩ => Int.le.intro 0 rfl | ⟨26, _⟩ => Int.le.intro 1 rfl
    | ⟨27, _⟩ => Int.le.intro 0 rfl | ⟨28, _⟩ => Int.le.intro 2 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 0 rfl | ⟨31, _⟩ => Int.le.intro 2 rfl | ⟨32, _⟩ => Int.le.intro 1 rfl
    | ⟨33, _⟩ => Int.le.intro 0 rfl | ⟨34, _⟩ => Int.le.intro 2 rfl | ⟨35, _⟩ => Int.le.intro 1 rfl
    | ⟨36, _⟩ => Int.le.intro 0 rfl | ⟨37, _⟩ => Int.le.intro 1 rfl | ⟨38, _⟩ => Int.le.intro 0 rfl
    | ⟨39, _⟩ => Int.le.intro 0 rfl | ⟨40, _⟩ => Int.le.intro 1 rfl | ⟨41, _⟩ => Int.le.intro 0 rfl
    | ⟨42, _⟩ => Int.le.intro 1 rfl | ⟨43, _⟩ => Int.le.intro 0 rfl | ⟨44, _⟩ => Int.le.intro 1 rfl
    | ⟨45, _⟩ => Int.le.intro 0 rfl | ⟨46, _⟩ => Int.le.intro 1 rfl | ⟨47, _⟩ => Int.le.intro 0 rfl
    | ⟨48, _⟩ => Int.le.intro 1 rfl | ⟨49, _⟩ => Int.le.intro 0 rfl | ⟨50, _⟩ => Int.le.intro 0 rfl
    | ⟨51, _⟩ => Int.le.intro 0 rfl | ⟨52, _⟩ => Int.le.intro 0 rfl | ⟨53, _⟩ => Int.le.intro 0 rfl
    | ⟨54, _⟩ => Int.le.intro 0 rfl | ⟨55, _⟩ => Int.le.intro 0 rfl | ⟨56, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨5, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl | ⟨2, _⟩ => Int.le.intro 1 rfl
    | ⟨3, _⟩ => Int.le.intro 1 rfl | ⟨4, _⟩ => Int.le.intro 2 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl | ⟨8, _⟩ => Int.le.intro 1 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 1 rfl | ⟨11, _⟩ => Int.le.intro 2 rfl
    | ⟨12, _⟩ => Int.le.intro 2 rfl | ⟨13, _⟩ => Int.le.intro 3 rfl | ⟨14, _⟩ => Int.le.intro 0 rfl
    | ⟨15, _⟩ => Int.le.intro 0 rfl | ⟨16, _⟩ => Int.le.intro 0 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 1 rfl | ⟨19, _⟩ => Int.le.intro 1 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 2 rfl | ⟨22, _⟩ => Int.le.intro 2 rfl | ⟨23, _⟩ => Int.le.intro 3 rfl
    | ⟨24, _⟩ => Int.le.intro 3 rfl | ⟨25, _⟩ => Int.le.intro 4 rfl | ⟨26, _⟩ => Int.le.intro 0 rfl
    | ⟨27, _⟩ => Int.le.intro 0 rfl | ⟨28, _⟩ => Int.le.intro 1 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 1 rfl | ⟨31, _⟩ => Int.le.intro 2 rfl | ⟨32, _⟩ => Int.le.intro 2 rfl
    | ⟨33, _⟩ => Int.le.intro 2 rfl | ⟨34, _⟩ => Int.le.intro 3 rfl | ⟨35, _⟩ => Int.le.intro 3 rfl
    | ⟨36, _⟩ => Int.le.intro 3 rfl | ⟨37, _⟩ => Int.le.intro 4 rfl | ⟨38, _⟩ => Int.le.intro 4 rfl
    | ⟨39, _⟩ => Int.le.intro 5 rfl | ⟨40, _⟩ => Int.le.intro 1 rfl | ⟨41, _⟩ => Int.le.intro 1 rfl
    | ⟨42, _⟩ => Int.le.intro 2 rfl | ⟨43, _⟩ => Int.le.intro 2 rfl | ⟨44, _⟩ => Int.le.intro 3 rfl
    | ⟨45, _⟩ => Int.le.intro 3 rfl | ⟨46, _⟩ => Int.le.intro 4 rfl | ⟨47, _⟩ => Int.le.intro 4 rfl
    | ⟨48, _⟩ => Int.le.intro 5 rfl | ⟨49, _⟩ => Int.le.intro 5 rfl | ⟨50, _⟩ => Int.le.intro 6 rfl
    | ⟨51, _⟩ => Int.le.intro 2 rfl | ⟨52, _⟩ => Int.le.intro 3 rfl | ⟨53, _⟩ => Int.le.intro 4 rfl
    | ⟨54, _⟩ => Int.le.intro 5 rfl | ⟨55, _⟩ => Int.le.intro 6 rfl | ⟨56, _⟩ => Int.le.intro 7 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨6, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 2 rfl | ⟨2, _⟩ => Int.le.intro 1 rfl
    | ⟨3, _⟩ => Int.le.intro 2 rfl | ⟨4, _⟩ => Int.le.intro 2 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 2 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 2 rfl | ⟨13, _⟩ => Int.le.intro 2 rfl | ⟨14, _⟩ => Int.le.intro 0 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 2 rfl | ⟨17, _⟩ => Int.le.intro 0 rfl
    | ⟨18, _⟩ => Int.le.intro 1 rfl | ⟨19, _⟩ => Int.le.intro 2 rfl | ⟨20, _⟩ => Int.le.intro 0 rfl
    | ⟨21, _⟩ => Int.le.intro 1 rfl | ⟨22, _⟩ => Int.le.intro 2 rfl | ⟨23, _⟩ => Int.le.intro 1 rfl
    | ⟨24, _⟩ => Int.le.intro 2 rfl | ⟨25, _⟩ => Int.le.intro 2 rfl | ⟨26, _⟩ => Int.le.intro 1 rfl
    | ⟨27, _⟩ => Int.le.intro 2 rfl | ⟨28, _⟩ => Int.le.intro 0 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 2 rfl | ⟨31, _⟩ => Int.le.intro 0 rfl | ⟨32, _⟩ => Int.le.intro 1 rfl
    | ⟨33, _⟩ => Int.le.intro 2 rfl | ⟨34, _⟩ => Int.le.intro 0 rfl | ⟨35, _⟩ => Int.le.intro 1 rfl
    | ⟨36, _⟩ => Int.le.intro 2 rfl | ⟨37, _⟩ => Int.le.intro 1 rfl | ⟨38, _⟩ => Int.le.intro 2 rfl
    | ⟨39, _⟩ => Int.le.intro 2 rfl | ⟨40, _⟩ => Int.le.intro 1 rfl | ⟨41, _⟩ => Int.le.intro 2 rfl
    | ⟨42, _⟩ => Int.le.intro 1 rfl | ⟨43, _⟩ => Int.le.intro 2 rfl | ⟨44, _⟩ => Int.le.intro 1 rfl
    | ⟨45, _⟩ => Int.le.intro 2 rfl | ⟨46, _⟩ => Int.le.intro 1 rfl | ⟨47, _⟩ => Int.le.intro 2 rfl
    | ⟨48, _⟩ => Int.le.intro 1 rfl | ⟨49, _⟩ => Int.le.intro 2 rfl | ⟨50, _⟩ => Int.le.intro 2 rfl
    | ⟨51, _⟩ => Int.le.intro 2 rfl | ⟨52, _⟩ => Int.le.intro 2 rfl | ⟨53, _⟩ => Int.le.intro 2 rfl
    | ⟨54, _⟩ => Int.le.intro 2 rfl | ⟨55, _⟩ => Int.le.intro 2 rfl | ⟨56, _⟩ => Int.le.intro 2 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨7, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 3 rfl | ⟨1, _⟩ => Int.le.intro 4 rfl | ⟨2, _⟩ => Int.le.intro 4 rfl
    | ⟨3, _⟩ => Int.le.intro 5 rfl | ⟨4, _⟩ => Int.le.intro 6 rfl | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 2 rfl | ⟨7, _⟩ => Int.le.intro 3 rfl | ⟨8, _⟩ => Int.le.intro 2 rfl
    | ⟨9, _⟩ => Int.le.intro 3 rfl | ⟨10, _⟩ => Int.le.intro 4 rfl | ⟨11, _⟩ => Int.le.intro 4 rfl
    | ⟨12, _⟩ => Int.le.intro 5 rfl | ⟨13, _⟩ => Int.le.intro 6 rfl | ⟨14, _⟩ => Int.le.intro 0 rfl
    | ⟨15, _⟩ => Int.le.intro 1 rfl | ⟨16, _⟩ => Int.le.intro 2 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 3 rfl | ⟨20, _⟩ => Int.le.intro 2 rfl
    | ⟨21, _⟩ => Int.le.intro 3 rfl | ⟨22, _⟩ => Int.le.intro 4 rfl | ⟨23, _⟩ => Int.le.intro 4 rfl
    | ⟨24, _⟩ => Int.le.intro 5 rfl | ⟨25, _⟩ => Int.le.intro 6 rfl | ⟨26, _⟩ => Int.le.intro 0 rfl
    | ⟨27, _⟩ => Int.le.intro 1 rfl | ⟨28, _⟩ => Int.le.intro 0 rfl | ⟨29, _⟩ => Int.le.intro 1 rfl
    | ⟨30, _⟩ => Int.le.intro 2 rfl | ⟨31, _⟩ => Int.le.intro 1 rfl | ⟨32, _⟩ => Int.le.intro 2 rfl
    | ⟨33, _⟩ => Int.le.intro 3 rfl | ⟨34, _⟩ => Int.le.intro 2 rfl | ⟨35, _⟩ => Int.le.intro 3 rfl
    | ⟨36, _⟩ => Int.le.intro 4 rfl | ⟨37, _⟩ => Int.le.intro 4 rfl | ⟨38, _⟩ => Int.le.intro 5 rfl
    | ⟨39, _⟩ => Int.le.intro 6 rfl | ⟨40, _⟩ => Int.le.intro 0 rfl | ⟨41, _⟩ => Int.le.intro 1 rfl
    | ⟨42, _⟩ => Int.le.intro 1 rfl | ⟨43, _⟩ => Int.le.intro 2 rfl | ⟨44, _⟩ => Int.le.intro 2 rfl
    | ⟨45, _⟩ => Int.le.intro 3 rfl | ⟨46, _⟩ => Int.le.intro 3 rfl | ⟨47, _⟩ => Int.le.intro 4 rfl
    | ⟨48, _⟩ => Int.le.intro 4 rfl | ⟨49, _⟩ => Int.le.intro 5 rfl | ⟨50, _⟩ => Int.le.intro 6 rfl
    | ⟨51, _⟩ => Int.le.intro 1 rfl | ⟨52, _⟩ => Int.le.intro 2 rfl | ⟨53, _⟩ => Int.le.intro 3 rfl
    | ⟨54, _⟩ => Int.le.intro 4 rfl | ⟨55, _⟩ => Int.le.intro 5 rfl | ⟨56, _⟩ => Int.le.intro 6 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨8, _⟩ => match i with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 1 rfl | ⟨2, _⟩ => Int.le.intro 0 rfl
    | ⟨3, _⟩ => Int.le.intro 1 rfl | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨9, _⟩ => Int.le.intro 1 rfl | ⟨10, _⟩ => Int.le.intro 2 rfl | ⟨11, _⟩ => Int.le.intro 1 rfl
    | ⟨12, _⟩ => Int.le.intro 2 rfl | ⟨13, _⟩ => Int.le.intro 2 rfl | ⟨14, _⟩ => Int.le.intro 1 rfl
    | ⟨15, _⟩ => Int.le.intro 2 rfl | ⟨16, _⟩ => Int.le.intro 3 rfl | ⟨17, _⟩ => Int.le.intro 1 rfl
    | ⟨18, _⟩ => Int.le.intro 2 rfl | ⟨19, _⟩ => Int.le.intro 3 rfl | ⟨20, _⟩ => Int.le.intro 1 rfl
    | ⟨21, _⟩ => Int.le.intro 2 rfl | ⟨22, _⟩ => Int.le.intro 3 rfl | ⟨23, _⟩ => Int.le.intro 2 rfl
    | ⟨24, _⟩ => Int.le.intro 3 rfl | ⟨25, _⟩ => Int.le.intro 3 rfl | ⟨26, _⟩ => Int.le.intro 3 rfl
    | ⟨27, _⟩ => Int.le.intro 4 rfl | ⟨28, _⟩ => Int.le.intro 2 rfl | ⟨29, _⟩ => Int.le.intro 3 rfl
    | ⟨30, _⟩ => Int.le.intro 4 rfl | ⟨31, _⟩ => Int.le.intro 2 rfl | ⟨32, _⟩ => Int.le.intro 3 rfl
    | ⟨33, _⟩ => Int.le.intro 4 rfl | ⟨34, _⟩ => Int.le.intro 2 rfl | ⟨35, _⟩ => Int.le.intro 3 rfl
    | ⟨36, _⟩ => Int.le.intro 4 rfl | ⟨37, _⟩ => Int.le.intro 3 rfl | ⟨38, _⟩ => Int.le.intro 4 rfl
    | ⟨39, _⟩ => Int.le.intro 4 rfl | ⟨40, _⟩ => Int.le.intro 4 rfl | ⟨41, _⟩ => Int.le.intro 5 rfl
    | ⟨42, _⟩ => Int.le.intro 4 rfl | ⟨43, _⟩ => Int.le.intro 5 rfl | ⟨44, _⟩ => Int.le.intro 4 rfl
    | ⟨45, _⟩ => Int.le.intro 5 rfl | ⟨46, _⟩ => Int.le.intro 4 rfl | ⟨47, _⟩ => Int.le.intro 5 rfl
    | ⟨48, _⟩ => Int.le.intro 4 rfl | ⟨49, _⟩ => Int.le.intro 5 rfl | ⟨50, _⟩ => Int.le.intro 5 rfl
    | ⟨51, _⟩ => Int.le.intro 6 rfl | ⟨52, _⟩ => Int.le.intro 6 rfl | ⟨53, _⟩ => Int.le.intro 6 rfl
    | ⟨54, _⟩ => Int.le.intro 6 rfl | ⟨55, _⟩ => Int.le.intro 6 rfl | ⟨56, _⟩ => Int.le.intro 6 rfl
    | ⟨_ + 57, h⟩ => absurd h (by omega)
  | ⟨_ + 9, h⟩ => absurd h (by omega)

lemma zLex_step : ∀ k : Fin 56,
    lex3 (zPts k.castSucc) + 1 ≤ lex3 (zPts k.succ)
  | ⟨0, _⟩ => Int.le.intro 0 rfl
  | ⟨1, _⟩ => Int.le.intro 7 rfl
  | ⟨2, _⟩ => Int.le.intro 0 rfl
  | ⟨3, _⟩ => Int.le.intro 8 rfl
  | ⟨4, _⟩ => Int.le.intro 69 rfl
  | ⟨5, _⟩ => Int.le.intro 0 rfl
  | ⟨6, _⟩ => Int.le.intro 0 rfl
  | ⟨7, _⟩ => Int.le.intro 6 rfl
  | ⟨8, _⟩ => Int.le.intro 0 rfl
  | ⟨9, _⟩ => Int.le.intro 0 rfl
  | ⟨10, _⟩ => Int.le.intro 7 rfl
  | ⟨11, _⟩ => Int.le.intro 0 rfl
  | ⟨12, _⟩ => Int.le.intro 8 rfl
  | ⟨13, _⟩ => Int.le.intro 60 rfl
  | ⟨14, _⟩ => Int.le.intro 0 rfl
  | ⟨15, _⟩ => Int.le.intro 0 rfl
  | ⟨16, _⟩ => Int.le.intro 6 rfl
  | ⟨17, _⟩ => Int.le.intro 0 rfl
  | ⟨18, _⟩ => Int.le.intro 0 rfl
  | ⟨19, _⟩ => Int.le.intro 6 rfl
  | ⟨20, _⟩ => Int.le.intro 0 rfl
  | ⟨21, _⟩ => Int.le.intro 0 rfl
  | ⟨22, _⟩ => Int.le.intro 7 rfl
  | ⟨23, _⟩ => Int.le.intro 0 rfl
  | ⟨24, _⟩ => Int.le.intro 8 rfl
  | ⟨25, _⟩ => Int.le.intro 52 rfl
  | ⟨26, _⟩ => Int.le.intro 0 rfl
  | ⟨27, _⟩ => Int.le.intro 6 rfl
  | ⟨28, _⟩ => Int.le.intro 0 rfl
  | ⟨29, _⟩ => Int.le.intro 0 rfl
  | ⟨30, _⟩ => Int.le.intro 6 rfl
  | ⟨31, _⟩ => Int.le.intro 0 rfl
  | ⟨32, _⟩ => Int.le.intro 0 rfl
  | ⟨33, _⟩ => Int.le.intro 6 rfl
  | ⟨34, _⟩ => Int.le.intro 0 rfl
  | ⟨35, _⟩ => Int.le.intro 0 rfl
  | ⟨36, _⟩ => Int.le.intro 7 rfl
  | ⟨37, _⟩ => Int.le.intro 0 rfl
  | ⟨38, _⟩ => Int.le.intro 8 rfl
  | ⟨39, _⟩ => Int.le.intro 52 rfl
  | ⟨40, _⟩ => Int.le.intro 0 rfl
  | ⟨41, _⟩ => Int.le.intro 7 rfl
  | ⟨42, _⟩ => Int.le.intro 0 rfl
  | ⟨43, _⟩ => Int.le.intro 7 rfl
  | ⟨44, _⟩ => Int.le.intro 0 rfl
  | ⟨45, _⟩ => Int.le.intro 7 rfl
  | ⟨46, _⟩ => Int.le.intro 0 rfl
  | ⟨47, _⟩ => Int.le.intro 7 rfl
  | ⟨48, _⟩ => Int.le.intro 0 rfl
  | ⟨49, _⟩ => Int.le.intro 8 rfl
  | ⟨50, _⟩ => Int.le.intro 53 rfl
  | ⟨51, _⟩ => Int.le.intro 8 rfl
  | ⟨52, _⟩ => Int.le.intro 8 rfl
  | ⟨53, _⟩ => Int.le.intro 8 rfl
  | ⟨54, _⟩ => Int.le.intro 8 rfl
  | ⟨55, _⟩ => Int.le.intro 8 rfl
  | ⟨_ + 56, h⟩ => absurd h (by omega)

lemma zScore_inj : Function.Injective (fun i => dot3 ![100, 10, 1] (zPts i)) :=
  score_inj_of_lex_step zPts zLex_step

lemma zDual_spec (α : Fin 14) (k l : Fin 3) :
    dot3 (zDual α k) (zRay (zCone α l)) = if k = l then 1 else 0 :=
  match α with
  | ⟨0, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨1, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨2, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨3, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨4, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨5, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨6, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨7, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨8, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨9, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨10, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨11, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨12, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨13, _⟩ => match k, l with
    | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
    | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
    | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl
  | ⟨_ + 14, h⟩ => absurd h (by omega)

lemma zVert_on (α : Fin 14) (k : Fin 3) :
    dot3 (zPts (zVertIdx α)) (zRay (zCone α k)) =
      -zBound (zCone α k) :=
  match α, k with
  | ⟨0, _⟩, 0 => rfl | ⟨0, _⟩, 1 => rfl | ⟨0, _⟩, 2 => rfl
  | ⟨1, _⟩, 0 => rfl | ⟨1, _⟩, 1 => rfl | ⟨1, _⟩, 2 => rfl
  | ⟨2, _⟩, 0 => rfl | ⟨2, _⟩, 1 => rfl | ⟨2, _⟩, 2 => rfl
  | ⟨3, _⟩, 0 => rfl | ⟨3, _⟩, 1 => rfl | ⟨3, _⟩, 2 => rfl
  | ⟨4, _⟩, 0 => rfl | ⟨4, _⟩, 1 => rfl | ⟨4, _⟩, 2 => rfl
  | ⟨5, _⟩, 0 => rfl | ⟨5, _⟩, 1 => rfl | ⟨5, _⟩, 2 => rfl
  | ⟨6, _⟩, 0 => rfl | ⟨6, _⟩, 1 => rfl | ⟨6, _⟩, 2 => rfl
  | ⟨7, _⟩, 0 => rfl | ⟨7, _⟩, 1 => rfl | ⟨7, _⟩, 2 => rfl
  | ⟨8, _⟩, 0 => rfl | ⟨8, _⟩, 1 => rfl | ⟨8, _⟩, 2 => rfl
  | ⟨9, _⟩, 0 => rfl | ⟨9, _⟩, 1 => rfl | ⟨9, _⟩, 2 => rfl
  | ⟨10, _⟩, 0 => rfl | ⟨10, _⟩, 1 => rfl | ⟨10, _⟩, 2 => rfl
  | ⟨11, _⟩, 0 => rfl | ⟨11, _⟩, 1 => rfl | ⟨11, _⟩, 2 => rfl
  | ⟨12, _⟩, 0 => rfl | ⟨12, _⟩, 1 => rfl | ⟨12, _⟩, 2 => rfl
  | ⟨13, _⟩, 0 => rfl | ⟨13, _⟩, 1 => rfl | ⟨13, _⟩, 2 => rfl
  | ⟨_ + 14, h⟩, _ => absurd h (by omega)

lemma zVert_strict (α : Fin 14) (s : Fin 9)
    (hs : ∀ k : Fin 3, s ≠ zCone α k) :
    -zBound s + 1 ≤ dot3 (zPts (zVertIdx α)) (zRay s) :=
  match α with
  | ⟨0, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 1 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl
    | ⟨2, _⟩ => Int.le.intro 0 rfl | ⟨3, _⟩ => Int.le.intro 1 rfl
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => absurd rfl (hs 1)
    | ⟨6, _⟩ => absurd rfl (hs 2) | ⟨7, _⟩ => absurd rfl (hs 0)
    | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨1, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 2 rfl | ⟨1, _⟩ => absurd rfl (hs 2)
    | ⟨2, _⟩ => Int.le.intro 0 rfl | ⟨3, _⟩ => Int.le.intro 3 rfl
    | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => absurd rfl (hs 1)
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => absurd rfl (hs 0)
    | ⟨8, _⟩ => Int.le.intro 2 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨2, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 3 rfl | ⟨1, _⟩ => absurd rfl (hs 2)
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => Int.le.intro 3 rfl
    | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => absurd rfl (hs 0)
    | ⟨8, _⟩ => Int.le.intro 3 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨3, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 2 rfl | ⟨1, _⟩ => Int.le.intro 0 rfl
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => Int.le.intro 1 rfl
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => absurd rfl (hs 2) | ⟨7, _⟩ => absurd rfl (hs 0)
    | ⟨8, _⟩ => Int.le.intro 1 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨4, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 2) | ⟨1, _⟩ => Int.le.intro 2 rfl
    | ⟨2, _⟩ => Int.le.intro 3 rfl | ⟨3, _⟩ => Int.le.intro 0 rfl
    | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => absurd rfl (hs 1)
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => Int.le.intro 2 rfl
    | ⟨8, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨5, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 1 rfl
    | ⟨2, _⟩ => Int.le.intro 1 rfl | ⟨3, _⟩ => Int.le.intro 0 rfl
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => absurd rfl (hs 1)
    | ⟨6, _⟩ => absurd rfl (hs 2) | ⟨7, _⟩ => Int.le.intro 0 rfl
    | ⟨8, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨6, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 1) | ⟨1, _⟩ => Int.le.intro 3 rfl
    | ⟨2, _⟩ => Int.le.intro 3 rfl | ⟨3, _⟩ => absurd rfl (hs 2)
    | ⟨4, _⟩ => Int.le.intro 0 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => Int.le.intro 0 rfl | ⟨7, _⟩ => Int.le.intro 3 rfl
    | ⟨8, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨7, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 0 rfl | ⟨1, _⟩ => Int.le.intro 2 rfl
    | ⟨2, _⟩ => Int.le.intro 1 rfl | ⟨3, _⟩ => absurd rfl (hs 2)
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 0 rfl
    | ⟨6, _⟩ => absurd rfl (hs 1) | ⟨7, _⟩ => Int.le.intro 1 rfl
    | ⟨8, _⟩ => absurd rfl (hs 0)
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨8, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 2 rfl | ⟨1, _⟩ => Int.le.intro 2 rfl
    | ⟨2, _⟩ => absurd rfl (hs 0) | ⟨3, _⟩ => absurd rfl (hs 2)
    | ⟨4, _⟩ => Int.le.intro 1 rfl | ⟨5, _⟩ => Int.le.intro 2 rfl
    | ⟨6, _⟩ => absurd rfl (hs 1) | ⟨7, _⟩ => Int.le.intro 1 rfl
    | ⟨8, _⟩ => Int.le.intro 1 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨9, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 1) | ⟨1, _⟩ => Int.le.intro 2 rfl
    | ⟨2, _⟩ => Int.le.intro 4 rfl | ⟨3, _⟩ => Int.le.intro 1 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 3 rfl
    | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨10, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 2 rfl | ⟨1, _⟩ => absurd rfl (hs 1)
    | ⟨2, _⟩ => Int.le.intro 1 rfl | ⟨3, _⟩ => Int.le.intro 4 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => absurd rfl (hs 0)
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl
    | ⟨8, _⟩ => Int.le.intro 3 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨11, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 4 rfl | ⟨1, _⟩ => absurd rfl (hs 0)
    | ⟨2, _⟩ => absurd rfl (hs 1) | ⟨3, _⟩ => Int.le.intro 4 rfl
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 0 rfl
    | ⟨8, _⟩ => Int.le.intro 5 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨12, _⟩ => match s with
    | ⟨0, _⟩ => Int.le.intro 4 rfl | ⟨1, _⟩ => Int.le.intro 4 rfl
    | ⟨2, _⟩ => absurd rfl (hs 0) | ⟨3, _⟩ => absurd rfl (hs 1)
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 6 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 5 rfl
    | ⟨8, _⟩ => Int.le.intro 5 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨13, _⟩ => match s with
    | ⟨0, _⟩ => absurd rfl (hs 0) | ⟨1, _⟩ => Int.le.intro 4 rfl
    | ⟨2, _⟩ => Int.le.intro 4 rfl | ⟨3, _⟩ => absurd rfl (hs 1)
    | ⟨4, _⟩ => absurd rfl (hs 2) | ⟨5, _⟩ => Int.le.intro 1 rfl
    | ⟨6, _⟩ => Int.le.intro 1 rfl | ⟨7, _⟩ => Int.le.intro 5 rfl
    | ⟨8, _⟩ => Int.le.intro 0 rfl
    | ⟨_ + 9, h⟩ => absurd h (by omega)
  | ⟨_ + 14, h⟩ => absurd h (by omega)

lemma zEdge_spec (α : Fin 14) (k : Fin 3) :
    zPts (zEdgeIdx α k) = zPts (zVertIdx α) + zDual α k :=
  match α, k with
  | ⟨0, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨0, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨0, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨1, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨2, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨3, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨4, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨5, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨6, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨7, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨8, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨8, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨8, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨9, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨9, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨9, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨10, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨10, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨10, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨11, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨11, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨11, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨12, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨12, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨12, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨13, _⟩, 0 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨13, _⟩, 1 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨13, _⟩, 2 => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  | ⟨_ + 14, h⟩, _ => absurd h (by omega)

lemma zMid_spec (i : Fin 57) : MidSpec zPts zVertIdx (zMid i) i :=
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨7, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨10, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨11, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨12, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨13, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨16, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨17, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨18, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨19, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨20, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨21, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨22, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨23, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨24, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨25, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨30, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨31, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨32, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨33, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨34, _⟩ => rfl
  | ⟨35, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨36, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨37, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨38, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨39, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨40, _⟩ => rfl
  | ⟨41, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨42, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨43, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨44, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨45, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨46, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨47, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨48, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨49, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨50, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨51, _⟩ => rfl
  | ⟨52, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨53, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨54, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨55, _⟩ => ⟨(fun h => by cases h),
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl⟩
  | ⟨56, _⟩ => rfl
  | ⟨_ + 57, h⟩ => absurd h (by omega)

def zToric : SmoothToric3 56 9 14 where
  hN := by omega
  hc := by omega
  pts := zPts
  ray := zRay
  bound := zBound
  cone := zCone
  dual := zDual
  vertIdx := zVertIdx
  edgeIdx := zEdgeIdx
  mid := zMid
  score := ![100, 10, 1]
  pts_in := zPts_in
  score_inj := zScore_inj
  dual_spec := zDual_spec
  vert_on := zVert_on
  vert_strict := zVert_strict
  edge_spec := zEdge_spec
  mid_spec := zMid_spec

def yToric : SmoothToric3 22 6 8 := xToric.swap

/-! ### Section 5: Pseudo-Isomorphism `f : X ⇢ Y`, Resolutions `p, q`, and Discrepancy `1 ≠ 2` -/

def wSet : Set (Fin 8) := {α : Fin 8 | 3 ≤ α.1}

def wSwap : Fin 8 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 5
  | ⟨_ + 8, h⟩ => absurd h (by omega)

lemma wSwap_mem {α : Fin 8} (hα : α ∈ wSet) : wSwap α ∈ wSet := by
  fin_cases α <;> simp [wSet, wSwap] at hα ⊢

lemma refines_X_Y : RefinesOn xToric yToric wSet wSwap := by
  intro α hα k l
  fin_cases α
  · simp [wSet] at hα
  · simp [wSet] at hα
  · simp [wSet] at hα
  · fin_cases k <;> fin_cases l <;>
      simp [xToric, yToric, SmoothToric3.swap, wSwap, xDual, xRay, xCone, swap01, dot3]
  · fin_cases k <;> fin_cases l <;>
      simp [xToric, yToric, SmoothToric3.swap, wSwap, xDual, xRay, xCone, swap01, dot3]
  · fin_cases k <;> fin_cases l <;>
      simp [xToric, yToric, SmoothToric3.swap, wSwap, xDual, xRay, xCone, swap01, dot3]
  · fin_cases k <;> fin_cases l <;>
      simp [xToric, yToric, SmoothToric3.swap, wSwap, xDual, xRay, xCone, swap01, dot3]
  · fin_cases k <;> fin_cases l <;>
      simp [xToric, yToric, SmoothToric3.swap, wSwap, xDual, xRay, xCone, swap01, dot3]

lemma refines_Y_X : RefinesOn yToric xToric wSet wSwap := by
  intro α hα k l
  have h : 0 ≤ dot3 (swap01 (xDual (wSwap α) k)) (xRay (xCone α l)) := refines_X_Y α hα k l
  change 0 ≤ dot3 (xDual (wSwap α) k) (swap01 (xRay (xCone α l)))
  rw [← dot3_swap01, swap01_swap01]; exact h

def perm120 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := fun k => by fin_cases k <;> rfl
  right_inv := fun k => by fin_cases k <;> rfl

def perm021 : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := fun k => by fin_cases k <;> rfl
  right_inv := fun k => by fin_cases k <;> rfl

lemma isProjCurve_T_02 (T : SmoothToric3 22 6 8)
    (hcone : T.cone = xCone)
    (hinv : dot3 (T.dual 0 0) (T.ray 3) = -1) :
    IsProjCurve (T.curve 0 2) := by
  refine T.isProjCurve_curve 0 2 perm120 (Equiv.refl (Fin 3))
    (by simp [hcone, perm120, xCone]) (by simp [hcone, perm120, xCone])
    (by simp [hcone, xCone]) (by simp [hcone, xCone]) ?_
    (by simpa [hcone, perm120, xCone] using hinv)
  intro α ⟨k, hk⟩ ⟨l, hl⟩
  rw [hcone] at hk hl
  fin_cases α <;> fin_cases k <;> fin_cases l <;> simp [xCone] at hk hl ⊢

lemma isProjCurve_T_52 (T : SmoothToric3 22 6 8)
    (hcone : T.cone = xCone)
    (hinv : dot3 (T.dual 0 1) (T.ray 1) = -1) :
    IsProjCurve (T.curve 5 2) := by
  refine T.isProjCurve_curve 0 1 perm021 (Equiv.refl (Fin 3))
    (by simp [hcone, perm021, xCone]) (by simp [hcone, perm021, xCone])
    (by simp [hcone, xCone]) (by simp [hcone, xCone]) ?_
    (by simpa [hcone, perm021, xCone] using hinv)
  intro α ⟨k, hk⟩ ⟨l, hl⟩
  rw [hcone] at hk hl
  fin_cases α <;> fin_cases k <;> fin_cases l <;> simp [xCone] at hk hl ⊢

lemma compl_openUnion_eq_curves (T : SmoothToric3 22 6 8)
    (hcone : T.cone = xCone) (hvert : T.vertIdx = xVertIdx)
    (hexp : ∀ (α β : Fin 8) (k : Fin 3),
      T.expNat α (T.vertIdx β) k = xToric.expNat α (xToric.vertIdx β) k) :
    T.variety \ openUnion T wSet = T.curve 0 2 ∪ T.curve 5 2 := by
  let S : Set (MvPolynomial (Fin 23) ℂ) := {f | ∃ β ∈ wSet, f = X (T.vertIdx β)}
  have hS : ∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k := by
    rintro _ ⟨β, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ (T.vertIdx β)⟩
  have hmemU : ∀ x ∈ T.variety, x ∉ openUnion T wSet ↔ x ∈ homogZeroLocus S := by
    intro x hxV
    refine ⟨fun hn => ?_, fun hZ ⟨_, β, t, hβ, hxt⟩ => ?_⟩
    · induction x using Projectivization.ind with | h v hv =>
      rw [mem_homogZeroLocus_mk hS hv]
      rintro _ ⟨β, hβ, rfl⟩
      rw [eval_X]; by_contra hvβ
      have heq := eq_chartToProj_of_ne_zero hv hvβ
      set z : Fin 22 → ℂ := fun r => v ((T.vertIdx β).succAbove r) / v (T.vertIdx β)
      have hz : chartToProj (T.vertIdx β) z ∈ T.variety := heq ▸ hxV
      exact hn ⟨hxV, β, fun k => z (T.edgePos β k), hβ,
        by rw [heq, SmoothToric3.chartPhi, T.chartAff_coord β hz]⟩
    · subst hxt
      have h := (mem_homogZeroLocus_mk hS _).mp hZ (X (T.vertIdx β)) ⟨β, hβ, rfl⟩
      simp only [eval_X, chartVec, Fin.insertNth_apply_same] at h
      exact one_ne_zero h
  have _ := hvert
  have hchar : ∀ (α : Fin 8) (t : Fin 3 → ℂ),
      T.chartPhi α t ∈ homogZeroLocus S ↔
        ∀ β : Fin 8, 3 ≤ β.1 →
          ∏ k : Fin 3, t k ^ xToric.expNat α (xToric.vertIdx β) k = 0 := by
    intro α t
    rw [SmoothToric3.chartPhi, chartToProj, mem_homogZeroLocus_mk hS]
    refine ⟨fun h β hβ => ?_, fun h f hf => ?_⟩
    · have h1 := h (X (T.vertIdx β)) ⟨β, show β ∈ wSet from hβ, rfl⟩
      rw [eval_X, T.chartVec_chartAff α] at h1
      simpa only [hexp α β] using h1
    · rcases hf with ⟨β, hβ, rfl⟩
      rw [eval_X, T.chartVec_chartAff α]; simp_rw [hexp α β]; exact h β hβ
  have hmemC : ∀ (α : Fin 8) (t : Fin 3 → ℂ) (s : Fin 6),
      T.chartPhi α t ∈ T.divisor s ↔ ∃ k : Fin 3, xCone α k = s ∧ t k = 0 := by
    intro α t s
    refine ⟨fun hD => ?_, fun ⟨k, hks, htk⟩ => ?_⟩
    · have hexk : ∃ k : Fin 3, s = T.cone α k := by
        by_contra hno; push Not at hno
        exact T.chart_not_mem_divisor α s hno _ hD
      obtain ⟨k, rfl⟩ := hexk
      exact ⟨k, by rw [hcone], (T.chartPhi_mem_divisor_iff α k t).mp hD⟩
    · rw [← hks, ← hcone, T.chartPhi_mem_divisor_iff α k t]; exact htk
  ext x
  refine ⟨fun ⟨hxV, hnU⟩ => ?_, fun hxC => ?_⟩
  · have hxZ : x ∈ homogZeroLocus S := (hmemU x hxV).mp hnU
    obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hxV
    have hall := (hchar α t).mp hxZ
    have h_ev : ∀ (a b : Fin 8) (e₀ e₁ e₂ : ℕ),
        xToric.expNat a (xToric.vertIdx b) 0 = e₀ →
        xToric.expNat a (xToric.vertIdx b) 1 = e₁ →
        xToric.expNat a (xToric.vertIdx b) 2 = e₂ →
        ∏ k : Fin 3, t k ^ xToric.expNat a (xToric.vertIdx b) k =
          t 0 ^ e₀ * t 1 ^ e₁ * t 2 ^ e₂ := by
      intro a b e₀ e₁ e₂ h0 h1 h2; rw [Fin.prod_univ_three, h0, h1, h2]
    fin_cases α
    · -- cone 0 = (5, 0, 2): β = 3 gives t 2 ^ 2 = 0; β = 5 gives t 0 * t 1 ^ 2 = 0
      have h3 : ∏ k : Fin 3, t k ^ xToric.expNat 0 (xToric.vertIdx 3) k = 0 := hall 3 (by simp)
      rw [h_ev 0 3 0 0 2 rfl rfl rfl, pow_zero, one_mul, pow_zero, one_mul] at h3
      have ht2 : t 2 = 0 := eq_zero_of_pow_eq_zero h3
      have h5 : ∏ k : Fin 3, t k ^ xToric.expNat 0 (xToric.vertIdx 5) k = 0 := hall 5 (by simp)
      rw [h_ev 0 5 1 2 0 rfl rfl rfl, pow_one, pow_zero, mul_one] at h5
      rcases mul_eq_zero.mp h5 with ht0 | ht1sq
      · exact Or.inr ⟨(hmemC 0 t 5).mpr ⟨0, rfl, ht0⟩, (hmemC 0 t 2).mpr ⟨2, rfl, ht2⟩⟩
      · exact Or.inl ⟨(hmemC 0 t 0).mpr ⟨1, rfl, eq_zero_of_pow_eq_zero ht1sq⟩,
          (hmemC 0 t 2).mpr ⟨2, rfl, ht2⟩⟩
    · -- cone 1 = (5, 2, 1): β = 4 gives t 1 = 0; β = 5 gives t 0 = 0
      have h4 : ∏ k : Fin 3, t k ^ xToric.expNat 1 (xToric.vertIdx 4) k = 0 := hall 4 (by simp)
      rw [h_ev 1 4 0 1 0 rfl rfl rfl] at h4
      have ht1 : t 1 = 0 := by simpa using h4
      have h5 : ∏ k : Fin 3, t k ^ xToric.expNat 1 (xToric.vertIdx 5) k = 0 := hall 5 (by simp)
      rw [h_ev 1 5 1 0 0 rfl rfl rfl] at h5
      have ht0 : t 0 = 0 := by simpa using h5
      exact Or.inr ⟨(hmemC 1 t 5).mpr ⟨0, rfl, ht0⟩, (hmemC 1 t 2).mpr ⟨1, rfl, ht1⟩⟩
    · -- cone 2 = (0, 2, 3): β = 6 gives t 0 ^ 2 = 0; β = 7 gives t 1 ^ 2 = 0
      have h6 : ∏ k : Fin 3, t k ^ xToric.expNat 2 (xToric.vertIdx 6) k = 0 := hall 6 (by simp)
      rw [h_ev 2 6 2 0 0 rfl rfl rfl] at h6
      have ht0 : t 0 = 0 := by simpa using h6
      have h7 : ∏ k : Fin 3, t k ^ xToric.expNat 2 (xToric.vertIdx 7) k = 0 := hall 7 (by simp)
      rw [h_ev 2 7 0 2 0 rfl rfl rfl] at h7
      have ht1 : t 1 = 0 := by simpa using h7
      exact Or.inl ⟨(hmemC 2 t 0).mpr ⟨0, rfl, ht0⟩, (hmemC 2 t 2).mpr ⟨1, rfl, ht1⟩⟩
    · exact absurd (hall 3 (by simp)) (by simp [xToric.expNat_vert 3])
    · exact absurd (hall 4 (by simp)) (by simp [xToric.expNat_vert 4])
    · exact absurd (hall 5 (by simp)) (by simp [xToric.expNat_vert 5])
    · exact absurd (hall 6 (by simp)) (by simp [xToric.expNat_vert 6])
    · exact absurd (hall 7 (by simp)) (by simp [xToric.expNat_vert 7])
  · have hxV : x ∈ T.variety := hxC.elim (fun h => h.1.1) (fun h => h.1.1)
    refine ⟨hxV, (hmemU x hxV).mpr ?_⟩
    obtain ⟨α, t, rfl⟩ := T.exists_chart_of_mem hxV
    rw [hchar α t]
    have hpos_zero : ∀ (β : Fin 8) (k : Fin 3),
        t k = 0 → xToric.expNat α (xToric.vertIdx β) k ≠ 0 →
        ∏ l : Fin 3, t l ^ xToric.expNat α (xToric.vertIdx β) l = 0 := fun β k htk hpos =>
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [htk, zero_pow hpos])
    rcases hxC with ⟨h0, h2⟩ | ⟨h5, h2⟩
    · obtain ⟨k₀, hk₀, htk₀⟩ := (hmemC α t 0).mp h0
      obtain ⟨k₂, hk₂, htk₂⟩ := (hmemC α t 2).mp h2
      intro β hβ
      fin_cases α <;> fin_cases k₀ <;> fin_cases k₂ <;> simp [xCone] at hk₀ hk₂
      · fin_cases β <;> simp at hβ
        exacts [hpos_zero 3 2 htk₂ (by rintro ⟨⟩), hpos_zero 4 2 htk₂ (by rintro ⟨⟩),
          hpos_zero 5 1 htk₀ (by rintro ⟨⟩), hpos_zero 6 1 htk₀ (by rintro ⟨⟩),
          hpos_zero 7 2 htk₂ (by rintro ⟨⟩)]
      · fin_cases β <;> simp at hβ
        exacts [hpos_zero 3 1 htk₂ (by rintro ⟨⟩), hpos_zero 4 1 htk₂ (by rintro ⟨⟩),
          hpos_zero 5 0 htk₀ (by rintro ⟨⟩), hpos_zero 6 0 htk₀ (by rintro ⟨⟩),
          hpos_zero 7 1 htk₂ (by rintro ⟨⟩)]
    · obtain ⟨k₅, hk₅, htk₅⟩ := (hmemC α t 5).mp h5
      obtain ⟨k₂, hk₂, htk₂⟩ := (hmemC α t 2).mp h2
      intro β hβ
      fin_cases α <;> fin_cases k₅ <;> fin_cases k₂ <;> simp [xCone] at hk₅ hk₂
      · fin_cases β <;> simp at hβ
        exacts [hpos_zero 3 2 htk₂ (by rintro ⟨⟩), hpos_zero 4 2 htk₂ (by rintro ⟨⟩),
          hpos_zero 5 0 htk₅ (by rintro ⟨⟩), hpos_zero 6 0 htk₅ (by rintro ⟨⟩),
          hpos_zero 7 2 htk₂ (by rintro ⟨⟩)]
      · fin_cases β <;> simp at hβ
        exacts [hpos_zero 3 1 htk₂ (by rintro ⟨⟩), hpos_zero 4 1 htk₂ (by rintro ⟨⟩),
          hpos_zero 5 0 htk₅ (by rintro ⟨⟩), hpos_zero 6 0 htk₅ (by rintro ⟨⟩),
          hpos_zero 7 1 htk₂ (by rintro ⟨⟩)]

lemma isUnionOfCurves_compl (T : SmoothToric3 22 6 8)
    (hcone : T.cone = xCone) (hvert : T.vertIdx = xVertIdx)
    (hexp : ∀ (α β : Fin 8) (k : Fin 3),
      T.expNat α (T.vertIdx β) k = xToric.expNat α (xToric.vertIdx β) k)
    (hi02 : dot3 (T.dual 0 0) (T.ray 3) = -1)
    (hi52 : dot3 (T.dual 0 1) (T.ray 1) = -1) :
    IsUnionOfCurves (T.variety \ openUnion T wSet) := by
  refine ⟨2, ![T.curve 0 2, T.curve 5 2], ?_, fun a => ?_⟩
  · rw [compl_openUnion_eq_curves T hcone hvert hexp]
    ext x; simp [Fin.exists_fin_two]
  · fin_cases a
    exacts [isProjCurve_T_02 T hcone hi02, isProjCurve_T_52 T hcone hi52]

def mapF : ProjSpace 22 → ProjSpace 22 := toricMap xToric yToric wSet wSwap
def mapG : ProjSpace 22 → ProjSpace 22 := toricMap yToric xToric wSet wSwap

lemma isPseudoIsomorphism_XY :
    IsPseudoIsomorphism xToric.variety yToric.variety
      (openUnion xToric wSet) (openUnion yToric wSet) mapF mapG := by
  have hneX : (openUnion xToric wSet).Nonempty :=
    ⟨xToric.chartPhi 3 0, xToric.chartPhi_mem 3 0, 3, 0, by simp [wSet], rfl⟩
  have hneY : (openUnion yToric wSet).Nonempty :=
    ⟨yToric.chartPhi 3 0, yToric.chartPhi_mem 3 0, 3, 0, by simp [wSet], rfl⟩
  have hexpY : ∀ (α β : Fin 8) (k : Fin 3),
      yToric.expNat α (yToric.vertIdx β) k = xToric.expNat α (xToric.vertIdx β) k := by
    intro α β k
    simp only [SmoothToric3.expNat, yToric, SmoothToric3.swap, dot3_sub_left, dot3_swap01]
  refine ⟨isZariskiOpenIn_openUnion xToric wSet, hneX,
    isZariskiOpenIn_openUnion yToric wSet, hneY,
    isUnionOfCurves_compl xToric rfl rfl (fun _ _ _ => rfl) rfl rfl,
    isUnionOfCurves_compl yToric rfl rfl hexpY rfl rfl,
    isRegularMorphism_toricMap xToric yToric refines_X_Y (fun _ => wSwap_mem),
    isRegularMorphism_toricMap yToric xToric refines_Y_X (fun _ => wSwap_mem),
    fun x hx => toricMap_left_inv xToric yToric refines_X_Y refines_Y_X (fun _ => wSwap_mem) hx,
    fun y hy => toricMap_left_inv yToric xToric refines_Y_X refines_X_Y (fun _ => wSwap_mem) hy⟩

def refZX : Fin 14 → Fin 8 := ![0, 1, 1, 0, 0, 0, 2, 2, 2, 3, 4, 5, 6, 7]
def refZY : Fin 14 → Fin 8 := ![0, 0, 2, 2, 1, 0, 1, 0, 2, 4, 3, 7, 6, 5]

lemma refines_Z_X : RefinesOn zToric xToric Set.univ refZX :=
  fun α _ k l => by
    fin_cases α <;> fin_cases k <;> fin_cases l <;>
      simp [zToric, xToric, refZX, xDual, zRay, zCone, dot3]

lemma refines_Z_Y : RefinesOn zToric yToric Set.univ refZY :=
  fun α _ k l => by
    fin_cases α <;> fin_cases k <;> fin_cases l <;>
      simp [zToric, xToric, yToric, SmoothToric3.swap, refZY, xDual, zRay, zCone, swap01, dot3]

def mapP : ProjSpace 56 → ProjSpace 22 := toricMap zToric xToric Set.univ refZX
def mapQ : ProjSpace 56 → ProjSpace 22 := toricMap zToric yToric Set.univ refZY

lemma isBirationalMorphism_P : IsBirationalMorphism zToric.variety xToric.variety mapP :=
  isBirationalMorphism_toricMap zToric xToric refines_Z_X 9
    (fun k => by fin_cases k <;> rfl)

lemma isBirationalMorphism_Q : IsBirationalMorphism zToric.variety yToric.variety mapQ :=
  isBirationalMorphism_toricMap zToric yToric refines_Z_Y 9
    (fun k => funext fun l => by fin_cases k <;> fin_cases l <;> rfl)

lemma mapQ_eq_mapF_mapP :
    ∀ z ∈ zToric.variety, mapP z ∈ openUnion xToric wSet → mapQ z = mapF (mapP z) := by
  intro z hz hpU
  obtain ⟨α, t, rfl⟩ := zToric.exists_chart_of_mem hz
  rcases hpU with ⟨_, β, s, hβ, hβeq⟩
  have hp_eq : mapP (zToric.chartPhi α t) =
      xToric.chartPhi (refZX α) (refTransition zToric xToric refZX α t) :=
    toricMap_chartPhi zToric xToric refines_Z_X trivial t
  rw [hp_eq] at hβeq
  rw [hp_eq, ← hβeq, show mapF (xToric.chartPhi β s) = _ from
      toricMap_chartPhi xToric yToric refines_X_Y hβ s,
    show mapQ (zToric.chartPhi α t) = _ from
      toricMap_chartPhi zToric yToric refines_Z_Y trivial t]
  -- On units, both sides equal torusPt yToric.pts (zToric.cochar α (u n))!
  let vX : (Fin 3 → ℂ) → Fin 23 → ℂ := fun w =>
    chartVec (xToric.vertIdx (refZX α))
      (xToric.chartAff (refZX α) (refTransition zToric xToric refZX α w))
  obtain ⟨c₀, hc₀⟩ := (mk_eq_mk_iff_unit _ _).mp hβeq.symm
  have hvX_ne : vX t (xToric.vertIdx β) ≠ 0 := by
    intro h0
    have h := congr_fun hc₀ (xToric.vertIdx β)
    simp only [chartVec, Fin.insertNth_apply_same, Pi.smul_apply, Units.smul_def,
      smul_eq_mul, vX] at h0 h
    rw [h0, mul_zero] at h; exact one_ne_zero h
  have hs_eq : ∀ k : Fin 3, s k = vX t (xToric.edgeIdx β k) / vX t (xToric.vertIdx β) := by
    intro k
    have he := congr_fun hc₀ (xToric.edgeIdx β k)
    have hv := congr_fun hc₀ (xToric.vertIdx β)
    have hce : chartVec (xToric.vertIdx β) (xToric.chartAff β s) (xToric.edgeIdx β k) = s k := by
      rw [← xToric.succAbove_edgePos β k, chartVec, Fin.insertNth_apply_succAbove,
        xToric.chartAff_edgePos β]
    have hcv : chartVec (xToric.vertIdx β) (xToric.chartAff β s) (xToric.vertIdx β) = 1 :=
      Fin.insertNth_apply_same (α := fun _ => ℂ) (xToric.vertIdx β) 1 _
    change _ = (c₀ : ℂ) * vX t (xToric.edgeIdx β k) at he
    change _ = (c₀ : ℂ) * vX t (xToric.vertIdx β) at hv
    rw [hce] at he; rw [hcv] at hv; rw [he, eq_div_iff hvX_ne]
    linear_combination -vX t (xToric.edgeIdx β k) * hv
  obtain ⟨u, hu⟩ := exists_units_tendsto t
  let sn : ℕ → Fin 3 → ℂˣ := fun n => xToric.invCochar β (zToric.cochar α (u n))
  have hcZX : Continuous (refTransition zToric xToric refZX α) :=
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  have hcZY : Continuous (refTransition zToric yToric refZY α) :=
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  have hcXY : Continuous (refTransition xToric yToric wSwap β) :=
    continuous_pi fun _ => continuous_finsetProd _ fun l _ => (continuous_apply l).pow _
  have hsn_eq : ∀ (n : ℕ) (k : Fin 3),
      (sn n k : ℂ) = vX (fun l => (u n l : ℂ)) (xToric.edgeIdx β k) /
        vX (fun l => (u n l : ℂ)) (xToric.vertIdx β) := by
    intro n k
    have hmk : xToric.chartPhi (refZX α)
        (refTransition zToric xToric refZX α (fun l => (u n l : ℂ))) =
        xToric.chartPhi β (fun j => (sn n j : ℂ)) := by
      rw [refChart_units_eq zToric xToric refines_Z_X trivial (u n),
        xToric.torusPt_eq_chartPhi β]
    obtain ⟨cn, hcn⟩ := (mk_eq_mk_iff_unit _ _).mp hmk
    have he := congr_fun hcn (xToric.edgeIdx β k)
    have hv := congr_fun hcn (xToric.vertIdx β)
    have hce : chartVec (xToric.vertIdx β)
        (xToric.chartAff β (fun j => (sn n j : ℂ))) (xToric.edgeIdx β k) = (sn n k : ℂ) := by
      rw [← xToric.succAbove_edgePos β k, chartVec, Fin.insertNth_apply_succAbove,
        xToric.chartAff_edgePos β]
    have hcv : chartVec (xToric.vertIdx β)
        (xToric.chartAff β (fun j => (sn n j : ℂ))) (xToric.vertIdx β) = 1 :=
      Fin.insertNth_apply_same (α := fun _ => ℂ) (xToric.vertIdx β) 1 _
    change _ = (cn : ℂ) * vX (fun l => (u n l : ℂ)) (xToric.edgeIdx β k) at he
    change _ = (cn : ℂ) * vX (fun l => (u n l : ℂ)) (xToric.vertIdx β) at hv
    rw [hce] at he; rw [hcv] at hv
    have hvn : vX (fun l => (u n l : ℂ)) (xToric.vertIdx β) ≠ 0 :=
      fun h0 => one_ne_zero (by rw [h0, mul_zero] at hv; exact hv)
    rw [he, eq_div_iff hvn]
    linear_combination -vX (fun l => (u n l : ℂ)) (xToric.edgeIdx β k) * hv
  have hsn : Tendsto (fun n => fun k => (sn n k : ℂ)) atTop (nhds s) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    simp_rw [hsn_eq _ k, hs_eq k]
    have ht1 := xToric.tendsto_chartVec_chartAff (refZX α) ((hcZX.tendsto t).comp hu)
    exact (ht1 (xToric.edgeIdx β k)).div (ht1 (xToric.vertIdx β)) hvX_ne
  refine SmoothToric3.chartPhi_eq_of_tendsto yToric (refZY α) (wSwap β)
    ((hcZY.tendsto t).comp hu) ((hcXY.tendsto s).comp hsn) (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  rw [refChart_units_eq zToric yToric refines_Z_Y trivial (u n),
    refChart_units_eq xToric yToric refines_X_Y hβ (sn n),
    xToric.cochar_invCochar β]

def divE : Set (ProjSpace 56) := zToric.divisor 7

lemma isPrimeDivisor_E : IsPrimeDivisor zToric.variety divE :=
  zToric.isPrimeDivisor 7 0 rfl

def phiP (y : Fin 3 → ℂ) : Fin 3 → ℂ := ![y 0 * y 1, y 2, y 0 * y 2]
def phiQ (y : Fin 3 → ℂ) : Fin 3 → ℂ := ![y 1, y 0 ^ 2 * y 2, y 0 * y 2]

lemma refTransition_P_0 (y : Fin 3 → ℂ) :
    refTransition zToric xToric refZX 0 y = phiP y := by
  ext k
  have hm : ∀ (a b : Fin 3) (e : ℕ), refMat zToric xToric refZX 0 a b = e →
      y b ^ refMat zToric xToric refZX 0 a b = y b ^ e := fun _ _ _ h => by rw [h]
  fin_cases k
  · change ∏ l : Fin 3, y l ^ refMat zToric xToric refZX 0 0 l = y 0 * y 1
    rw [Fin.prod_univ_three, hm 0 0 1 rfl, hm 0 1 1 rfl, hm 0 2 0 rfl]; ring
  · change ∏ l : Fin 3, y l ^ refMat zToric xToric refZX 0 1 l = y 2
    rw [Fin.prod_univ_three, hm 1 0 0 rfl, hm 1 1 0 rfl, hm 1 2 1 rfl]; ring
  · change ∏ l : Fin 3, y l ^ refMat zToric xToric refZX 0 2 l = y 0 * y 2
    rw [Fin.prod_univ_three, hm 2 0 1 rfl, hm 2 1 0 rfl, hm 2 2 1 rfl]; ring

lemma refTransition_Q_0 (y : Fin 3 → ℂ) :
    refTransition zToric yToric refZY 0 y = phiQ y := by
  ext k
  have hm : ∀ (a b : Fin 3) (e : ℕ), refMat zToric yToric refZY 0 a b = e →
      y b ^ refMat zToric yToric refZY 0 a b = y b ^ e := fun _ _ _ h => by rw [h]
  fin_cases k
  · change ∏ l : Fin 3, y l ^ refMat zToric yToric refZY 0 0 l = y 1
    rw [Fin.prod_univ_three, hm 0 0 0 rfl, hm 0 1 1 rfl, hm 0 2 0 rfl]; ring
  · change ∏ l : Fin 3, y l ^ refMat zToric yToric refZY 0 1 l = y 0 ^ 2 * y 2
    rw [Fin.prod_univ_three, hm 1 0 2 rfl, hm 1 1 0 rfl, hm 1 2 1 rfl]; ring
  · change ∏ l : Fin 3, y l ^ refMat zToric yToric refZY 0 2 l = y 0 * y 2
    rw [Fin.prod_univ_three, hm 2 0 1 rfl, hm 2 1 0 rfl, hm 2 2 1 rfl]; ring

lemma hasFDerivAt_phiP (y : Fin 3 → ℂ) :
    ∃ L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ),
      HasFDerivAt phiP L y ∧ LinearMap.det L.toLinearMap = (y 0) ^ 1 * y 2 := by
  let p : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
  have hp : ∀ k : Fin 3, HasFDerivAt (fun w : Fin 3 → ℂ => w k) (p k) y :=
    fun k => (p k).hasFDerivAt
  have h0 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0 * w 1) (y 0 • p 1 + y 1 • p 0) y :=
    (hp 0).mul (hp 1)
  have h1 : HasFDerivAt (fun w : Fin 3 → ℂ => w 2) (p 2) y := hp 2
  have h2 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0 * w 2) (y 0 • p 2 + y 2 • p 0) y :=
    (hp 0).mul (hp 2)
  let row : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := ![y 0 • p 1 + y 1 • p 0, p 2, y 0 • p 2 + y 2 • p 0]
  refine ⟨ContinuousLinearMap.pi row, hasFDerivAt_pi.mpr fun k => ?_, ?_⟩
  · fin_cases k
    exacts [h0, h1, h2]
  · let M : Matrix (Fin 3) (Fin 3) ℂ := ![![y 1, y 0, 0], ![0, 0, 1], ![y 2, 0, y 0]]
    have hL : (ContinuousLinearMap.pi row).toLinearMap = Matrix.toLin' M := by
      refine LinearMap.ext fun v => funext fun i => ?_
      change row i v = ∑ j : Fin 3, M i j * v j
      fin_cases i <;> (simp [row, p, M, Fin.sum_univ_three]; try ring)
    rw [hL, LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [M, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

lemma hasFDerivAt_phiQ (y : Fin 3 → ℂ) :
    ∃ L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ),
      HasFDerivAt phiQ L y ∧ LinearMap.det L.toLinearMap = (y 0) ^ 2 * (-y 2) := by
  let p : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
  have hp : ∀ k : Fin 3, HasFDerivAt (fun w : Fin 3 → ℂ => w k) (p k) y :=
    fun k => (p k).hasFDerivAt
  have hsq : HasFDerivAt (fun w : Fin 3 → ℂ => w 0 * w 0) (y 0 • p 0 + y 0 • p 0) y :=
    (hp 0).mul (hp 0)
  have h0 : HasFDerivAt (fun w : Fin 3 → ℂ => w 1) (p 1) y := hp 1
  have h1 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0 ^ 2 * w 2)
      ((y 0 * y 0) • p 2 + y 2 • (y 0 • p 0 + y 0 • p 0)) y := by
    have heq : (fun w : Fin 3 → ℂ => w 0 ^ 2 * w 2) = fun w => (w 0 * w 0) * w 2 := by
      funext w; ring
    rw [heq]; exact hsq.mul (hp 2)
  have h2 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0 * w 2) (y 0 • p 2 + y 2 • p 0) y :=
    (hp 0).mul (hp 2)
  let row : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ :=
    ![p 1, (y 0 * y 0) • p 2 + y 2 • (y 0 • p 0 + y 0 • p 0), y 0 • p 2 + y 2 • p 0]
  refine ⟨ContinuousLinearMap.pi row, hasFDerivAt_pi.mpr fun k => ?_, ?_⟩
  · fin_cases k
    exacts [h0, h1, h2]
  · let M : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![0, 1, 0], ![2 * y 0 * y 2, 0, y 0 * y 0], ![y 2, 0, y 0]]
    have hL : (ContinuousLinearMap.pi row).toLinearMap = Matrix.toLin' M := by
      refine LinearMap.ext fun v => funext fun i => ?_
      change row i v = ∑ j : Fin 3, M i j * v j
      fin_cases i <;> (simp [row, p, M, Fin.sum_univ_three]; try ring)
    rw [hL, LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [M, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

lemma hasDiscrepancy_of_chart0 (T : SmoothToric3 22 6 8)
    (ref : Fin 14 → Fin 8) (hRef : RefinesOn zToric T Set.univ ref) (href0 : ref 0 = 0)
    (Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (h : (Fin 3 → ℂ) → ℂ) (a : ℕ)
    (htrans : ∀ y : Fin 3 → ℂ, refTransition zToric T ref 0 y = Φ y)
    (hcontΦ : Continuous Φ) (hconth : Continuous h) (hh0 : h ![0, 1, 1] ≠ 0)
    (hdet : ∀ y : Fin 3 → ℂ, ∃ L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ),
      HasFDerivAt Φ L y ∧ LinearMap.det L.toLinearMap = (y 0) ^ a * h y) :
    HasDiscrepancy 3 zToric.variety T.variety (toricMap zToric T Set.univ ref) divE a := by
  let y₀ : Fin 3 → ℂ := ![0, 1, 1]
  let z₀ : Fin 56 → ℂ := zToric.chartAff 0 y₀
  let x₀ : ProjSpace 56 := zToric.chartPhi 0 y₀
  let w₀ : Fin 22 → ℂ := T.chartAff 0 (Φ y₀)
  have hy₀ : evalTuple (zToric.coordPoly 0) z₀ = y₀ :=
    zToric.evalTuple_coordPoly_chartAff 0 y₀
  have hpx₀ : toricMap zToric T Set.univ ref x₀ = chartToProj (T.vertIdx 0) w₀ := by
    rw [toricMap_chartPhi zToric T hRef trivial y₀, htrans y₀, href0]; rfl
  refine ⟨x₀, zToric.vertIdx 0, z₀, 1, zToric.coordPoly 0,
    T.vertIdx 0, w₀, 1, T.coordPoly 0, Φ, h, ?_,
    zToric.isLocalCoordSystem_chart 0 z₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change zToric.chartPhi 0 y₀ ∈ zToric.divisor (zToric.cone 0 0)
    rw [zToric.chartPhi_mem_divisor_iff 0 0]; rfl
  · intro z _
    have h7 : zToric.cone 0 0 = 7 := rfl
    simpa [divE, SmoothToric3.coordPoly, h7] using zToric.mem_divisor_chart_of_cone 0 0 z
  · rw [hpx₀]; exact T.isLocalCoordSystem_chart 0 w₀
  · exact Eventually.of_forall fun y => (hdet y).choose_spec.1.differentiableAt
  · exact hconth.continuousAt
  · rw [hy₀]; exact hh0
  · intro W hW
    let wMap : (Fin 56 → ℂ) → (Fin 22 → ℂ) :=
      fun z => T.chartAff 0 (Φ (evalTuple (zToric.coordPoly 0) z))
    have hcw : Continuous wMap :=
      (T.continuous_chartAff 0).comp
        (hcontΦ.comp (continuous_pi fun k => continuous_eval_mvPoly (zToric.coordPoly 0 k)))
    have hw₀ : wMap z₀ = w₀ := by simp [wMap, hy₀, w₀]
    refine Filter.mem_of_superset
      (hcw.continuousAt.preimage_mem_nhds (hw₀.symm ▸ hW)) fun z hzW hzZ => ?_
    refine ⟨wMap z, hzW, by simp, ?_, ?_⟩
    · have hzp : chartToProj (zToric.vertIdx 0) z =
          zToric.chartPhi 0 (evalTuple (zToric.coordPoly 0) z) := by
        rw [zToric.evalTuple_coordPoly 0 z, SmoothToric3.chartPhi, zToric.chartAff_coord 0 hzZ]
      rw [hzp, toricMap_chartPhi zToric T hRef trivial, htrans, href0]; rfl
    · exact T.evalTuple_coordPoly_chartAff 0 _
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨L, hL, hd⟩ := hdet y
    rw [hL.fderiv, hd]

lemma hasDiscrepancy_P : HasDiscrepancy 3 zToric.variety xToric.variety mapP divE 1 :=
  hasDiscrepancy_of_chart0 xToric refZX refines_Z_X rfl phiP (fun y => y 2) 1
    refTransition_P_0
    (continuous_pi fun k => by fin_cases k <;> simp [phiP] <;> fun_prop)
    (continuous_apply 2)
    (by simp)
    hasFDerivAt_phiP

lemma hasDiscrepancy_Q : HasDiscrepancy 3 zToric.variety yToric.variety mapQ divE 2 :=
  hasDiscrepancy_of_chart0 yToric refZY refines_Z_Y rfl phiQ (fun y => -y 2) 2
    refTransition_Q_0
    (continuous_pi fun k => by fin_cases k <;> simp [phiQ] <;> fun_prop)
    (continuous_apply 2).neg
    (by simp)
    hasFDerivAt_phiQ

end Mo159418

theorem OMA.solution : type_of% @OMA.S_mo_159418.main :=
  ⟨22, 22, 56,
    Mo159418.xToric.variety, Mo159418.yToric.variety, Mo159418.zToric.variety,
    Mo159418.openUnion Mo159418.xToric Mo159418.wSet,
    Mo159418.openUnion Mo159418.yToric Mo159418.wSet,
    Mo159418.mapF, Mo159418.mapG, Mo159418.mapP, Mo159418.mapQ,
    Mo159418.divE, 1, 2,
    Mo159418.xToric.isSmoothProjVariety,
    Mo159418.yToric.isSmoothProjVariety,
    Mo159418.zToric.isSmoothProjVariety,
    Mo159418.isPseudoIsomorphism_XY,
    Mo159418.isBirationalMorphism_P,
    Mo159418.isBirationalMorphism_Q,
    Mo159418.mapQ_eq_mapF_mapP,
    Mo159418.isPrimeDivisor_E,
    Mo159418.hasDiscrepancy_P,
    Mo159418.hasDiscrepancy_Q,
    by omega⟩
