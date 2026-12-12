import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of R1.H1.R1.H2.R1.H2.R1.H1: Non-Commutative Semisimple Sinclair–Tullo Theorem (1974)

Credit: @faddat (proof from closed PR #220641, rejected only because it was filed before the
reduction merged; re-filed unchanged by @survexman)

Proves that every left-Noetherian semisimple unital complex Banach algebra `A` is
finite-dimensional over `ℂ`.

## Proof Outline (Self-Contained, Elementary via ACC + Open Mapping + Kaplansky + Jacobson Density)
1. **Sinclair–Tullo Lemma 1 (`isClosed_of_closure_fg`):** Every left ideal of a left-Noetherian
   unital complex Banach algebra is closed (via Open Mapping + entrywise Neumann series under
   `Matrix.linftyOpNormedRing`).
2. **Isolated boundary spectrum (`spectrum_finite_of_noetherian`):** For any `x : A` and any
   `z₀ ∈ frontier (spectrum ℂ x)`, setting `a := z₀ • 1 - x`, ACC on left annihilators
   `K_n := {b | b * a ^ n = 0}` gives `N` with `R_a : A a^N → A a^(N+1)` bijective between closed
   left ideals. By Open Mapping, `‖y‖ ≤ C ‖y * a‖` on `A a^N`. Approximating `z₀` by
   `z₁ ∉ spectrum ℂ x` and summing an explicit Neumann series in `A a^N` shows `R_{z • 1 - x}`
   is bijective on `A a^N` for all `0 < ‖z - z₀‖ < (8 C)⁻¹`; combined with the geometric identity
   mod `A a^N`, `z • 1 - x` is a two-sided unit! Thus every boundary point of `spectrum ℂ x` is
   isolated, forcing `interior (spectrum ℂ x) = ∅` and `(spectrum ℂ x).Finite`.
3. **Every element is algebraic (`exists_nonzero_polynomial_aeval_eq_zero`):** If `q` is
   quasinilpotent (`spectrum ℂ q ⊆ {0}`), ACC + Open Mapping gives `‖y‖ ≤ C ‖y * q‖` on `A q^N`,
   so `‖q^N‖ ≤ C^k ‖q^N‖ ‖q^k‖`; by Gelfand's formula `‖q^k‖^(1/k) → 0`, forcing `q^N = 0`.
   For general `x : A`, `p := ∏ z ∈ spectrum ℂ x, (X - C z)` satisfies `spectrum ℂ (aeval x p) ⊆ {0}`
   (via `IsAlgClosed ℂ` splitting of `p - C w`), hence `(aeval x p)^N = 0`.
4. **Kaplansky's Baire Category Theorem (1954):** `A = ⋃ d, F_d` with `F_d` closed (`deg ≤ d`),
   so by Baire category some `F_{d₀}` contains `ball x₀ r`. Extending dual functionals algebraically
   and computing the leading coefficient of `det(ψ_i((x₀ + t y)^j)) ∈ ℂ[t]` proves EVERY `y : A`
   lies in `F_{d₀}` (uniform degree bound `≤ d₀`).
5. **Jacobson Density + Chinese Remainder Theorem → `Module.Finite ℂ A`:** By Gelfand–Mazur on
   the idealizer quotient `D / M ≅ End_A(A ⧸ M)`, every simple left `A`-module `E = A ⧸ M` has
   `End_A(E) = ℂ`. By Jacobson's Density Theorem and Vandermonde, `finrank ℂ (A ⧸ M) ≤ d₀` and
   `A → End_ℂ(A ⧸ M)` is surjective, so each primitive ideal `P_M = ann_A(A ⧸ M)` is a maximal
   two-sided ideal. By Chinese Remainder + Vandermonde, there are at most `d₀` primitive ideals;
   since `Ring.jacobson A = ⊥`, `A` embeds into a finite product of `End_ℂ(A ⧸ M_i)`, hence
   `Module.Finite ℂ A`.
-/

namespace OMA.P_dales_zelazko_sinclair_tullo

/-- **Sinclair–Tullo Lemma 1 (non-commutative)**: If `I` is a left ideal of a unital complex Banach
algebra `A` such that `I.topologicalClosure` is finitely generated, then `I` is closed. -/
private lemma isClosed_of_closure_fg {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (I : Ideal A) (hfg : (Submodule.topologicalClosure I).FG) :
    IsClosed (I : Set A) := by
  classical
  let K : Ideal A := Submodule.topologicalClosure I
  have hK_closed : IsClosed (K : Set A) := isClosed_closure
  let Ksub : Submodule ℂ A := K.restrictScalars ℂ
  have : CompleteSpace Ksub := hK_closed.completeSpace_coe
  obtain ⟨S, hS⟩ := hfg
  have hS' : Ideal.span (S : Set A) = K := hS
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hKbot : K = ⊥ := by rw [← hS', hSempty, Finset.coe_empty, Ideal.span_empty]
    have hIbot : I = ⊥ := le_bot_iff.mp ((Submodule.le_topologicalClosure I).trans hKbot.le)
    rw [hIbot]
    exact isClosed_singleton
  let n : ℕ := S.card
  have hn : 0 < n := hSne.card_pos
  let a : Fin n → A := fun i => (S.equivFin.symm i : A)
  have haK : ∀ i : Fin n, a i ∈ K := fun i => by
    rw [← hS']; exact Ideal.subset_span (S.equivFin.symm i).2
  let Φlin : (Fin n → A) →ₗ[ℂ] Ksub :=
    { toFun := fun x => ⟨∑ i : Fin n, x i * a i, Submodule.sum_mem K fun i _ => K.mul_mem_left _ (haK i)⟩
      map_add' := fun x y => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext; simp [Finset.smul_sum] }
  have hΦ_cont : Continuous Φlin := by
    apply Continuous.subtype_mk
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  let Φ : (Fin n → A) →L[ℂ] Ksub := ⟨Φlin, hΦ_cont⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hy : (y : A) ∈ Ideal.span (S : Set A) := by rw [hS']; exact y.2
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, _, hfy⟩ := hy
    refine ⟨fun i => f (a i), ?_⟩
    ext
    change ∑ i : Fin n, f (a i) * a i = (y : A)
    rw [← hfy]
    simp only [smul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun s => f s * s)]
    exact Equiv.sum_comp S.equivFin.symm (fun s : S => f (s : A) * (s : A))
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
  let δ : ℝ := (2 * (n : ℝ) * C)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  have happrox : ∀ i : Fin n, ∃ b : A, b ∈ I ∧ ‖a i - b‖ < δ := by
    intro i
    have hi : a i ∈ closure (I : Set A) := haK i
    obtain ⟨b, hbI, hdist⟩ := Metric.mem_closure_iff.mp hi δ hδpos
    exact ⟨b, hbI, by simpa [dist_eq_norm] using hdist⟩
  choose b hbI hbnorm using happrox
  have hrow : ∀ i : Fin n, ∃ r : Fin n → A,
      a i - b i = ∑ j : Fin n, r j * a j ∧ ∀ j : Fin n, ‖r j‖ < (2 * (n : ℝ))⁻¹ := by
    intro i
    have hmem : a i - b i ∈ K := K.sub_mem (haK i) (Submodule.le_topologicalClosure I (hbI i))
    obtain ⟨r, hr, hrnorm⟩ := hC ⟨a i - b i, hmem⟩
    refine ⟨r, (congrArg Subtype.val hr).symm, fun j => ?_⟩
    calc
      ‖r j‖ ≤ ‖r‖ := norm_le_pi_norm r j
      _ ≤ C * ‖a i - b i‖ := hrnorm
      _ < C * δ := mul_lt_mul_of_pos_left (hbnorm i) hCpos
      _ = (2 * (n : ℝ))⁻¹ := by
        dsimp only [δ]
        field_simp [hCpos.ne', (Nat.cast_pos.mpr hn).ne']
  choose X hXeq hXnorm using hrow
  let Xm : Matrix (Fin n) (Fin n) A := Matrix.of X
  have hX_pow_entry : ∀ (k : ℕ) (i j : Fin n),
      ‖(Xm ^ (k + 1)) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    let _ : NormedRing (Matrix (Fin n) (Fin n) A) := Matrix.linftyOpNormedRing
    have hX_norm_le : ‖Xm‖ ≤ (1 / 2 : ℝ) := by
      rw [Matrix.linfty_opNorm_def]
      rw [show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      have hsum : ∑ j : Fin n, ‖X i j‖ ≤ (1 / 2 : ℝ) := by
        calc
          ∑ j : Fin n, ‖X i j‖ ≤ ∑ _j : Fin n, (2 * (n : ℝ))⁻¹ :=
            Finset.sum_le_sum fun j _ => (hXnorm i j).le
          _ = (n : ℝ) * (2 * (n : ℝ))⁻¹ := by simp [n]
          _ = 1 / 2 := by field_simp [(Nat.cast_pos.mpr hn).ne']
      rw [← NNReal.coe_le_coe]
      simpa [Xm, NNReal.coe_sum] using hsum
    intro k i j
    have hrow_sum : ∀ m : ℕ, ‖Xm ^ (m + 1)‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using hX_norm_le
      | succ m ih =>
        calc
          ‖Xm ^ (m + 2)‖ = ‖Xm ^ (m + 1) * Xm‖ := by rw [pow_succ]
          _ ≤ ‖Xm ^ (m + 1)‖ * ‖Xm‖ := norm_mul_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) :=
            mul_le_mul ih hX_norm_le (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 2) := by ring
    have hentry : ‖(Xm ^ (k + 1)) i j‖ ≤ ‖Xm ^ (k + 1)‖ := by
      refine (Finset.single_le_sum (f := fun c => ‖(Xm ^ (k + 1)) i c‖)
        (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
      rw [Matrix.linfty_opNorm_def]
      have hsup : ((∑ c, ‖(Xm ^ (k + 1)) i c‖₊ : NNReal) : ℝ) ≤
          ((Finset.univ.sup fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup
          (f := fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊) (Finset.mem_univ i)
      simpa [NNReal.coe_sum] using hsup
    exact hentry.trans (hrow_sum k)
  have hsumm : ∀ i j : Fin n, Summable (fun k : ℕ => (Xm ^ k) i j) := by
    intro i j
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (summable_geometric_two.comp_injective (add_left_injective 1))
      fun k => hX_pow_entry k i j
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ∑' k : ℕ, (Xm ^ k) i j
  have hY_inv : Y * (1 - Xm) = 1 := by
    rw [mul_sub, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hhas : ∀ r c : Fin n, HasSum (fun k : ℕ => (Xm ^ k) r c) (Y r c) :=
      fun r c => (hsumm r c).hasSum
    have hsum1 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (∑ l : Fin n, Y i l * Xm l j) := by
      have hterm := hasSum_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) =>
        (hhas i l).mul_right (Xm l j)
      refine hterm.congr_fun fun k => ?_
      rw [pow_succ, Matrix.mul_apply]
    have hsum2 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (Y i j - (1 : Matrix (Fin n) (Fin n) A) i j) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr (hhas i j)
      simpa [Finset.sum_range_one, pow_zero] using hshift
    have heq : ∑ l : Fin n, Y i l * Xm l j = Y i j - (1 : Matrix (Fin n) (Fin n) A) i j :=
      hsum1.unique hsum2
    rw [heq]
    abel
  have hab : Matrix.mulVec (1 - Xm) a = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hi : a i - b i = ∑ j : Fin n, Xm i j * a j := hXeq i
    rw [← hi]; abel
  have haI : ∀ i : Fin n, a i ∈ I := by
    intro i
    have hmul : Matrix.mulVec Y b = a := by
      rw [← hab, Matrix.mulVec_mulVec, hY_inv, Matrix.one_mulVec]
    rw [← congrFun hmul i]
    change ∑ j : Fin n, Y i j * b j ∈ I
    exact Submodule.sum_mem I fun j _ => I.mul_mem_left _ (hbI j)
  have hKI : K ≤ I := by
    rw [← hS', Ideal.span_le]
    intro s hs
    have : s = a (S.equivFin ⟨s, hs⟩) := by simp [a]
    rw [this]
    exact haI _
  have hIK : I = K := le_antisymm (Submodule.le_topologicalClosure I) hKI
  rw [hIK]
  exact hK_closed

/-- In a left-Noetherian unital complex Banach algebra, every left ideal is closed. -/
private lemma isClosed_ideal_of_noetherian {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A]
    (I : Ideal A) : IsClosed (I : Set A) :=
  isClosed_of_closure_fg I (IsNoetherian.noetherian (Submodule.topologicalClosure I))

/-- ACC + Open Mapping lower bound on `A a^N`: for any `a : A` in a left-Noetherian Banach algebra,
there exist `N : ℕ` and `C > 0` such that `∀ y ∈ A a^N, ‖y‖ ≤ C * ‖y * a‖`. -/
private lemma exists_pow_right_mul_bound {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A] (a : A) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      (∀ b : A, b * a ^ (N + 1) = 0 → b * a ^ N = 0) ∧
      (∀ y ∈ Ideal.span ({a ^ N} : Set A), ‖y‖ ≤ C * ‖y * a‖) := by
  let K : ℕ →o Ideal A :=
    { toFun := fun n =>
        { carrier := {b : A | b * a ^ n = 0}
          add_mem' := fun {x y} hx hy => by change (x + y) * a ^ n = 0; rw [add_mul, hx, hy, add_zero]
          zero_mem' := zero_mul _
          smul_mem' := fun c {x} hx => by change (c * x) * a ^ n = 0; rw [mul_assoc, hx, mul_zero] }
      monotone' := fun m n hmn b hb => by
        change b * a ^ n = 0
        have : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
        rw [this, pow_add, ← mul_assoc, hb, zero_mul] }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  have hstab : ∀ b : A, b * a ^ (N + 1) = 0 → b * a ^ N = 0 := by
    intro b hb
    have hmem : b ∈ K (N + 1) := hb
    rw [← hN (N + 1) (Nat.le_succ N)] at hmem
    exact hmem
  let I₁ : Ideal A := Ideal.span ({a ^ N} : Set A)
  let I₂ : Ideal A := Ideal.span ({a ^ (N + 1)} : Set A)
  let E₁ : Submodule ℂ A := I₁.restrictScalars ℂ
  let E₂ : Submodule ℂ A := I₂.restrictScalars ℂ
  have : CompleteSpace E₁ := (isClosed_ideal_of_noetherian I₁).completeSpace_coe
  have : CompleteSpace E₂ := (isClosed_ideal_of_noetherian I₂).completeSpace_coe
  have hmap_mem : ∀ y : E₁, (y : A) * a ∈ E₂ := by
    intro y
    have hy : (y : A) ∈ Ideal.span ({a ^ N} : Set A) := y.2
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨b, hb⟩ := hy
    change (y : A) * a ∈ Ideal.span ({a ^ (N + 1)} : Set A)
    rw [Submodule.mem_span_singleton]
    exact ⟨b, by change b * a ^ (N + 1) = (y : A) * a; rw [pow_succ, ← mul_assoc]; exact congrArg (· * a) hb⟩
  let Rlin : E₁ →ₗ[ℂ] E₂ :=
    { toFun := fun y => ⟨(y : A) * a, hmap_mem y⟩
      map_add' := fun x y => by ext; exact add_mul _ _ _
      map_smul' := fun c x => by ext; exact smul_mul_assoc c (x : A) a }
  have hR_cont : Continuous Rlin := (continuous_subtype_val.mul continuous_const).subtype_mk _
  let R : E₁ →L[ℂ] E₂ := ⟨Rlin, hR_cont⟩
  have hR_surj : Function.Surjective R := by
    rintro ⟨w, hw⟩
    change w ∈ Ideal.span ({a ^ (N + 1)} : Set A) at hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨b, hb⟩ := hw
    have hbmem : b * a ^ N ∈ E₁ := Submodule.mem_span_singleton.mpr ⟨b, rfl⟩
    refine ⟨⟨b * a ^ N, hbmem⟩, ?_⟩
    ext
    change (b * a ^ N) * a = w
    rw [mul_assoc, ← pow_succ]
    exact hb
  have hR_inj : Function.Injective R := by
    intro x y hxy
    have hdiff : ((x : A) - (y : A)) * a = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hx_sub_y : (x : A) - (y : A) ∈ Ideal.span ({a ^ N} : Set A) := I₁.sub_mem x.2 y.2
    rw [Submodule.mem_span_singleton] at hx_sub_y
    obtain ⟨b, hb⟩ := hx_sub_y
    have hb0 : b * a ^ (N + 1) = 0 := by
      rw [pow_succ, ← mul_assoc]
      change (b • a ^ N) * a = 0
      rw [hb]
      exact hdiff
    have hbN0 : b * a ^ N = 0 := hstab b hb0
    have hxy0 : (x : A) - (y : A) = 0 := by
      rw [← hb]
      exact hbN0
    exact Subtype.ext (sub_eq_zero.mp hxy0)
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le R hR_surj
  refine ⟨N, C, hCpos, hstab, fun y hy => ?_⟩
  let y' : E₁ := ⟨y, hy⟩
  obtain ⟨z, hz, hznorm⟩ := hC (R y')
  have hzy : z = y' := hR_inj hz
  rw [hzy] at hznorm
  exact hznorm

/-- Every boundary point of `spectrum ℂ x` in a left-Noetherian complex Banach algebra is isolated
in `spectrum ℂ x`. -/
private lemma isolated_of_frontier_spectrum {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A]
    (x : A) {z₀ : ℂ} (hz₀_mem : z₀ ∈ spectrum ℂ x)
    (hz₀_fr : ∀ r > 0, ∃ z₁ ∉ spectrum ℂ x, ‖z₁ - z₀‖ < r) :
    ∃ δ > 0, ∀ z ∈ spectrum ℂ x, ‖z - z₀‖ < δ → z = z₀ := by
  let a : A := algebraMap ℂ A z₀ - x
  obtain ⟨N, C, hCpos, hstab, hbound⟩ := exists_pow_right_mul_bound a
  let I₁ : Ideal A := Ideal.span ({a ^ N} : Set A)
  have hI₁_closed : IsClosed (I₁ : Set A) := isClosed_ideal_of_noetherian I₁
  let δ : ℝ := (8 * C)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  obtain ⟨z₁, hz₁_not, hz₁_dist⟩ := hz₀_fr δ hδpos
  have hv_unit : IsUnit (algebraMap ℂ A z₁ - x) := by
    rwa [spectrum.mem_iff, not_not] at hz₁_not
  obtain ⟨v, hv⟩ := hv_unit
  -- v commutes with a, hence v⁻¹ commutes with a and a^N!
  have hv_eq : (v : A) = a + (z₁ - z₀) • (1 : A) := by
    rw [hv]
    dsimp only [a]
    rw [← Algebra.algebraMap_eq_smul_one, map_sub]
    abel
  have hva : (v : A) * a = a * (v : A) := by
    rw [hv_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hvaN : (v : A) * a ^ N = a ^ N * (v : A) := (Commute.pow_right hva N)
  have hvinv_aN : (↑v⁻¹ : A) * a ^ N = a ^ N * (↑v⁻¹ : A) := by
    calc
      (↑v⁻¹ : A) * a ^ N = (↑v⁻¹ : A) * a ^ N * ((v : A) * (↑v⁻¹ : A)) := by
        rw [Units.mul_inv, mul_one]
      _ = (↑v⁻¹ : A) * (a ^ N * (v : A)) * (↑v⁻¹ : A) := by simp only [mul_assoc]
      _ = (↑v⁻¹ : A) * ((v : A) * a ^ N) * (↑v⁻¹ : A) := by rw [← hvaN]
      _ = ((↑v⁻¹ : A) * (v : A)) * a ^ N * (↑v⁻¹ : A) := by simp only [mul_assoc]
      _ = a ^ N * (↑v⁻¹ : A) := by rw [Units.inv_mul, one_mul]
  have hI₁_vinv : ∀ y ∈ I₁, y * (↑v⁻¹ : A) ∈ I₁ := by
    intro y hy
    rw [Submodule.mem_span_singleton] at hy ⊢
    obtain ⟨b, rfl⟩ := hy
    exact ⟨b * (↑v⁻¹ : A), by
      change (b * (↑v⁻¹ : A)) * a ^ N = (b * a ^ N) * (↑v⁻¹ : A)
      rw [mul_assoc, hvinv_aN, ← mul_assoc]⟩
  -- Norm bound: ∀ y ∈ I₁, ‖y * v⁻¹‖ ≤ 2 * C * ‖y‖
  have hvinv_bound : ∀ y ∈ I₁, ‖y * (↑v⁻¹ : A)‖ ≤ 2 * C * ‖y‖ := by
    intro y hy
    have hmem : y * (↑v⁻¹ : A) ∈ I₁ := hI₁_vinv y hy
    have h1 := hbound (y * (↑v⁻¹ : A)) hmem
    have hmul_eq : (y * (↑v⁻¹ : A)) * a = y - (z₁ - z₀) • (y * (↑v⁻¹ : A)) := by
      have ha_eq : a = (v : A) - (z₁ - z₀) • (1 : A) := eq_sub_of_add_eq hv_eq.symm
      rw [ha_eq, mul_sub, mul_assoc, Units.inv_mul, mul_one, mul_smul_comm, mul_one]
    rw [hmul_eq] at h1
    have htri : ‖y - (z₁ - z₀) • (y * (↑v⁻¹ : A))‖ ≤ ‖y‖ + ‖z₁ - z₀‖ * ‖y * (↑v⁻¹ : A)‖ := by
      calc
        ‖y - (z₁ - z₀) • (y * (↑v⁻¹ : A))‖ ≤ ‖y‖ + ‖(z₁ - z₀) • (y * (↑v⁻¹ : A))‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖z₁ - z₀‖ * ‖y * (↑v⁻¹ : A)‖ := add_le_add le_rfl (norm_smul_le _ _)
    have hle2 : ‖y * (↑v⁻¹ : A)‖ ≤ C * ‖y‖ + (C * ‖z₁ - z₀‖) * ‖y * (↑v⁻¹ : A)‖ := by
      calc
        ‖y * (↑v⁻¹ : A)‖ ≤ C * (‖y‖ + ‖z₁ - z₀‖ * ‖y * (↑v⁻¹ : A)‖) :=
          h1.trans (mul_le_mul_of_nonneg_left htri hCpos.le)
        _ = C * ‖y‖ + (C * ‖z₁ - z₀‖) * ‖y * (↑v⁻¹ : A)‖ := by ring
    have hsmall : C * ‖z₁ - z₀‖ ≤ 1 / 2 := by
      have : C * ‖z₁ - z₀‖ < C * δ := mul_lt_mul_of_pos_left hz₁_dist hCpos
      have hcd : C * δ = 1 / 8 := by dsimp only [δ]; field_simp [hCpos.ne']
      linarith
    have hnn : 0 ≤ ‖y * (↑v⁻¹ : A)‖ := norm_nonneg _
    nlinarith
  have hvinv_pow_bound : ∀ (k : ℕ) (y : A), y ∈ I₁ →
      y * (↑v⁻¹ : A) ^ k ∈ I₁ ∧ ‖y * (↑v⁻¹ : A) ^ k‖ ≤ (2 * C) ^ k * ‖y‖ := by
    intro k
    induction k with
    | zero => intro y hy; simp [hy]
    | succ k ih =>
      intro y hy
      obtain ⟨hmem, hnorm⟩ := ih y hy
      refine ⟨?_, ?_⟩
      · rw [pow_succ, ← mul_assoc]
        exact hI₁_vinv _ hmem
      · rw [pow_succ, ← mul_assoc]
        calc
          ‖y * (↑v⁻¹ : A) ^ k * (↑v⁻¹ : A)‖ ≤ 2 * C * ‖y * (↑v⁻¹ : A) ^ k‖ := hvinv_bound _ hmem
          _ ≤ 2 * C * ((2 * C) ^ k * ‖y‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (2 * C) ^ (k + 1) * ‖y‖ := by ring
  -- Now prove: for EVERY z with 0 < ‖z - z₀‖ < δ, w := algebraMap ℂ A z - x is a two-sided unit!
  refine ⟨δ, hδpos, fun z hz_mem hz_dist => ?_⟩
  by_contra hzne
  have hzz1 : ‖z - z₁‖ < (4 * C)⁻¹ := by
    have htri : ‖z - z₁‖ ≤ ‖z - z₀‖ + ‖z₁ - z₀‖ := by
      calc
        ‖z - z₁‖ = ‖(z - z₀) - (z₁ - z₀)‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₁ - z₀‖ := norm_sub_le _ _
    have : 2 * δ = (4 * C)⁻¹ := by dsimp only [δ]; field_simp [hCpos.ne']; ring
    linarith
  let w : A := algebraMap ℂ A z - x
  have hw_eq_v : w = (v : A) + (z - z₁) • (1 : A) := by
    dsimp only [w]
    rw [hv, ← Algebra.algebraMap_eq_smul_one, map_sub]
    abel
  have hw_eq_a : w = a + (z - z₀) • (1 : A) := by
    dsimp only [w, a]
    rw [← Algebra.algebraMap_eq_smul_one, map_sub]
    abel
  have hwa : w * a = a * w := by
    rw [hw_eq_a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  -- (A) R_w is surjective on I₁ via explicit Neumann series in closed ideal I₁!
  have hRw_surj : ∀ y ∈ I₁, ∃ q ∈ I₁, q * w = y := by
    intro y hy
    let u : ℕ → A := fun k => (-(z - z₁)) ^ k • (y * (↑v⁻¹ : A) ^ (k + 1))
    have hu_mem : ∀ k : ℕ, u k ∈ I₁ := fun k => by
      dsimp only [u]
      rw [Algebra.smul_def]
      exact I₁.mul_mem_left _ (hvinv_pow_bound (k + 1) y hy).1
    have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ (1 / 2 : ℝ) ^ k * (2 * C * ‖y‖) := by
      intro k
      dsimp only [u]
      calc
        ‖(-(z - z₁)) ^ k • (y * (↑v⁻¹ : A) ^ (k + 1))‖
            ≤ ‖(-(z - z₁)) ^ k‖ * ‖y * (↑v⁻¹ : A) ^ (k + 1)‖ := norm_smul_le _ _
        _ = ‖z - z₁‖ ^ k * ‖y * (↑v⁻¹ : A) ^ (k + 1)‖ := by rw [norm_pow, norm_neg]
        _ ≤ ((4 * C)⁻¹) ^ k * ((2 * C) ^ (k + 1) * ‖y‖) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzz1.le k)
            (hvinv_pow_bound (k + 1) y hy).2 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ k * (2 * C * ‖y‖) := by
          have h1 : (4 * C)⁻¹ * (2 * C) = 1 / 2 := by field_simp [hCpos.ne']; ring
          calc
            ((4 * C)⁻¹) ^ k * ((2 * C) ^ (k + 1) * ‖y‖)
                = ((4 * C)⁻¹) ^ k * (2 * C) ^ k * (2 * C * ‖y‖) := by rw [pow_succ]; ring
            _ = ((4 * C)⁻¹ * (2 * C)) ^ k * (2 * C * ‖y‖) := by rw [← mul_pow]
            _ = (1 / 2 : ℝ) ^ k * (2 * C * ‖y‖) := by rw [h1]
    have hu_summ : Summable u :=
      Summable.of_norm_bounded (summable_geometric_two.mul_right (2 * C * ‖y‖)) hu_norm
    let q : A := ∑' k : ℕ, u k
    have hq_mem : q ∈ I₁ := by
      have htend : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, u k) Filter.atTop (nhds q) :=
        hu_summ.hasSum.tendsto_sum_nat
      exact hI₁_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n =>
        Submodule.sum_mem I₁ fun k _ => hu_mem k)
    have hqw : q * w = y := by
      have hhas_q : HasSum u q := hu_summ.hasSum
      have hhas_qv : HasSum (fun k => u k * (v : A)) (q * (v : A)) := hhas_q.mul_right (v : A)
      have hhas_qz : HasSum (fun k => (z - z₁) • u k) ((z - z₁) • q) := hhas_q.const_smul (z - z₁)
      have hv_inv_mul : (↑v⁻¹ : A) * (v : A) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hterm_v : ∀ k : ℕ, u k * (v : A) = (-(z - z₁)) ^ k • (y * (↑v⁻¹ : A) ^ k) := by
        intro k
        dsimp only [u]
        rw [smul_mul_assoc]
        congr 1
        calc
          y * (↑v⁻¹ : A) ^ (k + 1) * (v : A)
              = y * ((↑v⁻¹ : A) ^ k * (↑v⁻¹ : A)) * (v : A) := by rw [pow_succ]
          _ = y * (↑v⁻¹ : A) ^ k * ((↑v⁻¹ : A) * (v : A)) := by simp only [mul_assoc]
          _ = y * (↑v⁻¹ : A) ^ k := by rw [hv_inv_mul, mul_one]
      have hterm_z : ∀ k : ℕ, (z - z₁) • u k = -((-(z - z₁)) ^ (k + 1) • (y * (↑v⁻¹ : A) ^ (k + 1))) := by
        intro k
        dsimp only [u]
        rw [smul_smul, ← neg_smul]
        congr 1
        rw [pow_succ']
        ring
      have hhas_v' : HasSum (fun k => (-(z - z₁)) ^ k • (y * (↑v⁻¹ : A) ^ k)) (q * (v : A)) :=
        hhas_qv.congr_fun fun k => (hterm_v k).symm
      have hhas_shift : HasSum (fun k => (-(z - z₁)) ^ (k + 1) • (y * (↑v⁻¹ : A) ^ (k + 1)))
          (q * (v : A) - y) := by
        have hs := (hasSum_nat_add_iff' 1).mpr hhas_v'
        simpa [Finset.sum_range_one] using hs
      have hhas_z' : HasSum (fun k => (-(z - z₁)) ^ (k + 1) • (y * (↑v⁻¹ : A) ^ (k + 1)))
          (-((z - z₁) • q)) := by
        have hneg := hhas_qz.neg
        refine hneg.congr_fun fun k => ?_
        rw [hterm_z k, neg_neg]
      rw [hw_eq_v, mul_add, mul_smul_comm, mul_one]
      have h0 : q * (v : A) - y + (z - z₁) • q = 0 := by
        rw [hhas_shift.unique hhas_z', neg_add_cancel]
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    exact ⟨q, hq_mem, hqw⟩
  -- (B) R_w is injective on I₁ (since ‖y * w‖ ≥ (4 C)⁻¹ ‖y‖) and hence on ALL of A!
  have hRw_inj_I₁ : ∀ y ∈ I₁, y * w = 0 → y = 0 := by
    intro y hy hyw
    have h1 := hbound y hy
    have hya : y * a = -((z - z₀) • y) := by
      have : y * a + (z - z₀) • y = 0 := by
        simpa [hw_eq_a, mul_add, mul_smul_comm, mul_one] using hyw
      exact eq_neg_of_add_eq_zero_left this
    rw [hya, norm_neg] at h1
    have hle2 : ‖y‖ ≤ (C * ‖z - z₀‖) * ‖y‖ := by
      calc
        ‖y‖ ≤ C * ‖(z - z₀) • y‖ := h1
        _ ≤ C * (‖z - z₀‖ * ‖y‖) := mul_le_mul_of_nonneg_left (norm_smul_le _ _) hCpos.le
        _ = (C * ‖z - z₀‖) * ‖y‖ := by ring
    have hsmall : C * ‖z - z₀‖ < 1 := by
      have : C * ‖z - z₀‖ < C * δ := mul_lt_mul_of_pos_left hz_dist hCpos
      have hcd : C * δ = 1 / 8 := by dsimp only [δ]; field_simp [hCpos.ne']
      linarith
    have hy0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    exact norm_eq_zero.mp hy0
  have hRw_inj : ∀ b : A, b * w = 0 → b = 0 := by
    intro b hbw
    have hbaN_w : (b * a ^ N) * w = 0 := by
      rw [mul_assoc, Commute.pow_left hwa.symm N, ← mul_assoc, hbw, zero_mul]
    have hbaN0 : b * a ^ N = 0 := hRw_inj_I₁ (b * a ^ N) (Submodule.mem_span_singleton.mpr ⟨b, rfl⟩) hbaN_w
    have hba : b * a = (-(z - z₀)) • b := by
      have : b * a + (z - z₀) • b = 0 := by
        simpa [hw_eq_a, mul_add, mul_smul_comm, mul_one] using hbw
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have hbpow : ∀ k : ℕ, b * a ^ k = (-(z - z₀)) ^ k • b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, hba, smul_smul, pow_succ]
    have hzero : (-(z - z₀)) ^ N • b = 0 := by rw [← hbpow N]; exact hbaN0
    have hcoeff_ne : (-(z - z₀)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr (sub_ne_zero.mpr hzne))
    have hscale := congrArg (((-(z - z₀)) ^ N)⁻¹ • ·) hzero
    rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul, smul_zero] at hscale
    exact hscale
  -- (C) Geometric identity mod I₁ gives a left inverse u of w, and injectivity makes u a two-sided inverse!
  let lam : ℂ := z - z₀
  have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr hzne
  let p : A := ∑ k ∈ Finset.range N, (lam⁻¹ * (-lam⁻¹) ^ k) • a ^ k
  have hgeom : p * w = 1 - (-lam⁻¹) ^ N • a ^ N := by
    have hw_lam : w = lam • (1 : A) + a := by rw [hw_eq_a, add_comm]
    rw [hw_lam, mul_add]
    have h1 : p * (lam • (1 : A)) = ∑ k ∈ Finset.range N, (-lam⁻¹) ^ k • a ^ k := by
      dsimp only [p]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, mul_one]
      congr 1
      field_simp [hlam_ne]
    have h2 : p * a = - ∑ k ∈ Finset.range N, (-lam⁻¹) ^ (k + 1) • a ^ (k + 1) := by
      dsimp only [p]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, ← pow_succ, ← neg_smul]
      congr 1
      rw [pow_succ']
      ring
    rw [h1, h2]
    -- Telescoping sum: ∑_{k<N} f k - ∑_{k<N} f (k+1) = f 0 - f N
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, (-lam⁻¹) ^ k • a ^ k) +
        - (∑ k ∈ Finset.range m, (-lam⁻¹) ^ (k + 1) • a ^ (k + 1)) =
        (1 : A) - (-lam⁻¹) ^ m • a ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih
        -- f 0 - f m + f m - f (m+1) = f 0 - f (m+1)
        calc
          (∑ k ∈ Finset.range m, (-lam⁻¹) ^ k • a ^ k) + (-lam⁻¹) ^ m • a ^ m +
              -((∑ k ∈ Finset.range m, (-lam⁻¹) ^ (k + 1) • a ^ (k + 1)) +
                (-lam⁻¹) ^ (m + 1) • a ^ (m + 1))
              = ((∑ k ∈ Finset.range m, (-lam⁻¹) ^ k • a ^ k) +
                  -(∑ k ∈ Finset.range m, (-lam⁻¹) ^ (k + 1) • a ^ (k + 1))) +
                (-lam⁻¹) ^ m • a ^ m - (-lam⁻¹) ^ (m + 1) • a ^ (m + 1) := by abel
          _ = (1 - (-lam⁻¹) ^ m • a ^ m) + (-lam⁻¹) ^ m • a ^ m - (-lam⁻¹) ^ (m + 1) • a ^ (m + 1) := by
            rw [this]
          _ = 1 - (-lam⁻¹) ^ (m + 1) • a ^ (m + 1) := by abel
    exact htele N
  have hrem_mem : (-lam⁻¹) ^ N • a ^ N ∈ I₁ := by
    rw [Algebra.smul_def]
    exact I₁.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨q, _, hqw⟩ := hRw_surj _ hrem_mem
  have hleft : (p + q) * w = 1 := by
    rw [add_mul, hgeom, hqw, sub_add_cancel]
  have hright : w * (p + q) = 1 := by
    have h0 : (w * (p + q) - 1) * w = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hleft, mul_one, sub_self]
    exact sub_eq_zero.mp (hRw_inj _ h0)
  have hw_unit : IsUnit w := ⟨⟨w, p + q, hright, hleft⟩, rfl⟩
  exact (spectrum.mem_iff.mp hz_mem) hw_unit

/-- In a left-Noetherian unital complex Banach algebra, every element has finite spectrum. -/
private lemma spectrum_finite_of_noetherian {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A] (x : A) :
    (spectrum ℂ x).Finite := by
  let K : Set ℂ := spectrum ℂ x
  have hK_comp : IsCompact K := spectrum.isCompact x
  have hK_closed : IsClosed K := hK_comp.isClosed
  -- First show `interior K = ∅` via ray infimum to the frontier
  have hint_empty : interior K = ∅ := by
    by_contra hne
    obtain ⟨z_in, hz_in⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz_in
    obtain ⟨r, hrpos, hball⟩ := hz_in
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ z_in + (t : ℂ) ∉ K}
    have hT_ne : T.Nonempty := by
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall z_in
      refine ⟨max R 0 + 1, by positivity, fun hmem => ?_⟩
      have hdist := hR hmem
      rw [Metric.mem_closedBall, dist_eq_norm] at hdist
      have hnorm : ‖(z_in + ((max R 0 + 1 : ℝ) : ℂ)) - z_in‖ = max R 0 + 1 := by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm] at hdist
      linarith [le_max_left R 0]
    have hT_bdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
    let t₀ : ℝ := sInf T
    have ht₀_ge : r ≤ t₀ := by
      refine le_csInf hT_ne fun t ht => ?_
      by_contra hlt
      push_neg at hlt
      apply ht.2
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      exact hlt
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hrpos ht₀_ge
    have hless_in : ∀ t : ℝ, 0 ≤ t → t < t₀ → z_in + (t : ℂ) ∈ K := by
      intro t ht0 htlt
      by_contra hnot
      exact (csInf_le hT_bdd ⟨ht0, hnot⟩).not_gt htlt
    let z₀ : ℂ := z_in + (t₀ : ℂ)
    have hz₀_mem : z₀ ∈ K := by
      have htend : Filter.Tendsto (fun n : ℕ => z_in + ((max 0 (t₀ - 1 / ((n : ℝ) + 1)) : ℝ) : ℂ))
          Filter.atTop (nhds z₀) := by
        have h1 : Filter.Tendsto (fun n : ℕ => t₀ - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds t₀) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h2 : Filter.Tendsto (fun n : ℕ => max 0 (t₀ - 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (max 0 t₀)) :=
          tendsto_const_nhds.max h1
        rw [max_eq_right ht₀_pos.le] at h2
        exact tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h2)
      refine hK_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
      refine hless_in _ (le_max_left _ _) ?_
      exact max_lt ht₀_pos (by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                               linarith)
    have hz₀_fr : ∀ ε > 0, ∃ z₁ ∉ K, ‖z₁ - z₀‖ < ε := by
      intro ε hε
      obtain ⟨t, htT, htlt⟩ := Real.lt_sInf_add_pos hT_ne hε
      refine ⟨z_in + (t : ℂ), htT.2, ?_⟩
      have hge : t₀ ≤ t := csInf_le hT_bdd htT
      have hsub : z_in + (t : ℂ) - z₀ = ((t - t₀ : ℝ) : ℂ) := by
        dsimp only [z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨δ, hδpos, hisol⟩ := isolated_of_frontier_spectrum x hz₀_mem hz₀_fr
    let t_near : ℝ := max 0 (t₀ - δ / 2)
    have ht_near_lt : t_near < t₀ := max_lt ht₀_pos (by linarith)
    have hz_near_mem : z_in + (t_near : ℂ) ∈ K := hless_in t_near (le_max_left _ _) ht_near_lt
    have hz_near_dist : ‖(z_in + (t_near : ℂ)) - z₀‖ < δ := by
      have hsub : (z_in + (t_near : ℂ)) - z₀ = ((t_near - t₀ : ℝ) : ℂ) := by
        dsimp only [z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have : t₀ - δ / 2 ≤ t_near := le_max_right _ _
      linarith
    have heq := hisol _ hz_near_mem hz_near_dist
    have : t_near = t₀ := by
      have := congrArg (fun w : ℂ => (w - z_in).re) heq
      simpa [z₀] using this
    linarith
  -- Hence every z ∈ K is isolated in K; compactness gives K.Finite!
  have hisol_all : ∀ z ∈ K, ∃ δ > 0, ∀ w ∈ K, ‖w - z‖ < δ → w = z := by
    intro z hz
    refine isolated_of_frontier_spectrum x hz fun r hr => ?_
    by_contra hall
    push_neg at hall
    have hsub : Metric.ball z r ⊆ K := fun w hw => by
      by_contra hwK
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (hall w hwK).not_gt hw
    have hmem_int : z ∈ interior K :=
      mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, hsub⟩)
    rw [hint_empty] at hmem_int
    exact hmem_int
  choose δ hδpos hδisol using fun z : K => hisol_all z.1 z.2
  have hcov : K ⊆ ⋃ z : K, Metric.ball z.1 (δ z) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδpos ⟨z, hz⟩)⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun z : K => Metric.ball z.1 (δ z))
    (fun z => Metric.isOpen_ball) hcov
  have hK_sub : K ⊆ (s.image Subtype.val : Set ℂ) := by
    intro w hw
    have hmem := hs hw
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨z, hzs, hball⟩ := hmem
    have hwz : w = z.1 := hδisol z w hw (by rwa [Metric.mem_ball, dist_eq_norm] at hball)
    rw [hwz]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzs)
  exact (Finset.finite_toSet _).subset hK_sub

/-- Every quasinilpotent element of a left-Noetherian complex Banach algebra is nilpotent. -/
private lemma exists_pow_eq_zero_of_spectrum_subset_zero {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A]
    {q : A} (hq : spectrum ℂ q ⊆ {0}) : ∃ N : ℕ, q ^ N = 0 := by
  obtain ⟨N, C, hCpos, _, hbound⟩ := exists_pow_right_mul_bound q
  refine ⟨N, ?_⟩
  by_contra hqN_ne
  have hqN_pos : 0 < ‖q ^ N‖ := norm_pos_iff.mpr hqN_ne
  -- By induction: ∀ k, ‖q ^ N‖ ≤ C ^ k * ‖q ^ N * q ^ k‖
  have hiter : ∀ k : ℕ, ‖q ^ N‖ ≤ C ^ k * ‖q ^ N * q ^ k‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : q ^ N * q ^ k ∈ Ideal.span ({q ^ N} : Set A) := by
        have hcomm : q ^ N * q ^ k = q ^ k * q ^ N := by rw [← pow_add, ← pow_add, add_comm]
        rw [hcomm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      have hstep := hbound (q ^ N * q ^ k) hmem
      rw [mul_assoc, ← pow_succ] at hstep
      calc
        ‖q ^ N‖ ≤ C ^ k * ‖q ^ N * q ^ k‖ := ih
        _ ≤ C ^ k * (C * ‖q ^ N * q ^ (k + 1)‖) := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = C ^ (k + 1) * ‖q ^ N * q ^ (k + 1)‖ := by rw [pow_succ]; ring
  have hlb : ∀ k : ℕ, 0 < k → C⁻¹ ≤ ‖q ^ k‖ ^ (1 / (k : ℝ)) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : ‖q ^ N‖ ≤ C ^ k * ‖q ^ N‖ * ‖q ^ k‖ := by
      calc
        ‖q ^ N‖ ≤ C ^ k * ‖q ^ N * q ^ k‖ := hiter k
        _ ≤ C ^ k * (‖q ^ N‖ * ‖q ^ k‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ = C ^ k * ‖q ^ N‖ * ‖q ^ k‖ := by ring
    have h2 : 1 ≤ C ^ k * ‖q ^ k‖ := by nlinarith
    have h3 : (C⁻¹) ^ k ≤ ‖q ^ k‖ := by
      rw [inv_pow]
      calc
        (C ^ k)⁻¹ = (C ^ k)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (C ^ k)⁻¹ * (C ^ k * ‖q ^ k‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ‖q ^ k‖ := by field_simp [hCpos.ne']
    have h4 : ((C⁻¹) ^ k) ^ (1 / (k : ℝ)) ≤ ‖q ^ k‖ ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h3 (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne',
      Real.rpow_one] at h4
    exact h4
  -- Gelfand's formula says ‖q ^ k‖ ^ (1/k) → spectralRadius ℂ q = 0!
  have hsr0 : spectralRadius ℂ q = 0 := by
    rw [spectralRadius]
    refine le_antisymm (iSup_le fun z => ?_) bot_le
    by_cases hz : z ∈ spectrum ℂ q
    · have hz0 : z = 0 := Set.mem_singleton_iff.mp (hq hz)
      simp [hz0]
    · simp [hz]
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius q
  rw [hsr0] at htend
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop, ENNReal.ofReal (‖q ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal C⁻¹ := by
    have hpos_e : (0 : ENNReal) < ENNReal.ofReal C⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hCpos)
    exact htend.eventually (gt_mem_nhds hpos_e)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hsmall
  let k := max K 1
  have hk_lt := hK k (le_max_left K 1)
  have hk_ge := hlb k (lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1))
  have hk_ge_e : ENNReal.ofReal C⁻¹ ≤ ENNReal.ofReal (‖q ^ k‖ ^ (1 / (k : ℝ))) :=
    ENNReal.ofReal_le_ofReal hk_ge
  exact hk_lt.not_ge hk_ge_e

/-- Every element of a left-Noetherian unital complex Banach algebra is algebraic over `ℂ`. -/
private lemma exists_nonzero_poly_aeval_zero {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsNoetherianRing A] (x : A) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval x p = 0 := by
  classical
  have hfin : (spectrum ℂ x).Finite := spectrum_finite_of_noetherian x
  let S : Finset ℂ := hfin.toFinset
  let p : Polynomial ℂ := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hp_monic : p.Monic := Polynomial.monic_prod_of_monic S _ fun z _ => Polynomial.monic_X_sub_C z
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  -- Show spectrum ℂ (aeval x p) ⊆ {0}
  have hspec_sub : spectrum ℂ (Polynomial.aeval x p) ⊆ {0} := by
    intro w hw
    by_contra hw0
    have hw_ne : w ≠ 0 := Set.mem_singleton_iff.not.mp hw0
    -- Factor p - C w over algebraically closed ℂ!
    let qw : Polynomial ℂ := p - Polynomial.C w
    by_cases hS_empty : S = ∅
    · -- If spectrum ℂ x = ∅, A is trivial (so spectrum ℂ (aeval x p) = ∅, contradiction!)
      have hp1 : p = 1 := by simp [p, hS_empty]
      have h1_unit : IsUnit (algebraMap ℂ A w - Polynomial.aeval x p) := by
        -- Actually if spectrum ℂ x = ∅, then 0 ∉ spectrum ℂ x and by spectrum.nonempty A is subsingleton!
        by_cases hnt : Nontrivial A
        · exfalso
          have : Nontrivial A := hnt
          obtain ⟨z, hz⟩ := spectrum.nonempty x
          have : z ∈ S := hfin.mem_toFinset.mpr hz
          rw [hS_empty] at this
          exact Finset.notMem_empty z this
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      exact (spectrum.mem_iff.mp hw) h1_unit
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hp_deg : p.natDegree = S.card := by
        dsimp only [p]
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
        simp [Polynomial.natDegree_X_sub_C]
      have hqw_monic : qw.Monic := by
        dsimp only [qw]
        refine hp_monic.sub_of_left ?_
        rw [Polynomial.degree_eq_natDegree hp_ne, hp_deg]
        exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr hSne.card_pos)
      have hqw_splits : qw.Splits := IsAlgClosed.splits qw
      have hqw_fac : qw = (qw.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
        (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqw_monic
          hqw_splits.natDegree_eq_card_roots.symm).symm
      have hroots_unit : ∀ r ∈ qw.roots, IsUnit (x - algebraMap ℂ A r) := by
        intro r hr
        have hroot : qw.IsRoot r := Polynomial.isRoot_of_mem_roots hr
        have hr_not_spec : r ∉ spectrum ℂ x := by
          intro hr_spec
          have hrS : r ∈ S := hfin.mem_toFinset.mpr hr_spec
          have hpr0 : p.eval r = 0 := by
            dsimp only [p]
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hrS (by simp)
          have hqwr : qw.eval r = -w := by simp [qw, hpr0]
          rw [Polynomial.IsRoot.def, hqwr] at hroot
          exact hw_ne (neg_eq_zero.mp hroot)
        have hu : IsUnit (algebraMap ℂ A r - x) := by rwa [spectrum.mem_iff, not_not] at hr_not_spec
        have : x - algebraMap ℂ A r = -(algebraMap ℂ A r - x) := by abel
        rw [this]
        exact hu.neg
      have hqw_unit : IsUnit (Polynomial.aeval x qw) := by
        obtain ⟨l, hl⟩ := Quotient.exists_rep qw.roots
        have hqw_list : qw = (l.map fun r => Polynomial.X - Polynomial.C r).prod := by
          rw [hqw_fac, ← hl]
          exact Multiset.prod_coe _
        rw [hqw_list, map_list_prod]
        have hprod_u : ∀ (L : List ℂ), (∀ r ∈ L, IsUnit (x - algebraMap ℂ A r)) →
            IsUnit ((L.map fun r => Polynomial.X - Polynomial.C r).map (Polynomial.aeval x)).prod := by
          intro L hL
          induction L with
          | nil => simp [isUnit_one]
          | cons r L ih =>
            simp only [List.map_cons, List.prod_cons]
            refine IsUnit.mul ?_ (ih fun s hs => hL s (List.mem_cons_of_mem r hs))
            simpa using hL r List.mem_cons_self
        exact hprod_u l fun r hr => hroots_unit r (hl ▸ Multiset.mem_coe.mpr hr)
      have hneg_u : IsUnit (algebraMap ℂ A w - Polynomial.aeval x p) := by
        have : algebraMap ℂ A w - Polynomial.aeval x p = -Polynomial.aeval x qw := by
          simp [qw]
        rw [this]
        exact hqw_unit.neg
      exact (spectrum.mem_iff.mp hw) hneg_u
  obtain ⟨N, hN⟩ := exists_pow_eq_zero_of_spectrum_subset_zero hspec_sub
  refine ⟨p ^ N, pow_ne_zero N hp_ne, ?_⟩
  rw [map_pow, hN]

/-- Leading coefficient lemma for polynomial products. -/
private lemma poly_prod_coeff_sum_deg {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (d : ι → ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    obtain ⟨ht_deg, ht_coeff⟩ := ih fun i hi => hdeg i (Finset.mem_insert_of_mem hi)
    have ha_deg : (f a).natDegree ≤ d a := hdeg a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add ha_deg ht_deg), ?_⟩
    rw [Polynomial.coeff_mul]
    have hsingle : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (d a + ∑ i ∈ t, d i),
        p ≠ (d a, ∑ i ∈ t, d i) → (f a).coeff p.1 * (∏ i ∈ t, f i).coeff p.2 = 0 := by
      intro p hp hne
      have hsum : p.1 + p.2 = d a + ∑ i ∈ t, d i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : d a < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha_deg h1), zero_mul]
      · have h2 : ∑ i ∈ t, d i < p.2 := by
          by_contra h2'
          apply hne
          ext <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht_deg h2), mul_zero]
    rw [Finset.sum_eq_single (d a, ∑ i ∈ t, d i) hsingle
      (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (rfl : (d a, ∑ i ∈ t, d i).1 + (d a, ∑ i ∈ t, d i).2 = d a + ∑ i ∈ t, d i)) h), ht_coeff]

/-- Recursive polynomial-expansion coefficients of `(x₀ + t • y) ^ j` in `t`. -/
private def polyCoeffA {A : Type} [Ring A] (x₀ y : A) : ℕ → ℕ → A
  | 0, k => if k = 0 then 1 else 0
  | j + 1, k => polyCoeffA x₀ y j k * x₀ + if k = 0 then 0 else polyCoeffA x₀ y j (k - 1) * y

/-- **Kaplansky's Baire Category Degree Bound (1954)**: If every element of a unital complex Banach
algebra is algebraic over `ℂ`, then there is a uniform bound `d₀` such that every element satisfies
a nonzero polynomial of degree `≤ d₀`. -/
private lemma exists_uniform_deg_bound {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (halg : ∀ x : A, ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval x p = 0) :
    ∃ d₀ : ℕ, ∀ y : A, ∃ c : Fin (d₀ + 1) → ℂ,
      (∃ j, c j ≠ 0) ∧ ∑ j : Fin (d₀ + 1), c j • y ^ (j : ℕ) = 0 := by
  classical
  let F : ℕ → Set A := fun d =>
    {x : A | ∃ c : Fin (d + 1) → ℂ, (∃ j, c j ≠ 0) ∧ ∑ j : Fin (d + 1), c j • x ^ (j : ℕ) = 0}
  have hF_closed : ∀ d : ℕ, IsClosed (F d) := by
    intro d
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu htend
    -- Normalize each coefficient vector c_n to have ‖c_n‖ = 1 in Fin (d+1) → ℂ
    have hnormed : ∀ n : ℕ, ∃ c : Fin (d + 1) → ℂ,
        ‖c‖ = 1 ∧ ∑ j : Fin (d + 1), c j • (u n) ^ (j : ℕ) = 0 := by
      intro n
      obtain ⟨c, ⟨j₀, hj₀⟩, hsum⟩ := hu n
      have hcnz : c ≠ 0 := fun h0 => hj₀ (by rw [h0]; rfl)
      have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hcnz
      let r : ℂ := (‖c‖ : ℂ)⁻¹
      refine ⟨r • c, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']
      · calc
          ∑ j : Fin (d + 1), (r • c) j • (u n) ^ (j : ℕ)
              = ∑ j : Fin (d + 1), r • (c j • (u n) ^ (j : ℕ)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [smul_smul]
          _ = r • ∑ j : Fin (d + 1), c j • (u n) ^ (j : ℕ) := (Finset.smul_sum).symm
          _ = 0 := by rw [hsum, smul_zero]
    choose c hc_norm hc_sum using hnormed
    have hcomp : IsCompact (Metric.closedBall (0 : Fin (d + 1) → ℂ) 1) := isCompact_closedBall 0 1
    have hmem : ∀ n : ℕ, c n ∈ Metric.closedBall (0 : Fin (d + 1) → ℂ) 1 := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right, hc_norm n]
    obtain ⟨c₀, _, φ, hφ_mono, hc_tend⟩ := hcomp.tendsto_subseq hmem
    have hc₀_norm : ‖c₀‖ = 1 :=
      tendsto_nhds_unique (hc_tend.norm) (by simpa [hc_norm] using tendsto_const_nhds)
    have hc₀_ne : ∃ j : Fin (d + 1), c₀ j ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : c₀ = 0 := funext hall
      rw [this, norm_zero] at hc₀_norm
      norm_num at hc₀_norm
    refine ⟨c₀, hc₀_ne, ?_⟩
    have hsum_tend : Filter.Tendsto
        (fun n => ∑ j : Fin (d + 1), c (φ n) j • (u (φ n)) ^ (j : ℕ))
        Filter.atTop (nhds (∑ j : Fin (d + 1), c₀ j • x ^ (j : ℕ))) := by
      refine tendsto_finset_sum Finset.univ fun j _ => ?_
      have hj_c : Filter.Tendsto (fun n => c (φ n) j) Filter.atTop (nhds (c₀ j)) :=
        (continuous_apply j).continuousAt.tendsto.comp hc_tend
      have hj_u : Filter.Tendsto (fun n => (u (φ n)) ^ (j : ℕ)) Filter.atTop (nhds (x ^ (j : ℕ))) :=
        (continuous_pow (j : ℕ)).continuousAt.tendsto.comp (htend.comp hφ_mono.tendsto_atTop)
      exact hj_c.smul hj_u
    have hzero_tend : Filter.Tendsto
        (fun n => ∑ j : Fin (d + 1), c (φ n) j • (u (φ n)) ^ (j : ℕ))
        Filter.atTop (nhds (0 : A)) := by
      simpa only [hc_sum] using tendsto_const_nhds
    exact tendsto_nhds_unique hsum_tend hzero_tend
  have hF_cover : (⋃ d : ℕ, F d) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨p, hp_ne, hp0⟩ := halg x
    refine Set.mem_iUnion.mpr ⟨p.natDegree, fun j => p.coeff j, ?_, ?_⟩
    · refine ⟨⟨p.natDegree, Nat.lt_succ_self _⟩, ?_⟩
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    · rw [Polynomial.aeval_eq_sum_range] at hp0
      rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x ^ i)]
      simpa [Algebra.smul_def] using hp0
  obtain ⟨d₀, hne_int⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨x₀, hx₀⟩ := hne_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hrpos, hball⟩ := hx₀
  -- Upgrade from ball x₀ r ⊆ F d₀ to ALL y : A via algebraic extension + polynomial determinant!
  refine ⟨d₀, fun y => ?_⟩
  by_contra hnot
  have hli : LinearIndependent ℂ (fun j : Fin (d₀ + 1) => y ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push_neg at hne
    exact hnot ⟨c, hne, hc⟩
  -- Build algebraic dual functionals ψ_i : A →ₗ[ℂ] ℂ with ψ_i (y ^ j) = if i = j then 1 else 0
  let V : Submodule ℂ A := Submodule.span ℂ (Set.range fun j : Fin (d₀ + 1) => y ^ (j : ℕ))
  let bV : Module.Basis (Fin (d₀ + 1)) ℂ V := Module.Basis.span hli
  have hex_psi : ∀ i : Fin (d₀ + 1), ∃ ψ : A →ₗ[ℂ] ℂ,
      ∀ j : Fin (d₀ + 1), ψ (y ^ (j : ℕ)) = if i = j then 1 else 0 := by
    intro i
    let φ : V →ₗ[ℂ] ℂ := bV.coord i
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    refine ⟨ψ, fun j => ?_⟩
    have hmem : y ^ (j : ℕ) ∈ V := Submodule.subset_span ⟨j, rfl⟩
    have hbj : bV j = ⟨y ^ (j : ℕ), hmem⟩ := Module.Basis.span_apply hli j
    calc
      ψ (y ^ (j : ℕ)) = (ψ.comp V.subtype) ⟨y ^ (j : ℕ), hmem⟩ := rfl
      _ = φ ⟨y ^ (j : ℕ), hmem⟩ := by rw [hψ]
      _ = bV.coord i (bV j) := by rw [← hbj]
      _ = if i = j then 1 else 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
  choose ψ hψ using hex_psi
  -- Express (x₀ + t • y) ^ j as a polynomial in t with coefficients in A!
  let coeffA : ℕ → ℕ → A := polyCoeffA x₀ y
  have hcoeffA_gt : ∀ (j k : ℕ), j < k → coeffA j k = 0 := by
    intro j
    induction j with
    | zero => intro k hk; simp [coeffA, polyCoeffA, hk.ne']
    | succ j ih =>
      intro k hk
      have hk0 : k ≠ 0 := by omega
      simp only [coeffA, polyCoeffA, if_neg hk0]
      change coeffA j k * x₀ + coeffA j (k - 1) * y = 0
      rw [ih k (by omega), ih (k - 1) (by omega), zero_mul, zero_mul, add_zero]
  have hcoeffA_top : ∀ j : ℕ, coeffA j j = y ^ j := by
    intro j
    induction j with
    | zero => simp [coeffA, polyCoeffA]
    | succ j ih =>
      simp only [coeffA, polyCoeffA, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      change coeffA j (j + 1) * x₀ + coeffA j j * y = y ^ (j + 1)
      rw [hcoeffA_gt j (j + 1) (Nat.lt_succ_self j), zero_mul, zero_add, ih, pow_succ]
  have hpow_expand : ∀ (j : ℕ) (t : ℂ),
      (x₀ + t • y) ^ j = ∑ k ∈ Finset.range (j + 1), t ^ k • coeffA j k := by
    intro j t
    induction j with
    | zero => simp [coeffA, polyCoeffA]
    | succ j ih =>
      rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
      have h1 : (∑ k ∈ Finset.range (j + 1), t ^ k • coeffA j k * x₀) =
          ∑ k ∈ Finset.range (j + 2), t ^ k • (coeffA j k * x₀) := by
        symm
        rw [Finset.sum_range_succ, hcoeffA_gt j (j + 1) (Nat.lt_succ_self j), zero_mul,
          smul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => (smul_mul_assoc _ _ _).symm
      have h2 : (∑ k ∈ Finset.range (j + 1), t ^ k • coeffA j k * (t • y)) =
          ∑ k ∈ Finset.range (j + 2), t ^ k • (if k = 0 then (0 : A) else coeffA j (k - 1) * y) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [if_pos rfl, smul_zero, add_zero, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_smul_comm, pow_succ]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_add]
      rfl
  -- Define matrix M : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) (Polynomial ℂ)
  let M : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) (Polynomial ℂ) :=
    Matrix.of fun i j => ∑ k ∈ Finset.range ((j : ℕ) + 1), Polynomial.C (ψ i (coeffA j k)) * Polynomial.X ^ k
  have hM_deg : ∀ i j : Fin (d₀ + 1), (M i j).natDegree ≤ (j : ℕ) := by
    intro i j
    dsimp only [M]
    rw [Matrix.of_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hM_top : ∀ i j : Fin (d₀ + 1), (M i j).coeff (j : ℕ) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [M]
    rw [Matrix.of_apply, Polynomial.finsetSum_coeff]
    have hsingle : ∀ k ∈ Finset.range ((j : ℕ) + 1), k ≠ (j : ℕ) →
        (Polynomial.C (ψ i (coeffA j k)) * Polynomial.X ^ k).coeff (j : ℕ) = 0 := by
      intro k _ hkj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hkj.symm]
    rw [Finset.sum_eq_single (j : ℕ) hsingle (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, hcoeffA_top, hψ i j]
  -- Show M.det ≠ 0 by computing its coefficient at D := ∑ j : Fin (d₀ + 1), (j : ℕ)!
  let D : ℕ := ∑ j : Fin (d₀ + 1), (j : ℕ)
  have hdet_coeff : M.det.coeff D = 1 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hsingle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (d₀ + 1)))), σ ≠ 1 →
        (Equiv.Perm.sign σ • ∏ j : Fin (d₀ + 1), M (σ j) j).coeff D = 0 := by
      intro σ _ hσ1
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
      obtain ⟨_, hcoeff⟩ := poly_prod_coeff_sum_deg Finset.univ (fun j => M (σ j) j)
        (fun j => (j : ℕ)) (fun j _ => hM_deg (σ j) j)
      change ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ j : Fin (d₀ + 1), M (σ j) j).coeff D = 0
      rw [hcoeff]
      have hex_ne : ∃ j : Fin (d₀ + 1), σ j ≠ j := by
        by_contra hall
        push_neg at hall
        exact hσ1 (Equiv.ext hall)
      obtain ⟨j₀, hj₀⟩ := hex_ne
      have hprod0 : (∏ j : Fin (d₀ + 1), (M (σ j) j).coeff (j : ℕ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hM_top, if_neg hj₀])
      rw [hprod0, mul_zero]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (d₀ + 1))) hsingle
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [map_one, one_smul]
    obtain ⟨_, hcoeff⟩ := poly_prod_coeff_sum_deg Finset.univ (fun j => M j j)
      (fun j => (j : ℕ)) (fun j _ => hM_deg j j)
    change (∏ j : Fin (d₀ + 1), M j j).coeff D = 1
    rw [hcoeff]
    exact Finset.prod_eq_one fun j _ => by rw [hM_top, if_pos rfl]
  have hdet_ne : M.det ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hdet_coeff; norm_num at hdet_coeff
  -- Yet M.det vanishes at infinitely many small real t!
  have heval_zero : ∀ k : ℕ, M.det.eval ((r / (2 * (‖y‖ + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
    intro k
    let t : ℂ := ((r / (2 * (‖y‖ + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ)
    have hball_mem : x₀ + t • y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have ht_pos : 0 < r / (2 * (‖y‖ + 1) * ((k : ℝ) + 1)) := by positivity
      calc
        ‖t • y‖ ≤ ‖t‖ * ‖y‖ := norm_smul_le t y
        _ = (r / (2 * (‖y‖ + 1) * ((k : ℝ) + 1))) * ‖y‖ := by
          dsimp only [t]; rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ < r := by
          have h1 : ‖y‖ < ‖y‖ + 1 := lt_add_one ‖y‖
          have h2 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hden : 0 < 2 * (‖y‖ + 1) * ((k : ℝ) + 1) := by positivity
          have h3 : ‖y‖ < 2 * (‖y‖ + 1) * ((k : ℝ) + 1) := by nlinarith [norm_nonneg y]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          exact mul_lt_mul_of_pos_left h3 hrpos
    obtain ⟨c, ⟨j₀, hj₀⟩, hc_sum⟩ := hball hball_mem
    have hM_eval : M.map (Polynomial.evalRingHom t) =
        Matrix.of fun (i j : Fin (d₀ + 1)) => ψ i ((x₀ + t • y) ^ (j : ℕ)) := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, hpow_expand, map_sum]
      dsimp only [M]
      rw [Matrix.of_apply, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_smul, smul_eq_mul, mul_comm]
    have hmv : Matrix.mulVec (M.map (Polynomial.evalRingHom t)) c = 0 := by
      ext i
      rw [hM_eval]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have : ∑ j : Fin (d₀ + 1), ψ i ((x₀ + t • y) ^ (j : ℕ)) * c j =
          ψ i (∑ j : Fin (d₀ + 1), c j • (x₀ + t • y) ^ (j : ℕ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [this, hc_sum, map_zero]
    have hdet0 : (M.map (Polynomial.evalRingHom t)).det = 0 := by
      by_contra hne0
      have h0 := Matrix.eq_zero_of_mulVec_eq_zero hne0 hmv
      exact hj₀ (congrFun h0 j₀)
    change ((Polynomial.evalRingHom t).mapMatrix M).det = 0 at hdet0
    rw [← RingHom.map_det (Polynomial.evalRingHom t) M] at hdet0
    exact hdet0
  -- Contradiction: a nonzero polynomial has only finitely many roots!
  let seq : ℕ → ℂ := fun k => ((r / (2 * (‖y‖ + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp only [seq, Complex.ofReal_re] at hre
    have h1 : 2 * (‖y‖ + 1) * ((a : ℝ) + 1) = 2 * (‖y‖ + 1) * ((b : ℝ) + 1) := by
      have ha_pos : 0 < 2 * (‖y‖ + 1) * ((a : ℝ) + 1) := by positivity
      have hb_pos : 0 < 2 * (‖y‖ + 1) * ((b : ℝ) + 1) := by positivity
      have := (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp hre
      nlinarith
    have h2 : (a : ℝ) = (b : ℝ) := by nlinarith [norm_nonneg y]
    exact Nat.cast_injective h2
  have hsub_roots : Set.range seq ⊆ (M.det.roots.toFinset : Set ℂ) := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdet_ne]
    exact heval_zero k
  exact Set.infinite_range_of_injective hseq_inj ((Finset.finite_toSet _).subset hsub_roots)

/-- Idealizer subalgebra `{a ∈ A | ∀ m ∈ M, m * a ∈ M}` for a closed maximal left ideal `M`. -/
private structure Idealizer {A : Type} [Semiring A] (M : Ideal A) where
  val : A
  mem_mul : ∀ m ∈ M, m * val ∈ M

private lemma Idealizer.ext {A : Type} [Semiring A] {M : Ideal A} {a b : Idealizer M}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

/-- **Schur + Gelfand–Mazur for simple Banach modules**: For any maximal left ideal `M` of a
unital complex Banach algebra `A`, every `A`-linear endomorphism of `A ⧸ M` is scalar
multiplication by some `z ∈ ℂ`. -/
private lemma end_simple_eq_smul {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (M : Ideal A) (hM : M.IsMaximal) (φ : (A ⧸ M) →ₗ[A] (A ⧸ M)) :
    ∃ z : ℂ, ∀ x : A ⧸ M, φ x = z • x := by
  -- Construct the Banach algebra Idealizer M, and its closed two-sided ideal M_D, then D ⧸ M_D ≅ ℂ!
  have hM_closed : IsClosed (M : Set A) := hM.isClosed
  letI : Ring (Idealizer M) :=
    { add := fun a b => ⟨a.val + b.val, fun m hm => by rw [mul_add]; exact M.add_mem (a.mem_mul m hm) (b.mem_mul m hm)⟩
      zero := ⟨0, fun m _ => by rw [mul_zero]; exact M.zero_mem⟩
      neg := fun a => ⟨-a.val, fun m hm => by rw [mul_neg]; exact M.neg_mem (a.mem_mul m hm)⟩
      mul := fun a b => ⟨a.val * b.val, fun m hm => by rw [← mul_assoc]; exact b.mem_mul _ (a.mem_mul m hm)⟩
      one := ⟨1, fun m hm => by rw [mul_one]; exact hm⟩
      add_assoc := fun a b c => Idealizer.ext (add_assoc a.val b.val c.val)
      zero_add := fun a => Idealizer.ext (zero_add a.val)
      add_zero := fun a => Idealizer.ext (add_zero a.val)
      nsmul := fun n a => ⟨n • a.val, fun m hm => by
        rw [mul_smul_comm]; exact M.nsmul_mem (a.mem_mul m hm) n⟩
      nsmul_zero := fun a => Idealizer.ext (zero_nsmul a.val)
      nsmul_succ := fun n a => Idealizer.ext (succ_nsmul a.val n)
      zsmul := fun z a => ⟨z • a.val, fun m hm => by
        rw [mul_smul_comm]; exact M.toAddSubgroup.zsmul_mem (a.mem_mul m hm) z⟩
      zsmul_zero' := fun a => Idealizer.ext (zero_zsmul a.val)
      zsmul_succ' := fun n a => Idealizer.ext (by
        change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
        push_cast; rw [add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Idealizer.ext (by
        change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
        rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
      neg_add_cancel := fun a => Idealizer.ext (neg_add_cancel a.val)
      add_comm := fun a b => Idealizer.ext (add_comm a.val b.val)
      mul_assoc := fun a b c => Idealizer.ext (mul_assoc a.val b.val c.val)
      one_mul := fun a => Idealizer.ext (one_mul a.val)
      mul_one := fun a => Idealizer.ext (mul_one a.val)
      left_distrib := fun a b c => Idealizer.ext (mul_add a.val b.val c.val)
      right_distrib := fun a b c => Idealizer.ext (add_mul a.val b.val c.val)
      zero_mul := fun a => Idealizer.ext (zero_mul a.val)
      mul_zero := fun a => Idealizer.ext (mul_zero a.val) }
  letI : NormedRing (Idealizer M) :=
    { (inferInstance : Ring (Idealizer M)) with
      norm := fun a => ‖a.val‖
      dist := fun a b => ‖a.val - b.val‖
      dist_self := fun a => by simp
      dist_comm := fun a b => norm_sub_rev a.val b.val
      dist_triangle := fun a b c => norm_sub_le_norm_sub_add_norm_sub a.val b.val c.val
      eq_of_dist_eq_zero := fun {a b} h => Idealizer.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
      dist_eq := fun a b => by
        change ‖a.val - b.val‖ = ‖-a.val + b.val‖
        rw [← neg_sub, norm_neg, neg_add_eq_sub]
      norm_mul_le := fun a b => norm_mul_le a.val b.val }
  letI : Algebra ℂ (Idealizer M) :=
    { algebraMap :=
        { toFun := fun z => ⟨algebraMap ℂ A z, fun m hm => by
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Algebra.smul_def]
            exact M.mul_mem_left _ hm⟩
          map_one' := Idealizer.ext (map_one _)
          map_mul' := fun z w => Idealizer.ext (map_mul _ z w)
          map_zero' := Idealizer.ext (map_zero _)
          map_add' := fun z w => Idealizer.ext (map_add _ z w) }
      smul := fun z a => ⟨z • a.val, fun m hm => by
        rw [mul_smul_comm, Algebra.smul_def]
        exact M.mul_mem_left _ (a.mem_mul m hm)⟩
      commutes' := fun z a => Idealizer.ext (Algebra.commutes z a.val)
      smul_def' := fun z a => Idealizer.ext (Algebra.smul_def z a.val) }
  letI : NormedAlgebra ℂ (Idealizer M) :=
    { (inferInstance : Algebra ℂ (Idealizer M)) with
      norm_smul_le := fun z a => norm_smul_le z a.val }
  have : CompleteSpace (Idealizer M) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have huA : CauchySeq (fun n => (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by
        have h := hN m hm n hn
        change ‖(u m).val - (u n).val‖ < ε at h
        rwa [dist_eq_norm]⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete huA
    have hL_mul : ∀ m ∈ M, m * L ∈ M := fun m hm =>
      hM_closed.mem_of_tendsto ((continuous_const.mul continuous_id).continuousAt.tendsto.comp hL)
        (Filter.Eventually.of_forall fun n => (u n).mem_mul m hm)
    refine ⟨⟨L, hL_mul⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    exact ⟨N, fun n hn => by have h := hN n hn; rw [dist_eq_norm] at h; exact h⟩
  -- M_D = {a : Idealizer M | a.val ∈ M} is a closed two-sided ideal of Idealizer M!
  let MD : Ideal (Idealizer M) :=
    { carrier := {a : Idealizer M | a.val ∈ M}
      add_mem' := fun ha hb => M.add_mem ha hb
      zero_mem' := M.zero_mem
      smul_mem' := fun c _ ha => M.mul_mem_left c.val ha }
  haveI : MD.IsTwoSided := ⟨fun {a} b ha => b.mem_mul a.val ha⟩
  haveI : IsClosed (MD : Set (Idealizer M)) := by
    have hcont : Continuous (fun a : Idealizer M => a.val) := by
      refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hab => ?_⟩
      change ‖b.val - a.val‖ < ε at hab
      rwa [dist_eq_norm]
    exact hM_closed.preimage hcont
  let _ : SeminormedAddCommGroup (Idealizer M ⧸ MD) := Submodule.Quotient.seminormedAddCommGroup MD
  let _ : NormedAddCommGroup (Idealizer M ⧸ MD) := Submodule.Quotient.normedAddCommGroup MD
  let _ : NormedRing (Idealizer M ⧸ MD) :=
    { (inferInstance : Ring (Idealizer M ⧸ MD)),
      (inferInstance : NormedAddCommGroup (Idealizer M ⧸ MD)) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := fun x y => le_of_forall_pos_le_add fun ε hε => by
        have hcont := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
          Metric.nhds_basis_ball).mp (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
        simp only [Set.mem_prod, Metric.mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
        rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
        obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
        obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
        simp only [dist, abs_sub_lt_iff] at h
        specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le MD a]⟩
          ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le MD b]⟩
        calc
          ‖Submodule.Quotient.mk (p := MD) a * Submodule.Quotient.mk (p := MD) b‖
              = ‖Submodule.Quotient.mk (p := MD) (a * b)‖ := rfl
          _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le MD (a * b)
          _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
          _ ≤ ‖Submodule.Quotient.mk (p := MD) a‖ * ‖Submodule.Quotient.mk (p := MD) b‖ + ε :=
              (sub_lt_iff_lt_add'.mp h.1).le }
  let _ : NormedAlgebra ℂ (Idealizer M ⧸ MD) :=
    { Submodule.Quotient.normedSpace MD ℂ, Ideal.Quotient.algebra ℂ with }
  haveI : Nontrivial (Idealizer M ⧸ MD) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1MD : (1 : Idealizer M) ∈ MD := (Ideal.Quotient.eq_zero_iff_mem).mp h10
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    exact h1MD
  -- Every nonzero element of Idealizer M ⧸ MD is a two-sided unit (Schur's lemma)!
  have hunit_of_ne_zero : ∀ u : Idealizer M ⧸ MD, u ≠ 0 → IsUnit u := by
    have hleft_inv : ∀ u : Idealizer M ⧸ MD, u ≠ 0 → ∃ v : Idealizer M ⧸ MD, v * u = 1 := by
      intro u hu
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective u
      have hd_notM : d.val ∉ M := fun hm => hu (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      have hMlt : M < M ⊔ Ideal.span ({d.val} : Set A) :=
        lt_of_le_of_ne le_sup_left fun heq => by
          have hmem : d.val ∈ M ⊔ Ideal.span ({d.val} : Set A) :=
            Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
          rw [← heq] at hmem
          exact hd_notM hmem
      have htop : M ⊔ Ideal.span ({d.val} : Set A) = ⊤ := hM.out.2 _ hMlt
      have h1 : (1 : A) ∈ M ⊔ Ideal.span ({d.val} : Set A) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨m, hmM, w, hw, hmw⟩ := h1
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨b, rfl⟩ := hw
      have hbd : 1 - b * d.val ∈ M := by
        have : 1 - b * d.val = m := by
          change m + b * d.val = 1 at hmw
          rw [← hmw]; abel
        rw [this]; exact hmM
      -- Show b ∈ Idealizer M!
      have hb_id : ∀ x ∈ M, x * b ∈ M := by
        intro x hxM
        -- Consider left ideal K := {c ∈ A | c * d.val ∈ M}; M ≤ K and d.val ∉ M.
        -- Since m + b * d.val = 1, (x * b) * d.val = x * (1 - m) = x - x * m ∈ M!
        have hxbd : (x * b) * d.val ∈ M := by
          have : (x * b) * d.val = x - x * (1 - b * d.val) := by
            rw [mul_sub, mul_one, mul_assoc]; abel
          rw [this]
          exact M.sub_mem hxM (M.mul_mem_left x hbd)
        -- If x * b ∉ M, then M ⊔ A*(x*b) = ⊤ so 1 = m' + c*(x*b); multiplying on right by d.val gives d.val ∈ M, contradiction!
        by_contra hxb_notM
        have hlt2 : M < M ⊔ Ideal.span ({x * b} : Set A) :=
          lt_of_le_of_ne le_sup_left fun heq => by
            have hmem : x * b ∈ M ⊔ Ideal.span ({x * b} : Set A) :=
              Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
            rw [← heq] at hmem
            exact hxb_notM hmem
        have htop2 : M ⊔ Ideal.span ({x * b} : Set A) = ⊤ := hM.out.2 _ hlt2
        have h1' : (1 : A) ∈ M ⊔ Ideal.span ({x * b} : Set A) := htop2 ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1'
        obtain ⟨m', hm'M, w', hw', hm'w'⟩ := h1'
        rw [Submodule.mem_span_singleton] at hw'
        obtain ⟨c, rfl⟩ := hw'
        have hdM : d.val ∈ M := by
          have := congrArg (· * d.val) hm'w'
          change (m' + c * (x * b)) * d.val = 1 * d.val at this
          rw [one_mul, add_mul, mul_assoc] at this
          rw [← this]
          exact M.add_mem (d.mem_mul m' hm'M) (M.mul_mem_left c hxbd)
        exact hd_notM hdM
      let b' : Idealizer M := ⟨b, hb_id⟩
      refine ⟨Ideal.Quotient.mk MD b', ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk MD), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      change b * d.val + -(1 : A) ∈ M
      rw [← sub_eq_add_neg]
      have : b * d.val - 1 = -(1 - b * d.val) := by abel
      rw [this]
      exact M.neg_mem hbd
    intro u hu
    obtain ⟨v, hvu⟩ := hleft_inv u hu
    have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hvu, h0, zero_mul])
    obtain ⟨w, hwv⟩ := hleft_inv v hv_ne
    have hwu : w = u := by
      calc w = w * 1 := (mul_one w).symm
        _ = w * (v * u) := by rw [hvu]
        _ = (w * v) * u := (mul_assoc w v u).symm
        _ = 1 * u := by rw [hwv]
        _ = u := one_mul u
    have huv : u * v = 1 := by rwa [hwu] at hwv
    exact ⟨⟨u, v, huv, hvu⟩, rfl⟩
  -- Represent φ(1 + M) = a + M, show a ∈ Idealizer M, and apply spectrum.nonempty!
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective M (φ (Submodule.Quotient.mk (1 : A)))
  have ha_id : ∀ m ∈ M, m * a ∈ M := by
    intro m hmM
    have h0 : Submodule.Quotient.mk (p := M) (m * a) = 0 := by
      calc
        Submodule.Quotient.mk (p := M) (m * a)
            = m • Submodule.Quotient.mk (p := M) a := rfl
        _ = m • φ (Submodule.Quotient.mk (1 : A)) := by rw [ha]
        _ = φ (m • Submodule.Quotient.mk (1 : A)) := (φ.map_smul m _).symm
        _ = φ (Submodule.Quotient.mk (p := M) m) := by
          congr 1; change Submodule.Quotient.mk (p := M) (m * 1) = _; rw [mul_one]
        _ = φ 0 := by rw [(Submodule.Quotient.mk_eq_zero M).mpr hmM]
        _ = 0 := map_zero φ
    exact (Submodule.Quotient.mk_eq_zero M).mp h0
  let d : Idealizer M := ⟨a, ha_id⟩
  let u : Idealizer M ⧸ MD := Ideal.Quotient.mk MD d
  obtain ⟨z, hz⟩ := spectrum.nonempty u
  have hnotu : ¬ IsUnit (algebraMap ℂ (Idealizer M ⧸ MD) z - u) := spectrum.mem_iff.mp hz
  have hzero : algebraMap ℂ (Idealizer M ⧸ MD) z - u = 0 := by
    by_contra hne
    exact hnotu (hunit_of_ne_zero _ hne)
  have hu_eq : u = algebraMap ℂ (Idealizer M ⧸ MD) z := (sub_eq_zero.mp hzero).symm
  have ha_sub : a - algebraMap ℂ A z ∈ M := by
    have hmem : d - algebraMap ℂ (Idealizer M) z ∈ MD := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hu_eq
    change a + -(algebraMap ℂ A z) ∈ M at hmem
    rwa [← sub_eq_add_neg] at hmem
  refine ⟨z, fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M x
  calc
    φ (Submodule.Quotient.mk (p := M) b)
        = φ (b • Submodule.Quotient.mk (p := M) (1 : A)) := by
          congr 1; change Submodule.Quotient.mk (p := M) b = Submodule.Quotient.mk (p := M) (b * 1); rw [mul_one]
    _ = b • φ (Submodule.Quotient.mk (p := M) (1 : A)) := φ.map_smul b _
    _ = b • Submodule.Quotient.mk (p := M) a := by rw [ha]
    _ = Submodule.Quotient.mk (p := M) (b * a) := rfl
    _ = Submodule.Quotient.mk (p := M) (z • b) := by
      rw [Submodule.Quotient.eq]
      have hdiff : b * a - z • b = b * (a - algebraMap ℂ A z) := by
        rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
      rw [hdiff]
      exact M.mul_mem_left b ha_sub
    _ = z • Submodule.Quotient.mk (p := M) b := rfl

/-- **Jacobson Density Theorem** for a simple Banach module `E = A ⧸ M`: for any `ℂ`-linearly
independent tuple `v : Fin k → A ⧸ M` and any targets `w : Fin k → A ⧸ M`, there exists `a : A`
with `∀ i, a • v i = w i`. -/
private lemma jacobson_density_simple {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (M : Ideal A) (hM : M.IsMaximal) :
    ∀ (k : ℕ) (v w : Fin k → A ⧸ M), LinearIndependent ℂ v →
      ∃ a : A, ∀ i : Fin k, a • v i = w i := by
  classical
  -- First prove: any nonzero element of A ⧸ M generates A ⧸ M as an A-module!
  have hsimple : ∀ x : A ⧸ M, x ≠ 0 → ∀ y : A ⧸ M, ∃ a : A, a • x = y := by
    intro x hx y
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M x
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective M y
    have hb_notM : b ∉ M := fun hm => hx ((Submodule.Quotient.mk_eq_zero M).mpr hm)
    have hMlt : M < M ⊔ Ideal.span ({b} : Set A) :=
      lt_of_le_of_ne le_sup_left fun heq =>
        hb_notM (heq.symm ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have htop : M ⊔ Ideal.span ({b} : Set A) = ⊤ := hM.out.2 _ hMlt
    have hc : c ∈ M ⊔ Ideal.span ({b} : Set A) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hc
    obtain ⟨m, hmM, w, hw, hmc⟩ := hc
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨a, rfl⟩ := hw
    refine ⟨a, ?_⟩
    change Submodule.Quotient.mk (p := M) (a * b) = Submodule.Quotient.mk (p := M) c
    rw [Submodule.Quotient.eq]
    have : a * b - c = -m := by change m + a * b = c at hmc; rw [← hmc]; abel
    rw [this]
    exact M.neg_mem hmM
  -- Core separation lemma: given linearly independent v_0, ..., v_{k-1} and u ∉ span(v),
  -- there exists b : A with ∀ j, b • v j = 0 and b • u ≠ 0!
  have hsep : ∀ (k : ℕ) (v : Fin k → A ⧸ M) (u : A ⧸ M),
      u ∉ Submodule.span ℂ (Set.range v) →
      ∃ b : A, (∀ j : Fin k, b • v j = 0) ∧ b • u ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro v u hu
      refine ⟨1, fun j => Fin.elim0 j, ?_⟩
      rw [one_smul]
      intro hu0
      exact hu (hu0 ▸ Submodule.zero_mem _)
    | succ m ih =>
      intro v u hu
      by_contra hnone
      push_neg at hnone
      let v' : Fin m → A ⧸ M := fun j => v j.castSucc
      let vm : A ⧸ M := v (Fin.last m)
      -- First check if vm ∈ span(v'); if so, u ∉ span(v'), apply ih directly!
      by_cases hvm_mem : vm ∈ Submodule.span ℂ (Set.range v')
      · have hu_not' : u ∉ Submodule.span ℂ (Set.range v') := fun hmem =>
          hu (Submodule.span_mono (Set.range_comp_subset_range Fin.castSucc v) hmem)
        obtain ⟨b, hbv', hbu⟩ := ih v' u hu_not'
        have hbvm : b • vm = 0 := by
          -- b • _ vanishes on span ℂ (Set.range v')!
          let ker_b : Submodule ℂ (A ⧸ M) :=
            { carrier := {x : A ⧸ M | b • x = 0}
              add_mem' := fun ha hb => by change b • (_ + _) = 0; rw [smul_add, ha, hb, add_zero]
              zero_mem' := smul_zero b
              smul_mem' := fun c x hx => by
                change b • (c • x) = 0
                rw [smul_comm, hx, smul_zero] }
          have hsub : Submodule.span ℂ (Set.range v') ≤ ker_b := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact hbv' j
          exact hsub hvm_mem
        have hbv_all : ∀ j : Fin (m + 1), b • v j = 0 :=
          Fin.lastCases hbvm hbv'
        exact hbu (hnone b hbv_all)
      · -- Now vm ∉ span(v'): by IH, I := {b | ∀ j, b • v' j = 0} satisfies I • vm = A ⧸ M!
        obtain ⟨b₀, hb₀v', hb₀vm⟩ := ih v' vm hvm_mem
        have hsurj_I : ∀ x : A ⧸ M, ∃ b : A, (∀ j : Fin m, b • v' j = 0) ∧ b • vm = x := by
          intro x
          obtain ⟨c, hc⟩ := hsimple (b₀ • vm) hb₀vm x
          refine ⟨c * b₀, fun j => by rw [mul_smul, hb₀v' j, smul_zero], ?_⟩
          rwa [mul_smul]
        choose lift hlift_v' hlift_vm using hsurj_I
        have hwelldef : ∀ b₁ b₂ : A,
            (∀ j : Fin m, b₁ • v' j = 0) → (∀ j : Fin m, b₂ • v' j = 0) →
            b₁ • vm = b₂ • vm → b₁ • u = b₂ • u := by
          intro b₁ b₂ h1 h2 hvm_eq
          have hsub_all : ∀ j : Fin (m + 1), (b₁ - b₂) • v j = 0 :=
            Fin.lastCases (by rw [sub_smul, sub_eq_zero]; exact hvm_eq)
              (fun j => by rw [sub_smul, h1 j, h2 j, sub_self])
          have := hnone (b₁ - b₂) hsub_all
          rw [sub_smul, sub_eq_zero] at this
          exact this
        let φ : (A ⧸ M) →ₗ[A] (A ⧸ M) :=
          { toFun := fun x => lift x • u
            map_add' := fun x y => by
              have h1 : ∀ j : Fin m, (lift x + lift y) • v' j = 0 := fun j => by
                rw [add_smul, hlift_v' x j, hlift_v' y j, add_zero]
              have h2 : (lift x + lift y) • vm = lift (x + y) • vm := by
                rw [add_smul, hlift_vm x, hlift_vm y, hlift_vm (x + y)]
              rw [← add_smul]
              exact (hwelldef _ _ h1 (hlift_v' (x + y)) h2).symm
            map_smul' := fun a x => by
              have h1 : ∀ j : Fin m, (a * lift x) • v' j = 0 := fun j => by
                rw [mul_smul, hlift_v' x j, smul_zero]
              have h2 : (a * lift x) • vm = lift (a • x) • vm := by
                rw [mul_smul, hlift_vm x, hlift_vm (a • x)]
              simp only [RingHom.id_apply]
              rw [← mul_smul]
              exact (hwelldef _ _ h1 (hlift_v' (a • x)) h2).symm }
        obtain ⟨z, hz⟩ := end_simple_eq_smul M hM φ
        -- Then every b killing v' also kills u - z • vm!
        have hu_sub_not : u - z • vm ∉ Submodule.span ℂ (Set.range v') := by
          intro hmem
          apply hu
          have hvm_in : vm ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨Fin.last m, rfl⟩
          have hmem' : u - z • vm ∈ Submodule.span ℂ (Set.range v) :=
            Submodule.span_mono (Set.range_comp_subset_range Fin.castSucc v) hmem
          have : u = (u - z • vm) + z • vm := by abel
          rw [this]
          exact Submodule.add_mem _ hmem' (Submodule.smul_mem _ z hvm_in)
        obtain ⟨b, hbv', hbu_sub⟩ := ih v' (u - z • vm) hu_sub_not
        apply hbu_sub
        have hbu_eq : b • u = φ (b • vm) :=
          hwelldef b (lift (b • vm)) hbv' (hlift_v' (b • vm)) (hlift_vm (b • vm)).symm
        rw [smul_sub, hbu_eq, hz (b • vm), smul_comm, sub_self]
  -- Deduce full Jacobson density from hsep + hsimple!
  intro k v w hli
  have heach : ∀ i : Fin k, ∃ a : A, a • v i = w i ∧ ∀ j : Fin k, j ≠ i → a • v j = 0 := by
    intro i
    -- Reindex Fin k \ {i} by Fin (k - 1) via i.succAbove!
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      let v' : Fin m → A ⧸ M := fun j => v (i.succAbove j)
      have hnot_mem : v i ∉ Submodule.span ℂ (Set.range v') := by
        intro hmem
        have hrange : Set.range v' = v '' {j : Fin (m + 1) | j ≠ i} := by
          ext x
          simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq, v']
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨i.succAbove j, i.succAbove_ne j, rfl⟩
          · rintro ⟨j, hji, rfl⟩
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
            exact ⟨j', rfl⟩
        rw [hrange] at hmem
        exact hli.notMem_span_image (by simp : i ∉ {j : Fin (m + 1) | j ≠ i}) hmem
      obtain ⟨b, hbv', hbvi⟩ := hsep m v' (v i) hnot_mem
      obtain ⟨c, hc⟩ := hsimple (b • v i) hbvi (w i)
      refine ⟨c * b, ?_, fun j hji => ?_⟩
      · rwa [mul_smul]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
        rw [mul_smul, hbv' j', smul_zero]
  choose a ha_self ha_other using heach
  refine ⟨∑ i : Fin k, a i, fun j => ?_⟩
  rw [Finset.sum_smul]
  rw [Finset.sum_eq_single j (fun i _ hij => ha_other i j hij.symm)
    (fun h => absurd (Finset.mem_univ j) h)]
  exact ha_self j

/-- Vandermonde nonvanishing helper: if `c : Fin m → ℂ` satisfies
`∀ i : Fin m, ∑ j : Fin m, c j * (i : ℂ) ^ (j : ℕ) = 0`, then `c = 0`. -/
private lemma vandermonde_zero_of_eval_zero {m : ℕ} (c : Fin m → ℂ)
    (h : ∀ i : Fin m, ∑ j : Fin m, c j * ((i : ℕ) : ℂ) ^ (j : ℕ) = 0) : c = 0 := by
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde (fun i : Fin m => ((i : ℕ) : ℂ))
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    have hne : ((j : ℕ) : ℂ) ≠ ((i : ℕ) : ℂ) := by
      intro heq
      exact hlt.ne' (Fin.ext (Nat.cast_injective heq))
    exact sub_ne_zero.mpr hne
  have hmv : Matrix.mulVec V c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, Pi.zero_apply]
    simpa [mul_comm] using h i
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmv

/-- Every primitive ideal `P_M = ann_A(A ⧸ M)` with `A ⧸ M` finite-dimensional is a maximal
two-sided ideal of `A`! -/
private lemma primitive_isMaximal_twoSided {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (M : Ideal A) (hM : M.IsMaximal) [Module.Finite ℂ (A ⧸ M)]
    (J : Ideal A) [J.IsTwoSided]
    (hPM_lt : ({a : A | ∀ x : A ⧸ M, a • x = 0} : Set A) ⊂ (J : Set A)) :
    J = ⊤ := by
  classical
  -- Let b : Fin n → A ⧸ M be a ℂ-basis of A ⧸ M (n > 0 since M ≠ ⊤)
  let E := A ⧸ M
  let n : ℕ := Module.finrank ℂ E
  let b : Module.Basis (Fin n) ℂ E := Module.finBasis ℂ E
  have hPM_le : ∀ a : A, (∀ x : E, a • x = 0) → a ∈ J := fun a ha => hPM_lt.1 ha
  obtain ⟨a₀, ha₀J, ha₀_not⟩ := Set.exists_of_ssubset hPM_lt
  simp only [Set.mem_setOf_eq, not_forall] at ha₀_not
  obtain ⟨x₀, hx₀⟩ := ha₀_not
  -- Show for EVERY i : Fin n, there exists e_i ∈ J acting as projection onto b i!
  have hproj : ∀ i : Fin n, ∃ e ∈ J, ∀ j : Fin n, e • b j = if j = i then b i else 0 := by
    intro i
    -- By Jacobson density: pick u ∈ A with u • (a₀ • x₀) = b i, and v ∈ A with v • b j = if j = i then x₀ else 0!
    have hli_one : LinearIndependent ℂ (fun _ : Fin 1 => a₀ • x₀) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      rw [Fin.eq_zero k]
      have h0 : g 0 • (a₀ • x₀) = 0 := by simpa using hg
      exact (smul_eq_zero.mp h0).resolve_right hx₀
    obtain ⟨u, hu⟩ := jacobson_density_simple M hM 1 (fun _ => a₀ • x₀) (fun _ => b i) hli_one
    obtain ⟨v, hv⟩ := jacobson_density_simple M hM n b (fun j => if j = i then x₀ else 0) b.linearIndependent
    refine ⟨u * a₀ * v, ?_, fun j => ?_⟩
    · exact Ideal.mul_mem_right v J (J.mul_mem_left u ha₀J)
    · rw [mul_smul, mul_smul, hv j]
      by_cases hji : j = i
      · rw [if_pos hji, if_pos hji]
        exact hu 0
      · rw [if_neg hji, if_neg hji, smul_zero, smul_zero]
  choose e heJ he_act using hproj
  let s : A := ∑ i : Fin n, e i
  have hsJ : s ∈ J := Submodule.sum_mem J fun i _ => heJ i
  have h1sub : ∀ x : E, (1 - s) • x = 0 := by
    intro x
    rw [← b.sum_repr x, sub_smul, one_smul, Finset.smul_sum]
    have hse : ∀ j : Fin n, s • b j = b j := fun j => by
      dsimp only [s]
      rw [Finset.sum_smul]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [he_act i j, if_neg hij.symm])
        (fun h => absurd (Finset.mem_univ j) h)]
      rw [he_act j j, if_pos rfl]
    have hsm : ∀ j : Fin n, s • ((b.repr x j) • b j) = (b.repr x j) • b j := fun j => by
      rw [smul_comm, hse j]
    simp_rw [hsm, sub_self]
  have h1subJ : 1 - s ∈ J := hPM_le (1 - s) h1sub
  rw [Ideal.eq_top_iff_one]
  simpa using J.add_mem h1subJ hsJ

end OMA.P_dales_zelazko_sinclair_tullo

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A _ _ _ hss hNoeth
  -- Step 1: Uniform Kaplansky degree bound d₀
  have halg : ∀ x : A, ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval x p = 0 :=
    fun x => OMA.P_dales_zelazko_sinclair_tullo.exists_nonzero_poly_aeval_zero x
  obtain ⟨d₀, hdeg⟩ := OMA.P_dales_zelazko_sinclair_tullo.exists_uniform_deg_bound halg
  -- Step 2: Every simple left A-module A ⧸ M has finrank ℂ (A ⧸ M) ≤ d₀!
  have hsimple_fin : ∀ (M : Ideal A), M.IsMaximal → Module.Finite ℂ (A ⧸ M) := by
    intro M hM
    by_contra hinf
    -- If A ⧸ M is infinite-dimensional, construct d₀ + 1 linearly independent vectors!
    have hli_ex : ∀ k : ℕ, ∃ v : Fin k → A ⧸ M, LinearIndependent ℂ v := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ m ih =>
        obtain ⟨v, hv⟩ := ih
        have hnot_top : Submodule.span ℂ (Set.range v) ≠ ⊤ := by
          intro htop
          apply hinf
          rw [Module.finite_def, ← htop]
          exact Submodule.fg_span (Set.finite_range v)
        have hex_u : ∃ u : A ⧸ M, u ∉ Submodule.span ℂ (Set.range v) := by
          by_contra hall
          push_neg at hall
          exact hnot_top (eq_top_iff.mpr fun x _ => hall x)
        obtain ⟨u, hu⟩ := hex_u
        refine ⟨Fin.snoc v u, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hclast : c (Fin.last m) = 0 := by
          by_contra hne
          apply hu
          have hu_eq : u = -(c (Fin.last m))⁻¹ • ∑ i : Fin m, c i.castSucc • v i := by
            have h1 : c (Fin.last m) • u = - ∑ i : Fin m, c i.castSucc • v i :=
              eq_neg_of_add_eq_zero_right hc
            have h2 := congrArg ((c (Fin.last m))⁻¹ • ·) h1
            simpa [smul_smul, inv_mul_cancel₀ hne, smul_neg] using h2
          rw [hu_eq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [hclast, zero_smul, add_zero] at hc
        have hrest : ∀ i : Fin m, c i.castSucc = 0 :=
          (Fintype.linearIndependent_iff.mp hv) (fun i => c i.castSucc) hc
        exact Fin.lastCases hclast hrest
    obtain ⟨v, hv⟩ := hli_ex (d₀ + 1)
    obtain ⟨y, hy⟩ := OMA.P_dales_zelazko_sinclair_tullo.jacobson_density_simple M hM (d₀ + 1)
      v (fun i => ((i : ℕ) : ℂ) • v i) hv
    obtain ⟨c, ⟨j₀, hj₀⟩, hc_sum⟩ := hdeg y
    have hypow : ∀ (m : ℕ) (i : Fin (d₀ + 1)), (y ^ m) • v i = (((i : ℕ) : ℂ) ^ m) • v i := by
      intro m i
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, hy i, smul_smul, pow_succ]
    have heval : ∀ i : Fin (d₀ + 1), ∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ) = 0 := by
      intro i
      have hact : (∑ j : Fin (d₀ + 1), c j • y ^ (j : ℕ)) • v i = 0 := by
        rw [hc_sum, zero_smul]
      rw [Finset.sum_smul] at hact
      have hsimp : (∑ j : Fin (d₀ + 1), (c j • y ^ (j : ℕ)) • v i) =
          (∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ)) • v i := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_assoc, hypow j i, smul_smul]
      rw [hsimp] at hact
      exact (smul_eq_zero.mp hact).resolve_right (hv.ne_zero i)
    have hc0 := OMA.P_dales_zelazko_sinclair_tullo.vandermonde_zero_of_eval_zero c heval
    exact hj₀ (congrFun hc0 j₀)
  -- Step 3: Define primitive ideals P_M := ann_A(A ⧸ M) and prove there are at most d₀ of them!
  let primIdeal : (M : Ideal A) → Ideal A := fun M =>
    { carrier := {a : A | ∀ x : A ⧸ M, a • x = 0}
      add_mem' := fun ha hb x => by change (_ + _) • x = 0; rw [add_smul, ha x, hb x, add_zero]
      zero_mem' := fun x => zero_smul A x
      smul_mem' := fun c a ha x => by change (c * a) • x = 0; rw [mul_smul, ha x, smul_zero] }
  have hprim_ts : ∀ M : Ideal A, (primIdeal M).IsTwoSided := fun M =>
    ⟨fun {a} b ha x => by change (a * b) • x = 0; rw [mul_smul]; exact ha (b • x)⟩
  have hprim_le : ∀ M : Ideal A, primIdeal M ≤ M := fun M a ha => by
    have h0 : a • Submodule.Quotient.mk (p := M) (1 : A) = 0 := ha _
    change Submodule.Quotient.mk (p := M) (a * 1) = 0 at h0
    rw [mul_one, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  let Prims : Set (Ideal A) := {P : Ideal A | ∃ M : Ideal A, M.IsMaximal ∧ P = primIdeal M}
  have hPrims_fin : Prims.Finite := by
    by_contra hinf
    -- Extract d₀ + 1 distinct primitive ideals P_0, ..., P_{d₀}
    have hex_tuple : ∀ k : ℕ, ∃ f : Fin k → Ideal A, Function.Injective f ∧ ∀ i, f i ∈ Prims := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ m ih =>
        obtain ⟨f, hfinj, hfmem⟩ := ih
        have hdiff_ne : (Prims \ Set.range f).Nonempty :=
          (Set.Infinite.diff hinf (Set.finite_range f)).nonempty
        obtain ⟨P, hP_mem, hP_not⟩ := hdiff_ne
        refine ⟨Fin.snoc f P, ?_, Fin.lastCases (by simpa using hP_mem) (fun i => by simpa using hfmem i)⟩
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd ⟨j', h.symm⟩ hP_not
        · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd ⟨i', h⟩ hP_not
          · simp only [Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hfinj h)
    obtain ⟨P, hPinj, hPmem⟩ := hex_tuple (d₀ + 1)
    have hP_ts : ∀ i : Fin (d₀ + 1), (P i).IsTwoSided := fun i => by
      obtain ⟨M, _, hEq⟩ := hPmem i; rw [hEq]; exact hprim_ts M
    have hP_ne_top : ∀ i : Fin (d₀ + 1), P i ≠ ⊤ := fun i htop => by
      obtain ⟨M, hM, hEq⟩ := hPmem i
      rw [hEq] at htop
      exact hM.ne_top (eq_top_iff.mpr (htop ▸ hprim_le M))
    have hP_comax : ∀ i j : Fin (d₀ + 1), i ≠ j → P i ⊔ P j = ⊤ := by
      intro i j hij
      obtain ⟨Mi, hMi, hPi⟩ := hPmem i
      haveI : Module.Finite ℂ (A ⧸ Mi) := hsimple_fin Mi hMi
      haveI : (P i ⊔ P j).IsTwoSided := by
        haveI := hP_ts i
        haveI := hP_ts j
        refine ⟨fun {a} b hab => ?_⟩
        rw [Submodule.mem_sup] at hab ⊢
        obtain ⟨x, hx, y, hy, rfl⟩ := hab
        exact ⟨x * b, Ideal.mul_mem_right b (P i) hx, y * b, Ideal.mul_mem_right b (P j) hy,
          (add_mul x y b).symm⟩
      have hssub : (P i : Set A) ⊂ ((P i ⊔ P j : Ideal A) : Set A) := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨SetLike.coe_subset_coe.mpr le_sup_left, fun heq => ?_⟩
        have hle : P j ≤ P i := fun x hx => by
          have hx' : x ∈ ((P i ⊔ P j : Ideal A) : Set A) := Submodule.mem_sup_right hx
          rwa [← heq] at hx'
        obtain ⟨Mj, hMj, hPj⟩ := hPmem j
        have : Module.Finite ℂ (A ⧸ Mj) := hsimple_fin Mj hMj
        have := hP_ts i
        by_cases hji_eq : P j = P i
        · exact hij (hPinj hji_eq.symm)
        · have hssub' : (P j : Set A) ⊂ (P i : Set A) :=
            Set.ssubset_iff_subset_ne.mpr ⟨hle, fun h => hji_eq (SetLike.coe_injective h)⟩
          have hssub'' : ({a : A | ∀ x : A ⧸ Mj, a • x = 0} : Set A) ⊂ (P i : Set A) := by
            change (primIdeal Mj : Set A) ⊂ (P i : Set A)
            rwa [← hPj]
          have : P i = ⊤ := OMA.P_dales_zelazko_sinclair_tullo.primitive_isMaximal_twoSided
            Mj hMj (P i) hssub''
          exact hP_ne_top i this
      have hssub_i : ({a : A | ∀ x : A ⧸ Mi, a • x = 0} : Set A) ⊂ ((P i ⊔ P j : Ideal A) : Set A) := by
        change (primIdeal Mi : Set A) ⊂ ((P i ⊔ P j : Ideal A) : Set A)
        rwa [← hPi]
      exact OMA.P_dales_zelazko_sinclair_tullo.primitive_isMaximal_twoSided Mi hMi (P i ⊔ P j) hssub_i
    -- Chinese Remainder Theorem: for each i, ∃ e_i with 1 - e_i ∈ P i and ∀ j ≠ i, e_i ∈ P j!
    have hcrt : ∀ i : Fin (d₀ + 1), ∃ e : A, (1 - e ∈ P i) ∧ ∀ j : Fin (d₀ + 1), j ≠ i → e ∈ P j := by
      intro i
      -- For each j ≠ i, pick x_j ∈ P i and y_j ∈ P j with x_j + y_j = 1 (so 1 - y_j ∈ P i)
      have hpair : ∀ j : Fin (d₀ + 1), j ≠ i → ∃ y : A, 1 - y ∈ P i ∧ y ∈ P j := by
        intro j hji
        have h1 : (1 : A) ∈ P i ⊔ P j := (hP_comax i j hji.symm) ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1
        obtain ⟨x, hx, y, hy, hxy⟩ := h1
        refine ⟨y, ?_, hy⟩
        have : 1 - y = x := by rw [← hxy]; abel
        rwa [this]
      -- Product of y_j over j ∈ Finset.univ.erase i lies in every P j (since each P j is two-sided)
      -- and satisfies 1 - ∏ y_j ∈ P i!
      have hprod : ∀ s : Finset (Fin (d₀ + 1)), i ∉ s →
          ∃ e : A, (1 - e ∈ P i) ∧ ∀ j ∈ s, e ∈ P j := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨1, by simp, fun j hj => absurd hj (Finset.notMem_empty j)⟩
        | @insert j t hjt ih =>
          intro hi_not
          have hji : j ≠ i := fun h => hi_not (h ▸ Finset.mem_insert_self j t)
          have hi_t : i ∉ t := fun h => hi_not (Finset.mem_insert_of_mem h)
          obtain ⟨e₁, he₁i, he₁t⟩ := ih hi_t
          obtain ⟨y, hyi, hyj⟩ := hpair j hji
          haveI := hP_ts j
          refine ⟨y * e₁, ?_, fun k hk => ?_⟩
          · have hdecomp : 1 - y * e₁ = (1 - y) + y * (1 - e₁) := by
              rw [mul_sub, mul_one]; abel
            rw [hdecomp]
            exact (P i).add_mem hyi ((P i).mul_mem_left y he₁i)
          · rcases Finset.mem_insert.mp hk with hkj | hkt
            · subst hkj
              exact Ideal.mul_mem_right e₁ (P k) hyj
            · exact (P k).mul_mem_left y (he₁t k hkt)
      obtain ⟨e, hei, he_rest⟩ := hprod (Finset.univ.erase i) (Finset.notMem_erase i _)
      exact ⟨e, hei, fun j hji => he_rest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩
    choose e he_self he_other using hcrt
    let y : A := ∑ i : Fin (d₀ + 1), ((i : ℕ) : ℂ) • e i
    have hy_mod : ∀ i : Fin (d₀ + 1), y - ((i : ℕ) : ℂ) • (1 : A) ∈ P i := by
      intro i
      have hsplit : y = ((i : ℕ) : ℂ) • e i + ∑ j ∈ Finset.univ.erase i, ((j : ℕ) : ℂ) • e j :=
        (Finset.add_sum_erase Finset.univ (fun j : Fin (d₀ + 1) => ((j : ℕ) : ℂ) • e j)
          (Finset.mem_univ i)).symm
      rw [hsplit]
      have hdiff : ((i : ℕ) : ℂ) • e i + ∑ j ∈ Finset.univ.erase i, ((j : ℕ) : ℂ) • e j -
          ((i : ℕ) : ℂ) • (1 : A) =
          -(((i : ℕ) : ℂ) • (1 - e i)) + ∑ j ∈ Finset.univ.erase i, ((j : ℕ) : ℂ) • e j := by
        rw [smul_sub, neg_sub]; abel
      rw [hdiff]
      refine (P i).add_mem ?_ (Submodule.sum_mem (P i) fun j hj => ?_)
      · refine (P i).neg_mem ?_
        rw [Algebra.smul_def]; exact (P i).mul_mem_left _ (he_self i)
      · rw [Algebra.smul_def]; exact (P i).mul_mem_left _ (he_other j i (Finset.mem_erase.mp hj).1.symm)
    have hypow_mod : ∀ (m : ℕ) (i : Fin (d₀ + 1)),
        y ^ m - (((i : ℕ) : ℂ) ^ m) • (1 : A) ∈ P i := by
      intro m i
      haveI := hP_ts i
      induction m with
      | zero => simp
      | succ m ih =>
        have hdecomp : y ^ (m + 1) - (((i : ℕ) : ℂ) ^ (m + 1)) • (1 : A) =
            (y ^ m - (((i : ℕ) : ℂ) ^ m) • (1 : A)) * y +
            (((i : ℕ) : ℂ) ^ m) • (y - ((i : ℕ) : ℂ) • (1 : A)) := by
          rw [pow_succ, sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, ← pow_succ]
          abel
        rw [hdecomp]
        refine (P i).add_mem (Ideal.mul_mem_right y (P i) ih) ?_
        rw [Algebra.smul_def]
        exact (P i).mul_mem_left _ (hy_mod i)
    obtain ⟨c, ⟨j₀, hj₀⟩, hc_sum⟩ := hdeg y
    have heval : ∀ i : Fin (d₀ + 1), ∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ) = 0 := by
      intro i
      have hcomb : (∑ j : Fin (d₀ + 1), c j • y ^ (j : ℕ)) -
          (∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ)) • (1 : A) ∈ P i := by
        have hrew : (∑ j : Fin (d₀ + 1), c j • y ^ (j : ℕ)) -
            (∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ)) • (1 : A) =
            ∑ j : Fin (d₀ + 1), c j • (y ^ (j : ℕ) - (((i : ℕ) : ℂ) ^ (j : ℕ)) • (1 : A)) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_sub, smul_smul]
        rw [hrew]
        refine Submodule.sum_mem (P i) fun j _ => ?_
        rw [Algebra.smul_def]
        exact (P i).mul_mem_left _ (hypow_mod j i)
      rw [hc_sum, zero_sub] at hcomb
      have hpos_mem : (∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ)) • (1 : A) ∈ P i := by
        simpa using (P i).neg_mem hcomb
      by_contra hne0
      have h1_in : (1 : A) ∈ P i := by
        have h := (P i).mul_mem_left (algebraMap ℂ A (∑ j : Fin (d₀ + 1), c j * ((i : ℕ) : ℂ) ^ (j : ℕ))⁻¹) hpos_mem
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hne0, one_smul] at h
        exact h
      exact hP_ne_top i ((Ideal.eq_top_iff_one (P i)).mpr h1_in)
    have hc0 := OMA.P_dales_zelazko_sinclair_tullo.vandermonde_zero_of_eval_zero c heval
    exact hj₀ (congrFun hc0 j₀)
  -- Step 4: Embed A injectively into the finite product ∏ P ∈ Prims.toFinset, Module.End ℂ (A ⧸ M_P)!
  let S : Finset (Ideal A) := hPrims_fin.toFinset
  have hex_M : ∀ P : S, ∃ M : Ideal A, M.IsMaximal ∧ (P : Ideal A) = primIdeal M :=
    fun P => hPrims_fin.mem_toFinset.mp P.2
  choose M hM hPM using hex_M
  have : ∀ P : S, Module.Finite ℂ (A ⧸ M P) := fun P => hsimple_fin (M P) (hM P)
  let Φ : A →ₗ[ℂ] ∀ P : S, Module.End ℂ (A ⧸ M P) :=
    { toFun := fun a P =>
        { toFun := fun x => a • x
          map_add' := fun x y => smul_add a x y
          map_smul' := fun c x => by
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (M P) x
            change Submodule.Quotient.mk (p := M P) (a * (c • b)) =
              Submodule.Quotient.mk (p := M P) (c • (a * b))
            rw [mul_smul_comm] }
      map_add' := fun a b => by
        funext P; apply LinearMap.ext; intro x; exact add_smul a b x
      map_smul' := fun c a => by
        funext P; apply LinearMap.ext; intro x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (M P) x
        change Submodule.Quotient.mk (p := M P) ((c • a) * b) =
          Submodule.Quotient.mk (p := M P) (c • (a * b))
        rw [smul_mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_jac : a ∈ Ring.jacobson A := by
      change a ∈ sInf {N : Ideal A | IsCoatom N}
      rw [Submodule.mem_sInf]
      intro (N : Ideal A) hN
      have hNmax : N.IsMaximal := ⟨hN⟩
      have hPN_mem : primIdeal N ∈ S := hPrims_fin.mem_toFinset.mpr ⟨N, hNmax, rfl⟩
      let P₀ : S := ⟨primIdeal N, hPN_mem⟩
      have ha_P₀ : a ∈ primIdeal (M P₀) := fun x => by
        have := congrFun (congrArg (fun f => (f P₀ : (A ⧸ M P₀) → (A ⧸ M P₀))) ha) x
        exact this
      have ha_PN : a ∈ primIdeal N := by
        have hEq : primIdeal N = primIdeal (M P₀) := hPM P₀
        rwa [hEq]
      exact hprim_le N ha_PN
    rw [hss] at ha_jac
    exact (Submodule.mem_bot A).mp ha_jac
  let N := ∀ P : S, Module.End ℂ (A ⧸ M P)
  have : Module.Finite ℂ N := inferInstance
  let bN := Module.finBasis ℂ N
  let Ψ : A →ₗ[ℂ] (Fin (Module.finrank ℂ N) → ℂ) := bN.equivFun.toLinearMap.comp Φ
  have hΨ_inj : Function.Injective Ψ := bN.equivFun.injective.comp hΦ_inj
  exact Module.Finite.of_injective Ψ hΨ_inj

