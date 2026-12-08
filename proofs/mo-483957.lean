import OMAStatements.S_mo_483957
import Mathlib

/-!
# MathOverflow 483957: the signature map is locally Lipschitz in 1-variation

Write `ν^X_l` for the Stieltjes measure of the `l`-th coordinate of `X`, and `P^X_l - N^X_l` for
its Jordan decomposition. The degree-`m` coordinate of the signature at a word `w` is the signed
expansion `Φ` of the product measure `⊗ᵢ (P_{wᵢ} - N_{wᵢ})` on the simplex `t₁ < ⋯ < tₘ`.

* **Masses.** Each coordinate `h` of a path of bounded variation `V` is `F - G`, where `F` and
  `F - h` are monotone with increments at most `V` and `2V`. Their Stieltjes measures `A, B`
  satisfy `P + B = N + A`. Since `P ⟂ N`, this gives `P(ℝ) + N(ℝ) ≤ A(ℝ) + B(ℝ) ≤ 3V`.
* **Simplex bound.** For one finite measure `σ`, the `m!` coordinate permutations of the simplex
  are disjoint and the product measure is invariant under them. Hence
  `m! · σ^{⊗m}(simplex) ≤ σ(ℝ)^m`.
* **Telescoping.** Change the slots from `X` to `Y` one at a time. Changing slot `k` costs a
  signed expansion with `A_δ, B_δ` in slot `k`, where `A_δ - B_δ` is the measure of the
  coordinate of `X - Y`. Its absolute value is at most the product measure of the total
  variations. Summing over words turns each slot into the sum over letters.
* **Scaling.** For `c > 0`, `c · Σ_k ρ^{⊗(k-1)} ⊗ δ ⊗ ρ^{⊗(m-k)}` is a sub-sum of
  `(ρ + cδ)^{⊗m}`. With `c = R / δ(ℝ)`, the degree-`m` difference is at most
  `3dV (2R)^m / (R m!)`, where `R = 6dM + 1` and `V` is the 1-variation of `X - Y`.
  Summing over `m` gives the Lipschitz constant `3d·e^{2R}/R`.
-/

namespace OMA.M483957

open MeasureTheory Set Filter Topology OMA.S_mo_483957
open scoped ENNReal NNReal BigOperators

/-! ## Product measures on the simplex -/

/-- The simplex. -/
def Sx (m : ℕ) (T : ℝ) : Set (Fin m → ℝ) := {t | StrictMono t ∧ ∀ i, t i ∈ Ioc 0 T}

lemma measurableSet_Sx (m : ℕ) (T : ℝ) : MeasurableSet (Sx m T) := by
  have h : Sx m T = (⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i < j), {t : Fin m → ℝ | t i < t j}) ∩
      ⋂ i : Fin m, (fun t : Fin m → ℝ => t i) ⁻¹' Ioc 0 T := by
    ext t
    simp only [Sx, StrictMono, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioc)

lemma isFinite_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] :
    IsFiniteMeasure (∑ j ∈ s, μ j) := by
  constructor
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _

lemma pi_sum_apply {m : ℕ} {J : Fin m → Type*} [∀ i, Fintype (J i)]
    (μ : (i : Fin m) → J i → Measure ℝ) [∀ i j, IsFiniteMeasure (μ i j)]
    (A : Set (Fin m → ℝ)) :
    Measure.pi (fun i => ∑ j, μ i j) A = ∑ c : (∀ i, J i), Measure.pi (fun i => μ i (c i)) A := by
  haveI : ∀ i, IsFiniteMeasure (∑ j, μ i j) := fun i => isFinite_sum Finset.univ (μ i)
  have h : Measure.pi (fun i => ∑ j, μ i j) =
      ∑ c : (∀ i, J i), Measure.pi (fun i => μ i (c i)) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    simp_rw [Measure.pi_pi, Measure.coe_finset_sum, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i j => μ i j (s i))).symm
  rw [h, Measure.coe_finset_sum, Finset.sum_apply]

lemma pi_mono_apply {m : ℕ} (μ ν : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] (h : ∀ i, μ i ≤ ν i) (A : Set (Fin m → ℝ)) :
    Measure.pi μ A ≤ Measure.pi ν A := by
  let κ : (i : Fin m) → Bool → Measure ℝ := fun i b => if b then ν i - μ i else μ i
  haveI : ∀ i b, IsFiniteMeasure (κ i b) := fun i b => by
    cases b
    · simp only [κ, Bool.false_eq_true, if_false]; infer_instance
    · simp only [κ, if_true]; exact isFiniteMeasure_of_le (ν i) Measure.sub_le
  have hν : Measure.pi ν A = Measure.pi (fun i => ∑ b, κ i b) A := by
    congr 2
    funext i
    simp only [κ, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    exact (Measure.sub_add_cancel_of_le (h i)).symm
  rw [hν, pi_sum_apply κ A]
  have hμ : Measure.pi μ A = Measure.pi (fun i => κ i ((fun _ : Fin m => false) i)) A := by
    congr 2
  rw [hμ]
  exact Finset.single_le_sum (f := fun c : Fin m → Bool => Measure.pi (fun i => κ i (c i)) A)
    (fun _ _ => bot_le) (Finset.mem_univ _)

lemma upd_fin {m : ℕ} (G : Fin m → Measure ℝ) [hG : ∀ i, IsFiniteMeasure (G i)] (k : Fin m)
    (x : Measure ℝ) [hx : IsFiniteMeasure x] : ∀ i, IsFiniteMeasure (Function.update G k x i) := by
  intro i
  rcases eq_or_ne i k with rfl | h
  · simpa using hx
  · rw [Function.update_of_ne h]; exact hG i

lemma prod_update_eq {m : ℕ} (G : Fin m → Measure ℝ) (k : Fin m) (x : Measure ℝ)
    (s : Fin m → Set ℝ) :
    (∏ i, Function.update G k x i (s i)) = x (s k) * ∏ i ∈ Finset.univ \ {k}, G i (s i) := by
  rw [← Finset.prod_update_of_mem (Finset.mem_univ k) (fun i => G i (s i)) (x (s k))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [Function.update_of_ne h]

lemma pi_update_add {m : ℕ} (G : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (G i)] (k : Fin m)
    (a b : Measure ℝ) [IsFiniteMeasure a] [IsFiniteMeasure b] (A : Set (Fin m → ℝ)) :
    Measure.pi (Function.update G k (a + b)) A =
      Measure.pi (Function.update G k a) A + Measure.pi (Function.update G k b) A := by
  haveI := upd_fin G k a
  haveI := upd_fin G k b
  haveI := upd_fin G k (a + b)
  have : Measure.pi (Function.update G k (a + b)) =
      Measure.pi (Function.update G k a) + Measure.pi (Function.update G k b) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.add_apply, Measure.pi_pi, Measure.pi_pi, prod_update_eq, prod_update_eq,
      prod_update_eq, Measure.add_apply, add_mul]
  rw [this, Measure.add_apply]

lemma pi_update_smul {m : ℕ} (G : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (G i)] (k : Fin m)
    (c : ℝ≥0) (a : Measure ℝ) [IsFiniteMeasure a] (A : Set (Fin m → ℝ)) :
    Measure.pi (Function.update G k (c • a)) A = (c : ℝ≥0∞) * Measure.pi (Function.update G k a) A := by
  haveI := upd_fin G k a
  haveI := upd_fin G k (c • a)
  have : Measure.pi (Function.update G k (c • a)) = c • Measure.pi (Function.update G k a) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, Measure.pi_pi, prod_update_eq, prod_update_eq, Measure.smul_apply]
    simp only [ENNReal.smul_def, smul_eq_mul]
    ring
  rw [this, Measure.smul_apply]
  simp [ENNReal.smul_def]

lemma pi_update_zero {m : ℕ} (G : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (G i)] (k : Fin m)
    (A : Set (Fin m → ℝ)) : Measure.pi (Function.update G k (0 : Measure ℝ)) A = 0 := by
  haveI := upd_fin G k (0 : Measure ℝ)
  refine le_antisymm ?_ bot_le
  calc _ ≤ Measure.pi (Function.update G k (0 : Measure ℝ)) univ := measure_mono (subset_univ _)
    _ = 0 := by
      rw [Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

lemma strictMono_perm_eq {m : ℕ} (t : Fin m → ℝ) (π π' : Equiv.Perm (Fin m))
    (m1 : StrictMono fun i => t (π.symm i)) (m2 : StrictMono fun i => t (π'.symm i)) : π = π' := by
  have hρ : StrictMono (fun i => π (π'.symm i)) := by
    intro i j hij
    have h2 := m2 hij
    rw [← m1.lt_iff_lt]
    simpa using h2
  have hid := hρ.eq_id
  refine Equiv.ext fun j => ?_
  have := congrFun hid (π' j)
  simpa using this

/-- `m! · σ^{⊗ m}(simplex) ≤ σ(ℝ)^m`. -/
lemma pi_const_Sx_le {m : ℕ} (σ : Measure ℝ) [IsFiniteMeasure σ] (T : ℝ) :
    (m.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin m => σ) (Sx m T) ≤ σ univ ^ m := by
  set μ := Measure.pi (fun _ : Fin m => σ) with hμ
  let e : Equiv.Perm (Fin m) → (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := fun π =>
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) π
  have he : ∀ π, MeasurePreserving (e π) μ μ := fun π =>
    measurePreserving_piCongrLeft (fun _ : Fin m => σ) π
  have hfun : ∀ π (t : Fin m → ℝ), e π t = fun i => t (π.symm i) := by
    intro π t
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hS := measurableSet_Sx m T
  have hdisj : Pairwise (Function.onFun Disjoint fun π => e π ⁻¹' Sx m T) := by
    intro π π' hne
    refine Set.disjoint_left.2 fun t h1 h2 => hne ?_
    have h1' : e π t ∈ Sx m T := h1
    have h2' : e π' t ∈ Sx m T := h2
    rw [hfun] at h1' h2'
    exact strictMono_perm_eq t π π' h1'.1 h2'.1
  have hall : ∀ π, μ (e π ⁻¹' Sx m T) = μ (Sx m T) := fun π =>
    (he π).measure_preimage hS.nullMeasurableSet
  calc (m.factorial : ℝ≥0∞) * μ (Sx m T)
      = ∑ π : Equiv.Perm (Fin m), μ (e π ⁻¹' Sx m T) := by
        simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
    _ = μ (⋃ π, e π ⁻¹' Sx m T) := by
        rw [measure_iUnion hdisj (fun π => (e π).measurable hS), tsum_fintype]
    _ ≤ μ univ := measure_mono (subset_univ _)
    _ = σ univ ^ m := by
        rw [hμ, Measure.pi_univ]
        simp

/-! ## Signed expansions -/

/-- Select `N i` in the negative slots and `P i` in the positive ones. -/
def sel {m : ℕ} (P N : Fin m → Measure ℝ) (neg : Fin m → Bool) : Fin m → Measure ℝ :=
  fun i => if neg i then N i else P i

def sg {m : ℕ} (neg : Fin m → Bool) : ℝ := ∏ i, if neg i then (-1 : ℝ) else 1

noncomputable def Lr {m : ℕ} (T : ℝ) (μ : Fin m → Measure ℝ) : ℝ := (Measure.pi μ).real (Sx m T)

noncomputable def Φ {m : ℕ} (T : ℝ) (P N : Fin m → Measure ℝ) : ℝ :=
  ∑ neg : Fin m → Bool, sg neg * Lr T (sel P N neg)

lemma abs_sg {m : ℕ} (neg : Fin m → Bool) : |sg neg| = 1 := by
  unfold sg
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

lemma sel_fin {m : ℕ} (P N : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (N i)] (neg : Fin m → Bool) : ∀ i, IsFiniteMeasure (sel P N neg i) := by
  intro i
  unfold sel
  split <;> infer_instance

lemma pi_ne_top {m : ℕ} (G : Fin m → Measure ℝ) (hG : ∀ i, IsFiniteMeasure (G i))
    (A : Set (Fin m → ℝ)) : Measure.pi G A ≠ ∞ :=
  measure_ne_top _ _

lemma abs_Φ_le {m : ℕ} (T : ℝ) (P N : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (N i)] :
    |Φ T P N| ≤ (Measure.pi (fun i => P i + N i) (Sx m T)).toReal := by
  let κ : (i : Fin m) → Bool → Measure ℝ := fun i b => if b then N i else P i
  haveI : ∀ i b, IsFiniteMeasure (κ i b) := fun i b => by
    cases b <;> simp only [κ, Bool.false_eq_true, if_false, if_true] <;> infer_instance
  have h1 : (fun i => P i + N i) = fun i => ∑ b, κ i b := by
    funext i
    simp [κ, Fintype.sum_bool, add_comm]
  rw [h1, pi_sum_apply κ, ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
  unfold Φ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun neg _ => ?_)
  rw [abs_mul, abs_sg, one_mul]
  unfold Lr
  rw [abs_of_nonneg measureReal_nonneg]
  rfl

lemma sg_insertNth {l : ℕ} (k : Fin (l + 1)) (b : Bool) (rest : Fin l → Bool) :
    sg (k.insertNth b rest) = (if b then -1 else 1) * sg rest := by
  unfold sg
  rw [Fin.prod_univ_succAbove _ k]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma Φ_group {l : ℕ} (T : ℝ) (P N : Fin (l + 1) → Measure ℝ) (k : Fin (l + 1)) :
    Φ T P N = ∑ rest : Fin l → Bool, sg rest *
      (Lr T (sel P N (k.insertNth false rest)) - Lr T (sel P N (k.insertNth true rest))) := by
  unfold Φ
  rw [← (Fin.insertNthEquiv (fun _ : Fin (l + 1) => Bool) k).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun rest _ => ?_
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, sg_insertNth]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

lemma upd_sel {l : ℕ} {k : Fin (l + 1)} {P N P' N' : Fin (l + 1) → Measure ℝ}
    (hP : ∀ i, i ≠ k → P' i = P i) (hN : ∀ i, i ≠ k → N' i = N i) (b b' : Bool)
    (rest : Fin l → Bool) (x : Measure ℝ) :
    Function.update (sel P' N' (k.insertNth b rest)) k x =
      Function.update (sel P N (k.insertNth b' rest)) k x := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    simp [sel, Fin.insertNth_apply_succAbove, hP _ h, hN _ h]

lemma toReal_eq3 {a b c d e f : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (hd : d ≠ ∞)
    (he : e ≠ ∞) (hf : f ≠ ∞) (h : a + b + c = d + e + f) :
    a.toReal + b.toReal + c.toReal = d.toReal + e.toReal + f.toReal := by
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha, hb⟩) hc, ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hd, he⟩) hf, ENNReal.toReal_add hd he] at this

lemma Φ_slot {l : ℕ} (T : ℝ) (k : Fin (l + 1)) (P N P' N' : Fin (l + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (N i)]
    [∀ i, IsFiniteMeasure (P' i)] [∀ i, IsFiniteMeasure (N' i)]
    (hP : ∀ i, i ≠ k → P' i = P i) (hN : ∀ i, i ≠ k → N' i = N i)
    (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hAB : P k + N' k + B = N k + P' k + A) :
    Φ T P N - Φ T P' N' = Φ T (Function.update P k A) (Function.update N k B) := by
  rw [Φ_group T P N k, Φ_group T P' N' k, Φ_group T _ _ k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun rest _ => ?_
  obtain ⟨H, hH⟩ : ∃ H, H = sel P N (k.insertNth false rest) := ⟨_, rfl⟩
  haveI hHf : ∀ i, IsFiniteMeasure (H i) := by rw [hH]; exact sel_fin P N _
  have key : ∀ (Q R : Fin (l + 1) → Measure ℝ), (∀ i, i ≠ k → Q i = P i) →
      (∀ i, i ≠ k → R i = N i) → ∀ b : Bool,
      sel Q R (k.insertNth b rest) = Function.update H k (if b then R k else Q k) := by
    intro Q R hQ hR b
    rw [hH, ← upd_sel hQ hR b false rest]
    funext i
    rcases eq_or_ne i k with rfl | h
    · simp [sel]
    · simp [Function.update_of_ne h]
  have hUP : ∀ i, i ≠ k → Function.update P k A i = P i := fun i h => Function.update_of_ne h _ _
  have hUN : ∀ i, i ≠ k → Function.update N k B i = N i := fun i h => Function.update_of_ne h _ _
  rw [key P N (fun _ _ => rfl) (fun _ _ => rfl) false, key P N (fun _ _ => rfl) (fun _ _ => rfl) true,
    key P' N' hP hN false, key P' N' hP hN true, key _ _ hUP hUN false, key _ _ hUP hUN true]
  simp only [if_true, Bool.false_eq_true, if_false, Function.update_self]
  have hadd := congrArg (fun x => Measure.pi (Function.update H k x) (Sx (l + 1) T)) hAB
  simp only [pi_update_add H k] at hadd
  haveI := upd_fin H k (P k); haveI := upd_fin H k (N k); haveI := upd_fin H k (P' k)
  haveI := upd_fin H k (N' k); haveI := upd_fin H k A; haveI := upd_fin H k B
  have t := toReal_eq3 (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _)
    (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _) hadd
  unfold Lr
  simp only [measureReal_def]
  linear_combination (sg rest) * t

/-! ## Telescoping -/

def Zf {m : ℕ} (j : ℕ) (P P' : Fin m → Measure ℝ) : Fin m → Measure ℝ :=
  fun i => if (i : ℕ) < j then P' i else P i

lemma Zf_fin {m : ℕ} (j : ℕ) (P P' : Fin m → Measure ℝ) [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (P' i)] : ∀ i, IsFiniteMeasure (Zf j P P' i) := by
  intro i; unfold Zf; split <;> infer_instance

lemma Φ_tele {l : ℕ} (T : ℝ) (P N P' N' A B : Fin (l + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (N i)]
    [∀ i, IsFiniteMeasure (P' i)] [∀ i, IsFiniteMeasure (N' i)]
    [∀ i, IsFiniteMeasure (A i)] [∀ i, IsFiniteMeasure (B i)]
    (h : ∀ k, P k + N' k + B k = N k + P' k + A k) :
    |Φ T P N - Φ T P' N'| ≤ ∑ j : Fin (l + 1),
      (Measure.pi (fun i => if i < j then P' i + N' i else if i = j then A i + B i
        else P i + N i) (Sx (l + 1) T)).toReal := by
  have e0 : ∀ (Q Q' : Fin (l + 1) → Measure ℝ), Zf 0 Q Q' = Q := by
    intro Q Q'; funext i; simp [Zf]
  have eL : ∀ (Q Q' : Fin (l + 1) → Measure ℝ), Zf (l + 1) Q Q' = Q' := by
    intro Q Q'; funext i; simp [Zf, i.isLt]
  have htel : Φ T P N - Φ T P' N' = ∑ j ∈ Finset.range (l + 1),
      (Φ T (Zf j P P') (Zf j N N') - Φ T (Zf (j + 1) P P') (Zf (j + 1) N N')) := by
    rw [Finset.sum_range_sub', e0, e0, eL, eL]
  rw [htel, Finset.sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  haveI := Zf_fin (j : ℕ) P P'; haveI := Zf_fin (j : ℕ) N N'
  haveI := Zf_fin ((j : ℕ) + 1) P P'; haveI := Zf_fin ((j : ℕ) + 1) N N'
  have hoff : ∀ (Q Q' : Fin (l + 1) → Measure ℝ) (i : Fin (l + 1)), i ≠ j →
      Zf ((j : ℕ) + 1) Q Q' i = Zf j Q Q' i := by
    intro Q Q' i hi
    have : ((i : ℕ) < j + 1) ↔ ((i : ℕ) < j) := by
      have : (i : ℕ) ≠ j := fun h' => hi (Fin.ext h')
      omega
    simp only [Zf, this]
  have hAB : Zf (j : ℕ) P P' j + Zf ((j : ℕ) + 1) N N' j + B j =
      Zf (j : ℕ) N N' j + Zf ((j : ℕ) + 1) P P' j + A j := by
    simp only [Zf, lt_irrefl, if_false, Nat.lt_succ_self, if_true]
    exact h j
  rw [Φ_slot T j _ _ _ _ (hoff P P') (hoff N N') (A j) (B j) hAB]
  haveI := upd_fin (Zf (j : ℕ) P P') j (A j); haveI := upd_fin (Zf (j : ℕ) N N') j (B j)
  refine (abs_Φ_le T _ _).trans (le_of_eq ?_)
  congr 3
  funext i
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 : i ≠ j := hij.ne
    simp [Function.update_of_ne h1, Zf, hij, Fin.lt_def.1 hij]
  · simp
  · have h1 : i ≠ j := hij.ne'
    have h2 : ¬ (i : ℕ) < j := not_lt.2 (Fin.le_def.1 hij.le)
    simp [Function.update_of_ne h1, Zf, h2, not_lt.2 hij.le, h1]

/-! ## Summation over words and the final simplex estimate -/

lemma sum_words {m d : ℕ} (T : ℝ) (F : Fin m → Fin d → Measure ℝ) [∀ i l, IsFiniteMeasure (F i l)] :
    ∑ w : Fin m → Fin d, (Measure.pi (fun i => F i (w i)) (Sx m T)).toReal =
      (Measure.pi (fun i => ∑ l, F i l) (Sx m T)).toReal := by
  rw [pi_sum_apply F, ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]

lemma scaled_le {m : ℕ} (T : ℝ) (ρ δ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure δ]
    (c : ℝ≥0) :
    (m.factorial : ℝ≥0∞) * ((c : ℝ≥0∞) *
      ∑ j : Fin m, Measure.pi (Function.update (fun _ => ρ) j δ) (Sx m T)) ≤
      (ρ univ + c * δ univ) ^ m := by
  let κ : Fin m → Bool → Measure ℝ := fun _ b => if b then c • δ else ρ
  have hκ : ∀ i b, IsFiniteMeasure (κ i b) := fun i b => by
    cases b <;> simp only [κ, Bool.false_eq_true, if_false, if_true] <;> infer_instance
  have h1 : (c : ℝ≥0∞) * ∑ j : Fin m, Measure.pi (Function.update (fun _ => ρ) j δ) (Sx m T) =
      ∑ j : Fin m, Measure.pi (fun i => κ i ((fun j : Fin m => fun i => decide (i = j)) j i))
        (Sx m T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pi_update_smul (fun _ => ρ) j c δ]
    congr 2
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp [κ]
    · simp [κ, h, Function.update_of_ne h]
  have hinj : Function.Injective (fun j : Fin m => fun i : Fin m => decide (i = j)) := by
    intro j j' hjj
    have := congrFun hjj j
    simpa [eq_comm] using this
  have h2 : ∑ j : Fin m, Measure.pi (fun i => κ i ((fun j : Fin m => fun i => decide (i = j)) j i))
      (Sx m T) ≤ ∑ b : Fin m → Bool, Measure.pi (fun i => κ i (b i)) (Sx m T) := by
    rw [← Finset.sum_image (f := fun b : Fin m → Bool => Measure.pi (fun i => κ i (b i)) (Sx m T))
      (fun x _ y _ hxy => hinj hxy)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ b : Fin m → Bool, Measure.pi (fun i => κ i (b i)) (Sx m T) =
      Measure.pi (fun _ : Fin m => ρ + c • δ) (Sx m T) := by
    rw [← @pi_sum_apply m (fun _ => Bool) _ κ hκ (Sx m T)]
    congr 2
    funext i
    simp [κ, Fintype.sum_bool, add_comm]
  rw [h1]
  calc (m.factorial : ℝ≥0∞) * _ ≤ (m.factorial : ℝ≥0∞) *
        Measure.pi (fun _ : Fin m => ρ + c • δ) (Sx m T) := by
        gcongr
        exact h2.trans h3.le
    _ ≤ (ρ + c • δ) univ ^ m := pi_const_Sx_le _ T
    _ = (ρ univ + c * δ univ) ^ m := by
        rw [Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- The real estimate obtained from `scaled_le` with `c = R / δ(ℝ)`. -/
lemma scaled_real {m : ℕ} (T : ℝ) (ρ δ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure δ]
    (R : ℝ) (hR : 1 ≤ R) (hρ : (ρ univ).toReal ≤ R) :
    ∑ j : Fin m, (Measure.pi (Function.update (fun _ => ρ) j δ) (Sx m T)).toReal ≤
      (δ univ).toReal * (2 * R) ^ m / (R * m.factorial) := by
  haveI := fun j : Fin m => upd_fin (fun _ : Fin m => ρ) j δ
  rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  set E := ∑ j : Fin m, Measure.pi (Function.update (fun _ => ρ) j δ) (Sx m T) with hE
  have hR0 : 0 < R := by linarith
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (δ univ).toReal) with hD | hD
  · have hδ0 : δ univ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hD.symm with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have : δ = 0 := Measure.measure_univ_eq_zero.1 hδ0
    subst this
    have : E = 0 := by
      rw [hE]
      exact Finset.sum_eq_zero fun j _ => pi_update_zero _ j _
    rw [this, ← hD]
    simp
  · set D := (δ univ).toReal
    set c : ℝ≥0 := ⟨R / D, by positivity⟩
    have key := scaled_le T ρ δ c (m := m)
    rw [← hE] at key
    have hcD : (c : ℝ≥0∞) * δ univ = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top δ univ), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      show R / (δ univ).toReal * (δ univ).toReal = R
      exact div_mul_cancel₀ R (ne_of_gt hD)
    have hρle : ρ univ ≤ ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
      exact ENNReal.ofReal_le_ofReal hρ
    rw [hcD] at key
    have key2 : (m.factorial : ℝ≥0∞) * ((c : ℝ≥0∞) * E) ≤ ENNReal.ofReal ((2 * R) ^ m) := by
      refine key.trans ?_
      rw [ENNReal.ofReal_pow (by positivity)]
      gcongr
      calc ρ univ + ENNReal.ofReal R ≤ ENNReal.ofReal R + ENNReal.ofReal R := by gcongr
        _ = ENNReal.ofReal (2 * R) := by rw [← ENNReal.ofReal_add hR0.le hR0.le]; ring_nf
    have hEfin : E ≠ ∞ := by
      rw [hE]; exact ENNReal.sum_ne_top.2 fun j _ => measure_ne_top _ _
    have key3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast, ENNReal.coe_toReal] at key3
    have key4 : (m.factorial : ℝ) * (R / D * E.toReal) ≤ (2 * R) ^ m := key3
    rw [le_div_iff₀ (by positivity)]
    have e : (m.factorial : ℝ) * (R / D * E.toReal) * D = E.toReal * (R * m.factorial) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right key4 hD.le]

/-! ## Measures of bounded variation functions -/

lemma stieltjes_univ_le {f : ℝ → ℝ} (hf : Monotone f) (K : ℝ) (hK : ∀ a b, f b - f a ≤ K) :
    hf.stieltjesFunction.measure univ ≤ ENNReal.ofReal K := by
  have hU : (univ : Set ℝ) = ⋃ n : ℕ, Ioc (-(n : ℝ)) n := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hmono : Monotone (fun n : ℕ => Ioc (-(n : ℝ)) n) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Ioc_subset_Ioc (by linarith) this
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Function.rightLim f n - Function.rightLim f (-(n : ℝ)) ≤ f (n + 1) - f (-(n : ℝ)) :=
        sub_le_sub (hf.rightLim_le (by linarith)) (hf.le_rightLim le_rfl)
    _ ≤ K := hK _ _

lemma stieltjes_Ioc {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a < b) :
    (hf.stieltjesFunction.measure (Ioc a b)).toReal =
      Function.rightLim f b - Function.rightLim f a := by
  rw [StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hf.rightLim hab.le))]

lemma rightLim_cont {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) : Function.rightLim h x = h x :=
  rightLim_eq_of_tendsto ((hh.tendsto x).mono_left nhdsWithin_le_nhds)

lemma rightLim_sub {F h : ℝ → ℝ} (hF : Monotone F) (hh : Continuous h) (x : ℝ) :
    Function.rightLim (F - h) x = Function.rightLim F x - h x :=
  rightLim_eq_of_tendsto ((hF.tendsto_rightLim x).sub ((hh.tendsto x).mono_left nhdsWithin_le_nhds))

lemma decomp {h : ℝ → ℝ} (hc : Continuous h) (hb : BoundedVariationOn h univ) :
    ∃ A B : Measure ℝ, IsFiniteMeasure A ∧ IsFiniteMeasure B ∧
      (∀ a b, a < b → (A (Ioc a b)).toReal - (B (Ioc a b)).toReal = h b - h a) ∧
      A univ + B univ ≤ ENNReal.ofReal (3 * (eVariationOn h univ).toReal) := by
  set V := (eVariationOn h univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hl := hb.locallyBoundedVariationOn
  set F := variationOnFromTo h univ 0 with hFdef
  have hF : Monotone F := monotoneOn_univ.1 (variationOnFromTo.monotoneOn hl (mem_univ 0))
  have hG : Monotone (F - h) :=
    monotoneOn_univ.1 (variationOnFromTo.sub_self_monotoneOn hl (mem_univ 0))
  have hFb : ∀ a b, F b - F a ≤ V := by
    intro a b
    have h1 := variationOnFromTo.add hl (mem_univ 0) (mem_univ a) (mem_univ b)
    have h2 := variationOnFromTo.abs_le_eVariationOn hb (a := a) (b := b)
    have : F b - F a = variationOnFromTo h univ a b := by simp only [hFdef]; linarith
    rw [this]
    exact (le_abs_self _).trans h2
  have hhb : ∀ a b, |h b - h a| ≤ V := by
    intro a b
    have := eVariationOn.edist_le h (mem_univ b) (mem_univ a)
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono hb this
  have hGb : ∀ a b, (F - h) b - (F - h) a ≤ 2 * V := by
    intro a b
    simp only [Pi.sub_apply]
    have := hFb a b
    have := hhb a b
    have := neg_abs_le (h b - h a)
    linarith
  haveI hAf : IsFiniteMeasure hF.stieltjesFunction.measure :=
    ⟨(stieltjes_univ_le hF V hFb).trans_lt ENNReal.ofReal_lt_top⟩
  haveI hBf : IsFiniteMeasure hG.stieltjesFunction.measure :=
    ⟨(stieltjes_univ_le hG (2 * V) hGb).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hF.stieltjesFunction.measure, hG.stieltjesFunction.measure, hAf, hBf, ?_, ?_⟩
  · intro a b hab
    rw [stieltjes_Ioc hF hab, stieltjes_Ioc hG hab, rightLim_sub hF hc, rightLim_sub hF hc]
    ring
  · calc _ ≤ ENNReal.ofReal V + ENNReal.ofReal (2 * V) :=
          add_le_add (stieltjes_univ_le hF V hFb) (stieltjes_univ_le hG (2 * V) hGb)
      _ = ENNReal.ofReal (3 * V) := by
          rw [← ENNReal.ofReal_add hV0 (by positivity)]; ring_nf

lemma ext_real_Ioc (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, a < b → (μ (Ioc a b)).toReal = (ν (Ioc a b)).toReal) : μ = ν :=
  Measure.ext_of_Ioc μ ν fun a b hab =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h a b hab)

lemma mass_le (P N A B : Measure ℝ) (hs : P ⟂ₘ N) (h : P + B = N + A) :
    P univ + N univ ≤ A univ + B univ := by
  obtain ⟨H, hH, hP, hN⟩ := hs
  have e1 : P univ = P Hᶜ := by rw [← measure_add_measure_compl hH, hP, zero_add]
  have e2 : N univ = N H := by rw [← measure_add_measure_compl hH, hN, add_zero]
  have i1 : P Hᶜ ≤ A Hᶜ := by
    calc P Hᶜ ≤ P Hᶜ + B Hᶜ := le_self_add
      _ = (P + B) Hᶜ := (Measure.add_apply _ _ _).symm
      _ = (N + A) Hᶜ := by rw [h]
      _ = A Hᶜ := by rw [Measure.add_apply, hN, zero_add]
  have i2 : N H ≤ B H := by
    calc N H ≤ N H + A H := le_self_add
      _ = (N + A) H := (Measure.add_apply _ _ _).symm
      _ = (P + B) H := by rw [h]
      _ = B H := by rw [Measure.add_apply, hP, zero_add]
  rw [e1, e2]
  exact add_le_add (i1.trans (measure_mono (subset_univ _))) (i2.trans (measure_mono (subset_univ _)))

/-! ## Paths -/

variable {d : ℕ} {T : ℝ}

noncomputable def coord (hT : 0 ≤ T) (Z : Icc (0 : ℝ) T → Point d) (l : Fin d) : ℝ → ℝ :=
  fun t => (EuclideanSpace.proj (𝕜 := ℝ) l) (Z (projIcc 0 T hT t))

lemma eVar_coord_le (hT : 0 ≤ T) (Z : Icc (0 : ℝ) T → Point d) (l : Fin d) :
    eVariationOn (coord hT Z l) univ ≤ eVariationOn Z univ := by
  have hL : LipschitzOnWith 1 (EuclideanSpace.proj (𝕜 := ℝ) l : Point d → ℝ) univ :=
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa using PiLp.dist_apply_le x y l).lipschitzOnWith
  calc eVariationOn (coord hT Z l) univ
      = eVariationOn ((EuclideanSpace.proj (𝕜 := ℝ) l : Point d → ℝ) ∘ (Z ∘ projIcc 0 T hT))
          univ := rfl
    _ ≤ (1 : ℝ≥0) * eVariationOn (Z ∘ projIcc 0 T hT) univ :=
        hL.comp_eVariationOn_le (mapsTo_univ _ _)
    _ ≤ eVariationOn Z univ := by
        rw [ENNReal.coe_one, one_mul]
        exact eVariationOn.comp_le_of_monotoneOn Z (projIcc 0 T hT)
          ((monotone_projIcc hT).monotoneOn _) (mapsTo_univ _ _)

lemma eVar_sub_le {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] (f g : α → E)
    (s : Set α) :
    eVariationOn (fun t => f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i)))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

lemma coord_cont (hT : 0 ≤ T) (Z : C(Icc (0 : ℝ) T, Point d)) (l : Fin d) :
    Continuous (coord hT Z l) :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (Z.continuous.comp continuous_projIcc)

lemma coord_bv (hT : 0 ≤ T) (Z : Icc (0 : ℝ) T → Point d) (hZ : BoundedVariationOn Z univ)
    (l : Fin d) : BoundedVariationOn (coord hT Z l) univ :=
  ne_top_of_le_ne_top hZ (eVar_coord_le hT Z l)

lemma coordMeasure_Ioc (hT : 0 ≤ T) (X : Path d T) (l : Fin d) {a b : ℝ} (hab : a ≤ b) :
    coordinateMeasure hT X l (Ioc a b) = coord hT X.val l b - coord hT X.val l a := by
  have hb : BoundedVariationOn (coord hT X.val l) univ := coord_bv hT X.val X.property l
  have hc := coord_cont hT X.val l
  have : coordinateMeasure hT X l = hb.vectorMeasure := rfl
  rw [this, hb.vectorMeasure_Ioc hab, rightLim_cont hc, rightLim_cont hc]

/-- Positive and negative Jordan parts of the coordinate measures. -/
noncomputable def Pj (hT : 0 ≤ T) (X : Path d T) (l : Fin d) : Measure ℝ :=
  (coordinateMeasure hT X l).toJordanDecomposition.posPart

noncomputable def Nj (hT : 0 ≤ T) (X : Path d T) (l : Fin d) : Measure ℝ :=
  (coordinateMeasure hT X l).toJordanDecomposition.negPart

instance (hT : 0 ≤ T) (X : Path d T) (l : Fin d) : IsFiniteMeasure (Pj hT X l) := by
  unfold Pj; infer_instance

instance (hT : 0 ≤ T) (X : Path d T) (l : Fin d) : IsFiniteMeasure (Nj hT X l) := by
  unfold Nj; infer_instance

lemma jordan_Ioc (hT : 0 ≤ T) (X : Path d T) (l : Fin d) {a b : ℝ} (hab : a < b) :
    (Pj hT X l (Ioc a b)).toReal - (Nj hT X l (Ioc a b)).toReal =
      coord hT X.val l b - coord hT X.val l a := by
  have h1 := coordMeasure_Ioc hT X l hab.le
  have h2 := (coordinateMeasure hT X l).toSignedMeasure_toJordanDecomposition
  rw [← h2, JordanDecomposition.toSignedMeasure, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
    Measure.toSignedMeasure_apply_measurable measurableSet_Ioc] at h1
  simpa [Pj, Nj, measureReal_def] using h1

lemma variation_le (Z : Icc (0 : ℝ) T → Point d) (hZ : BoundedVariationOn Z univ) (hT : 0 ≤ T)
    (l : Fin d) : (eVariationOn (coord hT Z l) univ).toReal ≤ variation Z :=
  ENNReal.toReal_mono hZ (eVar_coord_le hT Z l)

lemma jordan_mass (hT : 0 ≤ T) (X : Path d T) (l : Fin d) :
    Pj hT X l univ + Nj hT X l univ ≤ ENNReal.ofReal (3 * variation X.val) := by
  obtain ⟨A, B, hA, hB, hAB, hmass⟩ :=
    decomp (coord_cont hT X.val l) (coord_bv hT X.val X.property l)
  have heq : Pj hT X l + B = Nj hT X l + A := by
    refine ext_real_Ioc _ _ fun a b hab => ?_
    rw [Measure.add_apply, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have := jordan_Ioc hT X l hab
    have := hAB a b hab
    linarith
  have hs : Pj hT X l ⟂ₘ Nj hT X l :=
    (coordinateMeasure hT X l).toJordanDecomposition.mutuallySingular
  refine (mass_le _ _ _ _ hs heq).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
  have := variation_le X.val X.property hT l
  linarith

lemma bv_sub (X Y : Path d T) : BoundedVariationOn (fun t => X.val t - Y.val t) univ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨X.property, Y.property⟩) (eVar_sub_le _ _ _)

lemma jordan_diff (hT : 0 ≤ T) (X Y : Path d T) (l : Fin d) :
    ∃ A B : Measure ℝ, IsFiniteMeasure A ∧ IsFiniteMeasure B ∧
      Pj hT X l + Nj hT Y l + B = Nj hT X l + Pj hT Y l + A ∧
      A univ + B univ ≤ ENNReal.ofReal (3 * variation (fun t => X.val t - Y.val t)) := by
  have hc : coord hT (fun t => X.val t - Y.val t) l =
      fun t => coord hT X.val l t - coord hT Y.val l t := by
    funext t; simp [coord]
  have hcont : Continuous (coord hT (fun t => X.val t - Y.val t) l) := by
    rw [hc]; exact (coord_cont hT X.val l).sub (coord_cont hT Y.val l)
  obtain ⟨A, B, hA, hB, hAB, hmass⟩ := decomp hcont (coord_bv hT _ (bv_sub X Y) l)
  refine ⟨A, B, hA, hB, ?_, hmass.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine ext_real_Ioc _ _ fun a b hab => ?_
    simp only [Measure.add_apply]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h1 := jordan_Ioc hT X l hab
    have h2 := jordan_Ioc hT Y l hab
    have h3 := hAB a b hab
    rw [hc] at h3
    linarith
  · have := variation_le _ (bv_sub X Y) hT l
    linarith

/-! ## Signature estimates -/

lemma sigCoord_succ (hT : 0 ≤ T) (X : Path d T) (l : ℕ) (w : Fin (l + 1) → Fin d) :
    signatureCoordinate hT X (l + 1) w =
      Φ T (fun i => Pj hT X (w i)) (fun i => Nj hT X (w i)) := rfl

lemma euc_norm_le_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  have h0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt ((∑ i, |v i|) ^ 2) := Real.sqrt_le_sqrt (by
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (v i)))
    _ = ∑ i, |v i| := Real.sqrt_sq h0

/-- Total variation measure `ρ_X = Σ_l (P_l + N_l)`. -/
noncomputable def ρm (hT : 0 ≤ T) (X : Path d T) : Measure ℝ := ∑ l, (Pj hT X l + Nj hT X l)

instance (hT : 0 ≤ T) (X : Path d T) : IsFiniteMeasure (ρm hT X) := by
  unfold ρm; exact isFinite_sum _ _

lemma ρm_univ (hT : 0 ≤ T) (X : Path d T) {M : ℝ} (hM : variation X.val ≤ M) :
    (ρm hT X univ).toReal ≤ 3 * d * M := by
  have h : ρm hT X univ ≤ ∑ _l : Fin d, ENNReal.ofReal (3 * M) := by
    unfold ρm
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Measure.add_apply]
    exact (jordan_mass hT X l).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hM0 : 0 ≤ M := le_trans ENNReal.toReal_nonneg hM
  have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  linarith

lemma norm_sig_le (hT : 0 ≤ T) (X : Path d T) (R : ℝ) (hR : 1 ≤ R)
    (hρ : (ρm hT X univ).toReal ≤ R) (n : ℕ) :
    ‖signature hT X n‖ ≤ R ^ n / n.factorial := by
  refine (euc_norm_le_sum _).trans ?_
  rcases n with _ | l
  · simp [signature, signatureCoordinate]
  · have h1 : ∀ w : Fin (l + 1) → Fin d, |signature hT X (l + 1) w| ≤
        (Measure.pi (fun i => Pj hT X (w i) + Nj hT X (w i)) (Sx (l + 1) T)).toReal := by
      intro w
      simp only [signature, PiLp.toLp_apply]
      rw [sigCoord_succ]
      exact abs_Φ_le T _ _
    refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
    rw [sum_words T (fun i l => Pj hT X l + Nj hT X l)]
    have hp := pi_const_Sx_le (m := l + 1) (ρm hT X) T
    have hfin : Measure.pi (fun _ : Fin (l + 1) => ρm hT X) (Sx (l + 1) T) ≠ ∞ :=
      measure_ne_top _ _
    have := ENNReal.toReal_mono (by simp) hp
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at this
    have hf : (0 : ℝ) < (l + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [le_div_iff₀ hf]
    have hpow : (ρm hT X univ).toReal ^ (l + 1) ≤ R ^ (l + 1) :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hρ _
    change (Measure.pi (fun _ : Fin (l + 1) => ρm hT X) (Sx (l + 1) T)).toReal * _ ≤ _
    nlinarith

lemma norm_sig_sub_le (hT : 0 ≤ T) (X Y : Path d T) (R : ℝ) (hR : 1 ≤ R)
    (hρ : (ρm hT X univ).toReal + (ρm hT Y univ).toReal ≤ R) (n : ℕ) :
    ‖signature hT X n - signature hT Y n‖ ≤
      3 * d * variation (fun t => X.val t - Y.val t) / R * (2 * R) ^ n / n.factorial := by
  set V := variation (fun t => X.val t - Y.val t)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hR0 : 0 < R := by linarith
  rcases n with _ | l
  · have : signature hT X 0 - signature hT Y 0 = 0 := by
      ext w; simp [signature, signatureCoordinate]
    rw [this, norm_zero]
    positivity
  choose A B hA hB hAB hmass using jordan_diff hT X Y
  refine (euc_norm_le_sum _).trans ?_
  let ρ := ρm hT X + ρm hT Y
  let δ : Measure ℝ := ∑ c, (A c + B c)
  haveI : IsFiniteMeasure δ := isFinite_sum _ _
  have h1 : ∀ w : Fin (l + 1) → Fin d, |(signature hT X (l + 1) - signature hT Y (l + 1)) w| ≤
      ∑ j : Fin (l + 1), (Measure.pi (fun i => if i < j then Pj hT Y (w i) + Nj hT Y (w i)
        else if i = j then A (w i) + B (w i) else Pj hT X (w i) + Nj hT X (w i))
        (Sx (l + 1) T)).toReal := by
    intro w
    simp only [signature, PiLp.sub_apply, PiLp.toLp_apply]
    rw [sigCoord_succ, sigCoord_succ]
    exact Φ_tele T _ _ _ _ _ _ (fun k => hAB (w k))
  refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin (l + 1), ∑ w : Fin (l + 1) → Fin d,
      (Measure.pi (fun i => if i < j then Pj hT Y (w i) + Nj hT Y (w i)
        else if i = j then A (w i) + B (w i) else Pj hT X (w i) + Nj hT X (w i))
        (Sx (l + 1) T)).toReal ≤
      (Measure.pi (Function.update (fun _ => ρ) j δ) (Sx (l + 1) T)).toReal := by
    intro j
    let F : Fin (l + 1) → Fin d → Measure ℝ := fun i c => if i < j then Pj hT Y c + Nj hT Y c
      else if i = j then A c + B c else Pj hT X c + Nj hT X c
    haveI : ∀ i c, IsFiniteMeasure (F i c) := fun i c => by
      simp only [F]; split_ifs <;> infer_instance
    have := sum_words T F
    simp only [F] at this
    rw [this]
    haveI := upd_fin (fun _ : Fin (l + 1) => ρ) j δ
    haveI : ∀ i, IsFiniteMeasure (∑ c, F i c) := fun i => isFinite_sum _ _
    refine ENNReal.toReal_mono (measure_ne_top _ _) (pi_mono_apply _ _ (fun i => ?_) _)
    rcases eq_or_ne i j with rfl | h
    · simp [F, δ]
    · rw [Function.update_of_ne h]
      rcases lt_or_gt_of_ne h with h' | h'
      · simp only [F, h', if_true]
        intro s
        simp only [ρ, ρm, Measure.add_apply]
        exact le_add_self
      · simp only [F, not_lt.2 h'.le, if_false, h, if_false]
        intro s
        simp only [ρ, ρm, Measure.add_apply]
        exact le_self_add
  refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
  have hρR : (ρ univ).toReal ≤ R := by
    simp only [ρ, Measure.add_apply]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hρ
  have hδ : (δ univ).toReal ≤ 3 * d * V := by
    have h : δ univ ≤ ∑ _c : Fin d, ENNReal.ofReal (3 * V) := by
      simp only [δ]
      rw [Measure.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [Measure.add_apply]
      exact hmass c
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  refine (scaled_real T ρ δ R hR hρR).trans ?_
  have hf : (0 : ℝ) < (l + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ (by positivity) hf]
  have hpos : 0 ≤ (2 * R) ^ (l + 1) * ((l + 1).factorial : ℝ) := by positivity
  have e : 3 * (d : ℝ) * V / R * (2 * R) ^ (l + 1) * (R * ((l + 1).factorial : ℝ)) =
      3 * d * V * ((2 * R) ^ (l + 1) * ((l + 1).factorial : ℝ)) := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hδ hpos]

theorem main_proof : type_of% @OMA.S_mo_483957.main := by
  intro d T hT M hM
  set R : ℝ := 6 * d * M + 1 with hRdef
  have hR : 1 ≤ R := by have : (0 : ℝ) ≤ d := by positivity
                        nlinarith
  have hR0 : 0 < R := by linarith
  refine ⟨3 * d * Real.exp (2 * R) / R, fun X Y hXM hYM => ?_⟩
  have hρX := ρm_univ hT X hXM
  have hρY := ρm_univ hT Y hYM
  have hdM : (0 : ℝ) ≤ d * M := by positivity
  have hXR : (ρm hT X univ).toReal ≤ R := by linarith
  have hYR : (ρm hT Y univ).toReal ≤ R := by linarith
  have hXYR : (ρm hT X univ).toReal + (ρm hT Y univ).toReal ≤ R := by linarith
  have hmem : ∀ Z : Path d T, (ρm hT Z univ).toReal ≤ R → Memℓp (signature hT Z) 2 := by
    intro Z hZ
    refine memℓp_gen ?_
    have hs := Real.summable_pow_div_factorial (R ^ 2)
    refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have h1 := norm_sig_le hT Z R hR hZ n
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : 0 ≤ R ^ n / n.factorial := by positivity
    norm_num
    calc ‖signature hT Z n‖ ^ 2 ≤ (R ^ n / n.factorial) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (R ^ 2) ^ n / n.factorial / n.factorial := by rw [div_pow, ← pow_mul, mul_comm]; ring
      _ ≤ (R ^ 2) ^ n / n.factorial := div_le_self (by positivity) hf
  refine ⟨hmem X hXR, hmem Y hYR, ?_⟩
  set V := variation (fun t => X.val t - Y.val t)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set b : ℕ → ℝ := fun n => 3 * d * V / R * (2 * R) ^ n / n.factorial with hb
  have hbs : Summable b := by
    have := (Real.summable_pow_div_factorial (2 * R)).mul_left (3 * d * V / R)
    refine this.congr fun n => ?_
    simp only [hb]; ring
  have hbt : ∑' n, b n = 3 * d * Real.exp (2 * R) / R * V := by
    have : ∑' n, b n = 3 * d * V / R * ∑' n, (2 * R) ^ n / n.factorial := by
      rw [← tsum_mul_left]; congr 1; funext n; simp only [hb]; ring
    rw [this, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    ring
  have hb0 : ∀ n, 0 ≤ b n := fun n => by simp only [hb]; positivity
  have hC : 0 ≤ 3 * d * Real.exp (2 * R) / R * V := by positivity
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) hC fun s => ?_
  have hcoord : ∀ n, ‖((⟨signature hT X, hmem X hXR⟩ : SignatureHilbert d) -
      ⟨signature hT Y, hmem Y hYR⟩) n‖ ≤ b n := by
    intro n
    rw [lp.coeFn_sub]
    exact norm_sig_sub_le hT X Y R hR hXYR n
  have hnn : ∀ n, 0 ≤ ‖((⟨signature hT X, hmem X hXR⟩ : SignatureHilbert d) -
      ⟨signature hT Y, hmem Y hYR⟩) n‖ := fun n => norm_nonneg _
  norm_num
  calc ∑ n ∈ s, ‖((⟨signature hT X, hmem X hXR⟩ : SignatureHilbert d) -
        ⟨signature hT Y, hmem Y hYR⟩) n‖ ^ 2
      ≤ (∑ n ∈ s, ‖((⟨signature hT X, hmem X hXR⟩ : SignatureHilbert d) -
        ⟨signature hT Y, hmem Y hYR⟩) n‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun n _ => hnn n
    _ ≤ (∑ n ∈ s, b n) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hnn n) (Finset.sum_le_sum fun n _ => hcoord n) 2
    _ ≤ (∑' n, b n) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hb0 n) (hbs.sum_le_tsum s fun n _ => hb0 n) 2
    _ = (3 * d * Real.exp (2 * R) / R * V) ^ 2 := by rw [hbt]

end OMA.M483957

theorem OMA.solution : type_of% @OMA.S_mo_483957.main := OMA.M483957.main_proof
