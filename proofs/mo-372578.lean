import OMAStatements.S_mo_372578
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- Proof by @kent234535 (closed PR #248855, rejected only because it was filed before the
-- statement merged); recovered unchanged and re-checked.

namespace OMA.P_mo_372578

open Matrix LieAlgebra.SpecialLinear OMA.S_mo_372578

/-! ### Part 1: Nilpotent cone spans `sl (Fin n) K` and bracket-extension theorem -/

section Part1

variable {K : Type} [Field K] {n : ℕ}

private lemma matrix_single_sq_zero {i j : Fin n} (hij : i ≠ j) :
    (Matrix.single i j (1 : K)) ^ 2 = 0 := by
  rw [sq]
  ext a b
  simp only [Matrix.mul_apply, Matrix.single, Matrix.zero_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : i = a ∧ j = k
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hij]
  · simp [h1]

private lemma nilpotent_of_sq_zero {A : sl (Fin n) K} (hn : 2 ≤ n) (hsq : A.val ^ 2 = 0) :
    A ∈ nilpotentCone n K := by
  show A.val ^ n = 0
  rw [show A.val ^ n = A.val ^ (2 + (n - 2)) from congrArg (A.val ^ ·) (Nat.add_sub_of_le hn).symm,
    pow_add, hsq, zero_mul]

private def nilpSingle {i j : Fin n} (hij : i ≠ j) : sl (Fin n) K :=
  LieAlgebra.SpecialLinear.single i j hij (1 : K)

private lemma nilpSingle_mem (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    nilpSingle (K := K) hij ∈ nilpotentCone n K :=
  nilpotent_of_sq_zero hn (matrix_single_sq_zero hij)

/-- The traceless matrix `E_{ii} - E_{jj} + E_{ij} - E_{ji}`, whose square is zero in every characteristic. -/
private def nilpDiagComb {i j : Fin n} (hij : i ≠ j) : sl (Fin n) K :=
  LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K) +
    nilpSingle (K := K) hij - nilpSingle (K := K) hij.symm

private lemma nilpDiagComb_val {i j : Fin n} (hij : i ≠ j) (a b : Fin n) :
    (nilpDiagComb (K := K) hij).val a b =
      (if i = a ∧ i = b then 1 else 0) - (if j = a ∧ j = b then 1 else 0) +
      (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0) := by
  change (Matrix.single i i (1 : K) - Matrix.single j j (1 : K) +
    Matrix.single i j (1 : K) - Matrix.single j i (1 : K)) a b = _
  simp [Matrix.single]

private lemma nilpDiagComb_sq_zero {i j : Fin n} (hij : i ≠ j) :
    (nilpDiagComb (K := K) hij).val ^ 2 = 0 := by
  rw [sq]
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  have hzero : ∀ k : Fin n, k ≠ i → k ≠ j →
      (nilpDiagComb (K := K) hij).val a k * (nilpDiagComb (K := K) hij).val k b = 0 := by
    intro k hki hkj
    rw [nilpDiagComb_val]
    simp [hki.symm, hkj.symm]
  rw [Finset.sum_eq_add i j hij (fun k _ hk => hzero k hk.1 hk.2)
    (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
  rw [nilpDiagComb_val, nilpDiagComb_val, nilpDiagComb_val, nilpDiagComb_val]
  by_cases hai : i = a <;> by_cases haj : j = a <;>
    by_cases hbi : i = b <;> by_cases hbj : j = b <;>
    simp_all [Ne.symm]

private lemma nilpDiagComb_mem (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    nilpDiagComb (K := K) hij ∈ nilpotentCone n K :=
  nilpotent_of_sq_zero hn (nilpDiagComb_sq_zero hij)

private lemma singleSubSingle_mem_span (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K) ∈ Submodule.span K (nilpotentCone n K) := by
  have heq : LieAlgebra.SpecialLinear.singleSubSingle i j (1 : K) =
      nilpDiagComb (K := K) hij - nilpSingle (K := K) hij + nilpSingle (K := K) hij.symm := by
    dsimp [nilpDiagComb]
    abel
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.sub_mem _
      (Submodule.subset_span (nilpDiagComb_mem hn hij))
      (Submodule.subset_span (nilpSingle_mem hn hij)))
    (Submodule.subset_span (nilpSingle_mem hn hij.symm))

private lemma nilpotentCone_span_top (hn : 2 ≤ n) :
    Submodule.span K (nilpotentCone n K) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let i0 : Fin n := ⟨0, by omega⟩
  have htr : ∑ i : Fin n, A.val i i = 0 := LinearMap.mem_ker.mp A.property
  have hA_eq : A =
      ∑ i : Fin n, ∑ j : Fin n,
        (if h : i ≠ j then A.val i j • nilpSingle (K := K) h else 0) +
      ∑ i : Fin n,
        (if h : i ≠ i0 then A.val i i • LieAlgebra.SpecialLinear.singleSubSingle i i0 (1 : K) else 0) := by
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
      Matrix.add_apply, Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      have hoff : ∑ i : Fin n, ∑ j : Fin n,
          ((if h : i ≠ j then A.val i j • nilpSingle (K := K) h else 0) : sl (Fin n) K).val a a = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i ≠ j
        · have hne : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
          simp [h, nilpSingle, Matrix.single, hne]
        · simp [h]
      rw [hoff, zero_add]
      by_cases ha0 : a = i0
      · subst ha0
        have hdiag : ∑ i : Fin n,
            ((if h : i ≠ i0 then A.val i i • LieAlgebra.SpecialLinear.singleSubSingle i i0 (1 : K) else 0) :
              sl (Fin n) K).val i0 i0 = - ∑ i ∈ Finset.univ.erase i0, A.val i i := by
          rw [← Finset.sum_neg_distrib]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte, ZeroMemClass.coe_zero, Matrix.zero_apply,
            zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
          simp [hne, Matrix.single]
        rw [hdiag]
        have hsum := Finset.add_sum_erase Finset.univ (fun i => A.val i i) (Finset.mem_univ i0)
        rw [htr] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      · rw [Finset.sum_eq_single a]
        · simp [ha0, Matrix.single, Ne.symm ha0]
        · intro i _ hia
          by_cases hi0 : i ≠ i0
          · simp [hi0, Matrix.single, hia, Ne.symm ha0]
          · simp [hi0]
        · intro h; exact absurd (Finset.mem_univ a) h
    · have hdiag : ∑ i : Fin n,
          ((if h : i ≠ i0 then A.val i i • LieAlgebra.SpecialLinear.singleSubSingle i i0 (1 : K) else 0) :
            sl (Fin n) K).val a b = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi0 : i ≠ i0
        · have h1 : ¬ (i = a ∧ i = b) := fun ⟨p, q⟩ => hab (p.symm.trans q)
          have h2 : ¬ (i0 = a ∧ i0 = b) := fun ⟨p, q⟩ => hab (p.symm.trans q)
          simp [hi0, Matrix.single, h1, h2]
        · simp [hi0]
      rw [hdiag, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hab, nilpSingle, Matrix.single]
        · intro j _ hjb
          by_cases haj : a ≠ j
          · simp [haj, nilpSingle, Matrix.single, hjb]
          · simp [haj]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i ≠ j
        · simp [hij, nilpSingle, Matrix.single, hia]
        · simp [hij]
      · intro h; exact absurd (Finset.mem_univ a) h
  rw [hA_eq]
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (nilpSingle_mem hn h))
    · exact Submodule.zero_mem _
  · refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (singleSubSingle_mem_span hn h)
    · exact Submodule.zero_mem _

private lemma map_lie_of_nilpotent (hn : 2 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hN : ∀ A ∈ nilpotentCone n K, ∀ B ∈ nilpotentCone n K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) :
    ∀ A B : sl (Fin n) K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆ := by
  have hspan := nilpotentCone_span_top (K := K) hn
  have hleft : ∀ A ∈ nilpotentCone n K, ∀ B : sl (Fin n) K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆ := by
    intro A hA
    let S : Submodule K (sl (Fin n) K) :=
      { carrier := {B | Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆}
        add_mem' := fun {x y} hx hy => by
          show Φ ⁅A, x + y⁆ = ⁅Φ A, Φ (x + y)⁆
          rw [lie_add, map_add, map_add, lie_add, hx, hy]
        zero_mem' := by show Φ ⁅A, 0⁆ = ⁅Φ A, Φ 0⁆; simp
        smul_mem' := fun c {x} hx => by
          show Φ ⁅A, c • x⁆ = ⁅Φ A, Φ (c • x)⁆
          rw [lie_smul, map_smul, map_smul, lie_smul, hx] }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      intro B hB
      exact hN A hA B hB
    intro B
    have : B ∈ S := htop ▸ Submodule.mem_top
    exact this
  intro A B
  let T : Submodule K (sl (Fin n) K) :=
    { carrier := {X | Φ ⁅X, B⁆ = ⁅Φ X, Φ B⁆}
      add_mem' := fun {x y} hx hy => by
        show Φ ⁅x + y, B⁆ = ⁅Φ (x + y), Φ B⁆
        rw [add_lie, map_add, map_add, add_lie, hx, hy]
      zero_mem' := by show Φ ⁅0, B⁆ = ⁅Φ 0, Φ B⁆; simp
      smul_mem' := fun c {x} hx => by
        show Φ ⁅c • x, B⁆ = ⁅Φ (c • x), Φ B⁆
        rw [smul_lie, map_smul, map_smul, smul_lie, hx] }
  have htop : T = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro X hX
    exact hleft X hX B
  have : A ∈ T := htop ▸ Submodule.mem_top
  exact this

private def part1_lieEquiv (hn : 2 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hN : ∀ A ∈ nilpotentCone n K, ∀ B ∈ nilpotentCone n K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) :
    sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
  { Φ with map_lie' := fun {x y} => map_lie_of_nilpotent hn Φ hN x y }

end Part1

/-! ### Part 2: Complete flags, exact kernel of fundamental vector fields, and characteristic dichotomy -/

section Part2

private lemma exists_completeFlag_with_line {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (v : Fin n → K) (hv : v ≠ 0) :
    ∃ F : CompleteFlag n K, F.sub ⟨1, Nat.succ_le_succ hn⟩ = Submodule.span K {v} := by
  have hli : LinearIndepOn K id ({v} : Set (Fin n → K)) := by
    rw [LinearIndepOn, linearIndependent_iff']
    intro s g hsum i hi
    have hsi : s = {i} := by
      ext x
      constructor
      · intro _; exact Finset.mem_singleton.mpr (Subtype.ext (by rw [x.property, i.property]))
      · intro hx; rw [Finset.mem_singleton.mp hx]; exact hi
    rw [hsi, Finset.sum_singleton] at hsum
    have hiv : (i : Fin n → K) = v := i.property
    rw [id_eq, hiv] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hv
  let extSet : Set (Fin n → K) := hli.extend (Set.subset_univ _)
  let b0 : Module.Basis extSet K (Fin n → K) := Module.Basis.extend hli
  have hv_mem : v ∈ extSet := hli.subset_extend (Set.subset_univ _) (Set.mem_singleton v)
  have _ : Finite extSet := Module.Finite.finite_basis b0
  let _ := Fintype.ofFinite extSet
  have hcard : Fintype.card extSet = n := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fin_fun]
  let e0 : Fin n ≃ extSet := (Fintype.equivFinOfCardEq hcard).symm
  let i0 : Fin n := ⟨0, hn⟩
  let iv : Fin n := e0.symm ⟨v, hv_mem⟩
  let e : Fin n ≃ extSet := (Equiv.swap i0 iv).trans e0
  let b : Module.Basis (Fin n) K (Fin n → K) := b0.reindex e.symm
  have hb0 : b i0 = v := by
    rw [Module.Basis.reindex_apply]
    simp only [Equiv.symm_symm, e, Equiv.trans_apply, Equiv.swap_apply_left, iv, Equiv.apply_symm_apply]
    exact Module.Basis.extend_apply_self hli ⟨v, hv_mem⟩
  let subF : Fin (n + 1) → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (b '' {i : Fin n | i.val < k.val})
  have hmono : Monotone subF := by
    intro k₁ k₂ hk
    refine Submodule.span_mono (Set.image_mono fun i hi => lt_of_lt_of_le hi (Fin.le_iff_val_le_val.mp hk))
  have hrank : ∀ k : Fin (n + 1), Module.finrank K (subF k) = k.val := by
    intro k
    have himg : b '' {i : Fin n | i.val < k.val} =
        Set.range (fun i : {i : Fin n // i.val < k.val} => b i.val) := by
      ext x
      simp
    rw [show subF k = Submodule.span K (Set.range (fun i : {i : Fin n // i.val < k.val} => b i.val))
      from congrArg (Submodule.span K) himg]
    have hli_sub : LinearIndependent K (fun i : {i : Fin n // i.val < k.val} => b i.val) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli_sub]
    have hcard_k : Fintype.card {i : Fin n // i.val < k.val} = k.val := by
      let eqv : {i : Fin n // i.val < k.val} ≃ Fin k.val :=
        { toFun := fun i => ⟨i.val.val, i.property⟩
          invFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩, j.isLt⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_fin]
    exact hcard_k
  refine ⟨⟨subF, hmono, hrank⟩, ?_⟩
  have hset : b '' {i : Fin n | i.val < 1} = {v} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = i0 := Fin.ext (Nat.lt_one_iff.mp hi)
      rw [hi0, hb0]
    · rintro rfl
      exact ⟨i0, Nat.zero_lt_one, hb0⟩
  exact congrArg (Submodule.span K) hset

private lemma stabilizes_all_flags_iff {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (∀ F : CompleteFlag n K, StabilizesFlag A F) ↔
      ∃ c : K, A = c • (1 : Matrix (Fin n) (Fin n) K) := by
  constructor
  · intro hstab
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by ext i; exact i.elim0⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have heig : ∀ v : Fin n → K, v ≠ 0 → ∃ μ : K, A.mulVec v = μ • v := by
        intro v hv
        obtain ⟨F, hF⟩ := exists_completeFlag_with_line hn_pos v hv
        have hv_mem : v ∈ F.sub ⟨1, Nat.succ_le_succ hn_pos⟩ := by
          rw [hF]; exact Submodule.subset_span (Set.mem_singleton v)
        have hAv : A.mulVec v ∈ Submodule.span K {v} := hF ▸ hstab F ⟨1, Nat.succ_le_succ hn_pos⟩ v hv_mem
        rw [Submodule.mem_span_singleton] at hAv
        obtain ⟨μ, hμ⟩ := hAv
        exact ⟨μ, hμ.symm⟩
      have hdiag_ex : ∀ j : Fin n, ∃ d : K, A.mulVec (Pi.single j 1) = d • Pi.single j 1 := by
        intro j
        apply heig
        intro h0
        have := congrFun h0 j
        simp at this
      choose d hd using hdiag_ex
      have hA_entry : ∀ i j : Fin n, A i j = if i = j then d j else 0 := by
        intro i j
        have h := congrFun (hd j) i
        rw [Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply, op_smul_eq_smul, one_smul,
          Matrix.col_apply, Pi.single_apply, smul_eq_mul] at h
        by_cases hij : i = j
        · subst hij; simpa using h
        · simp [hij] at h ⊢; exact h
      have hd_eq : ∀ i j : Fin n, d i = d j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        · let v : Fin n → K := Pi.single i 1 + Pi.single j 1
          have hv : v ≠ 0 := by
            intro h0
            have := congrFun h0 i
            simp [v, hij] at this
          obtain ⟨μ, hμ⟩ := heig v hv
          have hAv : A.mulVec v = d i • Pi.single i 1 + d j • Pi.single j 1 := by
            dsimp [v]
            rw [Matrix.mulVec_add, hd i, hd j]
          rw [hAv] at hμ
          have hi := congrFun hμ i
          have hj := congrFun hμ j
          simp [v, hij, Ne.symm hij] at hi hj
          exact hi.trans hj.symm
      let i0 : Fin n := ⟨0, hn_pos⟩
      refine ⟨d i0, ?_⟩
      ext i j
      rw [hA_entry i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hd_eq i i0]
      · simp [hij]
  · rintro ⟨c, rfl⟩ F k v hv
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ c hv

private lemma sl_stabilizes_all_flags_zero {K : Type} [Field K] {n : ℕ}
    (hnK : (n : K) ≠ 0) (A : sl (Fin n) K)
    (hstab : ∀ F : CompleteFlag n K, StabilizesFlag A.val F) : A = 0 := by
  obtain ⟨c, hc⟩ := (stabilizes_all_flags_iff A.val).mp hstab
  have htr : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.property
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hnK
  apply Subtype.ext
  rw [hc, hc0, zero_smul]
  rfl

private lemma char2_counterexample :
    ∃ A : sl (Fin 2) (ZMod 2), A ≠ 0 ∧ ∀ F : CompleteFlag 2 (ZMod 2), StabilizesFlag A.val F := by
  let A : sl (Fin 2) (ZMod 2) := ⟨1, by
    change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0
    simp [Matrix.trace_one]
    decide⟩
  refine ⟨A, ?_, ?_⟩
  · intro h0
    have h1 := congrArg Subtype.val h0
    have h2 := congrFun (congrFun h1 0) 0
    simp [A] at h2
  · exact (stabilizes_all_flags_iff A.val).mpr ⟨1, by simp [A]⟩

end Part2

/-! ### Part 3: Global Lie algebra bundle isomorphism `End0Section E ≃ₗ⁅K⁆ End0Section E'` -/

section Part3

private lemma part3_bundle_iso (X U K : Type) [Field K] (r : ℕ) (hr : 2 ≤ r)
    (E E' : VectorBundleCocycle X U r K)
    (Φ : U → X → (sl (Fin r) K ≃ₗ[K] sl (Fin r) K))
    (hcompat : ∀ i j x (A : sl (Fin r) K),
      (Φ i x (conjSl (E.g i j x) A)).val =
        (E'.g i j x).val * (Φ j x A).val * (E'.g i j x)⁻¹.val)
    (hN : ∀ i x, ∀ A ∈ nilpotentCone r K, ∀ B ∈ nilpotentCone r K,
      Φ i x ⁅A, B⁆ = ⁅Φ i x A, Φ i x B⁆) :
    ∃ Ψ : End0Section E ≃ₗ⁅K⁆ End0Section E',
      ∀ s i x, (Ψ s).sec i x = Φ i x (s.sec i x) := by
  have hlie : ∀ i x (A B : sl (Fin r) K), Φ i x ⁅A, B⁆ = ⁅Φ i x A, Φ i x B⁆ :=
    fun i x => map_lie_of_nilpotent hr (Φ i x) (hN i x)
  let toFun : End0Section E → End0Section E' := fun s =>
    { sec := fun i x => Φ i x (s.sec i x)
      compat := fun i j x => by
        have hs : s.sec i x = conjSl (E.g i j x) (s.sec j x) :=
          Subtype.ext (s.compat i j x)
        rw [hs]
        exact hcompat i j x (s.sec j x) }
  let invFun : End0Section E' → End0Section E := fun s' =>
    { sec := fun i x => (Φ i x).symm (s'.sec i x)
      compat := fun i j x => by
        have hEq : (Φ i x).symm (s'.sec i x) = conjSl (E.g i j x) ((Φ j x).symm (s'.sec j x)) := by
          apply (Φ i x).injective
          apply Subtype.ext
          rw [(Φ i x).apply_symm_apply, hcompat i j x ((Φ j x).symm (s'.sec j x)),
            (Φ j x).apply_symm_apply]
          exact s'.compat i j x
        exact congrArg Subtype.val hEq }
  let Ψ : End0Section E ≃ₗ⁅K⁆ End0Section E' :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun s => by
        cases s
        show End0Section.mk _ _ = End0Section.mk _ _
        congr 1; funext i x
        exact (Φ i x).symm_apply_apply _
      right_inv := fun s' => by
        cases s'
        show End0Section.mk _ _ = End0Section.mk _ _
        congr 1; funext i x
        exact (Φ i x).apply_symm_apply _
      map_add' := fun a b => by
        show End0Section.mk _ _ = End0Section.mk _ _
        congr 1; funext i x
        exact map_add (Φ i x) _ _
      map_smul' := fun c a => by
        show End0Section.mk _ _ = End0Section.mk _ _
        congr 1; funext i x
        exact map_smul (Φ i x) c _
      map_lie' := fun {a b} => by
        show End0Section.mk _ _ = End0Section.mk _ _
        congr 1; funext i x
        exact hlie i x _ _ }
  exact ⟨Ψ, fun _ _ _ => rfl⟩

end Part3

/-! ### Part 4: Inner `Ad_g` vs. outer flag-dualization `τ(A) = -Aᵀ` -/

section Part4

private lemma conj_pow {K : Type} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (g.val * M * g⁻¹.val) ^ k = g.val * M ^ k * g⁻¹.val := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    have hinv : g⁻¹.val * g.val = 1 := Units.inv_mul g
    calc (g.val * M ^ k * g⁻¹.val) * (g.val * M * g⁻¹.val)
        = g.val * M ^ k * (g⁻¹.val * g.val) * M * g⁻¹.val := by simp [Matrix.mul_assoc]
      _ = g.val * (M ^ k * M) * g⁻¹.val := by rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]

private lemma part4_inner (K : Type) [Field K] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ Ad_g : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
      (∀ A, (Ad_g A).val = g.val * A.val * g⁻¹.val) ∧
      (∀ A ∈ nilpotentCone n K, Ad_g A ∈ nilpotentCone n K) := by
  have hinv : g⁻¹.val * g.val = 1 := Units.inv_mul g
  have hmul : g.val * g⁻¹.val = 1 := Units.mul_inv g
  let Ad_g : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
    { toFun := conjSl g
      invFun := conjSl g⁻¹
      left_inv := fun A => by
        apply Subtype.ext
        change g⁻¹.val * (g.val * A.val * g⁻¹.val) * (g⁻¹)⁻¹.val = A.val
        simp only [inv_inv]
        calc g⁻¹.val * (g.val * A.val * g⁻¹.val) * g.val
            = (g⁻¹.val * g.val) * A.val * (g⁻¹.val * g.val) := by simp [Matrix.mul_assoc]
          _ = A.val := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun A => by
        apply Subtype.ext
        change g.val * (g⁻¹.val * A.val * (g⁻¹)⁻¹.val) * g⁻¹.val = A.val
        simp only [inv_inv]
        calc g.val * (g⁻¹.val * A.val * g.val) * g⁻¹.val
            = (g.val * g⁻¹.val) * A.val * (g.val * g⁻¹.val) := by simp [Matrix.mul_assoc]
          _ = A.val := by rw [hmul, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun A B => by
        apply Subtype.ext
        change g.val * (A.val + B.val) * g⁻¹.val =
          g.val * A.val * g⁻¹.val + g.val * B.val * g⁻¹.val
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by
        apply Subtype.ext
        change g.val * (c • A.val) * g⁻¹.val = c • (g.val * A.val * g⁻¹.val)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      map_lie' := fun {A B} => by
        apply Subtype.ext
        change g.val * (A.val * B.val - B.val * A.val) * g⁻¹.val =
          (g.val * A.val * g⁻¹.val) * (g.val * B.val * g⁻¹.val) -
          (g.val * B.val * g⁻¹.val) * (g.val * A.val * g⁻¹.val)
        have h1 : (g.val * A.val * g⁻¹.val) * (g.val * B.val * g⁻¹.val) =
            g.val * (A.val * B.val) * g⁻¹.val := by
          calc (g.val * A.val * g⁻¹.val) * (g.val * B.val * g⁻¹.val)
              = g.val * A.val * (g⁻¹.val * g.val) * B.val * g⁻¹.val := by simp [Matrix.mul_assoc]
            _ = g.val * (A.val * B.val) * g⁻¹.val := by rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        have h2 : (g.val * B.val * g⁻¹.val) * (g.val * A.val * g⁻¹.val) =
            g.val * (B.val * A.val) * g⁻¹.val := by
          calc (g.val * B.val * g⁻¹.val) * (g.val * A.val * g⁻¹.val)
              = g.val * B.val * (g⁻¹.val * g.val) * A.val * g⁻¹.val := by simp [Matrix.mul_assoc]
            _ = g.val * (B.val * A.val) * g⁻¹.val := by rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul] }
  refine ⟨Ad_g, fun _ => rfl, fun A hA => ?_⟩
  show (g.val * A.val * g⁻¹.val) ^ n = 0
  rw [conj_pow, hA, Matrix.mul_zero, Matrix.zero_mul]

private def negTransposeSl {K : Type} [Field K] {n : ℕ} (A : sl (Fin n) K) : sl (Fin n) K :=
  ⟨-(A.val)ᵀ, by
    change Matrix.trace (-(A.val)ᵀ) = 0
    have hA : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.property
    rw [Matrix.trace_neg, Matrix.trace_transpose, hA, neg_zero]⟩

private lemma part4_dual (K : Type) [Field K] (n : ℕ) :
    ∃ τ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
      (∀ A, (τ A).val = -(A.val)ᵀ) ∧
      (∀ A ∈ nilpotentCone n K, τ A ∈ nilpotentCone n K) ∧
      (∀ (A : sl (Fin n) K) (F : CompleteFlag n K), StabilizesFlag A.val F →
        ∀ k w, (∀ v ∈ F.sub k, dotProduct w v = 0) →
          ∀ v ∈ F.sub k, dotProduct ((τ A).val.mulVec w) v = 0) := by
  let τ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
    { toFun := negTransposeSl
      invFun := negTransposeSl
      left_inv := fun A => by
        apply Subtype.ext
        change -(-(A.val)ᵀ)ᵀ = A.val
        simp
      right_inv := fun A => by
        apply Subtype.ext
        change -(-(A.val)ᵀ)ᵀ = A.val
        simp
      map_add' := fun A B => by
        apply Subtype.ext
        change -(A.val + B.val)ᵀ = -(A.val)ᵀ + -(B.val)ᵀ
        rw [Matrix.transpose_add, neg_add]
      map_smul' := fun c A => by
        apply Subtype.ext
        change -(c • A.val)ᵀ = c • (-(A.val)ᵀ)
        rw [Matrix.transpose_smul, smul_neg]
      map_lie' := fun {A B} => by
        apply Subtype.ext
        change -(A.val * B.val - B.val * A.val)ᵀ =
          (-(A.val)ᵀ) * (-(B.val)ᵀ) - (-(B.val)ᵀ) * (-(A.val)ᵀ)
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
        simp [neg_sub] }
  refine ⟨τ, fun _ => rfl, ?_, ?_⟩
  · intro A hA
    show (-(A.val)ᵀ) ^ n = 0
    rw [neg_pow, ← Matrix.transpose_pow, hA, Matrix.transpose_zero, mul_zero]
  · intro A F hstab k w hw v hv
    change dotProduct ((-(A.val)ᵀ).mulVec w) v = 0
    rw [Matrix.neg_mulVec, neg_dotProduct]
    have hdot : dotProduct ((A.val)ᵀ.mulVec w) v = dotProduct w (A.val.mulVec v) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hdot, hw (A.val.mulVec v) (hstab k v hv), neg_zero]

private lemma part4_outer_sl3 :
    ¬ ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℚ,
      ∀ A : sl (Fin 3) ℚ, -(A.val)ᵀ = g.val * A.val * g⁻¹.val := by
  rintro ⟨g, hg⟩
  let Xmat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -2]
  let X : sl (Fin 3) ℚ := ⟨Xmat, by
    change Matrix.trace Xmat = 0
    simp [Xmat, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num⟩
  have hX := hg X
  have hcube : (-(X.val)ᵀ) ^ 3 = g.val * X.val ^ 3 * g⁻¹.val := by
    rw [hX, conj_pow]
  have htr_eq := congrArg Matrix.trace hcube
  have htr_rhs : Matrix.trace (g.val * X.val ^ 3 * g⁻¹.val) = Matrix.trace (X.val ^ 3) := by
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  have htr_lhs : Matrix.trace ((-(X.val)ᵀ) ^ 3) = -Matrix.trace (X.val ^ 3) := by
    rw [neg_pow, show (-1 : Matrix (Fin 3) (Fin 3) ℚ) ^ 3 = -1 by norm_num,
      neg_one_mul, ← Matrix.transpose_pow, Matrix.trace_neg, Matrix.trace_transpose]
  rw [htr_lhs, htr_rhs] at htr_eq
  have htr_val : Matrix.trace (X.val ^ 3) = -6 := by
    change Matrix.trace (Xmat ^ 3) = -6
    have hpow : Xmat ^ 3 = Matrix.diagonal ![1, 1, (-8 : ℚ)] := by
      dsimp [Xmat]
      rw [Matrix.diagonal_pow]
      congr 1
      funext i
      fin_cases i <;> norm_num
    rw [hpow, Matrix.trace_diagonal, Fin.sum_univ_three]
    change (1 : ℚ) + 1 + (-8) = -6
    norm_num
  rw [htr_val] at htr_eq
  norm_num at htr_eq

end Part4

end OMA.P_mo_372578

theorem OMA.solution : type_of% @OMA.S_mo_372578.main :=
  ⟨fun _ _ _ hn =>
    ⟨OMA.P_mo_372578.nilpotentCone_span_top hn,
     fun Φ hN => ⟨OMA.P_mo_372578.part1_lieEquiv hn Φ hN, fun _ => rfl⟩⟩,
   ⟨fun _ _ _ A => OMA.P_mo_372578.stabilizes_all_flags_iff A,
    fun _ _ _ hnK A hstab => OMA.P_mo_372578.sl_stabilizes_all_flags_zero hnK A hstab,
    OMA.P_mo_372578.char2_counterexample⟩,
   fun X U K _ r hr E E' Φ hcompat hN =>
     OMA.P_mo_372578.part3_bundle_iso X U K r hr E E' Φ hcompat hN,
   ⟨fun K _ n g => OMA.P_mo_372578.part4_inner K n g,
    fun K _ n => OMA.P_mo_372578.part4_dual K n,
    OMA.P_mo_372578.part4_outer_sl3⟩⟩
