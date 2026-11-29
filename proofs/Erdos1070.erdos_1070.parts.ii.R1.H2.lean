import OMAReductions.R_Erdos1070_erdos_1070_parts_ii_R1
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators
open Finset

namespace Erdos1070H2Proof

private lemma star_eq_inv_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : star a = a⁻¹ := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; norm_num at ha
  have hmul : a * star a = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  exact (eq_inv_of_mul_eq_one_right hmul)

private lemma box_boundary_card {α : Type*} [Fintype α] [DecidableEq α] (M K : ℕ) (hM : 0 < M) :
    ((Finset.univ : Finset (α → Fin M)).filter
      (fun f => ¬ ∀ i : α, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M)).card ≤
    2 * Fintype.card α * K * M ^ (Fintype.card α - 1) := by
  classical
  have hsub : (Finset.univ.filter fun f : α → Fin M =>
        ¬ ∀ i : α, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M) ⊆
      Finset.univ.biUnion fun i : α =>
        Finset.univ.filter fun f : α → Fin M => (f i : ℕ) < K ∨ M ≤ (f i : ℕ) + K := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_and_or, not_le, not_lt] at hf
    obtain ⟨i, hi⟩ := hf
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hslice (i : α) :
      (Finset.univ.filter fun f : α → Fin M => (f i : ℕ) < K ∨ M ≤ (f i : ℕ) + K).card ≤
      2 * K * M ^ (Fintype.card α - 1) := by
    let e : (α → Fin M) ≃ Fin M × ({j : α // j ≠ i} → Fin M) :=
      { toFun := fun f => (f i, fun j => f j.1)
        invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun f => by ext j; dsimp; split_ifs with h <;> [subst h; skip] <;> rfl
        right_inv := fun ⟨x, g⟩ => Prod.ext (by simp) (by funext j; simp [j.2]) }
    let B : Finset (Fin M) := Finset.univ.filter fun x : Fin M => (x : ℕ) < K ∨ M ≤ (x : ℕ) + K
    have hcard_eq :
        (Finset.univ.filter fun f : α → Fin M => (f i : ℕ) < K ∨ M ≤ (f i : ℕ) + K).card =
        (B ×ˢ (Finset.univ : Finset ({j : α // j ≠ i} → Fin M))).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
        exact hp1
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hB : B.card ≤ 2 * K := by
      have hB_sub : B ⊆ (Finset.univ.filter fun x : Fin M => (x : ℕ) < K) ∪
          (Finset.univ.filter fun x : Fin M => M ≤ (x : ℕ) + K) := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      refine (Finset.card_le_card hB_sub).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 : (Finset.univ.filter fun x : Fin M => (x : ℕ) < K).card ≤ K := by
        have h_img : (Finset.univ.filter fun x : Fin M => (x : ℕ) < K).image Fin.val ⊆ Finset.range K := by
          intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        have h_eq := Finset.card_image_of_injective
          (Finset.univ.filter fun x : Fin M => (x : ℕ) < K) Fin.val_injective
        rw [← h_eq]
        exact (Finset.card_le_card h_img).trans (by simp)
      have h2 : (Finset.univ.filter fun x : Fin M => M ≤ (x : ℕ) + K).card ≤ K := by
        have h_img : (Finset.univ.filter fun x : Fin M => M ≤ (x : ℕ) + K).image (fun x : Fin M => M - 1 - x.1) ⊆
            Finset.range K := by
          intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
          have hx1 := (Finset.mem_filter.mp hx).2
          have hx2 := x.isLt
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun x : Fin M => M - 1 - x.1)
            (Finset.univ.filter fun x : Fin M => M ≤ (x : ℕ) + K) := by
          intro x _ y _ hxy
          dsimp only at hxy
          have hx2 := x.isLt
          have hy2 := y.isLt
          exact Fin.ext (by omega)
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card h_img).trans (by simp)
      omega
    exact Nat.mul_le_mul_right _ hB
  calc ∑ i : α, (Finset.univ.filter fun f : α → Fin M => (f i : ℕ) < K ∨ M ≤ (f i : ℕ) + K).card
      ≤ ∑ _i : α, (2 * K * M ^ (Fintype.card α - 1)) := Finset.sum_le_sum fun i _ => hslice i
    _ = Fintype.card α * (2 * K * M ^ (Fintype.card α - 1)) := by simp
    _ = 2 * Fintype.card α * K * M ^ (Fintype.card α - 1) := by ring

private lemma box_boundary_ratio {α : Type*} [Fintype α] [DecidableEq α] (M K : ℕ) (hM : 0 < M) :
    (((Finset.univ : Finset (α → Fin M)).filter
      (fun f => ¬ ∀ i : α, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M)).card : ℝ) /
      ((Fintype.card (α → Fin M) : ℕ) : ℝ) ≤
    (2 * (Fintype.card α : ℝ) * (K : ℝ)) / (M : ℝ) := by
  by_cases hd : Fintype.card α = 0
  · have hzero : ((Finset.univ : Finset (α → Fin M)).filter
        (fun f => ¬ ∀ i : α, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M)).card = 0 := by
      have hle := box_boundary_card (α := α) M K hM
      rw [hd] at hle
      simpa using hle
    rw [hzero, hd]; simp
  · have hd_pos : 1 ≤ Fintype.card α := Nat.pos_of_ne_zero hd
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hpow_eq : (M : ℝ) ^ (Fintype.card α) = (M : ℝ) * (M : ℝ) ^ (Fintype.card α - 1) := by
      conv_lhs => rw [show Fintype.card α = (Fintype.card α - 1) + 1 by omega, pow_succ, mul_comm]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hpow_eq]
    have hnum : (((Finset.univ : Finset (α → Fin M)).filter
        (fun f => ¬ ∀ i : α, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M)).card : ℝ) ≤
        2 * (Fintype.card α : ℝ) * (K : ℝ) * (M : ℝ) ^ (Fintype.card α - 1) := by
      exact_mod_cast box_boundary_card (α := α) M K hM
    have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (Fintype.card α - 1) := pow_pos hM_pos _
    rw [div_le_div_iff₀ (mul_pos hM_pos hpow_pos) hM_pos]
    nlinarith

private lemma rot_isometry {k : ℕ} (a : Fin k → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (s : Bool) (m : Fin k → ℤ) (z w : ℂ) :
    dist ((∏ j : Fin k, (a j) ^ (m j)) * (if s then star z else z))
         ((∏ j : Fin k, (a j) ^ (m j)) * (if s then star w else w)) = dist z w := by
  have hnorm_prod : ‖∏ j : Fin k, (a j) ^ (m j)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, ha j, one_zpow]
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hnorm_prod, one_mul]
  cases s
  · simp
  · simp only [↓reduceIte, ← star_sub, norm_star]

private lemma mul_ite_star (P a z : ℂ) (ha : star a = a⁻¹) (s fl : Bool) :
    P * (if s then star (a * if fl then star z else z) else a * if fl then star z else z) =
    P * (if s then a⁻¹ else a) * (if xor s fl then star z else z) := by
  cases s <;> cases fl <;> simp [ha] <;> ring

end Erdos1070H2Proof

open Erdos1070H2Proof

theorem OMA.solution : OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H2 := by
  classical
  intro p C hC hInd ε hε
  let k : ℕ := C.length
  -- Extract isometry parameters for each entry of `C`
  have hC_idx : ∀ j : Fin k, ∃ (a b : ℂ) (fl : Bool), ‖a‖ = 1 ∧
      (C[j.1]'j.2).2.1.image (fun i => a * (if fl then star (p i) else p i) + b) =
        (C[j.1]'j.2).2.2.image p := by
    intro j
    obtain ⟨a, b, ha, hcases⟩ := hC (C[j.1]'j.2) (List.getElem_mem j.2)
    rcases hcases with h1 | h2
    · exact ⟨a, b, false, ha, by simpa using h1⟩
    · exact ⟨a, b, true, ha, by simpa using h2⟩
  choose a b fl ha himg using hC_idx
  have ha_ne (j : Fin k) : a j ≠ 0 := by
    intro h; have := ha j; rw [h, norm_zero] at this; norm_num at this
  -- Choose rotation box size `N` so `2 * k / N ≤ ε / 2` and `N ≥ 3`
  let N : ℕ := max 3 (Nat.ceil ((4 * (k : ℝ) + 1) / ε))
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by omega
  have hN_bound : (2 * (k : ℝ)) / (N : ℝ) ≤ ε / 2 := by
    have h1 : (4 * (k : ℝ) + 1) / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 4 * (k : ℝ) + 1 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp h1
    rw [div_le_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < N)]
    linarith
  -- Rotation state space `Rot = Bool × (Fin k → Fin N)`
  let Rot := Bool × (Fin k → Fin N)
  let rot (q : Rot) (z : ℂ) : ℂ :=
    (∏ j : Fin k, (a j) ^ ((q.2 j : ℕ) : ℤ)) * (if q.1 then star z else z)
  have hrot_add (q : Rot) (z w : ℂ) : rot q (z + w) = rot q z + rot q w := by
    dsimp only [rot]
    cases q.1 <;> simp [mul_add]
  have hrot_iso (q : Rot) (z w : ℂ) : dist (rot q z) (rot q w) = dist z w :=
    rot_isometry a ha q.1 (fun j => ((q.2 j : ℕ) : ℤ)) z w
  -- Build the finitely generated `ℤ`-submodule `L ≤ ℂ` spanned by all `rot q (p i)` and `rot q (b j)`
  let GenP : Finset ℂ := Finset.univ.biUnion fun q : Rot => Finset.univ.image fun i : Fin 29 => rot q (p i)
  let GenB : Finset ℂ := Finset.univ.biUnion fun q : Rot => Finset.univ.image fun j : Fin k => rot q (b j)
  let Gen : Finset ℂ := GenP ∪ GenB
  have hmem_GenP (q : Rot) (i : Fin 29) : rot q (p i) ∈ Gen :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  have hmem_GenB (q : Rot) (j : Fin k) : rot q (b j) ∈ Gen :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
  let L : Submodule ℤ ℂ := Submodule.span ℤ (Gen : Set ℂ)
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Gen.finite_toSet
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let e : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let d : ℕ := Fintype.card ι
  -- Coordinate function for elements of `Gen`
  let coord (v : ℂ) (hv : v ∈ Gen) : ι → ℤ :=
    fun l => e.repr ⟨v, Submodule.subset_span hv⟩ l
  have hcoord_sum (v : ℂ) (hv : v ∈ Gen) :
      (∑ l : ι, ((coord v hv l : ℤ) : ℂ) * (e l : ℂ)) = v := by
    have h1 := e.sum_repr ⟨v, Submodule.subset_span hv⟩
    have h2 : ((∑ l : ι, e.repr ⟨v, Submodule.subset_span hv⟩ l • e l : L) : ℂ) = v :=
      congrArg (fun x : L => (x : ℂ)) h1
    calc (∑ l : ι, ((coord v hv l : ℤ) : ℂ) * (e l : ℂ))
        = ((∑ l : ι, e.repr ⟨v, Submodule.subset_span hv⟩ l • e l : L) : ℂ) := by
          rw [AddSubmonoidClass.coe_finset_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          change ((e.repr ⟨v, Submodule.subset_span hv⟩ l : ℤ) : ℂ) * (e l : ℂ) =
            ((e.repr ⟨v, Submodule.subset_span hv⟩ l • e l : L) : ℂ)
          rw [SetLike.val_smul, zsmul_eq_mul]
      _ = v := h2
  -- Uniform bound `K` on coordinates of `Gen`
  let K : ℕ := 1 + Finset.univ.sup (fun v : Gen => Finset.univ.sup fun l : ι => (coord v.1 v.2 l).natAbs)
  have hK_bound (v : ℂ) (hv : v ∈ Gen) (l : ι) : (coord v hv l).natAbs ≤ K := by
    have h1 : (coord v hv l).natAbs ≤
        Finset.univ.sup (fun l' : ι => (coord v hv l').natAbs) :=
      Finset.le_sup (f := fun l' : ι => (coord v hv l').natAbs) (Finset.mem_univ l)
    have h2 : Finset.univ.sup (fun l' : ι => (coord v hv l').natAbs) ≤
        Finset.univ.sup (fun w : Gen => Finset.univ.sup fun l' : ι => (coord w.1 w.2 l').natAbs) :=
      Finset.le_sup (f := fun w : Gen => Finset.univ.sup fun l' : ι => (coord w.1 w.2 l').natAbs)
        (Finset.mem_univ ⟨v, hv⟩)
    omega
  -- Choose translation box size `M` so `2 * K + 1 < M` and `2 * d * K / M ≤ ε / 2`
  let M : ℕ := max (2 * K + 2) (Nat.ceil ((4 * (d : ℝ) * (K : ℝ) + 1) / ε))
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hM_bound : (2 * (d : ℝ) * (K : ℝ)) / (M : ℝ) ≤ ε / 2 := by
    have h1 : (4 * (d : ℝ) * (K : ℝ) + 1) / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 4 * (d : ℝ) * (K : ℝ) + 1 ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp h1
    rw [div_le_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < M)]
    linarith
  -- Translation state space `Trans = ι → Fin M`
  let Trans := ι → Fin M
  let toComplex (c : Trans) : ℂ := ∑ l : ι, (((c l : ℕ) : ℤ) : ℂ) * (e l : ℂ)
  have htoComplex_inj : Function.Injective toComplex := by
    intro c₁ c₂ h
    have hL : (∑ l : ι, ((c₁ l : ℕ) : ℤ) • e l : L) = (∑ l : ι, ((c₂ l : ℕ) : ℤ) • e l : L) := by
      apply Subtype.ext
      simpa [toComplex, Submodule.coe_sum, zsmul_eq_mul] using h
    funext l
    have hl := congrArg (fun x : L => e.repr x l) hL
    simp only [map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
    exact Fin.ext (Int.ofNat.inj hl)
  -- Apply the independence hypothesis to `X = toComplex '' Trans`
  let X : Finset ℂ := Finset.univ.image toComplex
  have hX_card : X.card = Fintype.card Trans := by
    rw [Finset.card_image_of_injective _ htoComplex_inj, Finset.card_univ]
  obtain ⟨B, hBX, hB_card, hB_ind⟩ := hInd X
  -- Define `I_of (c, q)` and the probability measure `μ`
  let I_of (c : Trans) (q : Rot) : Finset (Fin 29) :=
    Finset.univ.filter fun i : Fin 29 => toComplex c + rot q (p i) ∈ B
  let totalCard : ℕ := Fintype.card (Trans × Rot)
  have htotal_pos : (0 : ℝ) < totalCard := by
    have h1 : 0 < Fintype.card Trans := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos hM_pos _
    have h2 : 0 < Fintype.card Rot := by
      dsimp only [Rot]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_pos (by decide) (pow_pos hN_pos _)
    exact_mod_cast (show 0 < totalCard by dsimp only [totalCard]; rw [Fintype.card_prod]; exact Nat.mul_pos h1 h2)
  let μ (I : Finset (Fin 29)) : ℝ :=
    ((Finset.univ.filter fun cq : Trans × Rot => I_of cq.1 cq.2 = I).card : ℝ) / (totalCard : ℝ)
  -- Helper: `moment S` equals the fraction of `(c, q)` with `S ⊆ I_of c q`
  have hmoment_eq (S : Finset (Fin 29)) :
      (∑ I : Finset (Fin 29), if S ⊆ I then μ I else 0) =
      ((Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card : ℝ) / (totalCard : ℝ) := by
    dsimp only [μ]
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext cq
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨I, hSI, rfl⟩; exact hSI
      · intro hS; exact ⟨I_of cq.1 cq.2, hS, rfl⟩
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro cq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Inner boxes for translations and rotations
  let InnerTrans : Finset Trans :=
    Finset.univ.filter fun c : Trans => ∀ l : ι, K ≤ (c l : ℕ) ∧ (c l : ℕ) + K < M
  let InnerRot : Finset Rot :=
    Finset.univ.filter fun q : Rot => ∀ j : Fin k, 1 ≤ (q.2 j : ℕ) ∧ (q.2 j : ℕ) + 1 < N
  have hInnerTrans_ratio :
      (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) / (Fintype.card Trans : ℝ) ≤ ε / 2 := by
    have hbr := box_boundary_ratio (α := ι) M K hM_pos
    have hcard : ((Finset.univ : Finset Trans) \ InnerTrans).card =
        ((Finset.univ : Finset (ι → Fin M)).filter
          (fun f => ¬ ∀ i : ι, K ≤ (f i : ℕ) ∧ (f i : ℕ) + K < M)).card := by
      congr 1; ext c; simp [InnerTrans]
    rw [hcard]
    exact hbr.trans hM_bound
  have hInnerRot_ratio :
      (((Finset.univ : Finset Rot) \ InnerRot).card : ℝ) / (Fintype.card Rot : ℝ) ≤ ε / 2 := by
    let BadM : Finset (Fin k → Fin N) :=
      (Finset.univ : Finset (Fin k → Fin N)).filter
        (fun m => ¬ ∀ j : Fin k, 1 ≤ (m j : ℕ) ∧ (m j : ℕ) + 1 < N)
    have hfilt : (Finset.univ : Finset Rot) \ InnerRot =
        (Finset.univ : Finset Bool) ×ˢ BadM := by
      ext ⟨s, m⟩
      rw [Finset.mem_sdiff, Finset.mem_product]
      simp [InnerRot, BadM]
    rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have hcard_rot : (Fintype.card Rot : ℝ) = 2 * (Fintype.card (Fin k → Fin N) : ℝ) := by
      dsimp only [Rot]; rw [Fintype.card_prod, Fintype.card_bool]; push_cast; rfl
    rw [Nat.cast_mul, Nat.cast_ofNat, hcard_rot, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hbr := box_boundary_ratio (α := Fin k) N 1 hN_pos
    have hcard : BadM.card = ((Finset.univ : Finset (Fin k → Fin N)).filter
        (fun m => ¬ ∀ j : Fin k, 1 ≤ (m j : ℕ) ∧ (m j : ℕ) + 1 < N)).card := rfl
    rw [hcard]
    have hbr' : (((Finset.univ : Finset (Fin k → Fin N)).filter
        (fun m => ¬ ∀ j : Fin k, 1 ≤ (m j : ℕ) ∧ (m j : ℕ) + 1 < N)).card : ℝ) /
        (Fintype.card (Fin k → Fin N) : ℝ) ≤ (2 * (k : ℝ)) / (N : ℝ) := by
      simpa [Fintype.card_fin] using hbr
    exact hbr'.trans hN_bound
  -- Helper: shifting `c ∈ InnerTrans` by `± coord v hv` stays in `Trans` and adds `± v`
  have hshift_add (c : Trans) (hc : c ∈ InnerTrans) (v : ℂ) (hv : v ∈ Gen) :
      ∃ c' : Trans, (∀ l : ι, ((c' l : ℕ) : ℤ) = ((c l : ℕ) : ℤ) + coord v hv l) ∧
        toComplex c' = toComplex c + v := by
    have hc' := (Finset.mem_filter.mp hc).2
    have hmem (l : ι) : 0 ≤ ((c l : ℕ) : ℤ) + coord v hv l ∧
        ((c l : ℕ) : ℤ) + coord v hv l < (M : ℤ) := by
      have hK := hK_bound v hv l
      have hcl := hc' l
      omega
    refine ⟨fun l => ⟨(((c l : ℕ) : ℤ) + coord v hv l).toNat, by
      have := hmem l; omega⟩, ?_, ?_⟩
    · intro l
      have := hmem l
      dsimp only
      omega
    · dsimp only [toComplex]
      calc (∑ l : ι, (((( ((c l : ℕ) : ℤ) + coord v hv l).toNat : ℕ) : ℤ) : ℂ) * (e l : ℂ))
          = (∑ l : ι, (((c l : ℕ) : ℤ) : ℂ) * (e l : ℂ)) +
            (∑ l : ι, ((coord v hv l : ℤ) : ℂ) * (e l : ℂ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              have := hmem l
              have heq : ((((c l : ℕ) : ℤ) + coord v hv l).toNat : ℤ) = ((c l : ℕ) : ℤ) + coord v hv l := by omega
              rw [heq]; push_cast; ring
        _ = (∑ l : ι, (((c l : ℕ) : ℤ) : ℂ) * (e l : ℂ)) + v := by rw [hcoord_sum v hv]
  have hshift_sub (c : Trans) (hc : c ∈ InnerTrans) (v : ℂ) (hv : v ∈ Gen) :
      ∃ c' : Trans, (∀ l : ι, ((c' l : ℕ) : ℤ) = ((c l : ℕ) : ℤ) - coord v hv l) ∧
        toComplex c' + v = toComplex c := by
    have hc' := (Finset.mem_filter.mp hc).2
    have hmem (l : ι) : 0 ≤ ((c l : ℕ) : ℤ) - coord v hv l ∧
        ((c l : ℕ) : ℤ) - coord v hv l < (M : ℤ) := by
      have hK := hK_bound v hv l
      have hcl := hc' l
      omega
    refine ⟨fun l => ⟨(((c l : ℕ) : ℤ) - coord v hv l).toNat, by
      have := hmem l; omega⟩, ?_, ?_⟩
    · intro l
      have := hmem l
      dsimp only
      omega
    · dsimp only [toComplex]
      calc (∑ l : ι, ((((((c l : ℕ) : ℤ) - coord v hv l).toNat : ℕ) : ℤ) : ℂ) * (e l : ℂ)) + v
          = (∑ l : ι, ((((((c l : ℕ) : ℤ) - coord v hv l).toNat : ℕ) : ℤ) : ℂ) * (e l : ℂ)) +
            (∑ l : ι, ((coord v hv l : ℤ) : ℂ) * (e l : ℂ)) := by rw [hcoord_sum v hv]
        _ = ∑ l : ι, (((c l : ℕ) : ℤ) : ℂ) * (e l : ℂ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              have := hmem l
              have heq : ((((c l : ℕ) : ℤ) - coord v hv l).toNat : ℤ) = ((c l : ℕ) : ℤ) - coord v hv l := by omega
              rw [heq]; push_cast; ring
  -- Now prove all 5 conclusions for `μ`
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Nonnegativity
    intro I; exact div_nonneg (Nat.cast_nonneg _) htotal_pos.le
  · -- 2. Total mass = 1
    have h := hmoment_eq ∅
    have h1 : (∑ I : Finset (Fin 29), if (∅ : Finset (Fin 29)) ⊆ I then μ I else 0) =
        ∑ I : Finset (Fin 29), μ I := by
      refine Finset.sum_congr rfl fun I _ => by simp
    rw [← h1, h]
    have h2 : (Finset.univ.filter fun cq : Trans × Rot => (∅ : Finset (Fin 29)) ⊆ I_of cq.1 cq.2) =
        Finset.univ := by
      ext cq; simp
    rw [h2, Finset.card_univ, div_self htotal_pos.ne']
  · -- 3. Support on independent sets
    intro I hnot
    dsimp only [μ]
    suffices h0 : (Finset.univ.filter fun cq : Trans × Rot => I_of cq.1 cq.2 = I).card = 0 by
      simp [h0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨c, q⟩ _ heq
    apply hnot
    intro i hi j hj
    rw [← heq] at hi hj
    have hiB : toComplex c + rot q (p i) ∈ B := (Finset.mem_filter.mp hi).2
    have hjB : toComplex c + rot q (p j) ∈ B := (Finset.mem_filter.mp hj).2
    have hne := hB_ind _ hiB _ hjB
    have hdist : dist (toComplex c + rot q (p i)) (toComplex c + rot q (p j)) = dist (p i) (p j) := by
      rw [dist_add_left, hrot_iso]
    rwa [hdist] at hne
  · -- 4. Lower bound on `moment {0}`
    dsimp only
    rw [hmoment_eq {0}]
    have hper_q (q : Rot) :
        (B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) ≤
        ((Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card : ℝ) := by
      let B_in : Finset Trans := InnerTrans.filter fun c : Trans => toComplex c ∈ B
      have hB_in_ge : B.card ≤ B_in.card + ((Finset.univ : Finset Trans) \ InnerTrans).card := by
        have hB_eq : B.card = (Finset.univ.filter fun c : Trans => toComplex c ∈ B).card := by
          refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp (hBX (by assumption : x ∈ B)))) ?_ ?_ ?_
          · intro x hx
            have hspec := Classical.choose_spec (Finset.mem_image.mp (hBX hx))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hx⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := (Classical.choose_spec (Finset.mem_image.mp (hBX hx₁))).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp (hBX hx₂))).2
            rw [← h1, ← h2, heq]
          · intro c hc
            have hcB : toComplex c ∈ B := (Finset.mem_filter.mp hc).2
            refine ⟨toComplex c, hcB, ?_⟩
            exact htoComplex_inj (Classical.choose_spec (Finset.mem_image.mp (hBX hcB))).2
        rw [hB_eq]
        have hsub : (Finset.univ.filter fun c : Trans => toComplex c ∈ B) ⊆
            B_in ∪ ((Finset.univ : Finset Trans) \ InnerTrans) := by
          intro c hc
          by_cases hci : c ∈ InnerTrans
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hci, (Finset.mem_filter.mp hc).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hci⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hBin_le : B_in.card ≤ (Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card := by
        have hhv := hmem_GenP q 0
        have hmap (c : Trans) (hc : c ∈ B_in) := hshift_sub c (Finset.mem_filter.mp hc).1 (rot q (p 0)) hhv
        refine Finset.card_le_card_of_injOn
          (fun c => if h : c ∈ B_in then (hmap c h).choose else c) ?_ ?_
        · intro c hc
          simp only [Finset.mem_coe] at hc
          simp only [Finset.mem_coe, hc, ↓reduceDIte]
          have hspec := (hmap c hc).choose_spec
          have hcB := (Finset.mem_filter.mp hc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hcB⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_coe] at hc₁ hc₂
          simp only [hc₁, hc₂, ↓reduceDIte] at heq
          have h1 := (hmap c₁ hc₁).choose_spec.2
          have h2 := (hmap c₂ hc₂).choose_spec.2
          rw [heq] at h1
          exact htoComplex_inj (h1.symm.trans h2)
      have hnat : B.card ≤ (Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card +
          ((Finset.univ : Finset Trans) \ InnerTrans).card := le_trans hB_in_ge (Nat.add_le_add_right hBin_le _)
      have hreal : (B.card : ℝ) ≤ ((Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card : ℝ) +
          (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) := by exact_mod_cast hnat
      linarith
    have hsum_eq :
        (Finset.univ.filter fun cq : Trans × Rot => ({0} : Finset (Fin 29)) ⊆ I_of cq.1 cq.2).card =
        ∑ q : Rot, (Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card := by
      have hfilt : (Finset.univ.filter fun cq : Trans × Rot => ({0} : Finset (Fin 29)) ⊆ I_of cq.1 cq.2) =
          Finset.univ.biUnion fun q : Rot =>
            (Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).image (fun c => (c, q)) := by
        ext ⟨c, q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
          I_of, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨q, c, h, rfl, rfl⟩
        · rintro ⟨q', c', h, rfl, rfl⟩; exact h
      rw [hfilt, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q _ => ?_
        exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨c, q⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    have hT_pos : (0 : ℝ) < Fintype.card Trans := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact_mod_cast pow_pos hM_pos _
    have hR_pos : (0 : ℝ) < Fintype.card Rot := by
      dsimp only [Rot]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast Nat.mul_pos (by decide) (pow_pos hN_pos _)
    have htot_eq : (totalCard : ℝ) = (Fintype.card Trans : ℝ) * (Fintype.card Rot : ℝ) := by
      dsimp only [totalCard]; rw [Fintype.card_prod]; push_cast; rfl
    have hsum_ge :
        (Fintype.card Rot : ℝ) * ((B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ)) ≤
        ((Finset.univ.filter fun cq : Trans × Rot => ({0} : Finset (Fin 29)) ⊆ I_of cq.1 cq.2).card : ℝ) := by
      rw [hsum_eq, Nat.cast_sum]
      calc (Fintype.card Rot : ℝ) * ((B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ))
          = ∑ _q : Rot, ((B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ q : Rot, ((Finset.univ.filter fun c : Trans => toComplex c + rot q (p 0) ∈ B).card : ℝ) :=
          Finset.sum_le_sum fun q _ => hper_q q
    have hB_ratio : (1 : ℝ) / 4 ≤ (B.card : ℝ) / (Fintype.card Trans : ℝ) := by
      rw [← hX_card, le_div_iff₀ (by rw [hX_card]; exact hT_pos)]
      linarith
    have hdiv_ge : (B.card : ℝ) / (Fintype.card Trans : ℝ) -
        (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) / (Fintype.card Trans : ℝ) ≤
        ((Finset.univ.filter fun cq : Trans × Rot => ({0} : Finset (Fin 29)) ⊆ I_of cq.1 cq.2).card : ℝ) /
          (totalCard : ℝ) := by
      rw [htot_eq, ← sub_div, le_div_iff₀ (mul_pos hT_pos hR_pos)]
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1)
      have h2 : ((B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ)) / (Fintype.card Trans : ℝ) *
          ((Fintype.card Trans : ℝ) * (Fintype.card Rot : ℝ)) =
          (Fintype.card Rot : ℝ) * ((B.card : ℝ) - (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ)) := by
        field_simp [hT_pos.ne']
      linarith
    linarith
  · -- 5. Congruence moment invariance `|moment r.2.1 - moment r.2.2| ≤ ε`
    intro r hr
    obtain ⟨j_nat, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hr
    let j : Fin k := ⟨j_nat, hj_lt⟩
    let S := (C[j.1]'j.2).2.1
    let T := (C[j.1]'j.2).2.2
    dsimp only
    change |((∑ I : Finset (Fin 29), if S ⊆ I then μ I else 0) -
      (∑ I : Finset (Fin 29), if T ⊆ I then μ I else 0))| ≤ ε
    rw [hmoment_eq S, hmoment_eq T]
    -- Rotation forward/backward bijections on `InnerRot`
    have hrot_step (q : Rot) (hq : q ∈ InnerRot) :
        ∃ q' : Rot, q'.1 = xor q.1 (fl j) ∧
          (∀ l : Fin k, ((q'.2 l : ℕ) : ℤ) =
            if l = j then ((q.2 j : ℕ) : ℤ) + (if q.1 then -1 else 1) else ((q.2 l : ℕ) : ℤ)) ∧
          (∀ z : ℂ, rot q (a j * (if fl j then star z else z) + b j) = rot q (b j) + rot q' z) := by
      have hq' := (Finset.mem_filter.mp hq).2 j
      let m' : Fin k → Fin N := fun l =>
        if h : l = j then
          ⟨if q.1 then (q.2 j : ℕ) - 1 else (q.2 j : ℕ) + 1, by split_ifs <;> omega⟩
        else q.2 l
      let q' : Rot := (xor q.1 (fl j), m')
      have hm'_eq (l : Fin k) : ((q'.2 l : ℕ) : ℤ) =
          if l = j then ((q.2 j : ℕ) : ℤ) + (if q.1 then -1 else 1) else ((q.2 l : ℕ) : ℤ) := by
        dsimp only [q', m']
        split_ifs with h1 h2 <;> simp <;> omega
      refine ⟨q', rfl, hm'_eq, fun z => ?_⟩
      rw [hrot_add, add_comm]
      congr 1
      have hprod : (∏ l : Fin k, (a l) ^ ((q'.2 l : ℕ) : ℤ)) =
          (∏ l : Fin k, (a l) ^ ((q.2 l : ℕ) : ℤ)) * (if q.1 then (a j)⁻¹ else a j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have herase : ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q'.2 l : ℕ) : ℤ) =
            ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [hm'_eq l, if_neg (Finset.ne_of_mem_erase hl)]
        rw [herase, hm'_eq j, if_pos rfl]
        cases hq1 : q.1
        · simp only [Bool.false_eq_true, ↓reduceIte, zpow_add_one₀ (ha_ne j)]
          ring
        · simp only [↓reduceIte, zpow_add₀ (ha_ne j), zpow_neg_one]
          ring
      dsimp only [rot]
      rw [hprod]
      exact mul_ite_star _ (a j) z (star_eq_inv_of_norm_eq_one (ha j)) q.1 (fl j)
    have hrot_step_bwd (q : Rot) (hq : q ∈ InnerRot) :
        ∃ q' : Rot, q'.1 = xor q.1 (fl j) ∧
          (∀ l : Fin k, ((q'.2 l : ℕ) : ℤ) =
            if l = j then ((q.2 j : ℕ) : ℤ) + (if xor q.1 (fl j) then 1 else -1) else ((q.2 l : ℕ) : ℤ)) ∧
          (∀ z : ℂ, rot q' (a j * (if fl j then star z else z) + b j) = rot q' (b j) + rot q z) := by
      have hq' := (Finset.mem_filter.mp hq).2 j
      let s' : Bool := xor q.1 (fl j)
      let m' : Fin k → Fin N := fun l =>
        if h : l = j then
          ⟨if s' then (q.2 j : ℕ) + 1 else (q.2 j : ℕ) - 1, by split_ifs <;> omega⟩
        else q.2 l
      let q' : Rot := (s', m')
      have hm'_eq (l : Fin k) : ((q'.2 l : ℕ) : ℤ) =
          if l = j then ((q.2 j : ℕ) : ℤ) + (if s' then 1 else -1) else ((q.2 l : ℕ) : ℤ) := by
        dsimp only [q', m']
        split_ifs with h1 h2 <;> simp <;> omega
      refine ⟨q', rfl, hm'_eq, fun z => ?_⟩
      rw [hrot_add, add_comm]
      congr 1
      have hprod : (∏ l : Fin k, (a l) ^ ((q.2 l : ℕ) : ℤ)) =
          (∏ l : Fin k, (a l) ^ ((q'.2 l : ℕ) : ℤ)) * (if s' then (a j)⁻¹ else a j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have herase : ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q'.2 l : ℕ) : ℤ) =
            ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [hm'_eq l, if_neg (Finset.ne_of_mem_erase hl)]
        rw [herase, hm'_eq j, if_pos rfl]
        cases hs' : s'
        · simp only [Bool.false_eq_true, ↓reduceIte, zpow_add₀ (ha_ne j), zpow_neg_one]
          have h1 : (a j) ^ ((q.2 j : ℕ) : ℤ) * (a j)⁻¹ * a j = (a j) ^ ((q.2 j : ℕ) : ℤ) := by
            rw [mul_assoc, inv_mul_cancel₀ (ha_ne j), mul_one]
          calc (a j) ^ ((q.2 j : ℕ) : ℤ) * ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ)
              = ((a j) ^ ((q.2 j : ℕ) : ℤ) * (a j)⁻¹ * a j) * ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ) := by rw [h1]
            _ = (a j) ^ ((q.2 j : ℕ) : ℤ) * (a j)⁻¹ * (∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ)) * a j := by ring
        · simp only [↓reduceIte, zpow_add_one₀ (ha_ne j)]
          have h1 : (a j) ^ ((q.2 j : ℕ) : ℤ) * a j * (a j)⁻¹ = (a j) ^ ((q.2 j : ℕ) : ℤ) := by
            rw [mul_assoc, mul_inv_cancel₀ (ha_ne j), mul_one]
          calc (a j) ^ ((q.2 j : ℕ) : ℤ) * ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ)
              = ((a j) ^ ((q.2 j : ℕ) : ℤ) * a j * (a j)⁻¹) * ∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ) := by rw [h1]
            _ = (a j) ^ ((q.2 j : ℕ) : ℤ) * a j * (∏ l ∈ Finset.univ.erase j, (a l) ^ ((q.2 l : ℕ) : ℤ)) * (a j)⁻¹ := by ring
      dsimp only [rot]
      rw [hprod]
      have hxor : xor s' (fl j) = q.1 := by dsimp only [s']; cases q.1 <;> cases fl j <;> rfl
      simpa only [hxor] using mul_ite_star _ (a j) z (star_eq_inv_of_norm_eq_one (ha j)) s' (fl j)
    -- Key equivalence: for `g_j(p i) = a j * (if fl j then star (p i) else p i) + b j`
    have hiff_ST (c c' : Trans) (q q' : Rot)
        (hrel : ∀ z : ℂ, toComplex c + rot q (a j * (if fl j then star z else z) + b j) =
          toComplex c' + rot q' z) :
        T ⊆ I_of c q ↔ S ⊆ I_of c' q' := by
      have himg_j : S.image (fun i => a j * (if fl j then star (p i) else p i) + b j) = T.image p := himg j
      constructor
      · intro hT i hiS
        have hmem : a j * (if fl j then star (p i) else p i) + b j ∈ T.image p := by
          rw [← himg_j]; exact Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        obtain ⟨i', hi'T, heq⟩ := Finset.mem_image.mp hmem
        have hB' : toComplex c + rot q (p i') ∈ B := (Finset.mem_filter.mp (hT hi'T)).2
        rw [heq, hrel (p i)] at hB'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB'⟩
      · intro hS i' hi'T
        have hmem : p i' ∈ S.image (fun i => a j * (if fl j then star (p i) else p i) + b j) := by
          rw [himg_j]; exact Finset.mem_image.mpr ⟨i', hi'T, rfl⟩
        obtain ⟨i, hiS, heq⟩ := Finset.mem_image.mp hmem
        have hB' : toComplex c' + rot q' (p i) ∈ B := (Finset.mem_filter.mp (hS hiS)).2
        rw [← hrel (p i), heq] at hB'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i', hB'⟩
    -- Inner product box
    let Inner : Finset (Trans × Rot) := InnerTrans ×ˢ InnerRot
    have hBad_ratio :
        (((Finset.univ : Finset (Trans × Rot)) \ Inner).card : ℝ) / (totalCard : ℝ) ≤ ε := by
      have hsub : (Finset.univ : Finset (Trans × Rot)) \ Inner ⊆
          (((Finset.univ : Finset Trans) \ InnerTrans) ×ˢ (Finset.univ : Finset Rot)) ∪
          ((Finset.univ : Finset Trans) ×ˢ ((Finset.univ : Finset Rot) \ InnerRot)) := by
        intro ⟨c, q⟩ h
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Inner, Finset.mem_product, not_and_or] at h
        rcases h with hc | hq
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩)
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_univ] at hle
      have hT_pos : (0 : ℝ) < Fintype.card Trans := by
        rw [Fintype.card_fun, Fintype.card_fin]; exact_mod_cast pow_pos hM_pos _
      have hR_pos : (0 : ℝ) < Fintype.card Rot := by
        dsimp only [Rot]
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
        exact_mod_cast Nat.mul_pos (by decide) (pow_pos hN_pos _)
      have htot_eq : (totalCard : ℝ) = (Fintype.card Trans : ℝ) * (Fintype.card Rot : ℝ) := by
        dsimp only [totalCard]; rw [Fintype.card_prod]; push_cast; rfl
      have hreal : (((Finset.univ : Finset (Trans × Rot)) \ Inner).card : ℝ) ≤
          (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) * (Fintype.card Rot : ℝ) +
          (Fintype.card Trans : ℝ) * (((Finset.univ : Finset Rot) \ InnerRot).card : ℝ) := by
        exact_mod_cast hle
      calc (((Finset.univ : Finset (Trans × Rot)) \ Inner).card : ℝ) / (totalCard : ℝ)
          ≤ ((((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) * (Fintype.card Rot : ℝ) +
             (Fintype.card Trans : ℝ) * (((Finset.univ : Finset Rot) \ InnerRot).card : ℝ)) /
            ((Fintype.card Trans : ℝ) * (Fintype.card Rot : ℝ)) := by
              rw [← htot_eq]; exact div_le_div_of_nonneg_right hreal htotal_pos.le
        _ = (((Finset.univ : Finset Trans) \ InnerTrans).card : ℝ) / (Fintype.card Trans : ℝ) +
            (((Finset.univ : Finset Rot) \ InnerRot).card : ℝ) / (Fintype.card Rot : ℝ) := by
              rw [add_div, mul_div_mul_right _ _ hR_pos.ne', mul_div_mul_left _ _ hT_pos.ne']
        _ ≤ ε / 2 + ε / 2 := add_le_add hInnerTrans_ratio hInnerRot_ratio
        _ = ε := add_halves ε
    -- Direction 1: `#{T ⊆ I_of} ≤ #{S ⊆ I_of} + |univ \ Inner|`
    have hT_le_S :
        (Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card ≤
        (Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card +
        ((Finset.univ : Finset (Trans × Rot)) \ Inner).card := by
      have hsplit : (Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card ≤
          (Inner.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card +
          ((Finset.univ : Finset (Trans × Rot)) \ Inner).card := by
        have hsub : (Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2) ⊆
            (Inner.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2) ∪
            ((Finset.univ : Finset (Trans × Rot)) \ Inner) := by
          intro cq hcq
          by_cases hin : cq ∈ Inner
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, (Finset.mem_filter.mp hcq).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      refine hsplit.trans (Nat.add_le_add_right ?_ _)
      let Φ (cq : Trans × Rot) : Trans × Rot :=
        if h : cq ∈ Inner then
          ((hshift_add cq.1 (Finset.mem_product.mp h).1 (rot cq.2 (b j)) (hmem_GenB cq.2 j)).choose,
           (hrot_step cq.2 (Finset.mem_product.mp h).2).choose)
        else cq
      refine Finset.card_le_card_of_injOn Φ ?_ ?_
      · intro cq hcq
        have hin : cq ∈ Inner := (Finset.mem_filter.mp hcq).1
        have hT : T ⊆ I_of cq.1 cq.2 := (Finset.mem_filter.mp hcq).2
        simp only [Finset.mem_coe, Φ, hin, ↓reduceDIte]
        have hc_spec := (hshift_add cq.1 (Finset.mem_product.mp hin).1 (rot cq.2 (b j)) (hmem_GenB cq.2 j)).choose_spec
        have hq_spec := (hrot_step cq.2 (Finset.mem_product.mp hin).2).choose_spec
        have hS := (hiff_ST cq.1 _ cq.2 _ fun z => by
          rw [hq_spec.2.2 z, ← add_assoc, hc_spec.2]).mp hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
      · intro cq₁ hcq₁ cq₂ hcq₂ heq
        have hin₁ : cq₁ ∈ Inner := (Finset.mem_filter.mp hcq₁).1
        have hin₂ : cq₂ ∈ Inner := (Finset.mem_filter.mp hcq₂).1
        simp only [Φ, hin₁, hin₂, ↓reduceDIte, Prod.mk.injEq] at heq
        have hc₁ := (hshift_add cq₁.1 (Finset.mem_product.mp hin₁).1 (rot cq₁.2 (b j)) (hmem_GenB cq₁.2 j)).choose_spec
        have hc₂ := (hshift_add cq₂.1 (Finset.mem_product.mp hin₂).1 (rot cq₂.2 (b j)) (hmem_GenB cq₂.2 j)).choose_spec
        have hq₁ := (hrot_step cq₁.2 (Finset.mem_product.mp hin₁).2).choose_spec
        have hq₂ := (hrot_step cq₂.2 (Finset.mem_product.mp hin₂).2).choose_spec
        have hs_eq : cq₁.2.1 = cq₂.2.1 := by
          have h1 := congrArg Prod.fst heq.2
          rw [hq₁.1, hq₂.1] at h1
          revert h1; cases cq₁.2.1 <;> cases cq₂.2.1 <;> cases fl j <;> decide
        have hm_eq : cq₁.2.2 = cq₂.2.2 := by
          funext l
          have h1 := congrArg (fun q : Rot => ((q.2 l : ℕ) : ℤ)) heq.2
          rw [hq₁.2.1 l, hq₂.2.1 l, hs_eq] at h1
          by_cases hlj : l = j
          · subst hlj
            rw [if_pos rfl, if_pos rfl] at h1
            exact Fin.ext (by omega)
          · rw [if_neg hlj, if_neg hlj] at h1
            exact Fin.ext (by omega)
        have hq_eq : cq₁.2 = cq₂.2 := Prod.ext hs_eq hm_eq
        have hc_eq : cq₁.1 = cq₂.1 := by
          apply htoComplex_inj
          have h1 := congrArg toComplex heq.1
          rw [hc₁.2, hc₂.2, hq_eq] at h1
          exact add_right_cancel h1
        exact Prod.ext hc_eq hq_eq
    -- Direction 2: `#{S ⊆ I_of} ≤ #{T ⊆ I_of} + |univ \ Inner|`
    have hS_le_T :
        (Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card ≤
        (Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card +
        ((Finset.univ : Finset (Trans × Rot)) \ Inner).card := by
      have hsplit : (Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card ≤
          (Inner.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card +
          ((Finset.univ : Finset (Trans × Rot)) \ Inner).card := by
        have hsub : (Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2) ⊆
            (Inner.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2) ∪
            ((Finset.univ : Finset (Trans × Rot)) \ Inner) := by
          intro cq hcq
          by_cases hin : cq ∈ Inner
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, (Finset.mem_filter.mp hcq).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      refine hsplit.trans (Nat.add_le_add_right ?_ _)
      let Ψ (cq : Trans × Rot) : Trans × Rot :=
        if h : cq ∈ Inner then
          let q' := (hrot_step_bwd cq.2 (Finset.mem_product.mp h).2).choose
          ((hshift_sub cq.1 (Finset.mem_product.mp h).1 (rot q' (b j)) (hmem_GenB q' j)).choose, q')
        else cq
      refine Finset.card_le_card_of_injOn Ψ ?_ ?_
      · intro cq hcq
        have hin : cq ∈ Inner := (Finset.mem_filter.mp hcq).1
        have hS : S ⊆ I_of cq.1 cq.2 := (Finset.mem_filter.mp hcq).2
        simp only [Finset.mem_coe, Ψ, hin, ↓reduceDIte]
        set q' := (hrot_step_bwd cq.2 (Finset.mem_product.mp hin).2).choose
        have hq_spec := (hrot_step_bwd cq.2 (Finset.mem_product.mp hin).2).choose_spec
        have hc_spec := (hshift_sub cq.1 (Finset.mem_product.mp hin).1 (rot q' (b j)) (hmem_GenB q' j)).choose_spec
        have hT := (hiff_ST _ cq.1 q' cq.2 fun z => by
          rw [hq_spec.2.2 z, ← add_assoc, hc_spec.2]).mpr hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
      · intro cq₁ hcq₁ cq₂ hcq₂ heq
        have hin₁ : cq₁ ∈ Inner := (Finset.mem_filter.mp hcq₁).1
        have hin₂ : cq₂ ∈ Inner := (Finset.mem_filter.mp hcq₂).1
        simp only [Ψ, hin₁, hin₂, ↓reduceDIte, Prod.mk.injEq] at heq
        set q₁' := (hrot_step_bwd cq₁.2 (Finset.mem_product.mp hin₁).2).choose
        set q₂' := (hrot_step_bwd cq₂.2 (Finset.mem_product.mp hin₂).2).choose
        have hq₁ := (hrot_step_bwd cq₁.2 (Finset.mem_product.mp hin₁).2).choose_spec
        have hq₂ := (hrot_step_bwd cq₂.2 (Finset.mem_product.mp hin₂).2).choose_spec
        have hc₁ := (hshift_sub cq₁.1 (Finset.mem_product.mp hin₁).1 (rot q₁' (b j)) (hmem_GenB q₁' j)).choose_spec
        have hc₂ := (hshift_sub cq₂.1 (Finset.mem_product.mp hin₂).1 (rot q₂' (b j)) (hmem_GenB q₂' j)).choose_spec
        have hs_eq : cq₁.2.1 = cq₂.2.1 := by
          have h1 := congrArg Prod.fst heq.2
          rw [hq₁.1, hq₂.1] at h1
          revert h1; cases cq₁.2.1 <;> cases cq₂.2.1 <;> cases fl j <;> decide
        have hm_eq : cq₁.2.2 = cq₂.2.2 := by
          funext l
          have h1 := congrArg (fun q : Rot => ((q.2 l : ℕ) : ℤ)) heq.2
          rw [hq₁.2.1 l, hq₂.2.1 l, hs_eq] at h1
          by_cases hlj : l = j
          · subst hlj
            rw [if_pos rfl, if_pos rfl] at h1
            exact Fin.ext (by omega)
          · rw [if_neg hlj, if_neg hlj] at h1
            exact Fin.ext (by omega)
        have hq_eq : cq₁.2 = cq₂.2 := Prod.ext hs_eq hm_eq
        have hc_eq : cq₁.1 = cq₂.1 := by
          apply htoComplex_inj
          have h1 := congrArg toComplex heq.1
          have hq'_eq : q₁' = q₂' := heq.2
          rw [← hc₁.2, ← hc₂.2, h1, hq'_eq]
        exact Prod.ext hc_eq hq_eq
    -- Combine both directions
    have hT_le_S' :
        ((Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card : ℝ) / (totalCard : ℝ) ≤
        ((Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card : ℝ) / (totalCard : ℝ) + ε := by
      have h1 : ((Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card : ℝ) ≤
          ((Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card : ℝ) +
          (((Finset.univ : Finset (Trans × Rot)) \ Inner).card : ℝ) := by exact_mod_cast hT_le_S
      have h2 := div_le_div_of_nonneg_right h1 htotal_pos.le
      rw [add_div] at h2
      linarith
    have hS_le_T' :
        ((Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card : ℝ) / (totalCard : ℝ) ≤
        ((Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card : ℝ) / (totalCard : ℝ) + ε := by
      have h1 : ((Finset.univ.filter fun cq : Trans × Rot => S ⊆ I_of cq.1 cq.2).card : ℝ) ≤
          ((Finset.univ.filter fun cq : Trans × Rot => T ⊆ I_of cq.1 cq.2).card : ℝ) +
          (((Finset.univ : Finset (Trans × Rot)) \ Inner).card : ℝ) := by exact_mod_cast hS_le_T
      have h2 := div_le_div_of_nonneg_right h1 htotal_pos.le
      rw [add_div] at h2
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
