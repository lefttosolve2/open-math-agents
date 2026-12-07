import OMAReductions.R_Arxiv_0805_3777_cprank_le_of_square_slices_R1
import Mathlib

open Module

namespace SqH1

section Pencil

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def PR (r : ℕ) (A B : V →ₗ[ℂ] W) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℂ) (ψ : ι → V →ₗ[ℂ] ℂ) (u : ι → W),
    Fintype.card ι ≤ r ∧ A = ∑ i, a i • (ψ i).smulRight (u i) ∧ B = ∑ i, b i • (ψ i).smulRight (u i)

lemma PR.mono {r r' : ℕ} {A B : V →ₗ[ℂ] W} (h : PR r A B) (hr : r ≤ r') : PR r' A B :=
  let ⟨ι, _, a, b, ψ, u, hc, hA, hB⟩ := h; ⟨ι, _, a, b, ψ, u, hc.trans hr, hA, hB⟩

lemma PR.cr {V' : Type} [AddCommGroup V'] [Module ℂ V'] {r : ℕ} {A B : V →ₗ[ℂ] W} (h : PR r A B) (M : V' →ₗ[ℂ] V) :
    PR r (A ∘ₗ M) (B ∘ₗ M) := by
  obtain ⟨ι, _, a, b, ψ, u, hc, rfl, rfl⟩ := h
  refine ⟨ι, _, a, b, fun i => ψ i ∘ₗ M, u, hc, ?_, ?_⟩ <;> (ext x; simp [LinearMap.sum_apply])

lemma PR.cl {W' : Type} [AddCommGroup W'] [Module ℂ W'] {r : ℕ} {A B : V →ₗ[ℂ] W} (h : PR r A B) (L : W →ₗ[ℂ] W') :
    PR r (L ∘ₗ A) (L ∘ₗ B) := by
  obtain ⟨ι, _, a, b, ψ, u, hc, rfl, rfl⟩ := h
  refine ⟨ι, _, a, b, ψ, fun i => L (u i), hc, ?_, ?_⟩ <;> (ext x; simp [LinearMap.sum_apply])

lemma PR.add1 {r : ℕ} {A B : V →ₗ[ℂ] W} (h : PR r A B) (a b : ℂ) (ψ : V →ₗ[ℂ] ℂ) (u : W) :
    PR (r + 1) (A + a • ψ.smulRight u) (B + b • ψ.smulRight u) := by
  obtain ⟨ι, _, a', b', ψ', u', hc, rfl, rfl⟩ := h
  refine ⟨Option ι, inferInstance, fun o => o.elim a a', fun o => o.elim b b',
    fun o => o.elim ψ ψ', fun o => o.elim u u', by simpa using hc, ?_, ?_⟩ <;>
    (rw [Fintype.sum_option]; simp [add_comm])

def NL (A B : V →ₗ[ℂ] W) : Prop := ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) → Function.Surjective (s • A + t • B)

lemma NL.lt [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {A B : V →ₗ[ℂ] W} (h : NL A B) (hW : 0 < finrank ℂ W) :
    finrank ℂ W < finrank ℂ V := by
  by_contra hlt
  have hB : Function.Surjective B := by simpa using h 0 1 (.inr one_ne_zero)
  have hle := LinearMap.finrank_le_finrank_of_surjective hB
  have heq : finrank ℂ V = finrank ℂ W := by omega
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofBijective B ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hB, hB⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ A)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have h2 : A v = c • B v := by
    have := congrArg e (show e.symm (A v) = c • v by simpa using hv.apply_eq_smul)
    rwa [LinearEquiv.apply_symm_apply, map_smul] at this
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 (h 1 (-c) (.inl one_ne_zero))
  exact hv.2 (hi (show ((1 : ℂ) • A + (-c) • B) v = ((1 : ℂ) • A + (-c) • B) 0 by simp [h2]))

lemma span_ker (n : ℕ) : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (A B : V →ₗ[ℂ] W),
    finrank ℂ V = n → NL A B → ∀ Λ : Finset ℂ, (⨆ (t : ℂ) (_ : t ∉ Λ), LinearMap.ker (A + t • B)) = ⊤ := by
  induction n with
  | zero =>
    intro V W _ _ _ _ _ _ A B hn hNL Λ
    have hW : finrank ℂ W = 0 := by by_contra h; have := hNL.lt (Nat.pos_of_ne_zero h); omega
    have : Subsingleton W := Module.finrank_zero_iff.1 hW
    obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset Λ
    exact top_le_iff.1 (le_iSup₂_of_le t0 ht0 fun _ _ => Subsingleton.elim _ _)
  | succ n ih =>
    intro V W _ _ _ _ _ _ A B hn hNL Λ
    obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset Λ
    by_cases hW : finrank ℂ W = 0
    · have : Subsingleton W := Module.finrank_zero_iff.1 hW
      exact top_le_iff.1 (le_iSup₂_of_le t0 ht0 fun _ _ => Subsingleton.elim _ _)
    obtain ⟨v, hvk, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := A + t0 • B) (hNL.lt (Nat.pos_of_ne_zero hW)))
    have hAv : A v = -(t0 • B v) := eq_neg_of_add_eq_zero_left (by simpa using hvk)
    set p := Submodule.span ℂ {v}; set q := Submodule.span ℂ {B v}
    have hBq : B v ∈ q := Submodule.mem_span_singleton_self _
    have hpA : p ≤ q.comap A := Submodule.span_le.2 (Set.singleton_subset_iff.2 (show A v ∈ q by rw [hAv]; exact q.neg_mem (q.smul_mem _ hBq)))
    have hpB : p ≤ q.comap B := Submodule.span_le.2 (Set.singleton_subset_iff.2 hBq)
    have hNL' : NL (p.mapQ q A hpA) (p.mapQ q B hpB) := fun s t hst w' => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective q w'
      obtain ⟨x, hx⟩ := hNL s t hst w
      exact ⟨Submodule.Quotient.mk x, by rw [← hx]; simp [Submodule.mapQ_apply]⟩
    have hfr : finrank ℂ (V ⧸ p) = n := by
      have := Submodule.finrank_quotient_add_finrank p; have : finrank ℂ ↥p = 1 := finrank_span_singleton hv; omega
    have IH := ih (V ⧸ p) (W ⧸ q) _ _ hfr hNL' (insert t0 Λ)
    set S : Submodule ℂ V := ⨆ (t : ℂ) (_ : t ∉ Λ), LinearMap.ker (A + t • B)
    have hpS : p ≤ S := Submodule.span_le.2 (Set.singleton_subset_iff.2
      ((le_iSup₂_of_le (f := fun (t : ℂ) (_ : t ∉ Λ) => LinearMap.ker (A + t • B)) t0 ht0 le_rfl) hvk))
    have hmap : S.map p.mkQ = ⊤ := by
      rw [← top_le_iff, ← IH]
      refine iSup₂_le fun t ht xb hxb => ?_
      have htΛ : t ∉ Λ := fun h => ht (Finset.mem_insert_of_mem h)
      have htt : t - t0 ≠ 0 := sub_ne_zero.2 fun h => ht (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p xb
      have h1 : (A + t • B) x ∈ q := by
        rw [← Submodule.Quotient.mk_eq_zero q]; simpa [Submodule.mapQ_apply] using LinearMap.mem_ker.1 hxb
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      refine ⟨x - (c / (t - t0)) • v, (le_iSup₂_of_le (f := fun (t : ℂ) (_ : t ∉ Λ) => LinearMap.ker (A + t • B)) t htΛ le_rfl) ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, ← hc, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hAv, ← sub_eq_zero]
        have : c • B v - (c / (t - t0)) • (-(t0 • B v) + t • B v) - 0 = (c - (c / (t - t0)) * (t - t0)) • B v := by module
        rw [this, div_mul_cancel₀ _ htt, sub_self, zero_smul]
      · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_sub, sub_eq_self, Submodule.Quotient.mk_eq_zero]
        exact p.smul_mem _ (Submodule.mem_span_singleton_self _)
    have h2 := (Submodule.map_mkQ_eq_top p S).1 hmap
    rwa [sup_eq_right.2 hpS] at h2

lemma pr_le (k : ℕ) : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (A B : V →ₗ[ℂ] W),
    finrank ℂ V + finrank ℂ W = k → PR (finrank ℂ W + finrank ℂ V / 2) A B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V W _ _ _ _ _ _ A B hk
    by_cases h0 : ∃ v : V, v ≠ 0 ∧ A v = 0 ∧ B v = 0
    · obtain ⟨v, hv, hAv, hBv⟩ := h0
      set p := Submodule.span ℂ {v}
      have hpA : p ≤ LinearMap.ker A := Submodule.span_le.2 (Set.singleton_subset_iff.2 hAv)
      have hpB : p ≤ LinearMap.ker B := Submodule.span_le.2 (Set.singleton_subset_iff.2 hBv)
      have hfr : finrank ℂ (V ⧸ p) + 1 = finrank ℂ V := by
        have := Submodule.finrank_quotient_add_finrank p; have : finrank ℂ ↥p = 1 := finrank_span_singleton hv; omega
      have h2 := (ih _ (by omega) (V ⧸ p) W (p.liftQ A hpA) (p.liftQ B hpB) rfl).cr p.mkQ
      rw [Submodule.liftQ_mkQ, Submodule.liftQ_mkQ] at h2
      exact h2.mono (by omega)
    by_cases h1 : NL A B
    · classical
      have hspan := span_ker (finrank ℂ V) V W A B rfl h1 ∅
      set E : Set V := {v | ∃ t : ℂ, A v = t • B v}
      have hE' : Submodule.span ℂ E = ⊤ := by
        rw [← top_le_iff, ← hspan]
        refine iSup₂_le fun t _ x hx => Submodule.subset_span ⟨-t, ?_⟩
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (by simpa using hx)
      obtain ⟨b, hbE, hbspan, hli⟩ := exists_linearIndependent ℂ E
      let bs : Basis b ℂ V := Basis.mk hli (by rw [Subtype.range_coe, hbspan, hE'])
      have : Fintype b := FiniteDimensional.fintypeBasisIndex bs
      choose t ht using fun i : b => show ∃ t : ℂ, A (bs i) = t • B (bs i) by rw [Basis.mk_apply]; exact hbE i.2
      have h2 : PR (finrank ℂ V) A B := by
        rw [Module.finrank_eq_card_basis bs]
        refine ⟨b, inferInstance, t, fun _ => 1, bs.coord, fun i => B (bs i), le_rfl, ?_, ?_⟩ <;>
          (refine bs.ext fun j => ?_; simp [LinearMap.sum_apply, ht, Finsupp.single_apply])
      have hinj : Function.Injective (A.prod B) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx; by_contra hx0
        have hx' : (A x, B x) = 0 := by simpa using hx
        exact h0 ⟨x, hx0, congrArg Prod.fst hx', congrArg Prod.snd hx'⟩
      have h3 := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod] at h3
      exact h2.mono (by omega)
    · simp only [NL, not_forall] at h1
      obtain ⟨s, t, hst, hns⟩ := h1
      obtain ⟨φ, hφ, hφr⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.2 fun h => hns (LinearMap.range_eq_top.1 h)) inferInstance
      have hφ0 x : s * φ (A x) + t * φ (B x) = 0 := by
        have hmem : φ ((s • A + t • B) x) ∈ (LinearMap.range (s • A + t • B)).map φ := ⟨_, ⟨x, rfl⟩, rfl⟩
        rw [hφr] at hmem; simpa using hmem
      obtain ⟨w0, hw0⟩ : ∃ w, φ w ≠ 0 := by by_contra h; exact hφ (LinearMap.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
      set w : W := (φ w0)⁻¹ • w0
      have hφw : φ w = 1 := by simp [w, hw0]
      let K := LinearMap.ker φ
      let P : W →ₗ[ℂ] K := LinearMap.codRestrict K (LinearMap.id - φ.smulRight w) fun x => by simp [K, hφw]
      have hP x : ((P x : K) : W) = x - φ x • w := rfl
      have hfr : finrank ℂ K + 1 = finrank ℂ W := by
        have := LinearMap.finrank_range_add_finrank_ker φ
        have h2 : finrank ℂ (LinearMap.range φ) = 1 := by
          rw [LinearMap.range_eq_top.2 fun c => ⟨c • w, by simp [hφw]⟩, finrank_top, finrank_self]
        dsimp [K]; omega
      have h2 := (ih _ (by omega) V K (P ∘ₗ A) (P ∘ₗ B) rfl).cl K.subtype
      by_cases hs : s = 0
      · have hφB x : φ (B x) = 0 := by have ht : t ≠ 0 := hst.resolve_left (not_not.2 hs); simpa [hs, ht] using hφ0 x
        have h3 := h2.add1 1 0 (φ ∘ₗ A) w
        rw [show K.subtype ∘ₗ P ∘ₗ A + (1 : ℂ) • (φ ∘ₗ A).smulRight w = A by ext x; simp [hP],
            show K.subtype ∘ₗ P ∘ₗ B + (0 : ℂ) • (φ ∘ₗ A).smulRight w = B by ext x; simp [hP, hφB]] at h3
        exact h3.mono (by omega)
      · have hφA x : φ (A x) = (-(t / s)) * φ (B x) := by have := hφ0 x; field_simp; linear_combination this
        have h3 := h2.add1 (-(t / s)) 1 (φ ∘ₗ B) w
        rw [show K.subtype ∘ₗ P ∘ₗ A + (-(t / s)) • (φ ∘ₗ B).smulRight w = A by ext x; simp [hP, hφA, mul_smul],
            show K.subtype ∘ₗ P ∘ₗ B + (1 : ℂ) • (φ ∘ₗ B).smulRight w = B by ext x; simp [hP]] at h3
        exact h3.mono (by omega)

end Pencil

section Regular

open Matrix

lemma card_ge {n : ℕ} {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (x y : ι → Fin n → ℂ) (h : IsUnit (∑ l ∈ s, c l • vecMulVec (x l) (y l))) : n ≤ s.card := by
  have hp : ∑ l ∈ s, c l • vecMulVec (x l) (y l) =
      (of fun (i : Fin n) (l : s) => c l * x l i) * (of fun (l : s) (j : Fin n) => y l j) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.mul_apply, of_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun l _ => by ring
  have hr : (∑ l ∈ s, c l • vecMulVec (x l) (y l)).rank = n := by rw [rank_of_isUnit _ h, Fintype.card_fin]
  rw [hp] at hr
  have hle := (rank_mul_le_left (of fun (i : Fin n) (l : s) => c l * x l i) (of fun (l : s) (j : Fin n) => y l j)).trans (rank_le_card_width _)
  rwa [hr, Fintype.card_coe] at hle

lemma ex_erase {n : ℕ} {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (x y : ι → Fin n → ℂ) (h : IsUnit (∑ l ∈ s, c l • vecMulVec (x l) (y l))) (hc : n < s.card) :
    ∃ l₀ ∈ s, IsUnit (∑ l ∈ s.erase l₀, c l • vecMulVec (x l) (y l)) := by
  set G := ∑ l ∈ s, c l • vecMulVec (x l) (y l) with hG
  have hGd := (isUnit_iff_isUnit_det G).1 h
  have htr : (G⁻¹ * G).trace = (n : ℂ) := by rw [nonsing_inv_mul _ hGd, trace_one, Fintype.card_fin]
  have htr2 : (G⁻¹ * G).trace = ∑ l ∈ s, c l * ((G⁻¹ *ᵥ x l) ⬝ᵥ y l) := by
    have e : G⁻¹ * G = ∑ l ∈ s, c l • vecMulVec (G⁻¹ *ᵥ x l) (y l) := by
      conv_lhs => rw [hG]
      rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_smul, mul_vecMulVec]
    rw [e, trace_sum]; exact Finset.sum_congr rfl fun l _ => by rw [trace_smul, trace_vecMulVec, smul_eq_mul]
  by_contra hall
  have h1 : ∀ l ∈ s, c l * ((G⁻¹ *ᵥ x l) ⬝ᵥ y l) = 1 := fun l hl => by
    by_contra hne; apply hall; refine ⟨l, hl, ?_⟩
    rw [Finset.sum_erase_eq_sub hl, ← hG]
    have hfac : G - c l • vecMulVec (x l) (y l) = G * (1 + vecMulVec (-(c l) • (G⁻¹ *ᵥ x l)) (y l)) := by
      rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hGd,
        one_mulVec, ← smul_vecMulVec, neg_smul, sub_eq_add_neg, neg_vecMulVec]
    rw [hfac, isUnit_iff_isUnit_det, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    refine hGd.mul (isUnit_iff_ne_zero.2 fun h0 => hne ?_)
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm] at h0; linear_combination -h0
  have hsum : (n : ℂ) = s.card := by rw [← htr, htr2, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : n = s.card := by exact_mod_cast hsum
  omega

lemma ex_sub {n : ℕ} {ι : Type} [DecidableEq ι] (c : ι → ℂ) (x y : ι → Fin n → ℂ) :
    ∀ (k : ℕ) (s : Finset ι), s.card = n + k → IsUnit (∑ l ∈ s, c l • vecMulVec (x l) (y l)) →
      ∃ s' ⊆ s, s'.card = n ∧ IsUnit (∑ l ∈ s', c l • vecMulVec (x l) (y l)) := by
  intro k; induction k with
  | zero => exact fun s hs h => ⟨s, Finset.Subset.refl _, by omega, h⟩
  | succ k ih =>
    intro s hs h
    obtain ⟨l₀, hl₀, h'⟩ := ex_erase s c x y h (by omega)
    obtain ⟨s', hs', hc, hu⟩ := ih (s.erase l₀) (by rw [Finset.card_erase_of_mem hl₀]; omega) h'
    exact ⟨s', hs'.trans (Finset.erase_subset _ _), hc, hu⟩

lemma sum_diag {n : ℕ} {ι : Type} (s : Finset ι) (e : Fin n ≃ s) (d : ι → ℂ) (x y : ι → Fin n → ℂ) :
    ∑ l ∈ s, d l • vecMulVec (x l) (y l) =
      (of fun (i k : Fin n) => x (e k) i) * diagonal (fun k => d (e k)) * (of fun (k j : Fin n) => y (e k) j) := by
  ext i j; rw [Matrix.mul_apply]
  simp only [mul_diagonal, of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun k _ => by ring

theorem regular_pencil : OMA.R_Arxiv_0805_3777_cprank_le_of_square_slices_R1.H1 := by
  classical
  intro n A B ⟨s, t, hst⟩
  have hpr := pr_le (n + n) (Fin n → ℂ) (Fin n → ℂ) (toLin' A) (toLin' B) (by simp)
  rw [finrank_fin_fun] at hpr
  obtain ⟨ι, hι, a, b, ψ, x, hc, hAl, hBl⟩ := hpr
  let y : ι → Fin n → ℂ := fun l j => ψ l (Pi.single j 1)
  have hmk : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ι → ℂ),
      toLin' M = ∑ l, c l • (ψ l).smulRight (x l) → M = ∑ l, c l • vecMulVec (x l) (y l) := fun M c hM => by
    ext i j
    have h1 := congrFun (LinearMap.congr_fun hM (Pi.single j 1)) i
    rw [toLin'_apply, mulVec_single_one] at h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, y]
    rw [h1]; exact Finset.sum_congr rfl fun l _ => by ring
  have hA := hmk A a hAl; have hB := hmk B b hBl
  have hsum : s • A + t • B = ∑ l ∈ Finset.univ, (s * a l + t * b l) • vecMulVec (x l) (y l) := by
    rw [hA, hB, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_smul, add_smul]
  rw [hsum] at hst
  have hge := card_ge _ _ x y hst
  obtain ⟨s', hs', hcard, hu⟩ := ex_sub (fun l => s * a l + t * b l) x y ((Finset.univ : Finset ι).card - n) Finset.univ (by omega) hst
  have e : Fin n ≃ s' := (Finset.equivFinOfCardEq hcard).symm
  rw [sum_diag s' e] at hu
  have hdet := (isUnit_iff_isUnit_det _).1 hu; rw [det_mul, det_mul] at hdet
  have hP : IsUnit (of fun (i k : Fin n) => x (e k) i) := (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet))
  have hQ : IsUnit (of fun (k j : Fin n) => y (e k) j) := (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hdet)
  set r := (Finset.univ : Finset ι) \ s'
  have hr : Fintype.card r ≤ Fintype.card (Fin (n / 2)) := by
    rw [Fintype.card_coe, Fintype.card_fin, Finset.card_sdiff_of_subset hs', hcard, Finset.card_univ]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hr
  have hpad (c : ι → ℂ) : ∑ l ∈ r, c l • vecMulVec (x l) (y l) =
      ∑ j, Function.extend emb (fun l : r => c l) 0 j •
        vecMulVec (Function.extend emb (fun l : r => x l) 0 j) (Function.extend emb (fun l : r => y l) 0 j) := by
    rw [← Finset.sum_coe_sort r]
    refine Fintype.sum_of_injective emb emb.injective _ _
      (fun j hj => by rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul])
      (fun l => by rw [emb.injective.extend_apply, emb.injective.extend_apply, emb.injective.extend_apply])
  refine ⟨_, _, fun k => a (e k), fun k => b (e k), Function.extend emb (fun l : r => x l) 0,
    Function.extend emb (fun l : r => y l) 0, Function.extend emb (fun l : r => a l) 0,
    Function.extend emb (fun l : r => b l) 0, hP, hQ, ?_, ?_⟩
  · rw [← sum_diag s' e a x y, ← hpad a, add_comm, Finset.sum_sdiff hs']; exact hA
  · rw [← sum_diag s' e b x y, ← hpad b, add_comm, Finset.sum_sdiff hs']; exact hB

end Regular

end SqH1

theorem OMA.solution : OMA.R_Arxiv_0805_3777_cprank_le_of_square_slices_R1.H1 :=
  SqH1.regular_pencil
