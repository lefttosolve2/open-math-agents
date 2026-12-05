import OMAStatements.S_mo_331644
import Mathlib

/-!
# Proof of MathOverflow 331644 (Laurent and rational identities for M_n(ℂ))

Proves `OMA.S_mo_331644.main` for every `n > 0`:
1. Every word `inverseWord σ` has only negative exponents (`snd = false`), hence is reduced
   and uniquely determines `σ`; thus the coefficient of `inverseWord 1` in `laurent (n*n+1)` is `1 ≠ 0`.
2. Any `n*n+1` matrices in `Mat n = Matrix (Fin n) (Fin n) ℂ` are `ℂ`-linearly dependent
   since `Module.finrank ℂ (Mat n) = n * n < n * n + 1`. Substituting the dependence relation
   into `alternatingProduct` yields a sum of alternating products with a repeated argument, each
   vanishing by pairing `σ` with `Equiv.swap i₀ j * σ`.
3. Taking `X _ = 1` and `Y _ = 0` witnesses `IsUnit (X i - Y i)` for all `i`.
-/

namespace OMA.P_mo_331644

open OMA.S_mo_331644
open Equiv

private lemma reduce_cons_nil {α : Type*} [DecidableEq α] (p : α × Bool)
    {L : List (α × Bool)} (h : FreeGroup.reduce L = []) :
    FreeGroup.reduce (p :: L) = [p] := by
  change List.rec [p] (fun head tail _ =>
    if p.1 = head.1 ∧ p.2 = !head.2 then tail else p :: head :: tail)
    (FreeGroup.reduce L) = [p]
  rw [h]

private lemma reduce_cons_cons {α : Type*} [DecidableEq α] (p q : α × Bool)
    {L qs : List (α × Bool)} (h : FreeGroup.reduce L = q :: qs) :
    FreeGroup.reduce (p :: L) =
      if p.1 = q.1 ∧ p.2 = !q.2 then qs else p :: q :: qs := by
  change List.rec [p] (fun head tail _ =>
    if p.1 = head.1 ∧ p.2 = !head.2 then tail else p :: head :: tail)
    (FreeGroup.reduce L) = if p.1 = q.1 ∧ p.2 = !q.2 then qs else p :: q :: qs
  rw [h]

private lemma reduce_all_false {k : ℕ} (L : List (Fin k × Bool))
    (h : ∀ p ∈ L, p.2 = false) :
    FreeGroup.reduce L = L := by
  induction L with
  | nil => rfl
  | cons p xs ih =>
    have hp : p.2 = false := h p (by simp)
    have hxs := ih (fun q hq => h q (by simp [hq]))
    cases xs with
    | nil => rw [reduce_cons_nil p hxs]
    | cons q qs =>
      have hq : q.2 = false := h q (by simp)
      rw [reduce_cons_cons p q hxs]
      have hne : ¬ (p.1 = q.1 ∧ p.2 = !q.2) := by
        intro ⟨_, he⟩
        rw [hp, hq] at he
        cases he
      rw [if_neg hne]

private lemma inverseWord_inj {k : ℕ} : Function.Injective (inverseWord (k := k)) := by
  intro σ τ h
  have hword := congrArg FreeGroup.toWord h
  simp only [inverseWord, FreeGroup.toWord_mk] at hword
  have hσ := reduce_all_false (List.ofFn fun i => (σ i, false)) (by simp)
  have hτ := reduce_all_false (List.ofFn fun i => (τ i, false)) (by simp)
  rw [hσ, hτ] at hword
  have hmap := congrArg (List.map Prod.fst) hword
  simp only [List.map_ofFn, Function.comp_def] at hmap
  exact Equiv.ext (congrFun (List.ofFn_inj.1 hmap))

private lemma laurent_ne_zero (k : ℕ) : laurent k ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun f : MonoidAlgebra ℤ (FreeGroup (Fin k)) =>
    f.coeff (inverseWord (1 : Perm (Fin k)))) hzero
  simp [laurent] at hcoeff
  rw [Finset.sum_eq_single (1 : Perm (Fin k))] at hcoeff
  · simp [Equiv.Perm.sign_one] at hcoeff
  · intro σ _ hne
    simp [inverseWord_inj.ne hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma list_prod_update_sum {k : ℕ} {R : Type} [CommRing R] {M : Type} [Ring M]
    [Algebra R M] (Z : Fin k → M) (i₀ : Fin k) (s : Finset (Fin k)) (a : Fin k → R) :
    ∀ L : List (Fin k), L.Nodup → i₀ ∈ L →
      (L.map (Function.update Z i₀ (∑ j ∈ s, a j • Z j))).prod =
        ∑ j ∈ s, a j • (L.map (Function.update Z i₀ (Z j))).prod
  | [], _, hmem => by simp at hmem
  | x :: xs, hnd, hmem => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.1 hnd).2
    have hx_nmem : x ∉ xs := (List.nodup_cons.1 hnd).1
    by_cases hx : x = i₀
    · subst hx
      have hcongr : ∀ w : M, xs.map (Function.update Z x w) = xs.map Z := by
        intro w
        apply List.map_congr_left
        intro y hy
        exact Function.update_of_ne (fun heq => hx_nmem (by rw [← heq]; exact hy)) _ _
      simp only [List.map_cons, List.prod_cons, Function.update_self, hcongr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc]
    · have hmem_xs : i₀ ∈ xs := by
        rcases List.mem_cons.1 hmem with rfl | h
        · exact False.elim (hx rfl)
        · exact h
      have ih := list_prod_update_sum Z i₀ s a xs hnd_xs hmem_xs
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hx, ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Algebra.mul_smul_comm (a j) (Z x) _

private lemma alternatingProduct_eq_zero_of_eq {k n : ℕ} (W : Fin k → Mat n)
    {i₀ j : Fin k} (hne : i₀ ≠ j) (heq : W i₀ = W j) :
    alternatingProduct W = 0 := by
  let τ : Perm (Fin k) := Equiv.swap i₀ j
  have hsign_τ : Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
  have hWτ : ∀ x : Fin k, W (τ x) = W x := by
    intro x
    by_cases hx1 : x = i₀
    · subst hx1; simp [τ, heq]
    · by_cases hx2 : x = j
      · subst hx2; simp [τ, heq]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hsum_neg : alternatingProduct W = -alternatingProduct W := by
    conv_lhs => rw [alternatingProduct]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    rw [alternatingProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : (List.ofFn fun i => W ((Equiv.mulLeft τ σ) i)).prod =
        (List.ofFn fun i => W (σ i)).prod := by
      congr 1
      rw [List.ofFn_inj]
      funext i
      exact hWτ (σ i)
    rw [hprod]
    change (Perm.sign (τ * σ)) • (List.ofFn fun i => W (σ i)).prod =
      -(Perm.sign σ • (List.ofFn fun i => W (σ i)).prod)
    rw [Equiv.Perm.sign_mul, hsign_τ, neg_one_mul, Units.neg_smul]
  have h2 : (2 : ℂ) • alternatingProduct W = 0 := by
    have hadd : alternatingProduct W + alternatingProduct W = 0 := by
      nth_rw 2 [hsum_neg]
      simp
    rwa [← two_smul ℂ] at hadd
  calc
    alternatingProduct W = (2 : ℂ)⁻¹ • (2 : ℂ) • alternatingProduct W := by
      rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    _ = 0 := by rw [h2, smul_zero]

private lemma alternatingProduct_mat_eq_zero {n : ℕ} (Z : Degree n → Mat n) :
    alternatingProduct Z = 0 := by
  have hfr : Module.finrank ℂ (Mat n) = n * n := by
    change Module.finrank ℂ (Fin n → Fin n → ℂ) = n * n
    rw [Module.finrank_pi_fintype, Module.finrank_pi]
    simp
  have hnot : ¬ LinearIndependent ℂ Z := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, hfr] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨c, hsum, i₀, hci₀⟩
  let s : Finset (Degree n) := Finset.univ.erase i₀
  let a : Degree n → ℂ := fun j => -(c j / c i₀)
  have hZi₀ : Z i₀ = ∑ j ∈ s, a j • Z j := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j => c j • Z j) (Finset.mem_univ i₀)
    rw [hsum] at hadd
    have hneg : c i₀ • Z i₀ = -∑ j ∈ s, c j • Z j := by
      simpa [s] using eq_neg_of_add_eq_zero_left hadd
    have hinv := congrArg (fun m : Mat n => (c i₀)⁻¹ • m) hneg
    rw [smul_smul, inv_mul_cancel₀ hci₀, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hinv
    refine hinv.trans (Finset.sum_congr rfl fun j _ => ?_)
    dsimp [a]
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  have hZ_eq : Z = Function.update Z i₀ (∑ j ∈ s, a j • Z j) := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [hZi₀]
    · simp [Function.update_of_ne hi]
  calc
    alternatingProduct Z = alternatingProduct (Function.update Z i₀ (∑ j ∈ s, a j • Z j)) := by
      nth_rw 1 [hZ_eq]
    _ = ∑ σ : Perm (Degree n), Equiv.Perm.sign σ •
          ∑ j ∈ s, a j • (((List.finRange (n * n + 1)).map σ).map
            (Function.update Z i₀ (Z j))).prod := by
      rw [alternatingProduct]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      have hL_eq : List.ofFn (fun i => Function.update Z i₀ (∑ j ∈ s, a j • Z j) (σ i)) =
          ((List.finRange (n * n + 1)).map σ).map
            (Function.update Z i₀ (∑ j ∈ s, a j • Z j)) := by
        rw [List.map_map, ← List.ofFn_eq_map]
        rfl
      rw [hL_eq]
      exact list_prod_update_sum Z i₀ s a _
        ((List.nodup_finRange _).map σ.injective)
        (List.mem_map.2 ⟨σ⁻¹ i₀, List.mem_finRange _, by simp⟩)
    _ = ∑ j ∈ s, a j • alternatingProduct (Function.update Z i₀ (Z j)) := by
      have hmove : ∀ σ : Perm (Degree n), Equiv.Perm.sign σ •
            ∑ j ∈ s, a j • (((List.finRange (n * n + 1)).map σ).map
              (Function.update Z i₀ (Z j))).prod =
            ∑ j ∈ s, a j • (Equiv.Perm.sign σ •
              (((List.finRange (n * n + 1)).map σ).map (Function.update Z i₀ (Z j))).prod) := by
        intro σ
        rw [Units.smul_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Units.smul_def, smul_comm]
      simp_rw [hmove]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum, alternatingProduct]
      refine congrArg (a j • ·) (Finset.sum_congr rfl fun σ _ => ?_)
      congr 1
      rw [List.map_map, ← List.ofFn_eq_map]
      rfl
    _ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i₀ ≠ j := (Finset.mem_erase.1 hj).1.symm
      rw [alternatingProduct_eq_zero_of_eq (Function.update Z i₀ (Z j)) hne (by simp [Function.update_of_ne hne.symm]),
        smul_zero]

private lemma main_proof :
    ∀ n : ℕ, 0 < n →
      laurent (n * n + 1) ≠ 0 ∧
      (∀ X Y : Degree n → Mat n, (∀ i, IsUnit (X i - Y i)) →
        alternatingProduct (fun i => (X i - Y i)⁻¹) = 0) ∧
      (∃ X Y : Degree n → Mat n, ∀ i, IsUnit (X i - Y i)) := by
  intro n _
  refine ⟨laurent_ne_zero (n * n + 1), ?_, ?_⟩
  · intro X Y _
    exact alternatingProduct_mat_eq_zero (fun i => (X i - Y i)⁻¹)
  · refine ⟨fun _ => 1, fun _ => 0, fun _ => ?_⟩
    simp [isUnit_one]

end OMA.P_mo_331644

/-- Affirmative proof of `OMA.S_mo_331644.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_331644.main := OMA.P_mo_331644.main_proof
