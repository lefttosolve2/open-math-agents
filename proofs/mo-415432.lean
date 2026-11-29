import OMAStatements.S_mo_415432
import Mathlib

namespace OMA.Proof_mo_415432

open scoped BigOperators
open OMA.S_mo_415432

private lemma score_eq_sum {m d : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ)
    (v : Fin d → ℝ) (mask : Fin m → Bool) :
    score W u v mask = ∑ j : Fin m, if mask j then (∑ i : Fin d, v i * W i j * u j) else 0 := by
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : mask j <;> simp [h]

private lemma card_mask_true {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun mask : Fin m → Bool => mask j = true)).card * 2 = 2 ^ m := by
  let S := Finset.univ.filter (fun mask : Fin m → Bool => mask j = true)
  let T := Finset.univ.filter (fun mask : Fin m → Bool => mask j = false)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro mask h1 h2
    have hm1 : mask j = true := (Finset.mem_filter.mp h1).2
    have hm2 : mask j = false := (Finset.mem_filter.mp h2).2
    rw [hm1] at hm2; cases hm2
  have hunion : S ∪ T = Finset.univ := by
    ext mask
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases mask j <;> simp
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun mask _ => Function.update mask j false) ?_ ?_ ?_
    · intro mask _; simp [T]
    · intro a ha b hb hEq
      ext k
      by_cases hk : k = j
      · subst hk
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      · have := congrFun hEq k
        simpa [Function.update_of_ne hk] using this
    · intro mask hmask
      refine ⟨Function.update mask j true, by simp [S], ?_⟩
      ext k
      by_cases hk : k = j
      · subst hk; simp [(Finset.mem_filter.mp hmask).2]
      · simp [Function.update_of_ne hk]
  have htot : S.card + T.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  change S.card * 2 = 2 ^ m
  omega

private lemma card_mask_two_true {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    (Finset.univ.filter (fun mask : Fin m → Bool => mask j = true ∧ mask k = true)).card * 4 =
      2 ^ m := by
  let S (a b : Bool) := Finset.univ.filter (fun mask : Fin m → Bool => mask j = a ∧ mask k = b)
  have hcard_eq : ∀ a b : Bool, (S true true).card = (S a b).card := by
    intro a b
    refine Finset.card_bij (fun mask _ => Function.update (Function.update mask j a) k b) ?_ ?_ ?_
    · intro mask _
      simp [S, Function.update_of_ne hjk]
    · intro x hx y hy hEq
      ext l
      by_cases hlk : l = k
      · subst hlk
        rw [(Finset.mem_filter.mp hx).2.2, (Finset.mem_filter.mp hy).2.2]
      · by_cases hlj : l = j
        · subst hlj
          rw [(Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hy).2.1]
        · have := congrFun hEq l
          simpa [Function.update_of_ne hlk, Function.update_of_ne hlj] using this
    · intro mask hmask
      refine ⟨Function.update (Function.update mask j true) k true,
        by simp [S, Function.update_of_ne hjk], ?_⟩
      ext l
      by_cases hlk : l = k
      · subst hlk; simp [(Finset.mem_filter.mp hmask).2.2]
      · by_cases hlj : l = j
        · subst hlj; simp [Function.update_of_ne hjk, (Finset.mem_filter.mp hmask).2.1]
        · simp [Function.update_of_ne hlk, Function.update_of_ne hlj]
  have hpart : (Finset.univ : Finset (Fin m → Bool)) =
      (S true true ∪ S true false) ∪ (S false true ∪ S false false) := by
    ext mask
    simp only [S, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases mask j <;> cases mask k <;> simp
  have hd : ∀ a₁ b₁ a₂ b₂ : Bool, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (S a₁ b₁) (S a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    rw [Finset.disjoint_left]
    intro mask h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    exact hne (Prod.ext (hm1.1.symm.trans hm2.1) (hm1.2.symm.trans hm2.2))
  have h12 : Disjoint (S true true) (S true false) := hd _ _ _ _ (by decide)
  have h34 : Disjoint (S false true) (S false false) := hd _ _ _ _ (by decide)
  have hall : Disjoint (S true true ∪ S true false) (S false true ∪ S false false) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩,
      ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩⟩
  have htot : (S true true).card + (S true false).card +
      ((S false true).card + (S false false).card) = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h34,
      ← Finset.card_union_of_disjoint hall, ← hpart, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [← hcard_eq true false, ← hcard_eq false true, ← hcard_eq false false] at htot
  change (S true true).card * 4 = 2 ^ m
  omega

private lemma sum_mask_sq {m : ℕ} (c : Fin m → ℝ) :
    (∑ mask : Fin m → Bool, (∑ j : Fin m, if mask j then c j else 0) ^ 2) / (2 : ℝ) ^ m =
      ((∑ j : Fin m, c j) ^ 2 + ∑ j : Fin m, c j ^ 2) / 4 := by
  have hexp : ∑ mask : Fin m → Bool, (∑ j : Fin m, if mask j then c j else 0) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m,
        ((Finset.univ.filter (fun mask : Fin m → Bool => mask j = true ∧ mask k = true)).card : ℝ) *
          (c j * c k) := by
    have h1 : ∀ mask : Fin m → Bool,
        (∑ j : Fin m, if mask j then c j else 0) ^ 2 =
          ∑ j : Fin m, ∑ k : Fin m,
            if mask j = true ∧ mask k = true then c j * c k else 0 := by
      intro mask
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases mask j <;> cases mask k <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hexp]
  have hterm : ∀ j k : Fin m,
      ((Finset.univ.filter (fun mask : Fin m → Bool => mask j = true ∧ mask k = true)).card : ℝ) *
          (c j * c k) =
        ((2 : ℝ) ^ m / 4) * (c j * c k + if j = k then c j * c k else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hcard := card_mask_true j
      have hfilt : (Finset.univ.filter (fun mask : Fin m → Bool => mask j = true ∧ mask j = true)) =
          Finset.univ.filter (fun mask : Fin m → Bool => mask j = true) := by
        ext mask; simp
      rw [hfilt, if_pos rfl]
      have hcast : ((Finset.univ.filter (fun mask : Fin m → Bool => mask j = true)).card : ℝ) * 2 =
          (2 : ℝ) ^ m := by exact_mod_cast hcard
      rw [← hcast]; ring
    · have hcard := card_mask_two_true hjk
      rw [if_neg hjk, add_zero]
      have hcast : ((Finset.univ.filter
          (fun mask : Fin m → Bool => mask j = true ∧ mask k = true)).card : ℝ) * 4 =
          (2 : ℝ) ^ m := by exact_mod_cast hcard
      rw [← hcast]; ring
  simp_rw [hterm]
  have hfactor : ∑ j : Fin m, ∑ k : Fin m,
      ((2 : ℝ) ^ m / 4) * (c j * c k + if j = k then c j * c k else 0) =
      ((2 : ℝ) ^ m / 4) * ((∑ j : Fin m, c j) ^ 2 + ∑ j : Fin m, c j ^ 2) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => by simp [sq]
  rw [hfactor]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

lemma main_proof :
    (∀ (m d N : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ)
        (v : Fin d → ℝ) (b : Fin N → Fin m → Bool), 0 < N →
        let c := fun j => ∑ i, v i * W i j * u j
        let y := fun k => score W u v (b k)
        let av := (∑ k, y k) / N
        ((∑ mask : Fin m → Bool, score W u v mask ^ 2) / (2 : ℝ) ^ m =
          ((∑ j, c j) ^ 2 + ∑ j, (c j) ^ 2) / 4) ∧
        ((∑ k, y k ^ 2) / N = av ^ 2 + (∑ k, (y k - av) ^ 2) / N)) ∧
      (∀ (m d : ℕ), ∃ (W : Matrix (Fin d) (Fin (m + 2)) ℝ) (u : Fin (m + 2) → ℝ),
        (∀ i, ∑ j, W i j ^ 2 = 1) ∧ (∑ j, u j ^ 2 = 1) ∧
        ∀ (v : Fin d → ℝ) (mask : Fin (m + 2) → Bool), score W u v mask = 0) := by
  constructor
  · intro m d N W u v b hN
    dsimp only
    constructor
    · simp_rw [score_eq_sum]
      exact sum_mask_sq (fun j => ∑ i : Fin d, v i * W i j * u j)
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      let y := fun k : Fin N => score W u v (b k)
      let av := (∑ k : Fin N, y k) / (N : ℝ)
      have hexp : ∑ k : Fin N, (y k - av) ^ 2 =
          (∑ k : Fin N, y k ^ 2) - 2 * av * (∑ k : Fin N, y k) + (N : ℝ) * av ^ 2 := by
        have h1 : ∀ k : Fin N, (y k - av) ^ 2 = y k ^ 2 - 2 * av * y k + av ^ 2 := fun k => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_y : ∑ k : Fin N, y k = (N : ℝ) * av := by
        dsimp [av]; field_simp [hN0]
      rw [hexp, hsum_y]
      field_simp [hN0]
      ring
  · intro m d
    let j0 : Fin (m + 2) := ⟨0, by omega⟩
    let j1 : Fin (m + 2) := ⟨1, by omega⟩
    let W : Matrix (Fin d) (Fin (m + 2)) ℝ := Matrix.of fun _ j => if j = j0 then 1 else 0
    let u : Fin (m + 2) → ℝ := fun j => if j = j1 then 1 else 0
    refine ⟨W, u, ?_, ?_, ?_⟩
    · intro i
      simp [W]
    · simp [u]
    · intro v mask
      unfold score
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      by_cases hj : j = j0
      · subst hj; simp [W, u, hne]
      · simp [W, hj]

end OMA.Proof_mo_415432

theorem OMA.solution : type_of% @OMA.S_mo_415432.main :=
  OMA.Proof_mo_415432.main_proof
