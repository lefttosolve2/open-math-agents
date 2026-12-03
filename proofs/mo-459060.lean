import OMAStatements.S_mo_459060
import Mathlib

namespace OMA.X_mo_459060

open Matrix OMA.S_mo_459060

def wP : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

lemma q1 : Question1 := by
  refine ⟨3, wP, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [wP]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [wP]
  · intro i; fin_cases i <;> simp [wP]
  have hq : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (laplacian wP *ᵥ x) =
      (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
    intro x
    simp [laplacian, wP, dotProduct, mulVec, Fin.sum_univ_three, diagonal]
    ring
  have hn : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x; simp [dotProduct, Fin.sum_univ_three]; ring
  have hA : (9 : ℝ) ≤ eigenvalueBound wP := by
    unfold eigenvalueBound
    have hb : BddAbove ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian wP *ᵥ x)) / (x ⬝ᵥ x)) ''
        {x | x ≠ 0}) := by
      refine ⟨4, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hpos : 0 < x ⬝ᵥ x := by
        rw [hn]
        by_contra h
        apply hx
        funext i
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      rw [div_le_iff₀ hpos, hq, hn]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 2),
        sq_nonneg (x 1)]
    have hmem : (3 : ℝ) ∈ ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian wP *ᵥ x)) / (x ⬝ᵥ x)) ''
        {x | x ≠ 0}) := by
      refine ⟨![1, -2, 1], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · simp only
        rw [hq, hn]
        simp
        norm_num
    have := le_csSup hb hmem
    push_cast
    linarith
  have hB : sdpBound wP ≤ 8 := by
    unfold sdpBound
    have hne : ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, wP i j * X i j) ''
        {X | (∀ i, X i i = 1) ∧ X.PosSemidef}).Nonempty :=
      ⟨_, ⟨1, ⟨fun i => by simp, PosDef.one.posSemidef⟩, rfl⟩⟩
    have hlow : -4 ≤ sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, wP i j * X i j) ''
        {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
      apply le_csInf hne
      rintro _ ⟨X, ⟨hd, hX⟩, rfl⟩
      have h1 := hX.dotProduct_mulVec_nonneg ![1, 1, 0]
      have h2 := hX.dotProduct_mulVec_nonneg ![0, 1, 1]
      simp [dotProduct, mulVec, Fin.sum_univ_three] at h1 h2
      have d0 := hd 0
      have d1 := hd 1
      have d2 := hd 2
      simp [wP, Fin.sum_univ_three]
      linarith
    have hs : (∑ i, ∑ j, wP i j) = 4 := by
      simp [wP, Fin.sum_univ_three]; norm_num
    rw [hs]
    linarith
  intro h
  rw [h] at hA
  linarith

def wK (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j => if i = j then 0 else 1

lemma wK_wg (N : ℕ) : IsWeightedGraph (wK N) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [wK]; by_cases h : i = j <;> simp [h, eq_comm]
  · simp only [wK]; split_ifs <;> norm_num
  · simp [wK]

lemma cut_K (N : ℕ) (x : Fin N → ℝ) (hx : IsSignVector x) :
    cutValue (wK N) x = (N : ℝ) ^ 2 - (∑ i, x i) ^ 2 := by
  have hsq : ∀ i, x i * x i = 1 := fun i => by
    rcases hx i with h | h <;> rw [h] <;> norm_num
  have e : ∀ i j, wK N i j * (1 - x i * x j) =
      (1 - x i * x j) - (if i = j then 1 - x i * x j else 0) := by
    intro i j; simp only [wK]; split_ifs <;> ring
  unfold cutValue
  have h2 : ∀ i, ∑ j, wK N i j * (1 - x i * x j) = ∑ j, (1 - x i * x j) := by
    intro i
    rw [Finset.sum_congr rfl (fun j _ => e i j), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [hsq]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  have h3 : ∀ i, ∑ j, (1 - x i * x j) = (N : ℝ) - x i * ∑ j, x j := by
    intro i; rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp
  rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp
  ring

lemma lap_K (N : ℕ) (u : Fin N → ℝ) :
    laplacian (wK N) *ᵥ u = fun i => (N : ℝ) * u i - ∑ j, u j := by
  funext i
  have s1 : ∑ j, wK N i j = (N : ℝ) - 1 := by
    have : ∀ j, wK N i j = 1 - (if i = j then 1 else 0) := by
      intro j; simp only [wK]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  have s2 : ∑ j, wK N i j * u j = (∑ j, u j) - u i := by
    have : ∀ j, wK N i j * u j = u j - (if i = j then u j else 0) := by
      intro j; simp only [wK]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  have : (laplacian (wK N) *ᵥ u) i = (∑ j, wK N i j) * u i - ∑ j, wK N i j * u j := by
    simp only [laplacian, mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [this, s1, s2]
  ring

lemma dom_K (N : ℕ) (v : Fin N → ℝ) (hv : v ≠ 0) (hs : ∑ j, v j = 0) :
    IsDominantEigenvector (wK N) v := by
  refine ⟨hv, N, ?_, ?_⟩
  · rw [lap_K, hs]; funext i; simp
  intro ν u hu he
  rw [lap_K] at he
  have hi : ∀ i, (N : ℝ) * u i - ∑ j, u j = ν * u i := fun i => by
    simpa using congrFun he i
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hsum : ∑ i, u i * ((N : ℝ) * u i - ∑ j, u j) = ∑ i, u i * (ν * u i) :=
    Finset.sum_congr rfl (fun i _ => by rw [hi i])
  have l1 : ∑ i, u i * ((N : ℝ) * u i - ∑ j, u j) = N * ∑ i, u i ^ 2 - (∑ j, u j) ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · rw [sq, Finset.sum_mul_sum]
  have l2 : ∑ i, u i * (ν * u i) = ν * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hQ : u k ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have hk2 : 0 < u k ^ 2 := by positivity
  rw [l1, l2] at hsum
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg (∑ j, u j)]

lemma q2 : ¬ Question2 := by
  rintro ⟨α, hα, h⟩
  set M : ℕ := ⌈2 / α⌉₊ + 1 with hM
  have hM1 : (1 : ℝ) ≤ M := by simp [hM]
  have hαM : 2 < α * M := by
    have : 2 / α ≤ (⌈2 / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 / α < (M : ℝ) := by simp [hM]; linarith
    rwa [div_lt_iff₀ hα, mul_comm] at h2
  have hN : 0 < 2 * M := by omega
  let i0 : Fin (2 * M) := ⟨0, hN⟩
  let v : Fin (2 * M) → ℝ := fun i => 1 - (if i = i0 then ((2 * M : ℕ) : ℝ) else 0)
  have hvs : ∑ j, v j = 0 := by
    simp [v, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hv0 : v i0 = 1 - 2 * M := by simp [v]
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    rw [hv0] at this
    simp at this
    linarith
  have hnz : ∀ i, v i ≠ 0 := by
    intro i
    by_cases hi : i = i0
    · rw [hi, hv0]; linarith
    · simp [v, hi]
  have hround : signRound v = fun i => 1 - (if i = i0 then 2 else 0) := by
    funext i
    by_cases hi : i = i0
    · subst hi
      simp only [signRound, hv0, if_true]
      rw [if_neg (by linarith)]
      norm_num
    · simp [signRound, v, hi]
  have hrs : IsSignVector (signRound v) := by
    intro i; simp only [signRound]; split_ifs <;> simp
  have hrsum : ∑ i, signRound v i = 2 * M - 2 := by
    rw [hround]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  let y : Fin (2 * M) → ℝ := fun i => if (i : ℕ) < M then 1 else -1
  have hy : IsSignVector y := by
    intro i; simp only [y]; split_ifs <;> simp
  have hysum : ∑ i, y i = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < M then (1 : ℝ) else -1) (2 * M),
      two_mul, Finset.sum_range_add]
    rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
      Finset.sum_congr rfl (fun i _ => if_neg (by omega : ¬ (M + i < M)))]
    simp
  have key := h (2 * M) (wK (2 * M)) (wK_wg _) v (dom_K _ v hv hvs) hnz y hy
  rw [cut_K _ _ hy, cut_K _ _ hrs, hysum, hrsum] at key
  push_cast at key
  nlinarith

end OMA.X_mo_459060

theorem OMA.solution : type_of% @OMA.S_mo_459060.main :=
  ⟨OMA.X_mo_459060.q1, OMA.X_mo_459060.q2⟩
