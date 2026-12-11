import OMAStatements.S_mo_283962

/-!
# Proof of mo-283962: Higher Chow Groups of Strongly A^1-Connected Varieties

Constructively proves all three parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_283962` and zero `Classical.choice`:
1. Starr's affine line `γ_a(t) = (a_0, ..., a_{n-1}, a_n t, a_n (1 - t))` in `Δ_{n+1}(K)`:
   sum-to-1 identity by induction on `n`, injectivity in coordinate `n`, avoidance of faces
   `0, ..., n - 1`, exact intersection points at `t = 0` (`δ_n(a)`) and `t = 1` (`δ_{n+1}(a)`),
   and alternating sign cancellation `(-1)^n + (-1)^{n+1} = 0`.
2. Jason Starr's Proposition: for any strongly `A^1`-connected `X` with base point `x0`,
   `piPush (iPush x0 c) = c`, `HigherChowEquiv K c (iPush x0 (piPush c))`, invariance of
   `piPush` under `HigherChowEquiv`, and trivial kernel.
3. Roitman's Fano complete intersection criterion `1 ≤ ciAntiKDeg n degs ↔ degSum degs ≤ n + r`.
-/

namespace OMA.P_mo_283962

open OMA.S_mo_283962

-- ============================================================================
-- Section 1: Starr's Affine Line γ_a in Δ_{n+1}(K)
-- ============================================================================

private theorem starrCurve_succ {K : Type} [Field K] (k : Nat) (a : Fin (k + 2) → K) (t : K) :
    (fun i : Fin (k + 2) => starrCurve (k + 1) a t i.succ) =
      starrCurve k (fun i : Fin (k + 1) => a i.succ) t := by
  funext ⟨iv, hi⟩
  unfold starrCurve
  dsimp only [Fin.succ]
  if hlt : iv < k then
    have hlt' : iv + 1 < k + 1 := by omega
    rw [dif_pos hlt', dif_pos hlt]
  else if heq : iv = k then
    have hnot : ¬ (iv + 1 < k + 1) := by omega
    have heq' : iv + 1 = k + 1 := by omega
    rw [dif_neg hnot, if_pos heq', dif_neg hlt, if_pos heq]
  else
    have hnot : ¬ (iv + 1 < k + 1) := by omega
    have hne : iv + 1 ≠ k + 1 := by omega
    rw [dif_neg hnot, if_neg hne, dif_neg hlt, if_neg heq]

private theorem finSum_starrCurve {K : Type} [Field K] :
    ∀ (n : Nat) (a : Fin (n + 1) → K) (t : K),
      finSum (starrCurve n a t) = finSum a
  | 0, a, t => by
      change starrCurve 0 a t ⟨0, by omega⟩ + (starrCurve 0 a t ⟨1, by omega⟩ + 0) =
        a ⟨0, by omega⟩ + 0
      have h0 : starrCurve 0 a t ⟨0, by omega⟩ = a ⟨0, by omega⟩ * t := rfl
      have h1 : starrCurve 0 a t ⟨1, by omega⟩ = a ⟨0, by omega⟩ * (1 - t) := rfl
      rw [h0, h1, add_zero, add_zero, ← mul_add, add_sub_cancel, mul_one]
  | k + 1, a, t => by
      change starrCurve (k + 1) a t 0 +
          finSum (fun i : Fin (k + 2) => starrCurve (k + 1) a t i.succ) =
        a 0 + finSum (fun i : Fin (k + 1) => a i.succ)
      have h0 : starrCurve (k + 1) a t 0 = a 0 := rfl
      rw [h0, starrCurve_succ k a t, finSum_starrCurve k (fun i => a i.succ) t]

private theorem starrCurve_at_n {K : Type} [Field K] (n : Nat) (a : Fin (n + 1) → K) (t : K) :
    starrCurve n a t ⟨n, by omega⟩ = a ⟨n, by omega⟩ * t := by
  unfold starrCurve
  have hnot : ¬ (n < n) := by omega
  rw [dif_neg hnot, if_pos rfl]

private theorem starrCurve_at_last {K : Type} [Field K] (n : Nat) (a : Fin (n + 1) → K) (t : K) :
    starrCurve n a t ⟨n + 1, by omega⟩ = a ⟨n, by omega⟩ * (1 - t) := by
  unfold starrCurve
  have hnot : ¬ (n + 1 < n) := by omega
  have hne : n + 1 ≠ n := by omega
  rw [dif_neg hnot, if_neg hne]

private theorem part1_starr_curve (K : Type) [Field K] (n : Nat) (a : Fin (n + 1) → K)
    (hS : InOpenSimplex n a) :
    (∀ t : K, finSum (starrCurve n a t) = 1) ∧
    (∀ t1 t2 : K, starrCurve n a t1 ⟨n, by omega⟩ = starrCurve n a t2 ⟨n, by omega⟩ → t1 = t2) ∧
    (∀ (t : K) (j : Fin (n + 2)), j.1 < n → starrCurve n a t j ≠ 0) ∧
    (∀ t : K, starrCurve n a t ⟨n, by omega⟩ = 0 ↔ t = 0) ∧
    (∀ t : K, starrCurve n a t ⟨n + 1, by omega⟩ = 0 ↔ t = 1) ∧
    starrCurve n a 0 = faceEmbedN n a ∧
    starrCurve n a 1 = faceEmbedLast n a ∧
    altSign n + altSign (n + 1) = 0 := by
  rcases hS with ⟨hsum, hne⟩
  have han : a ⟨n, by omega⟩ ≠ 0 := hne ⟨n, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [finSum_starrCurve n a t, hsum]
  · intro t1 t2 heq
    rw [starrCurve_at_n, starrCurve_at_n] at heq
    exact mul_left_cancel₀ han heq
  · intro t j hj
    unfold starrCurve
    rw [dif_pos hj]
    exact hne ⟨j.1, by omega⟩
  · intro t
    rw [starrCurve_at_n]
    constructor
    · intro h0
      exact (mul_eq_zero.mp h0).resolve_left han
    · intro ht
      rw [ht, mul_zero]
  · intro t
    rw [starrCurve_at_last]
    constructor
    · intro h0
      have h1t : 1 - t = 0 := (mul_eq_zero.mp h0).resolve_left han
      exact (sub_eq_zero.mp h1t).symm
    · intro ht
      rw [ht, sub_self, mul_zero]
  · funext ⟨jv, hj⟩
    unfold starrCurve faceEmbedN
    if hlt : jv < n then
      rw [dif_pos hlt, dif_pos hlt]
    else if heq : jv = n then
      rw [dif_neg hlt, if_pos heq, dif_neg hlt, if_pos heq, mul_zero]
    else
      rw [dif_neg hlt, if_neg heq, dif_neg hlt, if_neg heq, sub_zero, mul_one]
  · funext ⟨jv, hj⟩
    unfold starrCurve faceEmbedLast
    if hlt : jv < n then
      have hlt' : jv < n + 1 := by omega
      rw [dif_pos hlt, dif_pos hlt']
    else if heq : jv = n then
      have hlt' : jv < n + 1 := by omega
      rw [dif_neg hlt, if_pos heq, dif_pos hlt', mul_one]
      congr 1
      apply Fin.ext
      exact heq.symm
    else
      have hnot : ¬ (jv < n + 1) := by omega
      rw [dif_neg hlt, if_neg heq, dif_neg hnot, sub_self, mul_zero]
  · unfold altSign
    if h : n % 2 = 0 then
      have h1 : ¬ ((n + 1) % 2 = 0) := by omega
      rw [if_pos h, if_neg h1]
      omega
    else
      have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h1]
      omega

-- ============================================================================
-- Section 2: Jason Starr's Proposition (Inverse Isomorphism on Higher Chow)
-- ============================================================================

private theorem piPush_iPush {X A : Type} (x0 : X) :
    ∀ c : HigherCycle Unit A, piPush (iPush x0 c) = c
  | [] => rfl
  | (m, (), a) :: rest => by
      change (m, (), a) :: piPush (iPush x0 rest) = (m, (), a) :: rest
      rw [piPush_iPush x0 rest]

private theorem higherChowEquiv_iPush_piPush (K : Type) [Field K] {X A : Type} (x0 : X)
    (hConn : StronglyA1Connected K X) :
    ∀ c : HigherCycle X A, HigherChowEquiv K c (iPush x0 (piPush c))
  | [] => HigherChowEquiv.refl []
  | (m, x, a) :: rest => by
      rcases hConn x x0 with ⟨u, hu0, hu1⟩
      have h1 : HigherChowEquiv K ((m, x, a) :: rest) ((m, x0, a) :: rest) :=
        HigherChowEquiv.starrBoundary m x x0 a rest u hu0 hu1
      have h2 : HigherChowEquiv K ((m, x0, a) :: rest)
          ((m, x0, a) :: iPush x0 (piPush rest)) :=
        HigherChowEquiv.cons_congr (m, x0, a) (higherChowEquiv_iPush_piPush K x0 hConn rest)
      exact HigherChowEquiv.trans h1 h2

private theorem higherChowEquiv_piPush (K : Type) [Field K] {X A : Type}
    {c1 c2 : HigherCycle X A} (h : HigherChowEquiv K c1 c2) : piPush c1 = piPush c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | starrBoundary _ _ _ _ _ _ _ _ => rfl
  | cons_congr term _ ih =>
    rcases term with ⟨m, x, a⟩
    change (m, (), a) :: piPush _ = (m, (), a) :: piPush _
    rw [ih]

private theorem part2_starr_iso (K : Type) [Field K] (X A : Type) (x0 : X)
    (hConn : StronglyA1Connected K X) :
    (∀ c : HigherCycle Unit A, piPush (iPush x0 c) = c) ∧
    (∀ c : HigherCycle X A, HigherChowEquiv K c (iPush x0 (piPush c))) ∧
    (∀ c1 c2 : HigherCycle X A, HigherChowEquiv K c1 c2 → piPush c1 = piPush c2) ∧
    (∀ c : HigherCycle X A, piPush c = [] → HigherChowEquiv K c []) := by
  refine ⟨piPush_iPush x0, higherChowEquiv_iPush_piPush K x0 hConn,
          fun _ _ h => higherChowEquiv_piPush K h, ?_⟩
  intro c hpi
  have h := higherChowEquiv_iPush_piPush K x0 hConn c
  rw [hpi] at h
  exact h

-- ============================================================================
-- Section 3: Roitman's Fano Complete Intersection Degree Criterion
-- ============================================================================

private theorem part3_roitman_degree (n : Nat) (degs : List Nat) :
    1 ≤ ciAntiKDeg n degs ↔ degSum degs ≤ n + degs.length := by
  unfold ciAntiKDeg
  omega

-- ============================================================================
-- Section 4: Main Solution
-- ============================================================================

theorem solution :
    (∀ (K : Type) [Field K] (n : Nat) (a : Fin (n + 1) → K),
      InOpenSimplex n a →
      (∀ t : K, finSum (starrCurve n a t) = 1) ∧
      (∀ t1 t2 : K, starrCurve n a t1 ⟨n, by omega⟩ = starrCurve n a t2 ⟨n, by omega⟩ → t1 = t2) ∧
      (∀ (t : K) (j : Fin (n + 2)), j.1 < n → starrCurve n a t j ≠ 0) ∧
      (∀ t : K, starrCurve n a t ⟨n, by omega⟩ = 0 ↔ t = 0) ∧
      (∀ t : K, starrCurve n a t ⟨n + 1, by omega⟩ = 0 ↔ t = 1) ∧
      starrCurve n a 0 = faceEmbedN n a ∧
      starrCurve n a 1 = faceEmbedLast n a ∧
      altSign n + altSign (n + 1) = 0) ∧
    (∀ (K : Type) [Field K] (X A : Type) (x0 : X),
      StronglyA1Connected K X →
      (∀ c : HigherCycle Unit A, piPush (iPush x0 c) = c) ∧
      (∀ c : HigherCycle X A, HigherChowEquiv K c (iPush x0 (piPush c))) ∧
      (∀ c1 c2 : HigherCycle X A, HigherChowEquiv K c1 c2 → piPush c1 = piPush c2) ∧
      (∀ c : HigherCycle X A, piPush c = [] → HigherChowEquiv K c [])) ∧
    (∀ (n : Nat) (degs : List Nat),
      1 ≤ ciAntiKDeg n degs ↔ degSum degs ≤ n + degs.length) :=
  ⟨fun K _ n a hS => part1_starr_curve K n a hS,
   fun K _ X A x0 hC => part2_starr_iso K X A x0 hC,
   part3_roitman_degree⟩

end OMA.P_mo_283962

theorem OMA.solution : type_of% @OMA.S_mo_283962.main :=
  OMA.P_mo_283962.solution
