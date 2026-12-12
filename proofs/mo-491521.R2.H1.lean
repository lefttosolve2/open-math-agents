import OMAReductions.R_mo_491521_R2

/-!
# Proof of Step H1 of `mo-491521.R2`

Proves the Hamming-ball total-variation volume inequality
`volume n k d y ≤ volume n k d (fun _ => 1)` for all `k ≤ n - 1`, `2 * d < n`,
and centers `y : Fin n → Fin 2` with `jumps y ≤ 3 ∨ (k % 2 = 0 ∧ jumps y ≤ 4)`.

## Proof Structure

1. **Block counting (`E1`, `E0`, `O`):** For a block of length `L ≥ 1`, count words of
   weight `w` and `j` jumps grouped by their endpoint bits. A one-step recurrence on `L`
   identifies `E1`, `E0`, `O` with explicit binomial products.
2. **Antisymmetry & unimodality engine:**
   - `B L r := E1 L r - E0 L r` is antisymmetric about `L / 2` and nonnegative on `2w < L`.
   - `O L r` and (for `r ≥ 1`) `A L r := E1 L r + E0 L r` are symmetric unimodal about `L / 2`.
   - Convolving an antisymmetric nonnegative-first-half function with a symmetric unimodal
     function yields an antisymmetric nonnegative-first-half function; `F_EE`, `F_BO`, `F_OB`
     are all antisymmetric nonnegative-first-half on `[0, a + c]`.
   - **Reflection lemma:** For any two antisymmetric nonnegative-first-half functions `F` on
     `[0, M]` and `G` on `[0, N]` with `2 * d < M + N`,
     `∑_{u + v ≤ d} F u * G v ≥ 0`.
3. **Case analysis on `jumps y`:**
   - `k = 0`: direct (`volume ≤ 1`).
   - `jumps y = 0`: `y` is constant, equality by complementation.
   - `jumps y = 1`: single-seam decomposition gives `∑ B(a) * B(b)` (0 if `k` odd, `≥ 0` if `k` even).
   - `jumps y = 2`: `k` even rotates cyclically to `jumps = 1`; `k` odd flips the middle block,
     factoring `vol(1) - vol(y)` as `B(b)` against `G(a, c) = F_EE + F_BO + F_OB`.
   - `jumps y = 3`:
     - `k` even: 4-block decomposition factors every `J ∈ {k - 2, k - 1, k}` level into positive
       products of `(a, c)`-antisymmetric and `(b, e)`-antisymmetric factors.
     - `k` odd: compare `1^a 0^b 1^c 0^e` against `1^{a+b+c} 0^e` (whose volume equals `vol(1)`
       by `jumps = 1, k` odd). Flipping the `b`-block reduces to `B(b)` against `G'(a, c, e)`,
       and the cyclic-complement bijection `(u, w₃, w₄) ↦ (1 - w₄, u, w₃)` preserves `jumps / 2`,
       weight, and seam bit, identifying `G'(a, c, e) = G(a + e, c)`.
   - `jumps y = 4` (`k` even): cyclic invariance rotates `y` to `jumps = 3`.
-/

-- Step mo-491521.R2.H1: hypothesis H1 of reduction mo-491521.R2
-- Credit: @josephabickel

namespace OMA.MO491521H1

open Finset OMA.S_mo_491521

/-! ### Part 1: Pure arithmetic — antisymmetry, unimodality, and binomial block counts -/

/-- `F` is supported on `[0, M]`, antisymmetric about `M / 2`, and `≥ 0` on `2u < M`. -/
private def IsAntiSym (M : ℕ) (F : ℕ → ℤ) : Prop :=
  (∀ u, M < u → F u = 0) ∧
  (∀ u ≤ M, F (M - u) = - F u) ∧
  (∀ u, 2 * u < M → 0 ≤ F u)

/-- `H` is supported on `[0, M]`, symmetric about `M / 2`, nonnegative, and weakly
increasing on `[0, M / 2]`. -/
private def IsSymUni (M : ℕ) (H : ℕ → ℤ) : Prop :=
  (∀ u, M < u → H u = 0) ∧
  (∀ u ≤ M, H (M - u) = H u) ∧
  (∀ u, 0 ≤ H u) ∧
  (∀ u v, u ≤ v → 2 * v ≤ M → H u ≤ H v)

private lemma isAntiSym_zero (M : ℕ) : IsAntiSym M (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp, fun _ _ => le_rfl⟩

private lemma isAntiSym_add {M : ℕ} {F G : ℕ → ℤ}
    (hF : IsAntiSym M F) (hG : IsAntiSym M G) : IsAntiSym M (fun u => F u + G u) :=
  ⟨fun u hu => by dsimp only; simp [hF.1 u hu, hG.1 u hu],
   fun u hu => by dsimp only; rw [hF.2.1 u hu, hG.2.1 u hu]; ring,
   fun u hu => add_nonneg (hF.2.2 u hu) (hG.2.2 u hu)⟩

private lemma isAntiSym_smul_nat {M : ℕ} (c : ℕ) {F : ℕ → ℤ} (hF : IsAntiSym M F) :
    IsAntiSym M (fun u => (c : ℤ) * F u) :=
  ⟨fun u hu => by dsimp only; simp [hF.1 u hu],
   fun u hu => by dsimp only; rw [hF.2.1 u hu]; ring,
   fun u hu => mul_nonneg (Nat.cast_nonneg c) (hF.2.2 u hu)⟩

private lemma isAntiSym_sum {ι : Type*} {M : ℕ} (s : Finset ι) (F : ι → ℕ → ℤ)
    (hF : ∀ i ∈ s, IsAntiSym M (F i)) : IsAntiSym M (fun u => ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAntiSym_zero M
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun u => ∑ i ∈ insert a s, F i u) = (fun u => F a u + ∑ i ∈ s, F i u) := by
      ext u; exact Finset.sum_insert ha
    rw [heq]
    exact isAntiSym_add h1 h2

private lemma isAntiSym_mid_zero {M : ℕ} {F : ℕ → ℤ} (hF : IsAntiSym M F)
    {u : ℕ} (hu : 2 * u = M) : F u = 0 := by
  have h1 := hF.2.1 u (by omega)
  have h2 : M - u = u := by omega
  rw [h2] at h1
  omega

/-- Convolution of an antisymmetric function on `[0, a]` with a symmetric unimodal function
on `[0, c]` is antisymmetric on `[0, a + c]`. -/
private lemma isAntiSym_conv_symUni {a c : ℕ} {F H : ℕ → ℤ}
    (hF : IsAntiSym a F) (hH : IsSymUni c H) :
    IsAntiSym (a + c) (fun u => ∑ w1 ∈ range (a + 1), if w1 ≤ u then F w1 * H (u - w1) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    apply Finset.sum_eq_zero
    intro w1 hw1
    have hw1a : w1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
    split_ifs with hle
    · have hgt : c < u - w1 := by omega
      rw [hH.1 _ hgt, mul_zero]
    · rfl
  · intro u hu
    have hbij : ∑ w1 ∈ range (a + 1),
        (if w1 ≤ a + c - u then F w1 * H (a + c - u - w1) else 0) =
        ∑ w1 ∈ range (a + 1),
          (if a - w1 ≤ a + c - u then F (a - w1) * H (a + c - u - (a - w1)) else 0) := by
      refine Finset.sum_nbij (fun w1 => a - w1) ?_ ?_ ?_ ?_
      · intro w1 hw1
        rw [Finset.mem_range] at hw1 ⊢; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_range] at hy
        exact ⟨a - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro x hx
        rw [Finset.mem_range] at hx
        simp [show a - (a - x) = x by omega]
    dsimp only
    rw [hbij, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w1 hw1
    have hw1a : w1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
    rw [hF.2.1 w1 hw1a]
    by_cases h1 : w1 ≤ u <;> by_cases h2 : a - w1 ≤ a + c - u
    · rw [if_pos h2, if_pos h1]
      have hsub : u - w1 ≤ c := by omega
      have heq : a + c - u - (a - w1) = c - (u - w1) := by omega
      rw [heq, hH.2.1 _ hsub]
      ring
    · rw [if_neg h2, if_pos h1]
      have hgt : c < u - w1 := by omega
      rw [hH.1 _ hgt]; ring
    · rw [if_pos h2, if_neg h1]
      have hgt : c < a + c - u - (a - w1) := by omega
      rw [hH.1 _ hgt]; ring
    · rw [if_neg h2, if_neg h1]; ring
  · intro u hu
    let term : ℕ → ℤ := fun w1 => if w1 ≤ u then F w1 * H (u - w1) else 0
    have hsplit : ∑ w1 ∈ range (a + 1), term w1 =
        (∑ w1 ∈ (range (a + 1)).filter (fun w => 2 * w < a), term w1) +
        (∑ w1 ∈ (range (a + 1)).filter (fun w => a < 2 * w), term w1) := by
      have hmid : ∑ w1 ∈ (range (a + 1)).filter (fun w => 2 * w = a), term w1 = 0 := by
        apply Finset.sum_eq_zero
        intro w1 hw1
        have heq := (Finset.mem_filter.mp hw1).2
        dsimp only [term]
        split_ifs
        · rw [isAntiSym_mid_zero hF heq, zero_mul]
        · rfl
      have hdisj1 : Disjoint ((range (a + 1)).filter (fun w => 2 * w < a))
          ((range (a + 1)).filter (fun w => a < 2 * w)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hdisj2 : Disjoint (((range (a + 1)).filter (fun w => 2 * w < a)) ∪
          ((range (a + 1)).filter (fun w => a < 2 * w)))
          ((range (a + 1)).filter (fun w => 2 * w = a)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · have := (Finset.mem_filter.mp h1').2; omega
        · have := (Finset.mem_filter.mp h1').2; omega
      have hunion : ((range (a + 1)).filter (fun w => 2 * w < a)) ∪
          ((range (a + 1)).filter (fun w => a < 2 * w)) ∪
          ((range (a + 1)).filter (fun w => 2 * w = a)) = range (a + 1) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hw : w ∈ range (a + 1)
        · simp only [hw, true_and, iff_true]; omega
        · simp [hw]
      calc ∑ w1 ∈ range (a + 1), term w1
          = ∑ w1 ∈ ((range (a + 1)).filter (fun w => 2 * w < a)) ∪
              ((range (a + 1)).filter (fun w => a < 2 * w)) ∪
              ((range (a + 1)).filter (fun w => 2 * w = a)), term w1 := by rw [hunion]
        _ = (∑ w1 ∈ (range (a + 1)).filter (fun w => 2 * w < a), term w1) +
            (∑ w1 ∈ (range (a + 1)).filter (fun w => a < 2 * w), term w1) +
            (∑ w1 ∈ (range (a + 1)).filter (fun w => 2 * w = a), term w1) := by
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        _ = _ := by rw [hmid, add_zero]
    have hrefl : ∑ w1 ∈ (range (a + 1)).filter (fun w => a < 2 * w), term w1 =
        ∑ w1 ∈ (range (a + 1)).filter (fun w => 2 * w < a), term (a - w1) := by
      refine Finset.sum_nbij (fun w1 => a - w1) ?_ ?_ ?_ ?_
      · intro w1 hw1
        rw [Finset.mem_filter, Finset.mem_range] at hw1 ⊢; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy; dsimp only at hxy; omega
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy
        exact ⟨a - y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        have : a - (a - x) = x := by omega
        rw [this]
    dsimp only
    change 0 ≤ ∑ w1 ∈ range (a + 1), term w1
    rw [hsplit, hrefl, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro w1 hw1
    rw [Finset.mem_filter, Finset.mem_range] at hw1
    have hw1a : w1 ≤ a := by omega
    have hFnn : 0 ≤ F w1 := hF.2.2 w1 hw1.2
    dsimp only [term]
    rw [hF.2.1 w1 hw1a]
    by_cases hle2 : a - w1 ≤ u
    · have hle1 : w1 ≤ u := by omega
      rw [if_pos hle1, if_pos hle2]
      have hdiff : F w1 * H (u - w1) + -F w1 * H (u - (a - w1)) =
          F w1 * (H (u - w1) - H (u - (a - w1))) := by ring
      rw [hdiff]
      apply mul_nonneg hFnn
      have hyx : u - (a - w1) ≤ u - w1 := by omega
      by_cases hxc : u - w1 ≤ c
      · by_cases hxmid : 2 * (u - w1) ≤ c
        · have := hH.2.2.2 (u - (a - w1)) (u - w1) hyx hxmid; omega
        · have hcx : c - (u - w1) ≤ c := by omega
          have hylt : u - (a - w1) ≤ c - (u - w1) := by omega
          have hcmid : 2 * (c - (u - w1)) ≤ c := by omega
          have := hH.2.2.2 (u - (a - w1)) (c - (u - w1)) hylt hcmid
          rw [hH.2.1 (u - w1) hxc] at this
          omega
      · -- impossible: `u - w1 > c` contradicts `u - (a - w1) ≥ 0` and `2*u < a + c`
        omega
    · rw [if_neg hle2, add_zero]
      split_ifs
      · exact mul_nonneg hFnn (hH.2.2.1 _)
      · exact le_rfl

/-- Key reflection lemma: for two antisymmetric nonnegative-first-half functions `F` on `[0, M]`
and `G` on `[0, N]` with `2 * d < M + N`, the cumulative sum over `u + v ≤ d` is `≥ 0`. -/
private lemma antisym_pair_sum_nonneg {M N d : ℕ} {F G : ℕ → ℤ}
    (hF : IsAntiSym M F) (hG : IsAntiSym N G) (hd : 2 * d < M + N) :
    0 ≤ ∑ u ∈ range (M + 1), ∑ v ∈ range (N + 1), if u + v ≤ d then F u * G v else 0 := by
  let S : ℕ → ℕ → ℤ := fun u v => if u + v ≤ d then F u * G v else 0
  have split_axis : ∀ (L : ℕ) (f : ℕ → ℤ) (hf : ∀ x, 2 * x = L → f x = 0),
      ∑ x ∈ range (L + 1), f x =
      ∑ x ∈ (range (L + 1)).filter (fun x => 2 * x < L), (f x + f (L - x)) := by
    intro L f hf
    have hmid : ∑ x ∈ (range (L + 1)).filter (fun x => 2 * x = L), f x = 0 :=
      Finset.sum_eq_zero (fun x hx => hf x (Finset.mem_filter.mp hx).2)
    have hdisj1 : Disjoint ((range (L + 1)).filter (fun x => 2 * x < L))
        ((range (L + 1)).filter (fun x => L < 2 * x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (((range (L + 1)).filter (fun x => 2 * x < L)) ∪
        ((range (L + 1)).filter (fun x => L < 2 * x)))
        ((range (L + 1)).filter (fun x => 2 * x = L)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have := (Finset.mem_filter.mp h1').2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    have hunion : ((range (L + 1)).filter (fun x => 2 * x < L)) ∪
        ((range (L + 1)).filter (fun x => L < 2 * x)) ∪
        ((range (L + 1)).filter (fun x => 2 * x = L)) = range (L + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hx : x ∈ range (L + 1)
      · simp only [hx, true_and, iff_true]; omega
      · simp [hx]
    have hrefl : ∑ x ∈ (range (L + 1)).filter (fun x => L < 2 * x), f x =
        ∑ x ∈ (range (L + 1)).filter (fun x => 2 * x < L), f (L - x) := by
      refine Finset.sum_nbij (fun x => L - x) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
      · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy; dsimp only at hxy; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy
        exact ⟨L - y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
      · intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx
        have : L - (L - x) = x := by omega
        rw [this]
    calc ∑ x ∈ range (L + 1), f x
        = (∑ x ∈ (range (L + 1)).filter (fun x => 2 * x < L), f x) +
          (∑ x ∈ (range (L + 1)).filter (fun x => L < 2 * x), f x) +
          (∑ x ∈ (range (L + 1)).filter (fun x => 2 * x = L), f x) := by
          rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
      _ = ∑ x ∈ (range (L + 1)).filter (fun x => 2 * x < L), (f x + f (L - x)) := by
          rw [hmid, add_zero, hrefl, Finset.sum_add_distrib]
  have h1 : ∑ u ∈ range (M + 1), ∑ v ∈ range (N + 1), S u v =
      ∑ u ∈ (range (M + 1)).filter (fun u => 2 * u < M),
        ((∑ v ∈ range (N + 1), S u v) + (∑ v ∈ range (N + 1), S (M - u) v)) := by
    apply split_axis M
    intro u hu
    apply Finset.sum_eq_zero
    intro v _
    dsimp only [S]
    split_ifs
    · rw [isAntiSym_mid_zero hF hu, zero_mul]
    · rfl
  rw [h1]
  apply Finset.sum_nonneg
  intro u hu
  rw [Finset.mem_filter, Finset.mem_range] at hu
  rw [← Finset.sum_add_distrib]
  have h2 : ∑ v ∈ range (N + 1), (S u v + S (M - u) v) =
      ∑ v ∈ (range (N + 1)).filter (fun v => 2 * v < N),
        ((S u v + S (M - u) v) + (S u (N - v) + S (M - u) (N - v))) := by
    apply split_axis N
    intro v hv
    dsimp only [S]
    have hGv : G v = 0 := isAntiSym_mid_zero hG hv
    split_ifs <;> simp [hGv]
  rw [h2]
  apply Finset.sum_nonneg
  intro v hv
  rw [Finset.mem_filter, Finset.mem_range] at hv
  have hFu : 0 ≤ F u := hF.2.2 u hu.2
  have hGv : 0 ≤ G v := hG.2.2 v hv.2
  have hFref : F (M - u) = - F u := hF.2.1 u (by omega)
  have hGref : G (N - v) = - G v := hG.2.1 v (by omega)
  have hno4 : ¬ (M - u + (N - v) ≤ d) := by omega
  dsimp only [S]
  rw [if_neg hno4, add_zero, hFref, hGref]
  by_cases ha : M - u + v ≤ d <;> by_cases hb : u + (N - v) ≤ d
  · omega
  · have hc : u + v ≤ d := by omega
    rw [if_pos hc, if_pos ha, if_neg hb]; ring_nf; exact le_rfl
  · have hc : u + v ≤ d := by omega
    rw [if_pos hc, if_neg ha, if_pos hb]; ring_nf; exact le_rfl
  · rw [if_neg ha, if_neg hb]
    by_cases hc : u + v ≤ d
    · rw [if_pos hc]; ring_nf; exact mul_nonneg hFu hGv
    · rw [if_neg hc]; ring_nf; exact le_rfl

/-- Explicit binomial formula for even-jump words of length `L`, weight `w`, starting & ending `1`. -/
private def E1 (L r w : ℕ) : ℤ :=
  if r = 0 then (if 1 ≤ L ∧ w = 0 then 1 else 0)
  else if r ≤ w ∧ r + 1 ≤ L - w then (((w - 1).choose (r - 1) * (L - w - 1).choose r : ℕ) : ℤ)
  else 0

/-- Even-jump words starting & ending `0`. -/
private def E0 (L r w : ℕ) : ℤ :=
  if w ≤ L then E1 L r (L - w) else 0

/-- Odd-jump words (`2r + 1` jumps) starting `1`, ending `0` (and by reversal, `0` to `1`). -/
private def O (L r w : ℕ) : ℤ :=
  if r + 1 ≤ w ∧ r + 1 ≤ L - w then (((w - 1).choose r * (L - w - 1).choose r : ℕ) : ℤ)
  else 0

private def A (L r w : ℕ) : ℤ := E1 L r w + E0 L r w
private def B (L r w : ℕ) : ℤ := E1 L r w - E0 L r w

private lemma E1_eq_zero_of_gt {L r w : ℕ} (h : L < w) : E1 L r w = 0 := by
  unfold E1
  split_ifs with h1 h2
  · omega
  · rfl
  · omega
  · rfl

private lemma E0_eq_zero_of_gt {L r w : ℕ} (h : L < w) : E0 L r w = 0 := by
  unfold E0; rw [if_neg (by omega)]

private lemma O_eq_zero_of_gt {L r w : ℕ} (h : L < w) : O L r w = 0 := by
  unfold O; rw [if_neg (by omega)]

private lemma E1_nonneg (L r w : ℕ) : 0 ≤ E1 L r w := by
  unfold E1; split_ifs <;> positivity

private lemma O_nonneg (L r w : ℕ) : 0 ≤ O L r w := by
  unfold O; split_ifs <;> positivity

private lemma choose_ratio_step (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1 - k) * (n + 1).choose k := by
  have h1 := Nat.choose_succ_right_eq (n + 1) k
  linarith

/-- Helper: `O L r` is weakly increasing on `2v ≤ L`. -/
private lemma O_step_le {L r u : ℕ} (hu : 2 * (u + 1) ≤ L) : O L r u ≤ O L r (u + 1) := by
  unfold O
  by_cases h1 : r + 1 ≤ u ∧ r + 1 ≤ L - u
  · have h2 : r + 1 ≤ u + 1 ∧ r + 1 ≤ L - (u + 1) := by omega
    rw [if_pos h1, if_pos h2]
    norm_cast
    have ha : u - 1 + 1 = u := by omega
    have hb : L - (u + 1) - 1 + 1 = L - u - 1 := by omega
    have hmul1 : (u - r) * u.choose r = u * (u - 1).choose r := by
      have hsub : u.choose r * (u - r) = (u - 1).choose r * u := by
        have hk : r ≤ u - 1 := by omega
        have := Nat.choose_mul_factorial_mul_factorial (show r ≤ u by omega)
        have h2' := Nat.choose_mul_factorial_mul_factorial hk
        have hf1 : u.factorial = u * (u - 1).factorial := by
          cases u with | zero => omega | succ u' => exact Nat.factorial_succ u'
        have hf2 : (u - r).factorial = (u - r) * (u - 1 - r).factorial := by
          have : u - r = (u - 1 - r) + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hpos : 0 < r.factorial * (u - 1 - r).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hcalc : u.choose r * (u - r) * (r.factorial * (u - 1 - r).factorial) =
            (u - 1).choose r * u * (r.factorial * (u - 1 - r).factorial) := by
          calc u.choose r * (u - r) * (r.factorial * (u - 1 - r).factorial)
              = u.choose r * r.factorial * ((u - r) * (u - 1 - r).factorial) := by ring
            _ = u.choose r * r.factorial * (u - r).factorial := by rw [← hf2]
            _ = u.factorial := this
            _ = u * (u - 1).factorial := hf1
            _ = u * ((u - 1).choose r * r.factorial * (u - 1 - r).factorial) := by rw [← h2']
            _ = (u - 1).choose r * u * (r.factorial * (u - 1 - r).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hcalc
      linarith
    have hmul2 : (L - u - 1 - r) * (L - u - 1).choose r = (L - u - 1) * (L - (u + 1) - 1).choose r := by
      have hk : r ≤ L - (u + 1) - 1 := by omega
      have h1' := Nat.choose_mul_factorial_mul_factorial (show r ≤ L - u - 1 by omega)
      have h2' := Nat.choose_mul_factorial_mul_factorial hk
      have hf1 : (L - u - 1).factorial = (L - u - 1) * (L - (u + 1) - 1).factorial := by
        have : L - u - 1 = (L - (u + 1) - 1) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hf2 : (L - u - 1 - r).factorial = (L - u - 1 - r) * (L - (u + 1) - 1 - r).factorial := by
        have : L - u - 1 - r = (L - (u + 1) - 1 - r) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hpos : 0 < r.factorial * (L - (u + 1) - 1 - r).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hcalc : (L - u - 1 - r) * (L - u - 1).choose r * (r.factorial * (L - (u + 1) - 1 - r).factorial) =
          (L - u - 1) * (L - (u + 1) - 1).choose r * (r.factorial * (L - (u + 1) - 1 - r).factorial) := by
        calc (L - u - 1 - r) * (L - u - 1).choose r * (r.factorial * (L - (u + 1) - 1 - r).factorial)
            = (L - u - 1).choose r * r.factorial * ((L - u - 1 - r) * (L - (u + 1) - 1 - r).factorial) := by ring
          _ = (L - u - 1).choose r * r.factorial * (L - u - 1 - r).factorial := by rw [← hf2]
          _ = (L - u - 1).factorial := h1'
          _ = (L - u - 1) * (L - (u + 1) - 1).factorial := hf1
          _ = (L - u - 1) * ((L - (u + 1) - 1).choose r * r.factorial * (L - (u + 1) - 1 - r).factorial) := by rw [← h2']
          _ = (L - u - 1) * (L - (u + 1) - 1).choose r * (r.factorial * (L - (u + 1) - 1 - r).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hcalc
    have hpos : 0 < (u - r) * (L - u - 1) := Nat.mul_pos (by omega) (by omega)
    have hmain : (u - r) * (L - u - 1) * ((u - 1).choose r * (L - u - 1).choose r) ≤
        (u - r) * (L - u - 1) * (u.choose r * (L - (u + 1) - 1).choose r) := by
      have hLHS : (u - r) * (L - u - 1) * ((u - 1).choose r * (L - u - 1).choose r) =
          ((u - r) * (L - u - 1)) * ((u - 1).choose r * (L - u - 1).choose r) := by ring
      have hRHS : (u - r) * (L - u - 1) * (u.choose r * (L - (u + 1) - 1).choose r) =
          (u * (L - u - 1 - r)) * ((u - 1).choose r * (L - u - 1).choose r) := by
        calc (u - r) * (L - u - 1) * (u.choose r * (L - (u + 1) - 1).choose r)
            = ((u - r) * u.choose r) * ((L - u - 1) * (L - (u + 1) - 1).choose r) := by ring
          _ = (u * (u - 1).choose r) * ((L - u - 1 - r) * (L - u - 1).choose r) := by rw [hmul1, ← hmul2]
          _ = (u * (L - u - 1 - r)) * ((u - 1).choose r * (L - u - 1).choose r) := by ring
      rw [hLHS, hRHS]
      apply Nat.mul_le_mul_right
      -- `(u - r) * (L - u - 1) ≤ u * (L - u - 1 - r)` since `2*u + 2 ≤ L`!
      have hz1 : ((u - r : ℕ) : ℤ) = (u : ℤ) - r := by omega
      have hz2 : ((L - u - 1 : ℕ) : ℤ) = (L : ℤ) - u - 1 := by omega
      have hz3 : ((L - u - 1 - r : ℕ) : ℤ) = (L : ℤ) - u - 1 - r := by omega
      zify; rw [hz1, hz2, hz3]; nlinarith
    exact Nat.le_of_mul_le_mul_left hmain hpos
  · rw [if_neg h1]
    split_ifs <;> positivity

private lemma isSymUni_O (L r : ℕ) : IsSymUni L (O L r) := by
  refine ⟨fun u hu => O_eq_zero_of_gt hu, ?_, O_nonneg L r, ?_⟩
  · intro u hu
    unfold O
    have heq : L - (L - u) = u := by omega
    rw [heq]
    by_cases h : r + 1 ≤ u ∧ r + 1 ≤ L - u
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h]; ring
    · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]
  · intro u v huv hv
    induction huv with
    | refl => exact le_rfl
    | @step m hmv ih =>
      exact le_trans (ih (by omega)) (O_step_le hv)

/-- For `r ≥ 1`, `r * A L r w = (L - 2 * r) * O L (r - 1) w` (when `2 * r ≤ L`),
and `A L r w = 0` when `L < 2 * r`. -/
private lemma mul_A_eq_O (L r w : ℕ) (hr : 1 ≤ r) :
    (r : ℤ) * A L r w = ((L : ℤ) - 2 * (r : ℤ)) * O L (r - 1) w := by
  have hcho : ∀ m : ℕ, r ≤ m → r * m.choose r = (m - (r - 1)) * m.choose (r - 1) := by
    intro m hm
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    have h1 := Nat.choose_succ_right_eq m r'
    have h2 : m - r' = m - (r' + 1 - 1) := by omega
    simpa [Nat.mul_comm, h2] using h1
  unfold A E0 E1 O
  have hr0 : r ≠ 0 := by omega
  have hrsub : r - 1 + 1 = r := by omega
  simp only [hr0, if_false, hrsub]
  by_cases hLw : w ≤ L
  · rw [if_pos hLw]
    have hLsub : L - (L - w) = w := by omega
    rw [hLsub]
    by_cases h1 : r ≤ w ∧ r + 1 ≤ L - w <;> by_cases h2 : r ≤ L - w ∧ r + 1 ≤ w
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2.1⟩]
      have hc1 := hcho (L - w - 1) (by omega)
      have hc2 := hcho (w - 1) (by omega)
      have hnat1 : r * ((w - 1).choose (r - 1) * (L - w - 1).choose r) =
          (L - w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((w - 1).choose (r - 1) * (L - w - 1).choose r)
            = (w - 1).choose (r - 1) * (r * (L - w - 1).choose r) := by ring
          _ = (w - 1).choose (r - 1) * ((L - w - 1 - (r - 1)) * (L - w - 1).choose (r - 1)) := by rw [hc1]
          _ = (L - w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : L - w - 1 - (r - 1) = L - w - r := by omega
              rw [this]; ring
      have hnat2 : r * ((L - w - 1).choose (r - 1) * (w - 1).choose r) =
          (w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((L - w - 1).choose (r - 1) * (w - 1).choose r)
            = (L - w - 1).choose (r - 1) * (r * (w - 1).choose r) := by ring
          _ = (L - w - 1).choose (r - 1) * ((w - 1 - (r - 1)) * (w - 1).choose (r - 1)) := by rw [hc2]
          _ = (w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : w - 1 - (r - 1) = w - r := by omega
              rw [this]; ring
      have hz1 : ((L - w - r : ℕ) : ℤ) = (L : ℤ) - (w : ℤ) - (r : ℤ) := by omega
      have hz2 : ((w - r : ℕ) : ℤ) = (w : ℤ) - (r : ℤ) := by omega
      have hcast1 : ((r : ℤ) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose r)) =
          ((L : ℤ) - w - r) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz1]; exact_mod_cast hnat1
      have hcast2 : ((r : ℤ) * ↑((L - w - 1).choose (r - 1) * (w - 1).choose r)) =
          ((w : ℤ) - r) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz2]; exact_mod_cast hnat2
      linarith
    · rw [if_pos h1, if_neg h2, if_pos ⟨h1.1, by omega⟩]
      have hw : w = r := by omega
      subst w
      have hc1 := hcho (L - r - 1) (by omega)
      have hnat1 : r * ((r - 1).choose (r - 1) * (L - r - 1).choose r) =
          (L - 2 * r) * ((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
        calc r * ((r - 1).choose (r - 1) * (L - r - 1).choose r)
            = (r - 1).choose (r - 1) * (r * (L - r - 1).choose r) := by ring
          _ = (r - 1).choose (r - 1) * ((L - r - 1 - (r - 1)) * (L - r - 1).choose (r - 1)) := by rw [hc1]
          _ = (L - 2 * r) * ((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
              have : L - r - 1 - (r - 1) = L - 2 * r := by omega
              rw [this]; ring
      have hz : ((L - 2 * r : ℕ) : ℤ) = (L : ℤ) - 2 * (r : ℤ) := by omega
      have hcast : ((r : ℤ) * ↑((r - 1).choose (r - 1) * (L - r - 1).choose r)) =
          ((L : ℤ) - 2 * r) * ↑((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
        rw [← hz]; exact_mod_cast hnat1
      linarith
    · rw [if_neg h1, if_pos h2, if_pos ⟨by omega, h2.1⟩]
      have hLw' : L - w = r := by omega
      have hc2 := hcho (w - 1) (by omega)
      have hnat2 : r * ((L - w - 1).choose (r - 1) * (w - 1).choose r) =
          (L - 2 * r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((L - w - 1).choose (r - 1) * (w - 1).choose r)
            = (L - w - 1).choose (r - 1) * (r * (w - 1).choose r) := by ring
          _ = (L - w - 1).choose (r - 1) * ((w - 1 - (r - 1)) * (w - 1).choose (r - 1)) := by rw [hc2]
          _ = (L - 2 * r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : w - 1 - (r - 1) = L - 2 * r := by omega
              rw [this]; ring
      have hz : ((L - 2 * r : ℕ) : ℤ) = (L : ℤ) - 2 * (r : ℤ) := by omega
      have hcast : ((r : ℤ) * ↑((L - w - 1).choose (r - 1) * (w - 1).choose r)) =
          ((L : ℤ) - 2 * r) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz]; exact_mod_cast hnat2
      linarith
    · rw [if_neg h1, if_neg h2]
      by_cases h3 : r ≤ w ∧ r ≤ L - w
      · have hEq : L = 2 * r := by omega
        rw [if_pos h3, hEq]; push_cast; ring
      · rw [if_neg h3]; ring
  · rw [if_neg hLw, if_neg (by omega), if_neg (by omega)]; ring

private lemma isSymUni_A {L r : ℕ} (hr : 1 ≤ r) : IsSymUni L (A L r) := by
  have hO := isSymUni_O L (r - 1)
  have hmul := fun w => mul_A_eq_O L r w hr
  have hrpos : (0 : ℤ) < (r : ℤ) := by omega
  by_cases h2r : 2 * r ≤ L
  · have hcoeff : (0 : ℤ) ≤ (L : ℤ) - 2 * (r : ℤ) := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      have h1 := hmul u; rw [hO.1 u hu, mul_zero] at h1; nlinarith
    · intro u hu
      have h1 := hmul (L - u); have h2 := hmul u; rw [hO.2.1 u hu] at h1; nlinarith
    · intro u
      have h1 := hmul u; have := mul_nonneg hcoeff (hO.2.2.1 u); nlinarith
    · intro u v huv hv
      have h1 := hmul u; have h2 := hmul v
      have hle := mul_le_mul_of_nonneg_left (hO.2.2.2 u v huv hv) hcoeff
      nlinarith
  · have hzero : ∀ u, A L r u = 0 := by
      intro u
      have h1 := hmul u
      have hOu : O L (r - 1) u = 0 := by
        unfold O; rw [if_neg (by omega)]
      rw [hOu, mul_zero] at h1; nlinarith
    exact ⟨fun u _ => hzero u, fun u _ => by simp [hzero], fun u => by simp [hzero],
      fun u v _ _ => by simp [hzero]⟩

private lemma mul_B_eq_O (L r w : ℕ) (hr : 1 ≤ r) :
    (r : ℤ) * B L r w = ((L : ℤ) - 2 * (w : ℤ)) * O L (r - 1) w := by
  have hcho : ∀ m : ℕ, r ≤ m → r * m.choose r = (m - (r - 1)) * m.choose (r - 1) := by
    intro m hm
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    have h1 := Nat.choose_succ_right_eq m r'
    have h2 : m - r' = m - (r' + 1 - 1) := by omega
    simpa [Nat.mul_comm, h2] using h1
  unfold B E0 E1 O
  have hr0 : r ≠ 0 := by omega
  have hrsub : r - 1 + 1 = r := by omega
  simp only [hr0, if_false, hrsub]
  by_cases hLw : w ≤ L
  · rw [if_pos hLw]
    have hLsub : L - (L - w) = w := by omega
    rw [hLsub]
    by_cases h1 : r ≤ w ∧ r + 1 ≤ L - w <;> by_cases h2 : r ≤ L - w ∧ r + 1 ≤ w
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2.1⟩]
      have hc1 := hcho (L - w - 1) (by omega)
      have hc2 := hcho (w - 1) (by omega)
      have hnat1 : r * ((w - 1).choose (r - 1) * (L - w - 1).choose r) =
          (L - w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((w - 1).choose (r - 1) * (L - w - 1).choose r)
            = (w - 1).choose (r - 1) * (r * (L - w - 1).choose r) := by ring
          _ = (w - 1).choose (r - 1) * ((L - w - 1 - (r - 1)) * (L - w - 1).choose (r - 1)) := by rw [hc1]
          _ = (L - w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : L - w - 1 - (r - 1) = L - w - r := by omega
              rw [this]; ring
      have hnat2 : r * ((L - w - 1).choose (r - 1) * (w - 1).choose r) =
          (w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((L - w - 1).choose (r - 1) * (w - 1).choose r)
            = (L - w - 1).choose (r - 1) * (r * (w - 1).choose r) := by ring
          _ = (L - w - 1).choose (r - 1) * ((w - 1 - (r - 1)) * (w - 1).choose (r - 1)) := by rw [hc2]
          _ = (w - r) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : w - 1 - (r - 1) = w - r := by omega
              rw [this]; ring
      have hz1 : ((L - w - r : ℕ) : ℤ) = (L : ℤ) - (w : ℤ) - (r : ℤ) := by omega
      have hz2 : ((w - r : ℕ) : ℤ) = (w : ℤ) - (r : ℤ) := by omega
      have hcast1 : ((r : ℤ) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose r)) =
          ((L : ℤ) - w - r) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz1]; exact_mod_cast hnat1
      have hcast2 : ((r : ℤ) * ↑((L - w - 1).choose (r - 1) * (w - 1).choose r)) =
          ((w : ℤ) - r) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz2]; exact_mod_cast hnat2
      linarith
    · rw [if_pos h1, if_neg h2, if_pos ⟨h1.1, by omega⟩]
      have hw : w = r := by omega
      subst w
      have hc1 := hcho (L - r - 1) (by omega)
      have hnat1 : r * ((r - 1).choose (r - 1) * (L - r - 1).choose r) =
          (L - 2 * r) * ((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
        calc r * ((r - 1).choose (r - 1) * (L - r - 1).choose r)
            = (r - 1).choose (r - 1) * (r * (L - r - 1).choose r) := by ring
          _ = (r - 1).choose (r - 1) * ((L - r - 1 - (r - 1)) * (L - r - 1).choose (r - 1)) := by rw [hc1]
          _ = (L - 2 * r) * ((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
              have : L - r - 1 - (r - 1) = L - 2 * r := by omega
              rw [this]; ring
      have hz : ((L - 2 * r : ℕ) : ℤ) = (L : ℤ) - 2 * (r : ℤ) := by omega
      have hcast : ((r : ℤ) * ↑((r - 1).choose (r - 1) * (L - r - 1).choose r)) =
          ((L : ℤ) - 2 * r) * ↑((r - 1).choose (r - 1) * (L - r - 1).choose (r - 1)) := by
        rw [← hz]; exact_mod_cast hnat1
      linarith
    · rw [if_neg h1, if_pos h2, if_pos ⟨by omega, h2.1⟩]
      have hLw' : L - w = r := by omega
      have hc2 := hcho (w - 1) (by omega)
      have hnat2 : r * ((L - w - 1).choose (r - 1) * (w - 1).choose r) =
          (2 * w - L) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        calc r * ((L - w - 1).choose (r - 1) * (w - 1).choose r)
            = (L - w - 1).choose (r - 1) * (r * (w - 1).choose r) := by ring
          _ = (L - w - 1).choose (r - 1) * ((w - 1 - (r - 1)) * (w - 1).choose (r - 1)) := by rw [hc2]
          _ = (2 * w - L) * ((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
              have : w - 1 - (r - 1) = 2 * w - L := by omega
              rw [this]; ring
      have hz : ((2 * w - L : ℕ) : ℤ) = 2 * (w : ℤ) - (L : ℤ) := by omega
      have hcast : ((r : ℤ) * ↑((L - w - 1).choose (r - 1) * (w - 1).choose r)) =
          (2 * (w : ℤ) - L) * ↑((w - 1).choose (r - 1) * (L - w - 1).choose (r - 1)) := by
        rw [← hz]; exact_mod_cast hnat2
      linarith
    · rw [if_neg h1, if_neg h2]
      by_cases h3 : r ≤ w ∧ r ≤ L - w
      · have hEq : L = 2 * w := by omega
        rw [if_pos h3, hEq]; push_cast; ring
      · rw [if_neg h3]; ring
  · rw [if_neg hLw, if_neg (by omega), if_neg (by omega)]; ring

private lemma isAntiSym_B (L r : ℕ) : IsAntiSym L (B L r) := by
  refine ⟨fun u hu => by unfold B; rw [E1_eq_zero_of_gt hu, E0_eq_zero_of_gt hu, sub_zero],
    fun u hu => by
      unfold B E0
      have h1 : L - u ≤ L := by omega
      have h2 : L - (L - u) = u := by omega
      rw [if_pos h1, if_pos hu, h2]; ring,
    ?_⟩
  intro u hu
  cases r with
  | zero =>
    unfold B E0 E1
    rw [if_pos (by omega)]
    have hneq : L - u ≠ 0 := by omega
    simp only [↓reduceIte, hneq, and_false]
    split_ifs <;> omega
  | succ r =>
    have hmul := mul_B_eq_O L (r + 1) u (by omega)
    simp only [Nat.add_sub_cancel] at hmul
    have hOnn : 0 ≤ O L r u := O_nonneg L r u
    have hcoef : (0 : ℤ) ≤ (L : ℤ) - 2 * (u : ℤ) := by omega
    have hprod := mul_nonneg hcoef hOnn
    have hrpos : (0 : ℤ) < ((r + 1 : ℕ) : ℤ) := by omega
    nlinarith

/-- `E1 L r` is weakly decreasing on `2u ≥ L` (for `r ≥ 1`). -/
private lemma E1_step_ge {L r u : ℕ} (hr : 1 ≤ r) (hu : L ≤ 2 * u) :
    E1 L r (u + 1) ≤ E1 L r u := by
  have h1 : (r : ℤ) * E1 L r u = ((L : ℤ) - (u : ℤ) - (r : ℤ)) * O L (r - 1) u := by
    have hA := mul_A_eq_O L r u hr
    have hB := mul_B_eq_O L r u hr
    unfold A at hA; unfold B at hB
    linarith
  have h2 : (r : ℤ) * E1 L r (u + 1) = ((L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ)) * O L (r - 1) (u + 1) := by
    have hA := mul_A_eq_O L r (u + 1) hr
    have hB := mul_B_eq_O L r (u + 1) hr
    unfold A at hA; unfold B at hB
    linarith
  have hO := isSymUni_O L (r - 1)
  have hOle : O L (r - 1) (u + 1) ≤ O L (r - 1) u := by
    by_cases hle : u + 1 ≤ L
    · have hlu : L - (u + 1) ≤ L - u := by omega
      have hmid : 2 * (L - u) ≤ L := by omega
      have := hO.2.2.2 (L - (u + 1)) (L - u) hlu hmid
      rwa [hO.2.1 (u + 1) hle, hO.2.1 u (by omega)] at this
    · rw [hO.1 (u + 1) (by omega)]; exact hO.2.2.1 u
  by_cases hpos : (r : ℤ) ≤ (L : ℤ) - ((u + 1 : ℕ) : ℤ)
  · have hc1 : (0 : ℤ) ≤ (L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ) := by omega
    have hc2 : (L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ) ≤ (L : ℤ) - (u : ℤ) - (r : ℤ) := by omega
    have hOnn : 0 ≤ O L (r - 1) u := hO.2.2.1 u
    have hprod : ((L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ)) * O L (r - 1) (u + 1) ≤
        ((L : ℤ) - (u : ℤ) - (r : ℤ)) * O L (r - 1) u := by
      calc ((L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ)) * O L (r - 1) (u + 1)
          ≤ ((L : ℤ) - ((u + 1 : ℕ) : ℤ) - (r : ℤ)) * O L (r - 1) u :=
            mul_le_mul_of_nonneg_left hOle hc1
        _ ≤ ((L : ℤ) - (u : ℤ) - (r : ℤ)) * O L (r - 1) u :=
            mul_le_mul_of_nonneg_right hc2 hOnn
    nlinarith
  · have hzero : E1 L r (u + 1) = 0 := by
      unfold E1
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hzero]
    exact E1_nonneg L r u

private lemma E1_antitone_right {L r u v : ℕ} (hr : 1 ≤ r) (hu : L ≤ 2 * u) (huv : u ≤ v) :
    E1 L r v ≤ E1 L r u := by
  induction huv with
  | refl => exact le_rfl
  | @step m hum ih =>
    have hle : u ≤ m := hum
    exact le_trans (E1_step_ge hr (by omega)) ih

/-- Two-block `EE` antisymmetric convolution:
`F_EE a c r1 r2 u = ∑_{w1 + w2 = u} (E1 a r1 w1 * E1 c r2 w2 - E0 a r1 w1 * E0 c r2 w2)`. -/
private def F_EE (a c r1 r2 u : ℕ) : ℤ :=
  ∑ w1 ∈ range (a + 1),
    if w1 ≤ u then E1 a r1 w1 * E1 c r2 (u - w1) - E0 a r1 w1 * E0 c r2 (u - w1) else 0

private lemma isAntiSym_F_EE {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (r1 r2 : ℕ) :
    IsAntiSym (a + c) (F_EE a c r1 r2) := by
  have hbasic : (∀ u, a + c < u → F_EE a c r1 r2 u = 0) ∧
      (∀ u ≤ a + c, F_EE a c r1 r2 (a + c - u) = - F_EE a c r1 r2 u) := by
    constructor
    · intro u hu
      unfold F_EE
      apply Finset.sum_eq_zero
      intro w1 hw1
      have hw1a : w1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
      split_ifs with hle
      · have hgt : c < u - w1 := by omega
        rw [E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt]; ring
      · rfl
    · intro u hu
      unfold F_EE
      have hbij : ∑ w1 ∈ range (a + 1),
          (if w1 ≤ a + c - u then E1 a r1 w1 * E1 c r2 (a + c - u - w1) -
            E0 a r1 w1 * E0 c r2 (a + c - u - w1) else 0) =
          ∑ w1 ∈ range (a + 1),
          (if a - w1 ≤ a + c - u then E1 a r1 (a - w1) * E1 c r2 (a + c - u - (a - w1)) -
            E0 a r1 (a - w1) * E0 c r2 (a + c - u - (a - w1)) else 0) := by
        refine Finset.sum_nbij (fun w1 => a - w1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
        · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
          exact ⟨a - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro x hx; rw [Finset.mem_range] at hx
          simp [show a - (a - x) = x by omega]
      rw [hbij, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w1 hw1
      have hw1a : w1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
      have hE0a : E0 a r1 w1 = E1 a r1 (a - w1) := by unfold E0; rw [if_pos hw1a]
      have hE1a : E0 a r1 (a - w1) = E1 a r1 w1 := by
        unfold E0; rw [if_pos (by omega), show a - (a - w1) = w1 by omega]
      by_cases h1 : w1 ≤ u <;> by_cases h2 : a - w1 ≤ a + c - u
      · rw [if_pos h2, if_pos h1]
        have hsub : u - w1 ≤ c := by omega
        have heq : a + c - u - (a - w1) = c - (u - w1) := by omega
        have hE0c : E0 c r2 (u - w1) = E1 c r2 (c - (u - w1)) := by unfold E0; rw [if_pos hsub]
        have hE1c : E0 c r2 (c - (u - w1)) = E1 c r2 (u - w1) := by
          unfold E0; rw [if_pos (by omega), show c - (c - (u - w1)) = u - w1 by omega]
        rw [heq, hE0a, hE1a, hE0c, hE1c]; ring
      · rw [if_neg h2, if_pos h1]
        have hgt : c < u - w1 := by omega
        rw [E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt]; ring
      · rw [if_pos h2, if_neg h1]
        have hgt : c < a + c - u - (a - w1) := by omega
        rw [E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt]; ring
      · rw [if_neg h2, if_neg h1]; ring
  refine ⟨hbasic.1, hbasic.2, ?_⟩
  intro u hu
  cases r1 with
  | zero =>
    have hF_simp : F_EE a c 0 r2 u = E1 c r2 u - (if a ≤ u then E0 c r2 (u - a) else 0) := by
      unfold F_EE
      have hsplit : ∑ w1 ∈ range (a + 1),
          (if w1 ≤ u then E1 a 0 w1 * E1 c r2 (u - w1) - E0 a 0 w1 * E0 c r2 (u - w1) else 0) =
          (∑ w1 ∈ range (a + 1), if w1 ≤ u then E1 a 0 w1 * E1 c r2 (u - w1) else 0) -
          (∑ w1 ∈ range (a + 1), if w1 ≤ u then E0 a 0 w1 * E0 c r2 (u - w1) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w1 _; split_ifs <;> ring
      rw [hsplit]
      have hS1 : (∑ w1 ∈ range (a + 1), if w1 ≤ u then E1 a 0 w1 * E1 c r2 (u - w1) else 0) =
          E1 c r2 u := by
        rw [Finset.sum_eq_single 0]
        · unfold E1; simp [ha]
        · intro w1 _ hw1; unfold E1; simp [hw1]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      have hS2 : (∑ w1 ∈ range (a + 1), if w1 ≤ u then E0 a 0 w1 * E0 c r2 (u - w1) else 0) =
          if a ≤ u then E0 c r2 (u - a) else 0 := by
        rw [Finset.sum_eq_single a]
        · unfold E0 E1; simp [ha]
        · intro w1 hw1 hne
          have hw1a : w1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
          have hsub : a - w1 ≠ 0 := by omega
          unfold E0 E1; simp [hw1a, hsub]
        · intro ha'; exfalso; exact ha' (Finset.mem_range.mpr (by omega))
      rw [hS1, hS2]
    rw [hF_simp]
    by_cases hau : a ≤ u
    · rw [if_pos hau]
      cases r2 with
      | zero =>
        unfold E0 E1
        have hneq : c - (u - a) ≠ 0 := by omega
        have hu0 : u ≠ 0 := by omega
        by_cases hle : u - a ≤ c
        · rw [if_pos hle]; simp [hneq, hu0]
        · rw [if_neg hle]; simp [hu0]
      | succ r2' =>
        by_cases hle : u - a ≤ c
        · unfold E0; rw [if_pos hle]
          have hEq : c - (u - a) = a + c - u := by omega
          rw [hEq]
          by_cases huc : 2 * u < c
          · have hBnn : 0 ≤ B c (r2' + 1) u := (isAntiSym_B c (r2' + 1)).2.2 u huc
            unfold B E0 at hBnn
            rw [if_pos (by omega)] at hBnn
            have hanti := E1_antitone_right (L := c) (r := r2' + 1) (u := c - u) (v := a + c - u)
              (by omega) (by omega) (by omega)
            linarith
          · have hanti := E1_antitone_right (L := c) (r := r2' + 1) (u := u) (v := a + c - u)
              (by omega) (by omega) (by omega)
            linarith
        · rw [E0_eq_zero_of_gt (by omega), sub_zero]; exact E1_nonneg c (r2' + 1) u
    · rw [if_neg hau, sub_zero]; exact E1_nonneg c r2 u
  | succ r1' =>
    cases r2 with
    | zero =>
      -- Symmetric to `r1 = 0`: rewrite by substituting `w2 = u - w1`!
      have hcomm : F_EE a c (r1' + 1) 0 u = F_EE c a 0 (r1' + 1) u := by
        unfold F_EE
        have hL : ∑ w1 ∈ range (a + 1),
            (if w1 ≤ u then E1 a (r1' + 1) w1 * E1 c 0 (u - w1) -
              E0 a (r1' + 1) w1 * E0 c 0 (u - w1) else 0) =
            ∑ w1 ∈ range (u + 1),
            (E1 a (r1' + 1) w1 * E1 c 0 (u - w1) - E0 a (r1' + 1) w1 * E0 c 0 (u - w1)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
          · intro w1 hw1; rw [Finset.mem_filter, Finset.mem_range] at hw1
            exact Finset.mem_range.mpr (by omega)
          · intro w1 hw1
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw1
            have hgt : a < w1 := by omega
            rw [E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt]; ring
          · intro _ _; rfl
        have hR : ∑ w2 ∈ range (c + 1),
            (if w2 ≤ u then E1 c 0 w2 * E1 a (r1' + 1) (u - w2) -
              E0 c 0 w2 * E0 a (r1' + 1) (u - w2) else 0) =
            ∑ w2 ∈ range (u + 1),
            (E1 c 0 w2 * E1 a (r1' + 1) (u - w2) - E0 c 0 w2 * E0 a (r1' + 1) (u - w2)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
          · intro w2 hw2; rw [Finset.mem_filter, Finset.mem_range] at hw2
            exact Finset.mem_range.mpr (by omega)
          · intro w2 hw2
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw2
            have hgt : c < w2 := by omega
            rw [E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt]; ring
          · intro _ _; rfl
        rw [hL, hR]
        refine Finset.sum_nbij (fun w1 => u - w1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
        · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
          exact ⟨u - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro x hx; rw [Finset.mem_range] at hx
          have : u - (u - x) = x := by omega
          rw [this]; ring
      rw [hcomm]
      -- Now reuse `r1 = 0` logic directly!
      have hF_simp : F_EE c a 0 (r1' + 1) u = E1 a (r1' + 1) u - (if c ≤ u then E0 a (r1' + 1) (u - c) else 0) := by
        unfold F_EE
        have hsplit : ∑ w1 ∈ range (c + 1),
            (if w1 ≤ u then E1 c 0 w1 * E1 a (r1' + 1) (u - w1) - E0 c 0 w1 * E0 a (r1' + 1) (u - w1) else 0) =
            (∑ w1 ∈ range (c + 1), if w1 ≤ u then E1 c 0 w1 * E1 a (r1' + 1) (u - w1) else 0) -
            (∑ w1 ∈ range (c + 1), if w1 ≤ u then E0 c 0 w1 * E0 a (r1' + 1) (u - w1) else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro w1 _; split_ifs <;> ring
        rw [hsplit]
        have hS1 : (∑ w1 ∈ range (c + 1), if w1 ≤ u then E1 c 0 w1 * E1 a (r1' + 1) (u - w1) else 0) =
            E1 a (r1' + 1) u := by
          rw [Finset.sum_eq_single 0]
          · unfold E1; simp [hc]
          · intro w1 _ hw1; unfold E1; simp [hw1]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
        have hS2 : (∑ w1 ∈ range (c + 1), if w1 ≤ u then E0 c 0 w1 * E0 a (r1' + 1) (u - w1) else 0) =
            if c ≤ u then E0 a (r1' + 1) (u - c) else 0 := by
          rw [Finset.sum_eq_single c]
          · unfold E0 E1; simp [hc]
          · intro w1 hw1 hne
            have hw1c : w1 ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
            have hsub : c - w1 ≠ 0 := by omega
            unfold E0 E1; simp [hw1c, hsub]
          · intro hc'; exfalso; exact hc' (Finset.mem_range.mpr (by omega))
        rw [hS1, hS2]
      rw [hF_simp]
      by_cases hcu : c ≤ u
      · rw [if_pos hcu]
        by_cases hle : u - c ≤ a
        · unfold E0; rw [if_pos hle]
          have hEq : a - (u - c) = a + c - u := by omega
          rw [hEq]
          by_cases hua : 2 * u < a
          · have hBnn : 0 ≤ B a (r1' + 1) u := (isAntiSym_B a (r1' + 1)).2.2 u hua
            unfold B E0 at hBnn
            rw [if_pos (by omega)] at hBnn
            have hanti := E1_antitone_right (L := a) (r := r1' + 1) (u := a - u) (v := a + c - u)
              (by omega) (by omega) (by omega)
            linarith
          · have hanti := E1_antitone_right (L := a) (r := r1' + 1) (u := u) (v := a + c - u)
              (by omega) (by omega) (by omega)
            linarith
        · rw [E0_eq_zero_of_gt (by omega), sub_zero]; exact E1_nonneg a (r1' + 1) u
      · rw [if_neg hcu, sub_zero]; exact E1_nonneg a (r1' + 1) u
    | succ r2' =>
      -- Both `r1, r2 ≥ 1`: `2 * F_EE = B(a, r1) * A(c, r2) + A(a, r1) * B(c, r2)`.
      have h1 := (isAntiSym_conv_symUni (isAntiSym_B a (r1' + 1)) (isSymUni_A (L := c) (r := r2' + 1) (by omega))).2.2 u hu
      have h2 := (isAntiSym_conv_symUni (isAntiSym_B c (r2' + 1)) (isSymUni_A (L := a) (r := r1' + 1) (by omega))).2.2 u (by omega)
      have h2' : ∑ w2 ∈ range (c + 1), (if w2 ≤ u then B c (r2' + 1) w2 * A a (r1' + 1) (u - w2) else 0) =
          ∑ w1 ∈ range (a + 1), (if w1 ≤ u then A a (r1' + 1) w1 * B c (r2' + 1) (u - w1) else 0) := by
        have hL : ∑ w2 ∈ range (c + 1), (if w2 ≤ u then B c (r2' + 1) w2 * A a (r1' + 1) (u - w2) else 0) =
            ∑ w2 ∈ range (u + 1), B c (r2' + 1) w2 * A a (r1' + 1) (u - w2) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter, Finset.mem_range] at hw; exact Finset.mem_range.mpr (by omega)
          · intro w hw; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw
            have hgt : c < w := by omega
            rw [(isAntiSym_B c (r2' + 1)).1 w hgt, zero_mul]
          · intro _ _; rfl
        have hR : ∑ w1 ∈ range (a + 1), (if w1 ≤ u then A a (r1' + 1) w1 * B c (r2' + 1) (u - w1) else 0) =
            ∑ w1 ∈ range (u + 1), A a (r1' + 1) w1 * B c (r2' + 1) (u - w1) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter, Finset.mem_range] at hw; exact Finset.mem_range.mpr (by omega)
          · intro w hw; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw
            have hgt : a < w := by omega
            rw [(isSymUni_A (L := a) (r := r1' + 1) (by omega)).1 w hgt, zero_mul]
          · intro _ _; rfl
        rw [hL, hR]
        refine Finset.sum_nbij (fun w2 => u - w2) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
        · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
          exact ⟨u - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro x hx; rw [Finset.mem_range] at hx
          have : u - (u - x) = x := by omega
          rw [this]; ring
      dsimp only at h1 h2
      rw [h2'] at h2
      have hsum : 2 * F_EE a c (r1' + 1) (r2' + 1) u =
          (∑ w1 ∈ range (a + 1), if w1 ≤ u then B a (r1' + 1) w1 * A c (r2' + 1) (u - w1) else 0) +
          (∑ w1 ∈ range (a + 1), if w1 ≤ u then A a (r1' + 1) w1 * B c (r2' + 1) (u - w1) else 0) := by
        unfold F_EE
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w1 _
        split_ifs
        · unfold A B; ring
        · ring
      linarith

private def F_BO (a c r1 r2 u : ℕ) : ℤ :=
  ∑ w1 ∈ range (a + 1), if w1 ≤ u then B a r1 w1 * O c r2 (u - w1) else 0

private def F_OB (a c r1 r2 u : ℕ) : ℤ :=
  ∑ w1 ∈ range (a + 1), if w1 ≤ u then O a r1 w1 * B c r2 (u - w1) else 0

private lemma isAntiSym_F_BO (a c r1 r2 : ℕ) : IsAntiSym (a + c) (F_BO a c r1 r2) :=
  isAntiSym_conv_symUni (isAntiSym_B a r1) (isSymUni_O c r2)

private lemma isAntiSym_F_OB (a c r1 r2 : ℕ) : IsAntiSym (a + c) (F_OB a c r1 r2) := by
  have h := isAntiSym_conv_symUni (isAntiSym_B c r2) (isSymUni_O a r1)
  have heq : F_OB a c r1 r2 =
      fun u => ∑ w2 ∈ range (c + 1), if w2 ≤ u then B c r2 w2 * O a r1 (u - w2) else 0 := by
    ext u
    unfold F_OB
    have hL : ∑ w1 ∈ range (a + 1), (if w1 ≤ u then O a r1 w1 * B c r2 (u - w1) else 0) =
        ∑ w1 ∈ range (u + 1), O a r1 w1 * B c r2 (u - w1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter, Finset.mem_range] at hw; exact Finset.mem_range.mpr (by omega)
      · intro w hw; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw
        rw [O_eq_zero_of_gt (by omega), zero_mul]
      · intro _ _; rfl
    have hR : ∑ w2 ∈ range (c + 1), (if w2 ≤ u then B c r2 w2 * O a r1 (u - w2) else 0) =
        ∑ w2 ∈ range (u + 1), B c r2 w2 * O a r1 (u - w2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter, Finset.mem_range] at hw; exact Finset.mem_range.mpr (by omega)
      · intro w hw; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hw
        rw [(isAntiSym_B c r2).1 w (by omega), zero_mul]
      · intro _ _; rfl
    rw [hL, hR]
    refine Finset.sum_nbij (fun w1 => u - w1) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
    · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
      exact ⟨u - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro x hx; rw [Finset.mem_range] at hx
      have : u - (u - x) = x := by omega
      rw [this]; ring
  rw [heq, Nat.add_comm a c]
  exact h

/-! ### Part 2: Connecting `Fin L → Fin 2` word counts to `E1`, `E0`, `O` -/

/-- Hamming weight = number of zeros = `hammingDist x (fun _ => 1)`. -/
private def wt {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = 0)).card

private lemma wt_eq_hammingDist_one {n : ℕ} (x : Fin n → Fin 2) :
    wt x = hammingDist x (fun _ => 1) := by
  unfold wt hammingDist
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize x i = b; fin_cases b <;> decide

private lemma wt_le {n : ℕ} (x : Fin n → Fin 2) : wt x ≤ n := by
  calc wt x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private def flipWord {L : ℕ} : (Fin L → Fin 2) ≃ (Fin L → Fin 2) where
  toFun x i := x i + 1
  invFun x i := x i + 1
  left_inv x := by ext i; dsimp only; generalize x i = p; fin_cases p <;> decide
  right_inv x := by ext i; dsimp only; generalize x i = p; fin_cases p <;> decide

@[simp]
private lemma flipWord_apply {L : ℕ} (x : Fin L → Fin 2) : flipWord x = fun i => x i + 1 := rfl

private def revWord {L : ℕ} : (Fin L → Fin 2) ≃ (Fin L → Fin 2) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; dsimp only; rw [Fin.rev_rev]
  right_inv x := by funext i; dsimp only; rw [Fin.rev_rev]

@[simp]
private lemma revWord_apply {L : ℕ} (x : Fin L → Fin 2) : revWord x = fun i => x i.rev := rfl

private lemma jumps_complement {n : ℕ} (x : Fin n → Fin 2) :
    jumps (fun i => x i + 1) = jumps x := by
  unfold jumps
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply exists_congr; intro j; apply and_congr_right; intro _
  generalize x i = a; generalize x j = b; fin_cases a <;> fin_cases b <;> decide

private lemma wt_complement {n : ℕ} (x : Fin n → Fin 2) :
    wt (fun i => x i + 1) = n - wt x := by
  have hpart : wt (fun i => x i + 1) + wt x = n := by
    unfold wt
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter (fun i : Fin n => x i + 1 = 0)) ∪
          (Finset.univ.filter (fun i : Fin n => x i = 0)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize x i = a; fin_cases a <;> decide
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro i h1 h2
      have ha : x i + 1 = 0 := (Finset.mem_filter.mp h1).2
      have hb : x i = 0 := (Finset.mem_filter.mp h2).2
      rw [hb] at ha; exact absurd ha (by decide)
  omega

private lemma jumps_rev {n : ℕ} (x : Fin n → Fin 2) :
    jumps (fun i => x i.rev) = jumps x := by
  cases n with
  | zero => simp [jumps]
  | succ m =>
    rw [OMA.R_mo_491521_R2.adjacent_sum, OMA.R_mo_491521_R2.adjacent_sum]
    refine Finset.sum_nbij (fun i : Fin m => i.rev) (fun _ _ => Finset.mem_univ _)
      (fun a b _ _ h => Fin.rev_injective h)
      (fun y _ => ⟨y.rev, Finset.mem_univ _, Fin.rev_rev y⟩) ?_
    intro i _
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.rev]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.rev]
    rw [h1, h2]
    by_cases h : x i.rev.succ = x i.rev.castSucc
    · simp [h]
    · have h' : x i.rev.castSucc ≠ x i.rev.succ := Ne.symm h
      simp [h, h']

private lemma wt_rev {n : ℕ} (x : Fin n → Fin 2) : wt (fun i => x i.rev) = wt x := by
  unfold wt
  refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h; exact Fin.rev_injective h
  · intro j hj
    exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.rev_rev] using (Finset.mem_filter.mp hj).2⟩,
      Fin.rev_rev j⟩

private lemma jumps_snoc {L : ℕ} (hL : 1 ≤ L) (x : Fin L → Fin 2) (b : Fin 2) :
    jumps (Fin.snoc x b) = jumps x + if x ⟨L - 1, by omega⟩ ≠ b then 1 else 0 := by
  cases L with
  | zero => omega
  | succ m =>
    rw [OMA.R_mo_491521_R2.adjacent_sum, OMA.R_mo_491521_R2.adjacent_sum, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have h1 : (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc := by ext; rfl
      rw [Fin.snoc_castSucc, h1, Fin.snoc_castSucc]
    · have h2 : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
      have hlast : (Fin.last m : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := by ext; simp
      rw [Fin.snoc_castSucc, h2, Fin.snoc_last, hlast]

private lemma wt_snoc {L : ℕ} (x : Fin L → Fin 2) (b : Fin 2) :
    wt (Fin.snoc x b) = wt x + if b = 0 then 1 else 0 := by
  unfold wt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- Exact parity of `jumps x` equals `[x 0 ≠ x (L - 1)]`. -/
private lemma jumps_mod_two {L : ℕ} (hL : 1 ≤ L) (x : Fin L → Fin 2) :
    jumps x % 2 = if x ⟨0, by omega⟩ ≠ x ⟨L - 1, by omega⟩ then 1 else 0 := by
  cases L with
  | zero => omega
  | succ m =>
    induction m with
  | zero =>
    have hj : jumps x = 0 := by
      rw [OMA.R_mo_491521_R2.adjacent_sum]; simp
    simp [hj]
  | succ m ih =>
    let x0 : Fin (m + 1) → Fin 2 := Fin.init x
    have hx : x = Fin.snoc x0 (x (Fin.last (m + 1))) := (Fin.snoc_init_self x).symm
    rw [hx, jumps_snoc (by omega)]
    have hih := ih (by omega) x0
    have h0 : Fin.snoc (α := fun _ => Fin 2) x0 (x (Fin.last (m + 1))) ⟨0, by omega⟩ = x0 ⟨0, by omega⟩ := by
      have : (⟨0, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨0, by omega⟩ := rfl
      rw [this, Fin.snoc_castSucc]
    have hlast : Fin.snoc (α := fun _ => Fin 2) x0 (x (Fin.last (m + 1))) ⟨m + 1 + 1 - 1, by omega⟩ = x (Fin.last (m + 1)) := by
      have : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
      rw [this, Fin.snoc_last]
    rw [h0, hlast]
    generalize x0 ⟨0, by omega⟩ = a at hih ⊢
    generalize x0 ⟨m + 1 - 1, by omega⟩ = b at hih ⊢
    generalize x (Fin.last (m + 1)) = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hih ⊢ <;> omega

/-- Word count with given endpoints `(s, e)`, weight `w`, and `j` jumps. -/
private def cntEnd (L j w : ℕ) (hL : 1 ≤ L) (s e : Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin L → Fin 2 =>
    wt x = w ∧ jumps x = j ∧ x ⟨0, by omega⟩ = s ∧ x ⟨L - 1, by omega⟩ = e)).card

private lemma cntEnd_eq_zero_of_bad_parity {L j w : ℕ} (hL : 1 ≤ L) (s e : Fin 2)
    (hbad : j % 2 ≠ if s ≠ e then 1 else 0) : cntEnd L j w hL s e = 0 := by
  unfold cntEnd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hp := jumps_mod_two hL x
  rw [hx.2.1, hx.2.2.1, hx.2.2.2] at hp
  exact hbad hp

/-- Induction on `L ≥ 1`: `cntEnd L (2*r) w hL 1 1 = E1 L r w` and
`cntEnd L (2*r + 1) w hL 1 0 = O L r w`. -/
private lemma cntEnd_formulas : ∀ (L : ℕ) (hL : 1 ≤ L) (r w : ℕ),
    ((cntEnd L (2 * r) w hL 1 1 : ℕ) : ℤ) = E1 L r w ∧
    ((cntEnd L (2 * r + 1) w hL 1 0 : ℕ) : ℤ) = O L r w := by
  intro L hL
  cases L with
  | zero => omega
  | succ m =>
    induction m with
  | zero =>
    intro r w
    constructor
    · unfold cntEnd E1
      by_cases hr : r = 0
      · subst hr
        by_cases hw : w = 0
        · subst hw
          have hset : (Finset.univ.filter (fun x : Fin 1 → Fin 2 =>
              wt x = 0 ∧ jumps x = 0 ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨0, by omega⟩ = 1)) = {fun _ => 1} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, _, h1, _⟩; funext i; fin_cases i; exact h1
            · rintro rfl; refine ⟨?_, ?_, rfl, rfl⟩
              · decide
              · decide
          rw [hset, Finset.card_singleton]; simp
        · have hset : (Finset.univ.filter (fun x : Fin 1 → Fin 2 =>
              wt x = w ∧ jumps x = 0 ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨0, by omega⟩ = 1)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x _ hx
            have hwt : wt x = 0 := by
              unfold wt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; fin_cases i; rw [hx.2.2.1]; decide
            exact hw (hx.1.symm.trans hwt)
          rw [hset, Finset.card_empty]; simp [hw]
      · have : (Finset.univ.filter (fun x : Fin 1 → Fin 2 =>
            wt x = w ∧ jumps x = 2 * r ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨0, by omega⟩ = 1)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hx
          have hj : jumps x = 0 := by rw [OMA.R_mo_491521_R2.adjacent_sum]; simp
          omega
        rw [this, Finset.card_empty, Nat.cast_zero, if_neg hr, if_neg (by omega)]
    · unfold cntEnd O
      have : (Finset.univ.filter (fun x : Fin 1 → Fin 2 =>
          wt x = w ∧ jumps x = 2 * r + 1 ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨0, by omega⟩ = 0)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx; rw [hx.2.2.1] at hx; exact absurd hx.2.2.2 (by decide)
      rw [this, Finset.card_empty, Nat.cast_zero, if_neg (by omega)]
  | succ m ih =>
    intro r w
    -- Splitting `x : Fin (m + 2) → Fin 2` as `Fin.snoc x0 b`:
    have hsplit_e1 : cntEnd (m + 2) (2 * r) w (by omega) 1 1 =
        cntEnd (m + 1) (2 * r) w (by omega) 1 1 +
        (if r = 0 then 0 else cntEnd (m + 1) (2 * (r - 1) + 1) w (by omega) 1 0) := by
      unfold cntEnd
      have hcard : (Finset.univ.filter (fun x : Fin (m + 2) → Fin 2 =>
          wt x = w ∧ jumps x = 2 * r ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨m + 2 - 1, by omega⟩ = 1)).card =
          (Finset.univ.filter (fun x0 : Fin (m + 1) → Fin 2 =>
            wt x0 = w ∧ jumps x0 + (if x0 ⟨m, by omega⟩ ≠ 1 then 1 else 0) = 2 * r ∧
            x0 ⟨0, by omega⟩ = 1)).card := by
        refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · have hsn := Fin.snoc_init_self x
            have hlast : x (Fin.last (m + 1)) = 1 := hx.2.2.2.2
            have hw' := wt_snoc (Fin.init x) (x (Fin.last (m + 1)))
            rw [hsn, hlast] at hw'
            simp only [Fin.reduceEq, if_false, add_zero] at hw'; omega
          · have hsn := Fin.snoc_init_self x
            have hlast : x (Fin.last (m + 1)) = 1 := hx.2.2.2.2
            have hj' := jumps_snoc (by omega) (Fin.init x) (x (Fin.last (m + 1)))
            rw [hsn, hlast] at hj'
            simpa [hx.2.2.1] using hj'.symm
          · simpa [Fin.init] using hx.2.2.2.1
        · intro x hx y hy hxy
          have hx1 : x (Fin.last (m + 1)) = 1 := (Finset.mem_filter.mp hx).2.2.2.2
          have hy1 : y (Fin.last (m + 1)) = 1 := (Finset.mem_filter.mp hy).2.2.2.2
          rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hxy, hx1, hy1]
        · intro x0 hx0
          rw [Finset.mem_filter] at hx0
          refine ⟨Fin.snoc x0 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            Fin.init_snoc (α := fun _ => Fin 2) 1 x0⟩
          · rw [wt_snoc]; simp [hx0.2.1]
          · rw [jumps_snoc (by omega)]; exact hx0.2.2.1
          · have : (⟨0, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨0, by omega⟩ := rfl
            rw [this, Fin.snoc_castSucc]; exact hx0.2.2.2
          · have : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
            rw [this, Fin.snoc_last]
      rw [hcard]
      by_cases hr0 : r = 0
      · subst hr0; simp only [if_true, add_zero]
        congr 1; ext x0; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := rfl
        constructor
        · rintro ⟨hw, hj, h0⟩
          have hm1 : x0 ⟨m, by omega⟩ = 1 := by
            by_contra hne; simp [hne] at hj
          refine ⟨hw, ?_, h0, hm1⟩; simp [hm1] at hj; exact hj
        · rintro ⟨hw, hj, h0, hm1⟩; exact ⟨hw, by rw [hfin, hm1]; simp [hj], h0⟩
      · rw [if_neg hr0]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x0; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := rfl
          constructor
          · rintro ⟨hw, hj, h0⟩
            by_cases hm1 : x0 ⟨m, by omega⟩ = 1
            · left; refine ⟨hw, ?_, h0, hm1⟩; simp [hm1] at hj; exact hj
            · right
              have hm0 : x0 ⟨m, by omega⟩ = 0 := by
                generalize x0 ⟨m, by omega⟩ = b at hm1 ⊢; fin_cases b <;> simp_all
              refine ⟨hw, ?_, h0, hm0⟩; simp [hm1] at hj; omega
          · rintro (⟨hw, hj, h0, hm1⟩ | ⟨hw, hj, h0, hm0⟩)
            · exact ⟨hw, by simp [hfin, hm1, hj], h0⟩
            · have hne : x0 ⟨m, by omega⟩ ≠ 1 := by rw [hfin, hm0]; decide
              exact ⟨hw, by simp [hne, hj]; omega, h0⟩
        · rw [Finset.disjoint_left]; intro x0 h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2.2.2
          have e2 := (Finset.mem_filter.mp h2).2.2.2.2
          rw [e1] at e2; exact absurd e2 (by decide)
    have hsplit_o : cntEnd (m + 2) (2 * r + 1) w (by omega) 1 0 =
        if w = 0 then 0 else
          cntEnd (m + 1) (2 * r + 1) (w - 1) (by omega) 1 0 +
          cntEnd (m + 1) (2 * r) (w - 1) (by omega) 1 1 := by
      unfold cntEnd
      by_cases hw0 : w = 0
      · subst hw0; rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        have hpos : 0 < wt x := Finset.card_pos.mpr
          ⟨⟨m + 2 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2.2⟩⟩
        omega
      · rw [if_neg hw0]
        have hcard : (Finset.univ.filter (fun x : Fin (m + 2) → Fin 2 =>
            wt x = w ∧ jumps x = 2 * r + 1 ∧ x ⟨0, by omega⟩ = 1 ∧ x ⟨m + 2 - 1, by omega⟩ = 0)).card =
            (Finset.univ.filter (fun x0 : Fin (m + 1) → Fin 2 =>
              wt x0 = w - 1 ∧ jumps x0 + (if x0 ⟨m, by omega⟩ ≠ 0 then 1 else 0) = 2 * r + 1 ∧
              x0 ⟨0, by omega⟩ = 1)).card := by
          refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · have hsn := Fin.snoc_init_self x
              have hlast : x (Fin.last (m + 1)) = 0 := hx.2.2.2.2
              have hw' := wt_snoc (Fin.init x) (x (Fin.last (m + 1)))
              rw [hsn, hlast] at hw'
              simp at hw'; omega
            · have hsn := Fin.snoc_init_self x
              have hlast : x (Fin.last (m + 1)) = 0 := hx.2.2.2.2
              have hj' := jumps_snoc (by omega) (Fin.init x) (x (Fin.last (m + 1)))
              rw [hsn, hlast] at hj'
              simpa [hx.2.2.1] using hj'.symm
            · simpa [Fin.init] using hx.2.2.2.1
          · intro x hx y hy hxy
            have hx0 : x (Fin.last (m + 1)) = 0 := (Finset.mem_filter.mp hx).2.2.2.2
            have hy0 : y (Fin.last (m + 1)) = 0 := (Finset.mem_filter.mp hy).2.2.2.2
            rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hxy, hx0, hy0]
          · intro x0 hx0
            rw [Finset.mem_filter] at hx0
            refine ⟨Fin.snoc x0 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
              Fin.init_snoc (α := fun _ => Fin 2) 0 x0⟩
            · rw [wt_snoc]; simp; omega
            · rw [jumps_snoc (by omega)]; exact hx0.2.2.1
            · have : (⟨0, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨0, by omega⟩ := rfl
              rw [this, Fin.snoc_castSucc]; exact hx0.2.2.2
            · have : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
              rw [this, Fin.snoc_last]
        rw [hcard, ← Finset.card_union_of_disjoint]
        · congr 1; ext x0; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := rfl
          constructor
          · rintro ⟨hw, hj, h0⟩
            by_cases hm0 : x0 ⟨m, by omega⟩ = 0
            · left; refine ⟨hw, ?_, h0, hm0⟩; simp [hm0] at hj; exact hj
            · right
              have hm1 : x0 ⟨m, by omega⟩ = 1 := by
                generalize x0 ⟨m, by omega⟩ = b at hm0 ⊢; fin_cases b <;> simp_all
              refine ⟨hw, ?_, h0, hm1⟩; simp [hm0] at hj; omega
          · rintro (⟨hw, hj, h0, hm0⟩ | ⟨hw, hj, h0, hm1⟩)
            · exact ⟨hw, by simp [hfin, hm0, hj], h0⟩
            · have hne : x0 ⟨m, by omega⟩ ≠ 0 := by rw [hfin, hm1]; decide
              exact ⟨hw, by simp [hne, hj], h0⟩
        · rw [Finset.disjoint_left]; intro x0 h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2.2.2
          have e2 := (Finset.mem_filter.mp h2).2.2.2.2
          rw [e1] at e2; exact absurd e2 (by decide)
    constructor
    · rw [hsplit_e1]
      cases r with
      | zero =>
        simp only [if_true, add_zero]
        have := (ih (by omega) 0 w).1
        rw [this]; unfold E1; simp
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
        rw [Nat.cast_add, (ih (by omega) (r' + 1) w).1, (ih (by omega) r' w).2]
        unfold E1 O
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
        by_cases hw : r' + 1 ≤ w
        · by_cases hL1 : r' + 2 ≤ m + 1 - w
          · have hL2 : r' + 2 ≤ m + 2 - w := by omega
            have hL0 : r' + 1 ≤ m + 1 - w := by omega
            rw [if_pos ⟨hw, hL1⟩, if_pos ⟨hw, hL0⟩, if_pos ⟨hw, hL2⟩]
            norm_cast
            have hsub : m + 2 - w - 1 = (m + 1 - w - 1) + 1 := by omega
            rw [hsub, Nat.choose_succ_succ]
            ring
          · by_cases hL0 : r' + 1 ≤ m + 1 - w
            · have hEq : m + 1 - w = r' + 1 := by omega
              have hL2 : r' + 2 ≤ m + 2 - w := by omega
              rw [if_neg (by omega), if_pos ⟨hw, hL0⟩, if_pos ⟨hw, hL2⟩, zero_add]
              have h1 : m + 1 - w - 1 = r' := by omega
              have h2 : m + 2 - w - 1 = r' + 1 := by omega
              rw [h1, h2, Nat.choose_self, Nat.choose_self]
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
    · rw [hsplit_o]
      cases w with
      | zero =>
        simp only [if_true, Nat.cast_zero]; unfold O; rw [if_neg (by omega)]
      | succ w' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
        rw [Nat.cast_add, (ih (by omega) r w').2, (ih (by omega) r w').1]
        unfold O E1
        cases r with
        | zero =>
          simp only [if_true, Nat.zero_add]
          by_cases hw0 : w' = 0
          · subst hw0
            rw [if_neg (by omega), if_pos ⟨by omega, rfl⟩, if_pos ⟨by omega, by omega⟩, zero_add]
            simp
          · have hE1 : (if 1 ≤ m + 1 ∧ w' = 0 then (1 : ℤ) else 0) = 0 := if_neg (by omega)
            rw [hE1, add_zero]
            by_cases hL : 1 ≤ m + 1 - w'
            · rw [if_pos ⟨by omega, hL⟩, if_pos ⟨by omega, by omega⟩]; simp
            · rw [if_neg (by omega), if_neg (by omega)]
        | succ r' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
          by_cases hL : r' + 2 ≤ m + 1 - w'
          · have hL2 : r' + 2 ≤ m + 2 - (w' + 1) := by omega
            by_cases hw1 : r' + 2 ≤ w'
            · rw [if_pos ⟨hw1, hL⟩, if_pos ⟨by omega, hL⟩, if_pos ⟨by omega, hL2⟩]
              norm_cast
              have hsub : w' = (w' - 1) + 1 := by omega
              have hsub2 : m + 2 - (w' + 1) - 1 = m + 1 - w' - 1 := by omega
              rw [hsub2, hsub, Nat.choose_succ_succ]
              have : (w' - 1) + 1 - 1 = w' - 1 := by omega
              rw [this]; ring
            · by_cases hw0 : r' + 1 ≤ w'
              · have hEq : w' = r' + 1 := by omega
                rw [if_neg (by omega), if_pos ⟨hw0, hL⟩, if_pos ⟨by omega, hL2⟩, zero_add]
                have hsub2 : m + 2 - (w' + 1) - 1 = m + 1 - w' - 1 := by omega
                have h1 : w' - 1 = r' := by omega
                rw [hsub2, h1, hEq, Nat.choose_self, Nat.choose_self]
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

private lemma cntEnd_00 {L r w : ℕ} (hL : 1 ≤ L) :
    ((cntEnd L (2 * r) w hL 0 0 : ℕ) : ℤ) = E0 L r w := by
  by_cases hLw : w ≤ L
  · have hbij : cntEnd L (2 * r) w hL 0 0 = cntEnd L (2 * r) (L - w) hL 1 1 := by
      unfold cntEnd
      refine Finset.card_bij (fun x _ => fun i => x i + 1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · rw [wt_complement, hx.2.1]
        · rw [jumps_complement, hx.2.2.1]
        · dsimp only; rw [hx.2.2.2.1]; decide
        · dsimp only; rw [hx.2.2.2.2]; decide
      · intro x _ y _ hxy
        exact flipWord.injective hxy
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨fun i => y i + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, flipWord.right_inv y⟩
        · rw [wt_complement, hy.2.1]; omega
        · rw [jumps_complement, hy.2.2.1]
        · dsimp only; rw [hy.2.2.2.1]; decide
        · dsimp only; rw [hy.2.2.2.2]; decide
    rw [hbij, (cntEnd_formulas L hL r (L - w)).1]
    unfold E0; rw [if_pos hLw]
  · have hzero : cntEnd L (2 * r) w hL 0 0 = 0 := by
      unfold cntEnd; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx; have := wt_le x; omega
    rw [hzero, Nat.cast_zero, E0_eq_zero_of_gt (by omega)]

private lemma cntEnd_01 {L r w : ℕ} (hL : 1 ≤ L) :
    ((cntEnd L (2 * r + 1) w hL 0 1 : ℕ) : ℤ) = O L r w := by
  have hbij : cntEnd L (2 * r + 1) w hL 0 1 = cntEnd L (2 * r + 1) w hL 1 0 := by
    unfold cntEnd
    refine Finset.card_bij (fun x _ => fun i => x i.rev) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hr0 : (⟨0, by omega⟩ : Fin L).rev = ⟨L - 1, by omega⟩ := by ext; simp [Fin.rev]
      have hr1 : (⟨L - 1, by omega⟩ : Fin L).rev = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
      exact ⟨Finset.mem_univ _, by rw [wt_rev, hx.2.1], by rw [jumps_rev, hx.2.2.1],
        by dsimp only; rw [hr0, hx.2.2.2.2], by dsimp only; rw [hr1, hx.2.2.2.1]⟩
    · intro x _ y _ hxy
      funext i
      have hi := congrFun hxy i.rev
      rw [Fin.rev_rev] at hi
      exact hi
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hr0 : (⟨0, by omega⟩ : Fin L).rev = ⟨L - 1, by omega⟩ := by ext; simp [Fin.rev]
      have hr1 : (⟨L - 1, by omega⟩ : Fin L).rev = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
      refine ⟨fun i => y i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [wt_rev, hy.2.1], by rw [jumps_rev, hy.2.2.1],
        by dsimp only; rw [hr0, hy.2.2.2.2], by dsimp only; rw [hr1, hy.2.2.2.1]⟩, ?_⟩
      ext i; simp [Fin.rev_rev]
  rw [hbij, (cntEnd_formulas L hL r w).2]

/-! ### Part 3: Block concatenation, cyclic rotation, and the 5-line `G' = G` bijection -/

private def appendWord {a b : ℕ} (u : Fin a → Fin 2) (v : Fin b → Fin 2) : Fin (a + b) → Fin 2 :=
  Fin.append u v

private def appendEquiv (a b : ℕ) : ((Fin a → Fin 2) × (Fin b → Fin 2)) ≃ (Fin (a + b) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma wt_append {a b : ℕ} (u : Fin a → Fin 2) (v : Fin b → Fin 2) :
    wt (Fin.append u v) = wt u + wt v := by
  unfold wt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp [Fin.append_left]
  · apply Finset.sum_congr rfl; intro j _; simp [Fin.append_right]

private lemma hammingDist_append {a b : ℕ} (u y1 : Fin a → Fin 2) (v y2 : Fin b → Fin 2) :
    hammingDist (Fin.append u v) (Fin.append y1 y2) = hammingDist u y1 + hammingDist v y2 := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp [Fin.append_left]
  · apply Finset.sum_congr rfl; intro j _; simp [Fin.append_right]

private lemma jumps_append {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin a → Fin 2) (v : Fin b → Fin 2) :
    jumps (Fin.append u v) = jumps u + jumps v +
      if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0 := by
  cases b with
  | zero => omega
  | succ b' =>
    induction b' with
  | zero =>
    have hEq : Fin.append u v = Fin.snoc u (v ⟨0, by omega⟩) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        have h1 : Fin.castAdd 1 j = j.castSucc := rfl
        rw [h1, Fin.snoc_castSucc]
      · fin_cases j
        have h1 : Fin.natAdd a (⟨0, by omega⟩ : Fin 1) = Fin.last a := by ext; simp
        rw [Fin.append_right, h1, Fin.snoc_last]
    have hjv : jumps v = 0 := by rw [OMA.R_mo_491521_R2.adjacent_sum]; simp
    rw [hEq, jumps_snoc ha, hjv, add_zero]
  | succ b' ih =>
    let v0 : Fin (b' + 1) → Fin 2 := Fin.init v
    have hv : v = Fin.snoc v0 (v (Fin.last (b' + 1))) := (Fin.snoc_init_self v).symm
    have hEq : Fin.append u v = Fin.snoc (Fin.append u v0) (v (Fin.last (b' + 1))) := by
      funext i
      by_cases hi : i.val < a + (b' + 1)
      · have hcast : i = Fin.castSucc ⟨i.val, hi⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
        by_cases hia : i.val < a
        · have h1 : (Fin.castSucc ⟨i.val, hi⟩ : Fin (a + (b' + 1 + 1))) = Fin.castAdd (b' + 1 + 1) ⟨i.val, hia⟩ := by
            ext; rfl
          have h2 : (⟨i.val, hi⟩ : Fin (a + (b' + 1))) = Fin.castAdd (b' + 1) ⟨i.val, hia⟩ := by ext; rfl
          rw [h1, h2, Fin.append_left, Fin.append_left]
        · have h1 : (Fin.castSucc ⟨i.val, hi⟩ : Fin (a + (b' + 1 + 1))) =
              Fin.natAdd a (⟨i.val - a, by omega⟩ : Fin (b' + 1 + 1)) := by ext; simp; omega
          have h2 : (⟨i.val, hi⟩ : Fin (a + (b' + 1))) =
              Fin.natAdd a (⟨i.val - a, by omega⟩ : Fin (b' + 1)) := by ext; simp; omega
          rw [h1, h2, Fin.append_right, Fin.append_right]
          simp [v0, Fin.init]
      · have hlast : i = Fin.last (a + (b' + 1)) := by ext; simp; omega
        have h1 : Fin.last (a + (b' + 1)) = Fin.natAdd a (Fin.last (b' + 1)) := by ext; simp
        rw [hlast]
        exact Eq.trans (by rw [h1, Fin.append_right]) (Fin.snoc_last (α := fun _ => Fin 2) _ _).symm
    rw [hEq, jumps_snoc (show 1 ≤ a + (b' + 1) by omega), ih (by omega) v0]
    have hlast_app : Fin.append u v0 ⟨a + (b' + 1) - 1, by omega⟩ = v0 ⟨b' + 1 - 1, by omega⟩ := by
      have : (⟨a + (b' + 1) - 1, by omega⟩ : Fin (a + (b' + 1))) = Fin.natAdd a ⟨b' + 1 - 1, by omega⟩ := by
        ext; simp
      rw [this, Fin.append_right]
    have hv0_0 : v0 ⟨0, by omega⟩ = v ⟨0, by omega⟩ := rfl
    have hjv : jumps v = jumps v0 + if v0 ⟨b' + 1 - 1, by omega⟩ ≠ v (Fin.last (b' + 1)) then 1 else 0 := by
      conv_lhs => rw [hv]
      exact jumps_snoc (by omega) v0 _
    rw [hlast_app, hv0_0, hjv]
    omega

/-- Circular jumps on `Fin n → Fin 2` (`n ≥ 1`). -/
private def cjumps {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 2) : ℕ :=
  jumps x + if x ⟨0, by omega⟩ ≠ x ⟨n - 1, by omega⟩ then 1 else 0

private lemma cjumps_even {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 2) : cjumps hn x % 2 = 0 := by
  unfold cjumps
  have hp := jumps_mod_two hn x
  split_ifs at hp ⊢ <;> omega

private lemma jumps_le_iff_cjumps_le_of_even {n k : ℕ} (hn : 1 ≤ n) (hk : k % 2 = 0)
    (x : Fin n → Fin 2) : jumps x ≤ k ↔ cjumps hn x ≤ k := by
  have hev := cjumps_even hn x
  unfold cjumps at hev ⊢
  split_ifs at hev ⊢ <;> omega

private lemma cjumps_eq_card {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 2) :
    cjumps hn x = (Finset.univ.filter (fun i : Fin n =>
      x i ≠ x ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)).card := by
  cases n with
  | zero => omega
  | succ m =>
    unfold cjumps
    rw [OMA.R_mo_491521_R2.adjacent_sum, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hmod : (i.castSucc.val + 1) % (m + 1) = i.succ.val := Nat.mod_eq_of_lt i.succ.isLt
      have hfin : (⟨(i.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = i.succ :=
        Fin.ext hmod
      rw [hfin]
    · have hmod : ((Fin.last m).val + 1) % (m + 1) = 0 := by simp
      have hfin0 : (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext hmod
      have hfinm : Fin.last m = (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) := by ext; simp
      rw [hfin0, hfinm]
      by_cases h : x ⟨0, by omega⟩ = x ⟨m + 1 - 1, by omega⟩
      · rw [h]
      · rw [if_pos h, if_pos (Ne.symm h)]

private lemma rot_sum_eq {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : s + (n - s % n) = (s / n + 1) * n := by
  have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
  have hlt : s % n < n := Nat.mod_lt s (by omega)
  zify [show s % n ≤ n by omega]
  have hdiv' : (n : ℤ) * (s / n : ℕ) + (s % n : ℕ) = (s : ℤ) := by exact_mod_cast hdiv
  linarith

private lemma rot_add_cancel {n : ℕ} (hn : 1 ≤ n) (s a : ℕ) (ha : a < n) :
    ((a + s) % n + (n - s % n)) % n = a := by
  rw [Nat.mod_add_mod, show a + s + (n - s % n) = a + (s + (n - s % n)) by omega,
    rot_sum_eq hn s, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private lemma rot_add_cancel' {n : ℕ} (hn : 1 ≤ n) (s a : ℕ) (ha : a < n) :
    ((a + (n - s % n)) % n + s) % n = a := by
  rw [Nat.mod_add_mod, show a + (n - s % n) + s = a + (s + (n - s % n)) by omega,
    rot_sum_eq hn s, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- Cyclic rotation of `x : Fin n → Fin 2` by `s` positions. -/
private def rot {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => x ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩

private def rotEquiv {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := rot hn s
  invFun := rot hn (n - s % n)
  left_inv x := by
    funext i; unfold rot; congr 1; ext; exact rot_add_cancel' hn s i.val i.isLt
  right_inv x := by
    funext i; unfold rot; congr 1; ext; exact rot_add_cancel hn s i.val i.isLt

private lemma cjumps_rot {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (x : Fin n → Fin 2) :
    cjumps hn (rot hn s x) = cjumps hn x := by
  rw [cjumps_eq_card hn, cjumps_eq_card hn]
  refine Finset.card_bij (fun i _ => ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hnext : ((i.val + s) % n + 1) % n = ((i.val + 1) % n + s) % n := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hfin : (⟨((i.val + s) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨((i.val + 1) % n + s) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hnext
    rw [hfin]; exact hi.2
  · intro i _ j _ hij
    have hsub : (i.val + s) % n = (j.val + s) % n := congrArg Fin.val hij
    have h1 := congrArg (fun t => (t + (n - s % n)) % n) hsub
    rw [rot_add_cancel hn s i.val i.isLt, rot_add_cancel hn s j.val j.isLt] at h1
    exact Fin.ext h1
  · intro j hj
    rw [Finset.mem_filter] at hj
    let i : Fin n := ⟨(j.val + (n - s % n)) % n, Nat.mod_lt _ (by omega)⟩
    have his : (i.val + s) % n = j.val := rot_add_cancel' hn s j.val j.isLt
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext his⟩
    unfold rot
    have h1 : (⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext his
    have h2 : (⟨((i.val + 1) % n + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp only
      rw [Nat.mod_add_mod, show i.val + 1 + s = i.val + s + 1 by omega, ← Nat.mod_add_mod, his]
    rw [h1, h2]; exact hj.2

private lemma hammingDist_rot {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (x y : Fin n → Fin 2) :
    hammingDist (rot hn s x) (rot hn s y) = hammingDist x y := by
  unfold hammingDist
  refine Finset.card_bij (fun i _ => ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    have hsub : (i.val + s) % n = (j.val + s) % n := congrArg Fin.val hij
    have h1 := congrArg (fun t => (t + (n - s % n)) % n) hsub
    rw [rot_add_cancel hn s i.val i.isLt, rot_add_cancel hn s j.val j.isLt] at h1
    exact Fin.ext h1
  · intro j hj
    let i : Fin n := ⟨(j.val + (n - s % n)) % n, Nat.mod_lt _ (by omega)⟩
    have his : (i.val + s) % n = j.val := rot_add_cancel' hn s j.val j.isLt
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext his⟩
    unfold rot
    have h1 : (⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext his
    rw [h1]; exact (Finset.mem_filter.mp hj).2

private lemma volume_rot_of_even {n k d : ℕ} (hn : 1 ≤ n) (hk : k % 2 = 0)
    (s : ℕ) (y : Fin n → Fin 2) :
    volume n k d (rot hn s y) = volume n k d y := by
  unfold volume
  refine Finset.card_bij (fun x _ => (rotEquiv hn s).symm x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [jumps_le_iff_cjumps_le_of_even hn hk]
      have h1 : rot hn s ((rotEquiv hn s).symm x) = x := (rotEquiv hn s).apply_symm_apply x
      rw [← cjumps_rot hn s, h1, ← jumps_le_iff_cjumps_le_of_even hn hk]
      exact hx.2.1
    · have h1 : rot hn s ((rotEquiv hn s).symm x) = x := (rotEquiv hn s).apply_symm_apply x
      rw [← hammingDist_rot hn s, h1]; exact hx.2.2
  · intro x _ z _ h; exact (rotEquiv hn s).symm.injective h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨rot hn s z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      (rotEquiv hn s).symm_apply_apply z⟩
    · rw [jumps_le_iff_cjumps_le_of_even hn hk, cjumps_rot hn s,
        ← jumps_le_iff_cjumps_le_of_even hn hk]; exact hz.2.1
    · rw [hammingDist_rot hn s]; exact hz.2.2

private lemma volume_complement (n k d : ℕ) (y : Fin n → Fin 2) :
    volume n k d (fun i => y i + 1) = volume n k d y := by
  unfold volume
  refine Finset.card_bij (fun x _ => fun i => x i + 1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, by rw [jumps_complement]; exact hx.2.1, ?_⟩
    have hd : hammingDist (fun i => x i + 1) y = hammingDist x (fun i => y i + 1) := by
      unfold hammingDist; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x i = a; generalize y i = b; fin_cases a <;> fin_cases b <;> decide
    rw [hd]; exact hx.2.2
  · intro x _ z _ h; exact flipWord.injective h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨fun i => z i + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [jumps_complement]; exact hz.2.1, ?_⟩, flipWord.right_inv z⟩
    · have hd : hammingDist (fun i => z i + 1) (fun i => y i + 1) = hammingDist z y := by
        unfold hammingDist; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize z i = a; generalize y i = b; fin_cases a <;> fin_cases b <;> decide
      rw [hd]; exact hz.2.2

private lemma volume_cast {n m k d : ℕ} (h : n = m) (y : Fin n → Fin 2) :
    volume m k d (fun i => y (Fin.cast h.symm i)) = volume n k d y := by
  subst h; rfl

private lemma jumps_cast {n m : ℕ} (h : n = m) (y : Fin n → Fin 2) :
    jumps (fun i => y (Fin.cast h.symm i)) = jumps y := by
  subst h; rfl

/-! ### Part 4: The 4 canonical center cases (`jumps = 0, 1, 2, 3`) -/

/-- Case `k = 0` for any center `y`. -/
private lemma case_k_zero {n d : ℕ} (hd : 2 * d < n) (y : Fin n → Fin 2) :
    volume n 0 d y ≤ volume n 0 d (fun _ => 1) := by
  have h1 : 1 ≤ volume n 0 d (fun _ => 1) := by
    unfold volume
    have hj0 : jumps (fun _ : Fin n => (1 : Fin 2)) = 0 := by
      unfold jumps; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp
    exact Finset.card_pos.mpr ⟨fun _ => 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by simp⟩⟩
  have hle : volume n 0 d y ≤ 1 := by
    unfold volume
    by_contra hgt
    have h2 : 1 < (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ 0 ∧ hammingDist x y ≤ d)).card := by omega
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_filter] at hx1 hx2
    have hconst : ∀ x : Fin n → Fin 2, jumps x = 0 → ∀ i j : Fin n, x i = x j := by
      intro x hj
      have hadj : ∀ i : ℕ, (hi : i + 1 < n) → x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩ := by
        intro i hi
        by_contra hne'
        have hpos : 0 < jumps x := Finset.card_pos.mpr
          ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i + 1, hi⟩, rfl, hne'⟩⟩⟩
        omega
      have h0 : ∀ i : ℕ, (hi : i < n) → x ⟨i, hi⟩ = x ⟨0, by omega⟩ := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ i ih => intro hi; rw [← hadj i hi, ih (by omega)]
      intro i j; rw [h0 i.val i.isLt, h0 j.val j.isLt]
    have hc1 := hconst x1 (by omega)
    have hc2 := hconst x2 (by omega)
    have hdiff : ∀ i : Fin n, x1 i ≠ x2 i := by
      intro i heq; apply hne; ext j; rw [hc1 j i, hc2 j i, heq]
    have hsum : hammingDist x1 y + hammingDist x2 y = n := by
      unfold hammingDist
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter (fun i : Fin n => x1 i ≠ y i)) ∪
            (Finset.univ.filter (fun i : Fin n => x2 i ≠ y i)) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hdiff i
          generalize x1 i = a at this; generalize x2 i = b at this; generalize y i = c
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1' h2'
        have ha := (Finset.mem_filter.mp h1').2
        have hb := (Finset.mem_filter.mp h2').2
        have := hdiff i
        generalize x1 i = a at ha this; generalize x2 i = b at hb this; generalize y i = c at ha hb
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    omega
  omega

/-- Generic helper: rewrite `∑ x, g x` over `Fin (a + b) → Fin 2` as double sum over blocks. -/
private lemma sum_append_equiv {a b : ℕ} (f : (Fin (a + b) → Fin 2) → ℤ) :
    ∑ x : Fin (a + b) → Fin 2, f x =
    ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, f (Fin.append u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (appendEquiv a b) f).symm

/-- Case `jumps y = 1`: `y = Fin.append (fun _ => 0) (fun _ => 1)`.
Proves BOTH `k` odd (exact equality!) and `k` even (`≥ 0` via `B(a) * B(b)`). -/
private lemma case_jumps_one {a b k d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 * d < a + b) :
    volume (a + b) k d (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2))) ≤
    volume (a + b) k d (fun _ => 1) ∧
    (k % 2 = 1 →
      volume (a + b) k d (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2))) =
      volume (a + b) k d (fun _ => 1)) := by
  let y : Fin (a + b) → Fin 2 := Fin.append (fun _ => 0) (fun _ => 1)
  -- Map `x ∈ B(y, d)` via `u ↦ u + 1` on the first `a` coordinates so both volumes sum over `wt ≤ d`:
  have hvol_y : (volume (a + b) k d y : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2,
        if wt u + wt v ≤ d ∧ jumps u + jumps v + (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) ≤ k
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    rw [← Equiv.sum_comp (flipWord (L := a))]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    simp only [flipWord_apply]
    have hhd : hammingDist (Fin.append (fun i => u i + 1) v) y = wt u + wt v := by
      rw [hammingDist_append, ← wt_eq_hammingDist_one v]
      congr 1; unfold hammingDist wt; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize u i = p; fin_cases p <;> decide
    have hjp : jumps (Fin.append (fun i => u i + 1) v) = jumps u + jumps v +
        if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0 := by
      rw [jumps_append ha hb, jumps_complement]
      congr 1
      generalize u ⟨a - 1, by omega⟩ = p; generalize v ⟨0, by omega⟩ = q
      fin_cases p <;> fin_cases q <;> decide
    simp only [hhd, hjp]
    by_cases h1 : wt u + wt v ≤ d <;> by_cases h2 : jumps u + jumps v + (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) ≤ k <;>
      simp [h1, h2]
  have hvol_1 : (volume (a + b) k d (fun _ => 1) : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2,
        if wt u + wt v ≤ d ∧ jumps u + jumps v + (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) ≤ k
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    rw [← wt_eq_hammingDist_one, wt_append, jumps_append ha hb]
    by_cases h1 : wt u + wt v ≤ d <;> by_cases h2 : jumps u + jumps v + (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) ≤ k <;>
      simp [h1]
  -- Subtract: only `jumps u + jumps v = k` survives, with `+1` if `u.last = v.first` and `-1` if `≠`!
  have hdiff : (volume (a + b) k d (fun _ => 1) : ℤ) - (volume (a + b) k d y : ℤ) =
      ∑ j1 ∈ range (k + 1),
        ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1),
          if w1 + w2 ≤ d then
            (((cntEnd a j1 w1 ha 1 1 + cntEnd a j1 w1 ha 0 1 : ℕ) : ℤ) -
             ((cntEnd a j1 w1 ha 1 0 + cntEnd a j1 w1 ha 0 0 : ℕ) : ℤ)) *
            (((cntEnd b (k - j1) w2 hb 1 1 + cntEnd b (k - j1) w2 hb 1 0 : ℕ) : ℤ) -
             ((cntEnd b (k - j1) w2 hb 0 1 + cntEnd b (k - j1) w2 hb 0 0 : ℕ) : ℤ))
          else 0 := by
    rw [hvol_1, hvol_y, ← Finset.sum_sub_distrib]
    have hstep1 : ∀ u : Fin a → Fin 2,
        (∑ v : Fin b → Fin 2,
          if wt u + wt v ≤ d ∧ jumps u + jumps v + (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) ≤ k
          then (1 : ℤ) else 0) -
        (∑ v : Fin b → Fin 2,
          if wt u + wt v ≤ d ∧ jumps u + jumps v + (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) ≤ k
          then (1 : ℤ) else 0) =
        ∑ v : Fin b → Fin 2,
          if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
            (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
            (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
          else 0 := by
      intro u
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro v _
      generalize u ⟨a - 1, by omega⟩ = p; generalize v ⟨0, by omega⟩ = q
      fin_cases p <;> fin_cases q <;> by_cases hw : wt u + wt v ≤ d <;>
        by_cases hj : jumps u + jumps v = k <;> by_cases hlt : jumps u + jumps v < k <;>
        simp [hw, hj, hlt] <;> omega
    simp_rw [hstep1]
    -- Group `(u, v)` by `(jumps u, wt u, wt v)`:
    have hgroup : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ),
        (∑ u ∈ Finset.univ.filter (fun u : Fin L → Fin 2 => wt u = w ∧ jumps u = j),
          (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1)) =
        ((cntEnd L j w hL 1 1 + cntEnd L j w hL 0 1 : ℕ) : ℤ) -
        ((cntEnd L j w hL 1 0 + cntEnd L j w hL 0 0 : ℕ) : ℤ) := by
      intro L hL j w
      have hpart : ∀ e : Fin 2,
          (Finset.univ.filter (fun u : Fin L → Fin 2 => wt u = w ∧ jumps u = j ∧ u ⟨L - 1, by omega⟩ = e)).card =
          cntEnd L j w hL 1 e + cntEnd L j w hL 0 e := by
        intro e; unfold cntEnd
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize u ⟨0, by omega⟩ = s; fin_cases s <;> tauto
        · rw [Finset.disjoint_left]; intro u h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2.2.1
          have e2 := (Finset.mem_filter.mp h2).2.2.2.1
          rw [e1] at e2; exact absurd e2 (by decide)
      have h1 := hpart 1; have h0 := hpart 0
      rw [← h1, ← h0]
      let S := Finset.univ.filter (fun u : Fin L → Fin 2 => wt u = w ∧ jumps u = j)
      have hS : S = (S.filter (fun u => u ⟨L - 1, by omega⟩ = 1)) ∪
          (S.filter (fun u => u ⟨L - 1, by omega⟩ = 0)) := by
        ext u; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize u ⟨L - 1, by omega⟩ = e; fin_cases e <;> tauto
      have hdisj : Disjoint (S.filter (fun u => u ⟨L - 1, by omega⟩ = 1))
          (S.filter (fun u => u ⟨L - 1, by omega⟩ = 0)) := by
        rw [Finset.disjoint_left]; intro u h1' h2'
        have e1 := (Finset.mem_filter.mp h1').2
        have e2 := (Finset.mem_filter.mp h2').2
        rw [e1] at e2; exact absurd e2 (by decide)
      have heq1 : S.filter (fun u => u ⟨L - 1, by omega⟩ = 1) =
          Finset.univ.filter (fun u : Fin L → Fin 2 => wt u = w ∧ jumps u = j ∧ u ⟨L - 1, by omega⟩ = 1) := by
        ext u; simp [S, and_assoc]
      have heq0 : S.filter (fun u => u ⟨L - 1, by omega⟩ = 0) =
          Finset.univ.filter (fun u : Fin L → Fin 2 => wt u = w ∧ jumps u = j ∧ u ⟨L - 1, by omega⟩ = 0) := by
        ext u; simp [S, and_assoc]
      calc ∑ u ∈ S, (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1)
          = (∑ u ∈ S.filter (fun u => u ⟨L - 1, by omega⟩ = 1), (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1)) +
            (∑ u ∈ S.filter (fun u => u ⟨L - 1, by omega⟩ = 0), (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1)) := by
            conv_lhs => rw [hS]; rw [Finset.sum_union hdisj]
        _ = ((S.filter (fun u => u ⟨L - 1, by omega⟩ = 1)).card : ℤ) -
            ((S.filter (fun u => u ⟨L - 1, by omega⟩ = 0)).card : ℤ) := by
            have ha1 : ∑ u ∈ S.filter (fun u => u ⟨L - 1, by omega⟩ = 1),
                (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1) =
                ((S.filter (fun u => u ⟨L - 1, by omega⟩ = 1)).card : ℤ) := by
              rw [Finset.sum_congr rfl (fun u hu => by rw [if_pos (Finset.mem_filter.mp hu).2])]
              simp
            have ha0 : ∑ u ∈ S.filter (fun u => u ⟨L - 1, by omega⟩ = 0),
                (if u ⟨L - 1, by omega⟩ = 1 then (1 : ℤ) else -1) =
                - ((S.filter (fun u => u ⟨L - 1, by omega⟩ = 0)).card : ℤ) := by
              rw [Finset.sum_congr rfl (fun u hu => by
                have : u ⟨L - 1, by omega⟩ ≠ 1 := by rw [(Finset.mem_filter.mp hu).2]; decide
                rw [if_neg this])]
              simp
            rw [ha1, ha0]; ring
        _ = _ := by rw [heq1, heq0]
    have hgroup_start : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ),
        (∑ v ∈ Finset.univ.filter (fun v : Fin L → Fin 2 => wt v = w ∧ jumps v = j),
          (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)) =
        ((cntEnd L j w hL 1 1 + cntEnd L j w hL 1 0 : ℕ) : ℤ) -
        ((cntEnd L j w hL 0 1 + cntEnd L j w hL 0 0 : ℕ) : ℤ) := by
      intro L hL j w
      have hpart : ∀ s : Fin 2,
          (Finset.univ.filter (fun v : Fin L → Fin 2 => wt v = w ∧ jumps v = j ∧ v ⟨0, by omega⟩ = s)).card =
          cntEnd L j w hL s 1 + cntEnd L j w hL s 0 := by
        intro s; unfold cntEnd
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize v ⟨L - 1, by omega⟩ = e; fin_cases e <;> tauto
        · rw [Finset.disjoint_left]; intro v h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2.2.2
          have e2 := (Finset.mem_filter.mp h2).2.2.2.2
          rw [e1] at e2; exact absurd e2 (by decide)
      have h1 := hpart 1; have h0 := hpart 0
      rw [← h1, ← h0]
      let S := Finset.univ.filter (fun v : Fin L → Fin 2 => wt v = w ∧ jumps v = j)
      have hS : S = (S.filter (fun v => v ⟨0, by omega⟩ = 1)) ∪
          (S.filter (fun v => v ⟨0, by omega⟩ = 0)) := by
        ext v; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize v ⟨0, by omega⟩ = s; fin_cases s <;> tauto
      have hdisj : Disjoint (S.filter (fun v => v ⟨0, by omega⟩ = 1))
          (S.filter (fun v => v ⟨0, by omega⟩ = 0)) := by
        rw [Finset.disjoint_left]; intro v h1' h2'
        have e1 := (Finset.mem_filter.mp h1').2
        have e2 := (Finset.mem_filter.mp h2').2
        rw [e1] at e2; exact absurd e2 (by decide)
      have heq1 : S.filter (fun v => v ⟨0, by omega⟩ = 1) =
          Finset.univ.filter (fun v : Fin L → Fin 2 => wt v = w ∧ jumps v = j ∧ v ⟨0, by omega⟩ = 1) := by
        ext v; simp [S, and_assoc]
      have heq0 : S.filter (fun v => v ⟨0, by omega⟩ = 0) =
          Finset.univ.filter (fun v : Fin L → Fin 2 => wt v = w ∧ jumps v = j ∧ v ⟨0, by omega⟩ = 0) := by
        ext v; simp [S, and_assoc]
      calc ∑ v ∈ S, (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
          = (∑ v ∈ S.filter (fun v => v ⟨0, by omega⟩ = 1), (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)) +
            (∑ v ∈ S.filter (fun v => v ⟨0, by omega⟩ = 0), (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)) := by
            conv_lhs => rw [hS]; rw [Finset.sum_union hdisj]
        _ = ((S.filter (fun v => v ⟨0, by omega⟩ = 1)).card : ℤ) -
            ((S.filter (fun v => v ⟨0, by omega⟩ = 0)).card : ℤ) := by
            have ha1 : ∑ v ∈ S.filter (fun v => v ⟨0, by omega⟩ = 1),
                (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) =
                ((S.filter (fun v => v ⟨0, by omega⟩ = 1)).card : ℤ) := by
              rw [Finset.sum_congr rfl (fun v hv => by rw [if_pos (Finset.mem_filter.mp hv).2])]
              simp
            have ha0 : ∑ v ∈ S.filter (fun v => v ⟨0, by omega⟩ = 0),
                (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) =
                - ((S.filter (fun v => v ⟨0, by omega⟩ = 0)).card : ℤ) := by
              rw [Finset.sum_congr rfl (fun v hv => by
                have : v ⟨0, by omega⟩ ≠ 1 := by rw [(Finset.mem_filter.mp hv).2]; decide
                rw [if_neg this])]
              simp
            rw [ha1, ha0]; ring
        _ = _ := by rw [heq1, heq0]
    -- Re-index RHS via `Finset.sum_fiberwise_of_maps_to`!
    have hRHS : ∀ j1 ∈ range (k + 1), ∀ w1 ∈ range (a + 1), ∀ w2 ∈ range (b + 1),
        (if w1 + w2 ≤ d then
          (((cntEnd a j1 w1 ha 1 1 + cntEnd a j1 w1 ha 0 1 : ℕ) : ℤ) -
           ((cntEnd a j1 w1 ha 1 0 + cntEnd a j1 w1 ha 0 0 : ℕ) : ℤ)) *
          (((cntEnd b (k - j1) w2 hb 1 1 + cntEnd b (k - j1) w2 hb 1 0 : ℕ) : ℤ) -
           ((cntEnd b (k - j1) w2 hb 0 1 + cntEnd b (k - j1) w2 hb 0 0 : ℕ) : ℤ))
        else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
            if w1 + w2 ≤ d then
              (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
              (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
            else 0 := by
      intro j1 _ w1 _ w2 _
      rw [← hgroup a ha j1 w1, ← hgroup_start b hb (k - j1) w2]
      by_cases hw : w1 + w2 ≤ d
      · rw [if_pos hw, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        rw [if_pos hw]
      · simp [if_neg hw]
    -- Collapse RHS back to sum over `(u, v)`:
    symm
    calc ∑ j1 ∈ range (k + 1), ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), _
        = ∑ j1 ∈ range (k + 1), ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1),
            ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
              ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
                if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                  (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                  (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                else 0 := by
          apply Finset.sum_congr rfl; intro j1 hj1
          apply Finset.sum_congr rfl; intro w1 hw1
          apply Finset.sum_congr rfl; intro w2 hw2
          rw [hRHS j1 hj1 w1 hw1 w2 hw2]
          apply Finset.sum_congr rfl; intro u hu
          apply Finset.sum_congr rfl; intro v hv
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          have hj1k : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
          have hjeq : jumps u + jumps v = k := by omega
          rw [hu'.1, hv'.1, hjeq]; simp
      _ = ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2,
            if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
              (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
              (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
            else 0 := by
          -- Collapse inner `w2` sum, then `w1`, then `j1`:
          have hcollapse_v : ∀ j1 ∈ range (k + 1), ∀ u : Fin a → Fin 2,
              (∑ w2 ∈ range (b + 1),
                ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
                  if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0) =
              ∑ v : Fin b → Fin 2,
                if jumps v = k - j1 then
                  (if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0)
                else 0 := by
            intro j1 _ u
            have h1 : ∀ w2, (∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
                (if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                  (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                  (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                else 0)) =
                ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2),
                  if jumps v = k - j1 then
                    (if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                      (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                      (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                    else 0)
                  else 0 := by
              intro w2
              conv_rhs => rw [← Finset.sum_filter]
              congr 1; ext v; simp [and_comm]
            simp_rw [h1]
            exact Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le v))) _
          -- Swap `w2` inside `u` sum:
          have hswap : ∀ j1 ∈ range (k + 1), ∀ w1 ∈ range (a + 1),
              (∑ w2 ∈ range (b + 1),
                ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
                  ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
                    if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                      (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                      (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                    else 0) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
                ∑ v : Fin b → Fin 2,
                  if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0 := by
            intro j1 hj1 w1 _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u hu
            rw [hcollapse_v j1 hj1 u]
            apply Finset.sum_congr rfl; intro v _
            have hju : jumps u = j1 := (Finset.mem_filter.mp hu).2.2
            have hj1k : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
            by_cases hjv : jumps v = k - j1
            · rw [if_pos hjv]
            · rw [if_neg hjv, if_neg (by omega)]
          have hstep2 : ∀ j1 ∈ range (k + 1),
              (∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1),
                ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
                  ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = k - j1),
                    if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                      (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                      (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                    else 0) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u = j1),
                ∑ v : Fin b → Fin 2,
                  if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0 := by
            intro j1 hj1
            rw [Finset.sum_congr rfl (fun w1 hw1 => hswap j1 hj1 w1 hw1)]
            have hfilt : ∀ w1, (∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
                ∑ v : Fin b → Fin 2,
                  if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0) =
                ∑ u ∈ (Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u = j1)).filter (fun u => wt u = w1),
                  ∑ v : Fin b → Fin 2,
                    if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                      (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                      (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                    else 0 := by
              intro w1; congr 1; ext u; simp [and_comm]
            simp_rw [hfilt]
            exact Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le u))) _
          rw [Finset.sum_congr rfl hstep2]
          have hfinal := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u ≤ k))
            (t := range (k + 1))
            (g := fun u => jumps u)
            (f := fun u => ∑ v : Fin b → Fin 2,
              if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
              else 0)
            (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2))
          have hfilt2 : ∀ j1 ∈ range (k + 1),
              (Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u ≤ k)).filter (fun u => jumps u = j1) =
              Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u = j1) := by
            intro j1 hj1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
            constructor
            · exact And.right
            · intro h; exact ⟨by omega, h⟩
          have hEq : (∑ j1 ∈ range (k + 1),
              ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u = j1),
                ∑ v : Fin b → Fin 2,
                  if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                    (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                    (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0) =
              ∑ j1 ∈ range (k + 1),
                ∑ u ∈ (Finset.univ.filter (fun u : Fin a → Fin 2 => jumps u ≤ k)).filter (fun u => jumps u = j1),
                  ∑ v : Fin b → Fin 2,
                    if wt u + wt v ≤ d ∧ jumps u + jumps v = k then
                      (if u ⟨a - 1, by omega⟩ = 1 then (1 : ℤ) else -1) *
                      (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                    else 0 :=
            Finset.sum_congr rfl (fun j1 hj1 => by rw [hfilt2 j1 hj1])
          rw [hEq, hfinal]
          refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ (fun _ _ => rfl)
          intro u hu
          rw [Finset.mem_sdiff, Finset.mem_filter] at hu
          have hgt : k < jumps u := by
            by_contra hle; exact hu.2 ⟨Finset.mem_univ _, by omega⟩
          apply Finset.sum_eq_zero; intro v _
          rw [if_neg (by omega)]
  -- Evaluate each `j1` term using `B` (even `j`) or `0` (odd `j`)!
  have hdiff_eval : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ),
      (((cntEnd L j w hL 1 1 + cntEnd L j w hL 0 1 : ℕ) : ℤ) -
       ((cntEnd L j w hL 1 0 + cntEnd L j w hL 0 0 : ℕ) : ℤ)) =
      (if j % 2 = 0 then B L (j / 2) w else 0) ∧
      (((cntEnd L j w hL 1 1 + cntEnd L j w hL 1 0 : ℕ) : ℤ) -
       ((cntEnd L j w hL 0 1 + cntEnd L j w hL 0 0 : ℕ) : ℤ)) =
      (if j % 2 = 0 then B L (j / 2) w else 0) := by
    intro L hL j w
    by_cases hp : j % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r := ⟨j / 2, by omega⟩
      have h01 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 0 1 (by simp)
      have h10 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 1 0 (by simp)
      have h11 := (cntEnd_formulas L hL r w).1
      have h00 := cntEnd_00 (L := L) (r := r) (w := w) hL
      have hdiv : 2 * r / 2 = r := by omega
      rw [if_pos hp, hdiv, h01, h10]; unfold B
      push_cast; rw [h11, h00]; constructor <;> ring
    · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
      have h11 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 1 1 (by simp)
      have h00 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 0 0 (by simp)
      have h10 := (cntEnd_formulas L hL r w).2
      have h01 := cntEnd_01 (L := L) (r := r) (w := w) hL
      rw [if_neg hp, h11, h00]; push_cast; rw [h10, h01]; constructor <;> ring
  have hmain : 0 ≤ (volume (a + b) k d (fun _ => 1) : ℤ) - (volume (a + b) k d y : ℤ) ∧
      (k % 2 = 1 → (volume (a + b) k d (fun _ => 1) : ℤ) - (volume (a + b) k d y : ℤ) = 0) := by
    rw [hdiff]
    constructor
    · apply Finset.sum_nonneg
      intro j1 hj1
      have hterm : ∀ w1 ∈ range (a + 1), ∀ w2 ∈ range (b + 1),
          (if w1 + w2 ≤ d then
            (((cntEnd a j1 w1 ha 1 1 + cntEnd a j1 w1 ha 0 1 : ℕ) : ℤ) -
             ((cntEnd a j1 w1 ha 1 0 + cntEnd a j1 w1 ha 0 0 : ℕ) : ℤ)) *
            (((cntEnd b (k - j1) w2 hb 1 1 + cntEnd b (k - j1) w2 hb 1 0 : ℕ) : ℤ) -
             ((cntEnd b (k - j1) w2 hb 0 1 + cntEnd b (k - j1) w2 hb 0 0 : ℕ) : ℤ))
          else 0) =
          if j1 % 2 = 0 ∧ (k - j1) % 2 = 0 then
            (if w1 + w2 ≤ d then B a (j1 / 2) w1 * B b ((k - j1) / 2) w2 else 0)
          else 0 := by
        intro w1 _ w2 _
        rw [(hdiff_eval a ha j1 w1).1, (hdiff_eval b hb (k - j1) w2).2]
        by_cases h1 : j1 % 2 = 0 <;> by_cases h2 : (k - j1) % 2 = 0 <;> by_cases h3 : w1 + w2 ≤ d <;>
          simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun w1 hw1 => Finset.sum_congr rfl (fun w2 hw2 => hterm w1 hw1 w2 hw2))]
      by_cases hpar : j1 % 2 = 0 ∧ (k - j1) % 2 = 0
      · simp only [if_pos hpar]
        exact antisym_pair_sum_nonneg (isAntiSym_B a (j1 / 2)) (isAntiSym_B b ((k - j1) / 2)) hd
      · simp [if_neg hpar]
    · intro hkodd
      apply Finset.sum_eq_zero
      intro j1 hj1
      have hj1k : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      apply Finset.sum_eq_zero; intro w1 _
      apply Finset.sum_eq_zero; intro w2 _
      rw [(hdiff_eval a ha j1 w1).1, (hdiff_eval b hb (k - j1) w2).2]
      by_cases hp1 : j1 % 2 = 0
      · have hp2 : (k - j1) % 2 ≠ 0 := by omega
        simp [hp1, hp2]
      · simp [hp1]
  change volume (a + b) k d y ≤ volume (a + b) k d (fun _ => 1) ∧
      (k % 2 = 1 → volume (a + b) k d y = volume (a + b) k d (fun _ => 1))
  exact ⟨Int.ofNat_le.mp (by linarith [hmain.1]),
    fun h => Nat.cast_injective (R := ℤ) (by linarith [hmain.2 h])⟩

/-- The `G(a, c, R, w')` count used in both `jumps = 2` (`k` odd) and `jumps = 3` (`k` odd):
counts `(u, w)` with `wt u + wt w = w'`, `jumps u + jumps w ∈ {2R, 2R + 1}`, `u.last = w.first`,
weighted `+1` if common seam bit is `1`, `-1` if `0`. -/
private def G_ac (a c R w' : ℕ) : ℤ :=
  ∑ r1 ∈ range (R + 1),
    (F_EE a c r1 (R - r1) w' + F_BO a c r1 (R - r1) w' + F_OB a c r1 (R - r1) w')

private lemma isAntiSym_G_ac {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (R : ℕ) :
    IsAntiSym (a + c) (G_ac a c R) :=
  isAntiSym_sum (range (R + 1)) _ (fun r1 _ =>
    isAntiSym_add (isAntiSym_add (isAntiSym_F_EE ha hc r1 (R - r1))
      (isAntiSym_F_BO a c r1 (R - r1))) (isAntiSym_F_OB a c r1 (R - r1)))

/-- `G_ac a c R w'` equals the direct sum over strings `s : Fin (a + c) → Fin 2` with
`wt s = w'`, `jumps s / 2 = R`, and `s (a - 1) = s a` signed by `s a`. -/
private lemma G_ac_eq_word_sum {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (R w' : ℕ) :
    G_ac a c R w' =
    ∑ s ∈ Finset.univ.filter (fun s : Fin (a + c) → Fin 2 =>
      wt s = w' ∧ jumps s / 2 = R ∧ s ⟨a - 1, by omega⟩ = s ⟨a, by omega⟩),
      if s ⟨a, by omega⟩ = 1 then (1 : ℤ) else -1 := by
  -- Express RHS over `(u, w)` via `appendEquiv a c`:
  have hR1 : (∑ s ∈ Finset.univ.filter (fun s : Fin (a + c) → Fin 2 =>
        wt s = w' ∧ jumps s / 2 = R ∧ s ⟨a - 1, by omega⟩ = s ⟨a, by omega⟩),
        if s ⟨a, by omega⟩ = 1 then (1 : ℤ) else -1) =
      ∑ u : Fin a → Fin 2, ∑ w : Fin c → Fin 2,
        if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
          (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
        else 0 := by
    rw [Finset.sum_filter, sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro w _
    have h1 : Fin.append u w ⟨a - 1, by omega⟩ = u ⟨a - 1, by omega⟩ := by
      have : (⟨a - 1, by omega⟩ : Fin (a + c)) = Fin.castAdd c ⟨a - 1, by omega⟩ := rfl
      rw [this, Fin.append_left]
    have h2 : Fin.append u w ⟨a, by omega⟩ = w ⟨0, by omega⟩ := by
      have : (⟨a, by omega⟩ : Fin (a + c)) = Fin.natAdd a ⟨0, by omega⟩ := by ext; simp
      rw [this, Fin.append_right]
    rw [wt_append, jumps_append ha hc, h1, h2]
    by_cases heq : u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩
    · simp [heq]
    · simp [heq]
  rw [hR1]
  -- Group by `(wt u, jumps u, jumps w)`:
  have hcnt : ∀ (j1 j2 w1 w2 : ℕ),
      (∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
        ∑ w ∈ Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w2 ∧ jumps w = j2),
          if u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
            (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
          else 0) =
      (((cntEnd a j1 w1 ha 1 1 + cntEnd a j1 w1 ha 0 1 : ℕ) : ℤ) *
       ((cntEnd c j2 w2 hc 1 1 + cntEnd c j2 w2 hc 1 0 : ℕ) : ℤ)) -
      (((cntEnd a j1 w1 ha 1 0 + cntEnd a j1 w1 ha 0 0 : ℕ) : ℤ) *
       ((cntEnd c j2 w2 hc 0 1 + cntEnd c j2 w2 hc 0 0 : ℕ) : ℤ)) := by
    intro j1 j2 w1 w2
    have hpart_a : ∀ e : Fin 2,
        (Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1 ∧ u ⟨a - 1, by omega⟩ = e)).card =
        cntEnd a j1 w1 ha 1 e + cntEnd a j1 w1 ha 0 e := by
      intro e; unfold cntEnd
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize u ⟨0, by omega⟩ = s; fin_cases s <;> tauto
      · rw [Finset.disjoint_left]; intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2.2.1
        have e2 := (Finset.mem_filter.mp h2).2.2.2.1
        rw [e1] at e2; exact absurd e2 (by decide)
    have hpart_c : ∀ s : Fin 2,
        (Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w2 ∧ jumps w = j2 ∧ w ⟨0, by omega⟩ = s)).card =
        cntEnd c j2 w2 hc s 1 + cntEnd c j2 w2 hc s 0 := by
      intro s; unfold cntEnd
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize w ⟨c - 1, by omega⟩ = e; fin_cases e <;> tauto
      · rw [Finset.disjoint_left]; intro w h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2.2.2
        have e2 := (Finset.mem_filter.mp h2).2.2.2.2
        rw [e1] at e2; exact absurd e2 (by decide)
    rw [← hpart_a 1, ← hpart_a 0, ← hpart_c 1, ← hpart_c 0]
    let Sa := Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1)
    let Sc := Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w2 ∧ jumps w = j2)
    have hinner : ∀ u ∈ Sa,
        (∑ w ∈ Sc, if u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) =
        if u ⟨a - 1, by omega⟩ = 1 then
          ((Sc.filter (fun w => w ⟨0, by omega⟩ = 1)).card : ℤ)
        else - ((Sc.filter (fun w => w ⟨0, by omega⟩ = 0)).card : ℤ) := by
      intro u _
      by_cases hu1 : u ⟨a - 1, by omega⟩ = 1
      · rw [if_pos hu1, hu1, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro w _
        generalize w ⟨0, by omega⟩ = b; fin_cases b <;> simp
      · have hu0 : u ⟨a - 1, by omega⟩ = 0 := by
          generalize u ⟨a - 1, by omega⟩ = b at hu1 ⊢; fin_cases b <;> simp_all
        rw [if_neg hu1, hu0, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro w _
        generalize w ⟨0, by omega⟩ = b; fin_cases b <;> simp
    rw [Finset.sum_congr rfl hinner]
    have hSa_split : Sa = (Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 1)) ∪
        (Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 0)) := by
      ext u; simp only [Sa, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize u ⟨a - 1, by omega⟩ = b; fin_cases b <;> tauto
    have hSa_disj : Disjoint (Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 1))
        (Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 0)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact absurd e2 (by decide)
    conv_lhs => rw [hSa_split]
    rw [Finset.sum_union hSa_disj]
    have h1 : ∑ u ∈ Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 1),
        (if u ⟨a - 1, by omega⟩ = 1 then ((Sc.filter (fun w => w ⟨0, by omega⟩ = 1)).card : ℤ)
         else -((Sc.filter (fun w => w ⟨0, by omega⟩ = 0)).card : ℤ)) =
        ((Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 1)).card : ℤ) *
        ((Sc.filter (fun w => w ⟨0, by omega⟩ = 1)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun u hu => by rw [if_pos (Finset.mem_filter.mp hu).2])]
      simp
    have h0 : ∑ u ∈ Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 0),
        (if u ⟨a - 1, by omega⟩ = 1 then ((Sc.filter (fun w => w ⟨0, by omega⟩ = 1)).card : ℤ)
         else -((Sc.filter (fun w => w ⟨0, by omega⟩ = 0)).card : ℤ)) =
        - (((Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 0)).card : ℤ) *
           ((Sc.filter (fun w => w ⟨0, by omega⟩ = 0)).card : ℤ)) := by
      rw [Finset.sum_congr rfl (fun u hu => by
        have : u ⟨a - 1, by omega⟩ ≠ 1 := by rw [(Finset.mem_filter.mp hu).2]; decide
        rw [if_neg this])]
      simp
    rw [h1, h0]
    have hf1 : Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 1) =
        Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1 ∧ u ⟨a - 1, by omega⟩ = 1) := by
      ext u; simp [Sa, and_assoc]
    have hf2 : Sa.filter (fun u => u ⟨a - 1, by omega⟩ = 0) =
        Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1 ∧ u ⟨a - 1, by omega⟩ = 0) := by
      ext u; simp [Sa, and_assoc]
    have hf3 : Sc.filter (fun w => w ⟨0, by omega⟩ = 1) =
        Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w2 ∧ jumps w = j2 ∧ w ⟨0, by omega⟩ = 1) := by
      ext w; simp [Sc, and_assoc]
    have hf4 : Sc.filter (fun w => w ⟨0, by omega⟩ = 0) =
        Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w2 ∧ jumps w = j2 ∧ w ⟨0, by omega⟩ = 0) := by
      ext w; simp [Sc, and_assoc]
    rw [hf1, hf2, hf3, hf4]; ring
  -- Evaluate the paired count by parity of `(j1, j2)`:
  have heval_pair : ∀ j1 j2 w1 w2 : ℕ,
      (((cntEnd a j1 w1 ha 1 1 + cntEnd a j1 w1 ha 0 1 : ℕ) : ℤ) *
       ((cntEnd c j2 w2 hc 1 1 + cntEnd c j2 w2 hc 1 0 : ℕ) : ℤ)) -
      (((cntEnd a j1 w1 ha 1 0 + cntEnd a j1 w1 ha 0 0 : ℕ) : ℤ) *
       ((cntEnd c j2 w2 hc 0 1 + cntEnd c j2 w2 hc 0 0 : ℕ) : ℤ)) =
      if j1 % 2 = 0 ∧ j2 % 2 = 0 then
        E1 a (j1 / 2) w1 * E1 c (j2 / 2) w2 - E0 a (j1 / 2) w1 * E0 c (j2 / 2) w2
      else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
        B a (j1 / 2) w1 * O c (j2 / 2) w2
      else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
        O a (j1 / 2) w1 * B c (j2 / 2) w2
      else 0 := by
    intro j1 j2 w1 w2
    have hside : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ),
        ((cntEnd L j w hL 1 1 + cntEnd L j w hL 0 1 : ℕ) : ℤ) =
          (if j % 2 = 0 then E1 L (j / 2) w else O L (j / 2) w) ∧
        ((cntEnd L j w hL 1 0 + cntEnd L j w hL 0 0 : ℕ) : ℤ) =
          (if j % 2 = 0 then E0 L (j / 2) w else O L (j / 2) w) ∧
        ((cntEnd L j w hL 1 1 + cntEnd L j w hL 1 0 : ℕ) : ℤ) =
          (if j % 2 = 0 then E1 L (j / 2) w else O L (j / 2) w) ∧
        ((cntEnd L j w hL 0 1 + cntEnd L j w hL 0 0 : ℕ) : ℤ) =
          (if j % 2 = 0 then E0 L (j / 2) w else O L (j / 2) w) := by
      intro L hL j w
      by_cases hp : j % 2 = 0
      · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r := ⟨j / 2, by omega⟩
        have h01 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 0 1 (by simp)
        have h10 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 1 0 (by simp)
        have h11 := (cntEnd_formulas L hL r w).1
        have h00 := cntEnd_00 (L := L) (r := r) (w := w) hL
        have hdiv : 2 * r / 2 = r := by omega
        simp [hp, hdiv, h01, h10, h11, h00]
      · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
        have h11 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 1 1 (by simp)
        have h00 := cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 0 0 (by simp)
        have h10 := (cntEnd_formulas L hL r w).2
        have h01 := cntEnd_01 (L := L) (r := r) (w := w) hL
        have hdiv : (2 * r + 1) / 2 = r := by omega
        simp [hdiv, h11, h00, h10, h01]
    obtain ⟨ha1, ha0, _, _⟩ := hside a ha j1 w1
    obtain ⟨_, _, hc1, hc0⟩ := hside c hc j2 w2
    rw [ha1, ha0, hc1, hc0]
    by_cases p1 : j1 % 2 = 0 <;> by_cases p2 : j2 % 2 = 0
    · simp [p1, p2]
    · have p2' : j2 % 2 = 1 := by omega
      simp [p1, p2']; unfold B; ring
    · have p1' : j1 % 2 = 1 := by omega
      simp [p2, p1']; unfold B; ring
    · have p1' : j1 % 2 = 1 := by omega
      have p2' : j2 % 2 = 1 := by omega
      simp [p1', p2']
  -- Partition the sum over `(u, w)` by `(w1 = wt u, j1 = jumps u, j2 = jumps w)`:
  have hpartition : (∑ u : Fin a → Fin 2, ∑ w : Fin c → Fin 2,
        if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
          (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
        else 0) =
      ∑ w1 ∈ range (a + 1), if w1 ≤ w' then
        ∑ j1 ∈ range (2 * R + 2), ∑ j2 ∈ range (2 * R + 2),
          if (j1 + j2) / 2 = R then
            (if j1 % 2 = 0 ∧ j2 % 2 = 0 then
              E1 a (j1 / 2) w1 * E1 c (j2 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (j2 / 2) (w' - w1)
            else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
              B a (j1 / 2) w1 * O c (j2 / 2) (w' - w1)
            else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
              O a (j1 / 2) w1 * B c (j2 / 2) (w' - w1)
            else 0)
          else 0
      else 0 := by
    symm
    have hrew : ∀ w1 ∈ range (a + 1),
        (if w1 ≤ w' then
          ∑ j1 ∈ range (2 * R + 2), ∑ j2 ∈ range (2 * R + 2),
            if (j1 + j2) / 2 = R then
              (if j1 % 2 = 0 ∧ j2 % 2 = 0 then
                E1 a (j1 / 2) w1 * E1 c (j2 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (j2 / 2) (w' - w1)
              else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
                B a (j1 / 2) w1 * O c (j2 / 2) (w' - w1)
              else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
                O a (j1 / 2) w1 * B c (j2 / 2) (w' - w1)
              else 0)
            else 0
        else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1),
          ∑ w : Fin c → Fin 2,
            if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
              (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
            else 0 := by
      intro w1 _
      by_cases hw1 : w1 ≤ w'
      · rw [if_pos hw1]
        have hstep : ∀ j1 ∈ range (2 * R + 2), ∀ j2 ∈ range (2 * R + 2),
            (if (j1 + j2) / 2 = R then
              (if j1 % 2 = 0 ∧ j2 % 2 = 0 then
                E1 a (j1 / 2) w1 * E1 c (j2 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (j2 / 2) (w' - w1)
              else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
                B a (j1 / 2) w1 * O c (j2 / 2) (w' - w1)
              else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
                O a (j1 / 2) w1 * B c (j2 / 2) (w' - w1)
              else 0)
            else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
              ∑ w ∈ Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w = j2),
                if (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                  (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                else 0 := by
          intro j1 _ j2 _
          rw [← heval_pair j1 j2 w1 (w' - w1), ← hcnt j1 j2 w1 (w' - w1)]
          by_cases hR : (j1 + j2) / 2 = R
          · rw [if_pos hR]
            apply Finset.sum_congr rfl; intro u hu
            apply Finset.sum_congr rfl; intro w hw
            rw [(Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hw).2.2]; simp [hR]
          · rw [if_neg hR]; symm
            apply Finset.sum_eq_zero; intro u hu
            apply Finset.sum_eq_zero; intro w hw
            rw [(Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hw).2.2, if_neg (by omega)]
        rw [Finset.sum_congr rfl (fun j1 hj1 => Finset.sum_congr rfl (fun j2 hj2 => hstep j1 hj1 j2 hj2))]
        -- Collapse `j2` then `j1`:
        have hcol2 : ∀ j1 ∈ range (2 * R + 2),
            (∑ j2 ∈ range (2 * R + 2),
              ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
                ∑ w ∈ Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w = j2),
                  if (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                    (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                  else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1),
              ∑ w : Fin c → Fin 2,
                if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                  (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                else 0 := by
          intro j1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u hu
          have huw : wt u = w1 := (Finset.mem_filter.mp hu).2.1
          have hS : ∀ j2, (∑ w ∈ Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w = j2),
              if (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
              else 0) =
              ∑ w ∈ (Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w ≤ 2 * R + 1)).filter
                (fun w => jumps w = j2),
                if (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                  (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
                else 0 := by
            intro j2
            by_cases hj2 : j2 ≤ 2 * R + 1
            · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · have hemp : (Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w ≤ 2 * R + 1)).filter
                  (fun w => jumps w = j2) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro w hw; rw [Finset.mem_filter] at hw; omega
              rw [hemp, Finset.sum_empty]
              apply Finset.sum_eq_zero; intro w hw
              have := (Finset.mem_filter.mp hw).2.2
              rw [if_neg (by omega)]
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w ≤ 2 * R + 1))
            (t := range (2 * R + 2))
            (g := fun w => jumps w)
            (f := fun w => if (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
              (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) else 0)
            (fun w hw => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hw).2.2; omega))
          rw [Finset.sum_congr rfl (fun j2 _ => hS j2), hfib]
          symm
          calc ∑ w : Fin c → Fin 2,
                (if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                  (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) else 0)
              = ∑ w ∈ Finset.univ.filter (fun w : Fin c → Fin 2 => wt w = w' - w1 ∧ jumps w ≤ 2 * R + 1),
                  (if wt u + wt w = w' ∧ (jumps u + jumps w) / 2 = R ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
                    (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) := by
                symm
                refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ (fun _ _ => rfl)
                intro w hw
                rw [Finset.mem_sdiff, Finset.mem_filter] at hw
                rw [if_neg]; intro hc'; apply hw.2; exact ⟨Finset.mem_univ _, by omega, by omega⟩
            _ = _ := by
                apply Finset.sum_congr rfl; intro w hw
                have hww : wt w = w' - w1 := (Finset.mem_filter.mp hw).2.1
                have heq : wt u + wt w = w' := by omega
                simp [heq]
        rw [Finset.sum_congr rfl hcol2]
        have hS1 : ∀ j1 ∈ range (2 * R + 2),
            (Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u = j1)) =
            (Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u ≤ 2 * R + 1)).filter
              (fun u => jumps u = j1) := by
          intro j1 hj1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := Finset.mem_range.mp hj1; omega
        rw [Finset.sum_congr rfl (fun j1 hj1 => by rw [hS1 j1 hj1])]
        rw [Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun u : Fin a → Fin 2 => wt u = w1 ∧ jumps u ≤ 2 * R + 1))
          (t := range (2 * R + 2)) (g := fun u => jumps u)
          (fun u hu => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2.2; omega))]
        refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
        · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, hu.2.1⟩
        · intro u hu
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hu
          have hgt : 2 * R + 1 < jumps u := by
            by_contra hle; exact hu.2 ⟨Finset.mem_univ _, hu.1.2, by omega⟩
          apply Finset.sum_eq_zero; intro w _
          rw [if_neg (by omega)]
      · rw [if_neg hw1]; symm
        apply Finset.sum_eq_zero; intro u hu
        have huw : wt u = w1 := (Finset.mem_filter.mp hu).2
        apply Finset.sum_eq_zero; intro w _
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hrew]
    exact Finset.sum_fiberwise_of_maps_to
      (fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le u))) _
  rw [hpartition]
  -- Now compare with `G_ac a c R w'`: swap `w1` outside `r1` and identify `(j1, j2)` with `(2r1, 2(R-r1))`, `(2r1, 2(R-r1)+1)`, `(2r1+1, 2(R-r1))`!
  unfold G_ac F_EE F_BO F_OB
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w1 _
  by_cases hw1 : w1 ≤ w'
  · simp only [if_pos hw1]
    -- Match `∑ r1 ∈ range (R + 1)` against `∑ j1, ∑ j2` with `(j1 + j2) / 2 = R`:
    symm
    have hsplit : ∀ j1 ∈ range (2 * R + 2),
        (∑ j2 ∈ range (2 * R + 2),
          if (j1 + j2) / 2 = R then
            (if j1 % 2 = 0 ∧ j2 % 2 = 0 then
              E1 a (j1 / 2) w1 * E1 c (j2 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (j2 / 2) (w' - w1)
            else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
              B a (j1 / 2) w1 * O c (j2 / 2) (w' - w1)
            else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
              O a (j1 / 2) w1 * B c (j2 / 2) (w' - w1)
            else 0)
          else 0) =
        if j1 % 2 = 0 then
          (E1 a (j1 / 2) w1 * E1 c (R - j1 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (R - j1 / 2) (w' - w1)) +
          B a (j1 / 2) w1 * O c (R - j1 / 2) (w' - w1)
        else
          O a (j1 / 2) w1 * B c (R - j1 / 2) (w' - w1) := by
      intro j1 hj1
      have hj1lt : j1 ≤ 2 * R + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      by_cases hp1 : j1 % 2 = 0
      · rw [if_pos hp1]
        let r1 := j1 / 2
        have hj1eq : j1 = 2 * r1 := by omega
        have hr1le : r1 ≤ R := by omega
        let j2a := 2 * (R - r1)
        let j2b := 2 * (R - r1) + 1
        have hne : j2a ≠ j2b := by omega
        have hmem_a : j2a ∈ range (2 * R + 2) := Finset.mem_range.mpr (by omega)
        have hmem_b : j2b ∈ range (2 * R + 2) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hmem_a,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hmem_b⟩)]
        have hzero : ∑ j2 ∈ ((range (2 * R + 2)).erase j2a).erase j2b,
            (if (j1 + j2) / 2 = R then
              (if j1 % 2 = 0 ∧ j2 % 2 = 0 then
                E1 a (j1 / 2) w1 * E1 c (j2 / 2) (w' - w1) - E0 a (j1 / 2) w1 * E0 c (j2 / 2) (w' - w1)
              else if j1 % 2 = 0 ∧ j2 % 2 = 1 then
                B a (j1 / 2) w1 * O c (j2 / 2) (w' - w1)
              else if j1 % 2 = 1 ∧ j2 % 2 = 0 then
                O a (j1 / 2) w1 * B c (j2 / 2) (w' - w1)
              else 0)
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j2 hj2
          rw [Finset.mem_erase, Finset.mem_erase] at hj2
          rw [if_neg (by omega)]
        rw [hzero, add_zero]
        have ha_ok : (j1 + j2a) / 2 = R := by omega
        have hb_ok : (j1 + j2b) / 2 = R := by omega
        have ha_p : j2a % 2 = 0 := by omega
        have hb_p : j2b % 2 = 1 := by omega
        have ha_d : j2a / 2 = R - r1 := by omega
        have hb_d : j2b / 2 = R - r1 := by omega
        simp [ha_ok, hb_ok, hp1, ha_p, hb_p, ha_d, hb_d, r1]
      · rw [if_neg hp1]
        let r1 := j1 / 2
        have hj1eq : j1 = 2 * r1 + 1 := by omega
        have hr1le : r1 ≤ R := by omega
        let j2a := 2 * (R - r1)
        have hmem_a : j2a ∈ range (2 * R + 2) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single j2a]
        · have ha_ok : (j1 + j2a) / 2 = R := by omega
          have ha_p : j2a % 2 = 0 := by omega
          have ha_d : j2a / 2 = R - r1 := by omega
          have hp1' : j1 % 2 = 1 := by omega
          simp [ha_ok, hp1', ha_p, ha_d, r1]
        · intro j2 _ hne
          by_cases hR : (j1 + j2) / 2 = R
          · have hp2 : j2 % 2 = 1 := by omega
            have hp1' : j1 % 2 = 1 := by omega
            simp [hR, hp1', hp2]
          · rw [if_neg hR]
        · intro h; exfalso; exact h hmem_a
    rw [Finset.sum_congr rfl hsplit]
    -- Group `j1 ∈ range (2 * R + 2)` into `2 * r1` and `2 * r1 + 1` for `r1 ∈ range (R + 1)`:
    have hpair : ∀ (f : ℕ → ℤ) (m : ℕ),
        ∑ j ∈ range (2 * m), f j = ∑ r ∈ range m, (f (2 * r) + f (2 * r + 1)) := by
      intro f m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ, add_assoc]
    have h2 : 2 * R + 2 = 2 * (R + 1) := by omega
    rw [h2, hpair]
    apply Finset.sum_congr rfl; intro r1 _
    have hp0 : (2 * r1) % 2 = 0 := by omega
    have hp1 : (2 * r1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * r1) / 2 = r1 := by omega
    have hd1 : (2 * r1 + 1) / 2 = r1 := by omega
    simp only [hp0, hp1, if_true, if_false, hd0, hd1]
  · simp [if_neg hw1]

/-- The cyclic-complement bijection for `jumps = 3, k` odd:
For `a, c, e ≥ 1`, `G'(a, c, e, R, w') = G_ac (a + e) c R w'`! -/
private lemma G_prime_eq_G_ac {a c e : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 ≤ e) (R w' : ℕ) :
    (∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
      if wt u + wt w3 + (e - wt w4) = w' ∧
         (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = R ∧
         u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩
      then (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) =
    G_ac (a + e) c R w' := by
  rw [G_ac_eq_word_sum (by omega) hc R w', Finset.sum_filter]
  -- Re-index RHS `(s : Fin ((a + e) + c) → Fin 2)` as `(w4' : Fin e → Fin 2, u : Fin a → Fin 2, w3 : Fin c → Fin 2)`
  -- via `s = Fin.append (Fin.append (1 + w4) u) w3` (actually `Fin.cast` from `(e + a) + c = (a + e) + c`)!
  let castN : Fin (e + a + c) ≃ Fin (a + e + c) := finCongr (by omega)
  have hRHS1 : (∑ s : Fin (a + e + c) → Fin 2,
        if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨a + e - 1, by omega⟩ = s ⟨a + e, by omega⟩ then
          (if s ⟨a + e, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) =
      ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
        let s : Fin (e + a + c) → Fin 2 := Fin.append (Fin.append (fun i => w4 i + 1) u) w3
        if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨e + a - 1, by omega⟩ = s ⟨e + a, by omega⟩ then
          (if s ⟨e + a, by omega⟩ = 1 then (1 : ℤ) else -1) else 0 := by
    -- Biject `Fin (a + e + c) → Fin 2` with `Fin (e + a + c) → Fin 2` then unpack 3 blocks + complement `w4`:
    have hcast_sum : (∑ s : Fin (a + e + c) → Fin 2,
          if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨a + e - 1, by omega⟩ = s ⟨a + e, by omega⟩ then
            (if s ⟨a + e, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) =
        ∑ s : Fin (e + a + c) → Fin 2,
          if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨e + a - 1, by omega⟩ = s ⟨e + a, by omega⟩ then
            (if s ⟨e + a, by omega⟩ = 1 then (1 : ℤ) else -1) else 0 := by
      have hgen : ∀ m1 m2 : ℕ, m1 = m2 → (h1 : 1 ≤ m1) → (h2 : 1 ≤ m2) →
          (∑ s : Fin (m1 + c) → Fin 2,
            if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨m1 - 1, by omega⟩ = s ⟨m1, by omega⟩ then
              (if s ⟨m1, by omega⟩ = 1 then (1 : ℤ) else -1) else 0) =
          ∑ s : Fin (m2 + c) → Fin 2,
            if wt s = w' ∧ jumps s / 2 = R ∧ s ⟨m2 - 1, by omega⟩ = s ⟨m2, by omega⟩ then
              (if s ⟨m2, by omega⟩ = 1 then (1 : ℤ) else -1) else 0 := by
        rintro m1 _ rfl _ _; rfl
      exact hgen (a + e) (e + a) (Nat.add_comm a e) (by omega) (by omega)
    rw [hcast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    rw [Finset.sum_comm]
    -- Reorder `(w4', u, w3)` to `(u, w3, w4)` with `w4' = fun i => w4 i + 1`:
    calc ∑ u : Fin a → Fin 2, ∑ w4' : Fin e → Fin 2, ∑ w3 : Fin c → Fin 2, _
        = ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4' : Fin e → Fin 2, _ := by
          apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      _ = ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2, _ := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w3 _
          exact (Equiv.sum_comp (flipWord (L := e)) _).symm
  rw [hRHS1]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro w3 _
  apply Finset.sum_congr rfl; intro w4 _
  dsimp only
  -- Check `wt`, seam bits, and THE KEY `jumps / 2` INVARIANCE!
  have hwt : wt (Fin.append (Fin.append (fun i => w4 i + 1) u) w3) = wt u + wt w3 + (e - wt w4) := by
    rw [wt_append, wt_append, wt_complement]; omega
  have hs1 : Fin.append (Fin.append (fun i => w4 i + 1) u) w3 ⟨e + a - 1, by omega⟩ = u ⟨a - 1, by omega⟩ := by
    have h1 : (⟨e + a - 1, by omega⟩ : Fin (e + a + c)) = Fin.castAdd c ⟨e + a - 1, by omega⟩ := rfl
    have h2 : (⟨e + a - 1, by omega⟩ : Fin (e + a)) = Fin.natAdd e ⟨a - 1, by omega⟩ := by ext; simp; omega
    rw [h1, Fin.append_left, h2, Fin.append_right]
  have hs2 : Fin.append (Fin.append (fun i => w4 i + 1) u) w3 ⟨e + a, by omega⟩ = w3 ⟨0, by omega⟩ := by
    have h1 : (⟨e + a, by omega⟩ : Fin (e + a + c)) = Fin.natAdd (e + a) ⟨0, by omega⟩ := by ext; simp
    rw [h1, Fin.append_right]
  rw [hwt, hs1, hs2]
  by_cases hseam : u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩
  · -- When `u.last = w3.first`, check `jumps s / 2 = (jumps u + jumps w3 + jumps w4 + [w3.last ≠ w4.first]) / 2`!
    have hj_s : jumps (Fin.append (Fin.append (fun i => w4 i + 1) u) w3) =
        jumps u + jumps w3 + jumps w4 + (if w4 ⟨e - 1, by omega⟩ = u ⟨0, by omega⟩ then 1 else 0) := by
      rw [jumps_append (by omega) hc, jumps_append he ha, jumps_complement]
      have hlast : Fin.append (fun i => w4 i + 1) u ⟨e + a - 1, by omega⟩ = u ⟨a - 1, by omega⟩ := by
        have : (⟨e + a - 1, by omega⟩ : Fin (e + a)) = Fin.natAdd e ⟨a - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hlast, hseam]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      have hflip : ((w4 ⟨e - 1, by omega⟩ + 1) ≠ u ⟨0, by omega⟩) ↔ (w4 ⟨e - 1, by omega⟩ = u ⟨0, by omega⟩) := by
        generalize w4 ⟨e - 1, by omega⟩ = p; generalize u ⟨0, by omega⟩ = q
        fin_cases p <;> fin_cases q <;> decide
      simp only [hflip]; omega
    have hdiv_eq : (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 =
        (jumps u + jumps w3 + jumps w4 + (if w4 ⟨e - 1, by omega⟩ = u ⟨0, by omega⟩ then 1 else 0)) / 2 := by
      have pu := jumps_mod_two ha u
      have p3 := jumps_mod_two hc w3
      have p4 := jumps_mod_two he w4
      rw [hseam] at pu
      generalize u ⟨0, by omega⟩ = u0 at pu ⊢
      generalize w3 ⟨0, by omega⟩ = w30 at pu p3 ⊢
      generalize w3 ⟨c - 1, by omega⟩ = w31 at p3 ⊢
      generalize w4 ⟨0, by omega⟩ = w40 at p4 ⊢
      generalize w4 ⟨e - 1, by omega⟩ = w41 at p4 ⊢
      fin_cases u0 <;> fin_cases w30 <;> fin_cases w31 <;> fin_cases w40 <;> fin_cases w41 <;>
        simp at pu p3 p4 ⊢ <;> omega
    rw [hj_s, hdiv_eq]
  · simp [hseam]

/-- Reusable middle-block factorization lemma: summing `±1` over `v : Fin b → Fin 2` for
`wt_rest + wt v ≤ d ∧ (j_rest + jumps v) / 2 = m` with endpoint bits `(p, r)` reduces to
`∑ r2, ∑ w2, [wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2 ∧ p = r] * (if r = 1 then 1 else -1) * B b r2 w2`. -/
private lemma sum_middle_block {b : ℕ} (hb : 1 ≤ b) (m d wt_rest j_rest : ℕ) (p r : Fin 2) :
    (∑ v : Fin b → Fin 2,
      if wt_rest + wt v ≤ d ∧ (j_rest + jumps v) / 2 = m then
        (if p = v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ = r then (1 : ℤ)
         else if p ≠ v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ ≠ r then -1
         else 0)
      else 0) =
    ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
      if wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2 ∧ p = r then
        (if r = 1 then (1 : ℤ) else -1) * B b r2 w2
      else 0 := by
  let g : (Fin b → Fin 2) → ℤ := fun v =>
    if wt_rest + wt v ≤ d ∧ (j_rest + jumps v) / 2 = m then
      (if p = v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ = r then (1 : ℤ)
       else if p ≠ v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ ≠ r then -1
       else 0)
    else 0
  have hodd_zero : ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1), g v = 0 := by
    let S := Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1)
    have hSmem : ∀ v ∈ S, revWord v ∈ S := by
      intro v hv; rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, by rw [revWord_apply, jumps_rev]; exact hv.2⟩
    have hSneg : ∀ v ∈ S, g (revWord v) = - g v := by
      intro v hv
      have hpv := jumps_mod_two hb v
      have hodd : jumps v % 2 = 1 := (Finset.mem_filter.mp hv).2
      have hne : v ⟨0, by omega⟩ ≠ v ⟨b - 1, by omega⟩ := by
        intro heq; rw [heq] at hpv; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hpv; omega
      have hr0 : (⟨0, by omega⟩ : Fin b).rev = ⟨b - 1, by omega⟩ := by ext; simp [Fin.rev]
      have hr1 : (⟨b - 1, by omega⟩ : Fin b).rev = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
      dsimp only [g]
      simp only [revWord_apply, wt_rev, jumps_rev, hr0, hr1]
      by_cases hc : wt_rest + wt v ≤ d ∧ (j_rest + jumps v) / 2 = m
      · rw [if_pos hc, if_pos hc]
        generalize v ⟨0, by omega⟩ = q1 at hne ⊢; generalize v ⟨b - 1, by omega⟩ = q2 at hne ⊢
        fin_cases p <;> fin_cases r <;> fin_cases q1 <;> fin_cases q2 <;> simp_all
      · rw [if_neg hc, if_neg hc, neg_zero]
    have hbij : ∑ v ∈ S, g v = ∑ v ∈ S, - g v :=
      Finset.sum_nbij (fun v => revWord v) hSmem
        (fun _ _ _ _ h => revWord.injective h)
        (fun y hy => ⟨revWord y, Finset.mem_coe.mpr (hSmem y (Finset.mem_coe.mp hy)), revWord.right_inv y⟩)
        (fun v hv => by linarith [hSneg v hv])
    rw [Finset.sum_neg_distrib] at hbij
    linarith
  have hsplit_v : ∑ v : Fin b → Fin 2, g v =
      ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0), g v := by
    have hun : Finset.univ = (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0)) ∪
        (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1)) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    have hdj : Disjoint (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0))
        (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    calc ∑ v : Fin b → Fin 2, g v
        = ∑ v ∈ (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0)) ∪
            (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1)), g v := by rw [← hun]
      _ = (∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0), g v) +
          (∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 1), g v) :=
          Finset.sum_union hdj
      _ = _ := by rw [hodd_zero, add_zero]
  change ∑ v : Fin b → Fin 2, g v = _
  rw [hsplit_v]
  have heven_eq : ∀ r2 ∈ range (m + 1), ∀ w2 ∈ range (b + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2), g v) =
      if wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2 ∧ p = r then
        (if r = 1 then (1 : ℤ) else -1) * B b r2 w2
      else 0 := by
    intro r2 hr2 w2 _
    have hr2m : r2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr2)
    have hcond : ∀ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2),
        (wt_rest + wt v ≤ d ∧ (j_rest + jumps v) / 2 = m) ↔
        (wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2) := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      rw [hv'.1, hv'.2]; omega
    by_cases hc0 : wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2
    · have hsub : ∀ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2),
          g v =
          if p = r then
            (if r = 1 then (1 : ℤ) else -1) * (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1)
          else 0 := by
        intro v hv
        dsimp only [g]
        rw [if_pos ((hcond v hv).mpr hc0)]
        have hpv := jumps_mod_two hb v
        rw [(Finset.mem_filter.mp hv).2.2] at hpv
        have hveq : v ⟨0, by omega⟩ = v ⟨b - 1, by omega⟩ := by
          by_contra hne; simp [hne] at hpv
        rw [← hveq]
        generalize v ⟨0, by omega⟩ = q
        fin_cases p <;> fin_cases r <;> fin_cases q <;> decide
      rw [Finset.sum_congr rfl hsub]
      by_cases hseam : p = r
      · simp_rw [if_pos hseam]
        have hcond_all : wt_rest + w2 ≤ d ∧ j_rest / 2 = m - r2 ∧ p = r := ⟨hc0.1, hc0.2, hseam⟩
        rw [if_pos hcond_all, ← Finset.mul_sum]
        congr 1
        have hS1 := (cntEnd_formulas b hb r2 w2).1
        have hS0 := cntEnd_00 (L := b) (r := r2) (w := w2) hb
        unfold B; rw [← hS1, ← hS0]; unfold cntEnd
        let Sv := Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2)
        have hpart : Sv = (Sv.filter (fun v => v ⟨0, by omega⟩ = 1)) ∪
            (Sv.filter (fun v => v ⟨0, by omega⟩ = 0)) := by
          ext v; simp only [Sv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize v ⟨0, by omega⟩ = q; fin_cases q <;> tauto
        have hdisj : Disjoint (Sv.filter (fun v => v ⟨0, by omega⟩ = 1))
            (Sv.filter (fun v => v ⟨0, by omega⟩ = 0)) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact absurd e2 (by decide)
        have hf1 : Sv.filter (fun v => v ⟨0, by omega⟩ = 1) =
            Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2 ∧
              v ⟨0, by omega⟩ = 1 ∧ v ⟨b - 1, by omega⟩ = 1) := by
          ext v; simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hw, hj⟩, h0⟩
            have hp := jumps_mod_two hb v; rw [hj] at hp
            have heq : v ⟨0, by omega⟩ = v ⟨b - 1, by omega⟩ := by by_contra hne; simp [hne] at hp
            exact ⟨hw, hj, h0, heq ▸ h0⟩
          · rintro ⟨hw, hj, h0, _⟩; exact ⟨⟨hw, hj⟩, h0⟩
        have hf0 : Sv.filter (fun v => v ⟨0, by omega⟩ = 0) =
            Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2 ∧
              v ⟨0, by omega⟩ = 0 ∧ v ⟨b - 1, by omega⟩ = 0) := by
          ext v; simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hw, hj⟩, h0⟩
            have hp := jumps_mod_two hb v; rw [hj] at hp
            have heq : v ⟨0, by omega⟩ = v ⟨b - 1, by omega⟩ := by by_contra hne; simp [hne] at hp
            exact ⟨hw, hj, h0, heq ▸ h0⟩
          · rintro ⟨hw, hj, h0, _⟩; exact ⟨⟨hw, hj⟩, h0⟩
        change ∑ v ∈ Sv, (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) = _
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        have ha1 : ∑ v ∈ Sv.filter (fun v => v ⟨0, by omega⟩ = 1),
            (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) =
            ((Sv.filter (fun v => v ⟨0, by omega⟩ = 1)).card : ℤ) := by
          rw [Finset.sum_congr rfl (fun v hv => by rw [if_pos (Finset.mem_filter.mp hv).2])]; simp
        have ha0 : ∑ v ∈ Sv.filter (fun v => v ⟨0, by omega⟩ = 0),
            (if v ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) =
            - ((Sv.filter (fun v => v ⟨0, by omega⟩ = 0)).card : ℤ) := by
          rw [Finset.sum_congr rfl (fun v hv => by
            have : v ⟨0, by omega⟩ ≠ 1 := by rw [(Finset.mem_filter.mp hv).2]; decide
            rw [if_neg this])]; simp
        rw [ha1, ha0, hf1, hf0]; ring
      · simp [hseam]
    · rw [if_neg (by tauto)]
      apply Finset.sum_eq_zero; intro v hv
      dsimp only [g]
      rw [if_neg (fun h => hc0 ((hcond v hv).mp h))]
  symm
  rw [Finset.sum_congr rfl (fun r2 hr2 => Finset.sum_congr rfl (fun w2 hw2 => (heven_eq r2 hr2 w2 hw2).symm))]
  have hcol_w2 : ∀ r2 ∈ range (m + 1),
      (∑ w2 ∈ range (b + 1),
        ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2), g v) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v = 2 * r2), g v := by
    intro r2 _
    have hf : ∀ w2, (Finset.univ.filter (fun v : Fin b → Fin 2 => wt v = w2 ∧ jumps v = 2 * r2)) =
        (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v = 2 * r2)).filter (fun v => wt v = w2) := by
      intro w2; ext v; simp [and_comm]
    simp_rw [hf]
    exact Finset.sum_fiberwise_of_maps_to
      (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le v))) _
  rw [Finset.sum_congr rfl hcol_w2]
  have hf2 : ∀ r2 ∈ range (m + 1),
      (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v = 2 * r2)) =
      (Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0 ∧ jumps v / 2 ≤ m)).filter
        (fun v => jumps v / 2 = r2) := by
    intro r2 hr2; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr2); omega
  rw [Finset.sum_congr rfl (fun r2 hr2 => by rw [hf2 r2 hr2])]
  rw [Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun v : Fin b → Fin 2 => jumps v % 2 = 0 ∧ jumps v / 2 ≤ m))
    (t := range (m + 1)) (g := fun v => jumps v / 2)
    (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2.2))]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, hv.2.1⟩
  · intro v hv
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hv
    have hgt : m < jumps v / 2 := by
      by_contra hle; exact hv.2 ⟨Finset.mem_univ _, hv.1.2, by omega⟩
    dsimp only [g]
    rw [if_neg (by omega)]

private lemma seam_diff_odd (J m : ℕ) (p q1 q2 r : Fin 2) :
    (if J + (if p ≠ q1 then 1 else 0) + (if q2 ≠ r then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
    (if J + (if p = q1 then 1 else 0) + (if q2 = r then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) =
    if J / 2 = m then
      (if p = q1 ∧ q2 = r then 1 else if p ≠ q1 ∧ q2 ≠ r then -1 else 0)
    else 0 := by
  by_cases h1 : p = q1 <;> by_cases h2 : q2 = r <;> simp [h1, h2] <;> split_ifs <;> omega

/-- Case `jumps y = 2`, `k` odd (`k = 2*m + 1`): `y = 1^a 0^b 1^c`. -/
private lemma case_jumps_two_odd {a b c m d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * d < a + b + c) :
    volume (a + b + c) (2 * m + 1) d
      (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
        (fun _ : Fin c => (1 : Fin 2))) ≤
    volume (a + b + c) (2 * m + 1) d (fun _ => 1) := by
  let y := Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
    (fun _ : Fin c => (1 : Fin 2))
  -- Map `x = (u, v, w) ∈ B(y, d)` by flipping `v` so both sums are over `wt u + wt v + wt w ≤ d`:
  have hvol_y : (volume (a + b + c) (2 * m + 1) d y : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w : Fin c → Fin 2,
        if wt u + wt v + wt w ≤ d ∧
           jumps u + jumps v + jumps w +
             (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    rw [← Equiv.sum_comp (flipWord (L := b))]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    simp only [flipWord_apply]
    have hhd : hammingDist (Fin.append (Fin.append u (fun i => v i + 1)) w) y = wt u + wt v + wt w := by
      rw [hammingDist_append, hammingDist_append, ← wt_eq_hammingDist_one u, ← wt_eq_hammingDist_one w]
      congr 2; unfold hammingDist wt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize v i = p; fin_cases p <;> decide
    have hjp : jumps (Fin.append (Fin.append u (fun i => v i + 1)) w) = jumps u + jumps v + jumps w +
        (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) := by
      rw [jumps_append (by omega) hc, jumps_append ha hb, jumps_complement]
      have hlast : Fin.append u (fun i => v i + 1) ⟨a + b - 1, by omega⟩ = v ⟨b - 1, by omega⟩ + 1 := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hlast]
      have h1 : (u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ + 1) ↔ (u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩) := by
        generalize u ⟨a - 1, by omega⟩ = p; generalize v ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      have h2 : (v ⟨b - 1, by omega⟩ + 1 ≠ w ⟨0, by omega⟩) ↔ (v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩) := by
        generalize v ⟨b - 1, by omega⟩ = p; generalize w ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      simp only [h1, h2]; omega
    simp only [hhd, hjp]
    by_cases h1 : wt u + wt v + wt w ≤ d <;>
      by_cases h2 : jumps u + jumps v + jumps w + (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 <;>
      simp [h1, h2]
  have hvol_1 : (volume (a + b + c) (2 * m + 1) d (fun _ => 1) : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w : Fin c → Fin 2,
        if wt u + wt v + wt w ≤ d ∧
           jumps u + jumps v + jumps w +
             (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    have hhd : hammingDist (Fin.append (Fin.append u v) w) (fun _ => 1) = wt u + wt v + wt w := by
      rw [← wt_eq_hammingDist_one, wt_append, wt_append]
    have hjp : jumps (Fin.append (Fin.append u v) w) = jumps u + jumps v + jumps w +
        (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) := by
      rw [jumps_append (by omega) hc, jumps_append ha hb]
      have hlast : Fin.append u v ⟨a + b - 1, by omega⟩ = v ⟨b - 1, by omega⟩ := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hlast]; omega
    simp only [hhd, hjp]
    by_cases h1 : wt u + wt v + wt w ≤ d <;>
      by_cases h2 : jumps u + jumps v + jumps w + (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 <;>
      simp [h1]
  -- Subtract `hvol_1 - hvol_y` and apply `sum_middle_block`!
  have hdiff_nn : 0 ≤ (volume (a + b + c) (2 * m + 1) d (fun _ => 1) : ℤ) -
      (volume (a + b + c) (2 * m + 1) d y : ℤ) := by
    rw [hvol_1, hvol_y, ← Finset.sum_sub_distrib]
    have hpt : ∀ u : Fin a → Fin 2, ∀ v : Fin b → Fin 2, ∀ w : Fin c → Fin 2,
        (if wt u + wt v + wt w ≤ d ∧
           jumps u + jumps v + jumps w +
             (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
        (if wt u + wt v + wt w ≤ d ∧
           jumps u + jumps v + jumps w +
             (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) =
        if (wt u + wt w) + wt v ≤ d ∧ ((jumps u + jumps w) + jumps v) / 2 = m then
          (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then (1 : ℤ)
           else if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then -1
           else 0)
        else 0 := by
      intro u v w
      have hw' : (wt u + wt w) + wt v ≤ d ↔ wt u + wt v + wt w ≤ d := by omega
      have hj' : ((jumps u + jumps w) + jumps v) / 2 = (jumps u + jumps v + jumps w) / 2 := by
        congr 1; omega
      by_cases hw : wt u + wt v + wt w ≤ d
      · simp only [hw, hw', true_and, hj']
        exact seam_diff_odd (jumps u + jumps v + jumps w) m
          (u ⟨a - 1, by omega⟩) (v ⟨0, by omega⟩) (v ⟨b - 1, by omega⟩) (w ⟨0, by omega⟩)
      · simp [hw, hw']
    have hstep1 : (∑ u : Fin a → Fin 2, ((∑ v : Fin b → Fin 2, ∑ w : Fin c → Fin 2,
          if wt u + wt v + wt w ≤ d ∧
             jumps u + jumps v + jumps w +
               (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
        (∑ v : Fin b → Fin 2, ∑ w : Fin c → Fin 2,
          if wt u + wt v + wt w ≤ d ∧
             jumps u + jumps v + jumps w +
               (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0))) =
        ∑ u : Fin a → Fin 2, ∑ w : Fin c → Fin 2, ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
          if wt u + wt w + w2 ≤ d ∧ (jumps u + jumps w) / 2 = m - r2 ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
            (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2
          else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ v : Fin b → Fin 2,
          (∑ w : Fin c → Fin 2, if wt u + wt v + wt w ≤ d ∧
             jumps u + jumps v + jumps w +
               (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
          (∑ w : Fin c → Fin 2, if wt u + wt v + wt w ≤ d ∧
             jumps u + jumps v + jumps w +
               (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) =
          ∑ w : Fin c → Fin 2,
            if (wt u + wt w) + wt v ≤ d ∧ ((jumps u + jumps w) + jumps v) / 2 = m then
              (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ = w ⟨0, by omega⟩ then (1 : ℤ)
               else if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then -1
               else 0)
            else 0 := by
        intro v; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun w _ => hpt u v w)
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      exact sum_middle_block hb m d (wt u + wt w) (jumps u + jumps w) (u ⟨a - 1, by omega⟩) (w ⟨0, by omega⟩)
    rw [hstep1]
    -- Swap `r2, w2` outside `(u, w)` and recognize `G_ac a c (m - r2) w'`!
    have hreord : (∑ u : Fin a → Fin 2, ∑ w : Fin c → Fin 2, ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
          if wt u + wt w + w2 ≤ d ∧ (jumps u + jumps w) / 2 = m - r2 ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
            (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2
          else 0) =
        ∑ r2 ∈ range (m + 1), ∑ w' ∈ range (a + c + 1), ∑ w2 ∈ range (b + 1),
          if w' + w2 ≤ d then G_ac a c (m - r2) w' * B b r2 w2 else 0 := by
      -- Pull `r2` and `w2` out to the front first:
      have hp1 : ∀ u : Fin a → Fin 2,
          (∑ w : Fin c → Fin 2, ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
            if wt u + wt w + w2 ≤ d ∧ (jumps u + jumps w) / 2 = m - r2 ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
              (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0) =
          ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1), ∑ w : Fin c → Fin 2,
            if wt u + wt w + w2 ≤ d ∧ (jumps u + jumps w) / 2 = m - r2 ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
              (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
        intro u
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r2 _; exact Finset.sum_comm
      simp_rw [hp1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r2 _
      rw [Finset.sum_comm]
      -- Match `∑ w2, ∑ u, ∑ w` with `∑ w', ∑ w2`:
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w2 _
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (a + c) → Fin 2)))
        (t := range (a + c + 1)) (g := fun s => wt s)
        (f := fun s =>
          if wt s + w2 ≤ d ∧ jumps s / 2 = m - r2 ∧ s ⟨a - 1, by omega⟩ = s ⟨a, by omega⟩ then
            (if s ⟨a, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0)
        (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le s)))
      have hLHS_eq : (∑ u : Fin a → Fin 2, ∑ w : Fin c → Fin 2,
            if wt u + wt w + w2 ≤ d ∧ (jumps u + jumps w) / 2 = m - r2 ∧ u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩ then
              (if w ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0) =
          ∑ s : Fin (a + c) → Fin 2,
            if wt s + w2 ≤ d ∧ jumps s / 2 = m - r2 ∧ s ⟨a - 1, by omega⟩ = s ⟨a, by omega⟩ then
              (if s ⟨a, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
        rw [sum_append_equiv]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro w _
        have h1 : Fin.append u w ⟨a - 1, by omega⟩ = u ⟨a - 1, by omega⟩ := by
          have : (⟨a - 1, by omega⟩ : Fin (a + c)) = Fin.castAdd c ⟨a - 1, by omega⟩ := rfl
          rw [this, Fin.append_left]
        have h2 : Fin.append u w ⟨a, by omega⟩ = w ⟨0, by omega⟩ := by
          have : (⟨a, by omega⟩ : Fin (a + c)) = Fin.natAdd a ⟨0, by omega⟩ := by ext; simp
          rw [this, Fin.append_right]
        rw [wt_append, jumps_append ha hc, h1, h2]
        by_cases heq : u ⟨a - 1, by omega⟩ = w ⟨0, by omega⟩
        · simp [heq]
        · simp [heq]
      rw [hLHS_eq, ← hfib]
      apply Finset.sum_congr rfl; intro w' _
      rw [G_ac_eq_word_sum ha hc (m - r2) w']
      by_cases hwd : w' + w2 ≤ d
      · rw [if_pos hwd, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro s _
        by_cases hw : wt s = w'
        · subst hw; simp [hwd]
        · simp [hw]
      · rw [if_neg hwd]
        apply Finset.sum_eq_zero; intro s hs
        rw [Finset.mem_filter] at hs
        rw [hs.2, if_neg (by tauto)]
    rw [hreord]
    apply Finset.sum_nonneg
    intro r2 _
    exact antisym_pair_sum_nonneg (isAntiSym_G_ac ha hc (m - r2)) (isAntiSym_B b r2) (by omega)
  exact Int.ofNat_le.mp (by linarith [hdiff_nn])


/-- Reordering helper for `case_jumps_three_odd`: identifies the triple sum over `(u, w3, w4)`
with the `G_ac (a + e) c (m - r2)` convolution via `G_prime_eq_G_ac`. -/
private lemma case_jumps_three_odd_reord {a b c e m d : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 ≤ e) :
    (∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
      ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
        if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
           (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
           u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
          (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2
        else 0) =
    ∑ r2 ∈ range (m + 1), ∑ w' ∈ range (a + e + c + 1), ∑ w2 ∈ range (b + 1),
      if w' + w2 ≤ d then G_ac (a + e) c (m - r2) w' * B b r2 w2 else 0 := by
  have pull1 : ∀ (u : Fin a → Fin 2) (w3 : Fin c → Fin 2), (∑ w4 : Fin e → Fin 2, ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
        if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
           (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
           u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
          (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0) =
      ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1), ∑ w4 : Fin e → Fin 2,
        if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
           (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
           u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
          (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
    intro u w3; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r2 _; exact Finset.sum_comm
  simp_rw [pull1]
  have pull2 : ∀ (u : Fin a → Fin 2), (∑ w3 : Fin c → Fin 2, ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1), ∑ w4 : Fin e → Fin 2,
        if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
           (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
           u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
          (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0) =
      ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1), ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
        if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
           (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
           u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
          (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
    intro u; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r2 _; exact Finset.sum_comm
  simp_rw [pull2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r2 _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w2 _
  symm
  calc ∑ w' ∈ range (a + e + c + 1), (if w' + w2 ≤ d then G_ac (a + e) c (m - r2) w' * B b r2 w2 else 0)
      = ∑ w' ∈ range (a + e + c + 1),
          ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
            if wt u + wt w3 + (e - wt w4) = w' ∧ w' + w2 ≤ d ∧
               (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
               u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
              (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
        apply Finset.sum_congr rfl; intro w' _
        rw [← G_prime_eq_G_ac ha hc he (m - r2) w']
        by_cases hwd : w' + w2 ≤ d
        · rw [if_pos hwd, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro w3 _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro w4 _
          by_cases hc1 : wt u + wt w3 + (e - wt w4) = w' ∧
              (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
              u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩
          · simp [hc1, hwd]
          · have hc2 : ¬(wt u + wt w3 + (e - wt w4) = w' ∧ w' + w2 ≤ d ∧
                (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
                u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩) := by tauto
            rw [if_neg hc1, if_neg hc2, zero_mul]
        · rw [if_neg hwd]; symm
          apply Finset.sum_eq_zero; intro u _
          apply Finset.sum_eq_zero; intro w3 _
          apply Finset.sum_eq_zero; intro w4 _
          rw [if_neg (by tauto)]
    _ = ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
          ∑ w' ∈ range (a + e + c + 1),
            if wt u + wt w3 + (e - wt w4) = w' ∧ w' + w2 ≤ d ∧
               (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
               u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
              (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2 else 0 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w3 _
        exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro w3 _
        apply Finset.sum_congr rfl; intro w4 _
        rw [Finset.sum_eq_single (wt u + wt w3 + (e - wt w4))]
        · simp
        · intro w' _ hne; rw [if_neg (by tauto)]
        · intro hnot; exfalso; apply hnot
          have h1 := wt_le u; have h2 := wt_le w3
          exact Finset.mem_range.mpr (by omega)

/-- Case `jumps y = 3`, `k` odd (`k = 2*m + 1`): `y = 1^a 0^b 1^c 0^e`. -/
private lemma case_jumps_three_odd {a b c e m d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hd : 2 * d < a + b + c + e) :
    volume (a + b + c + e) (2 * m + 1) d
      (Fin.append (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
        (fun _ : Fin c => (1 : Fin 2))) (fun _ : Fin e => (0 : Fin 2))) ≤
    volume (a + b + c + e) (2 * m + 1) d (fun _ => 1) := by
  let y := Fin.append (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
    (fun _ : Fin c => (1 : Fin 2))) (fun _ : Fin e => (0 : Fin 2))
  let y' := Fin.append (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (1 : Fin 2)))
    (fun _ : Fin c => (1 : Fin 2))) (fun _ : Fin e => (0 : Fin 2))
  -- First, `volume y' = volume 1` by `case_jumps_one` (`k` odd)!
  have hy'_eq_1 : volume (a + b + c + e) (2 * m + 1) d y' =
      volume (a + b + c + e) (2 * m + 1) d (fun _ => 1) := by
    have hy'comp : (fun i => y' i + 1) =
        Fin.append (fun _ : Fin (a + b + c) => (0 : Fin 2)) (fun _ : Fin e => (1 : Fin 2)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [y', Fin.append_left]
        refine Fin.addCases (fun j2 => ?_) (fun j2 => ?_) j
        · simp only [Fin.append_left]
          refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j2
        · simp
      · simp [y', Fin.append_right]
    rw [← volume_complement, hy'comp]
    exact (case_jumps_one (a := a + b + c) (b := e) (by omega) he (by omega)).2 (by omega)
  rw [← hy'_eq_1]
  -- Now prove `0 ≤ vol(y') - vol(y)` by flipping block `b` (`v ↦ v + 1`) and applying `G_prime_eq_G_ac`!
  have hvol_y : (volume (a + b + c + e) (2 * m + 1) d y : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
        if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
           jumps u + jumps v + jumps w3 + jumps w4 +
             (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
             (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    rw [← Equiv.sum_comp (flipWord (L := b))]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w3 _
    apply Finset.sum_congr rfl; intro w4 _
    simp only [flipWord_apply]
    have hhd : hammingDist (Fin.append (Fin.append (Fin.append u (fun i => v i + 1)) w3) w4) y =
        wt u + wt v + wt w3 + (e - wt w4) := by
      rw [hammingDist_append, hammingDist_append, hammingDist_append,
        ← wt_eq_hammingDist_one u, ← wt_eq_hammingDist_one w3]
      have hv1 : hammingDist (fun i => v i + 1) (fun _ => 0) = wt v := by
        unfold hammingDist wt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize v i = p; fin_cases p <;> decide
      have hw4' : hammingDist w4 (fun _ => 0) = e - wt w4 := by
        rw [← wt_complement w4]; unfold hammingDist wt; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; generalize w4 i = p; fin_cases p <;> decide
      rw [hv1, hw4']
    have hjp : jumps (Fin.append (Fin.append (Fin.append u (fun i => v i + 1)) w3) w4) =
        jumps u + jumps v + jumps w3 + jumps w4 +
          (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
          (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
          (if v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then 1 else 0) := by
      rw [jumps_append (by omega) he, jumps_append (by omega) hc, jumps_append ha hb, jumps_complement]
      have hl1 : Fin.append u (fun i => v i + 1) ⟨a + b - 1, by omega⟩ = v ⟨b - 1, by omega⟩ + 1 := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      have hl2 : Fin.append (Fin.append u (fun i => v i + 1)) w3 ⟨a + b + c - 1, by omega⟩ = w3 ⟨c - 1, by omega⟩ := by
        have : (⟨a + b + c - 1, by omega⟩ : Fin (a + b + c)) = Fin.natAdd (a + b) ⟨c - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hl1, hl2]
      have h1 : (u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ + 1) ↔ (u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩) := by
        generalize u ⟨a - 1, by omega⟩ = p; generalize v ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      have h2 : (v ⟨b - 1, by omega⟩ + 1 ≠ w3 ⟨0, by omega⟩) ↔ (v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩) := by
        generalize v ⟨b - 1, by omega⟩ = p; generalize w3 ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      simp only [h1, h2]; omega
    simp only [hhd, hjp]
    by_cases h1 : wt u + wt v + wt w3 + (e - wt w4) ≤ d <;>
      by_cases h2 : jumps u + jumps v + jumps w3 + jumps w4 +
        (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
        (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 <;>
      simp [h1]
  have hvol_y' : (volume (a + b + c + e) (2 * m + 1) d y' : ℤ) =
      ∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
        if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
           jumps u + jumps v + jumps w3 + jumps w4 +
             (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
             (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
             (if v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w3 _
    apply Finset.sum_congr rfl; intro w4 _
    have hhd : hammingDist (Fin.append (Fin.append (Fin.append u v) w3) w4) y' =
        wt u + wt v + wt w3 + (e - wt w4) := by
      rw [hammingDist_append, hammingDist_append, hammingDist_append,
        ← wt_eq_hammingDist_one u, ← wt_eq_hammingDist_one v, ← wt_eq_hammingDist_one w3]
      congr 1
      rw [← wt_complement w4]; unfold hammingDist wt; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; generalize w4 i = p; fin_cases p <;> decide
    have hjp : jumps (Fin.append (Fin.append (Fin.append u v) w3) w4) =
        jumps u + jumps v + jumps w3 + jumps w4 +
          (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
          (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
          (if v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then 1 else 0) := by
      rw [jumps_append (by omega) he, jumps_append (by omega) hc, jumps_append ha hb]
      have hl1 : Fin.append u v ⟨a + b - 1, by omega⟩ = v ⟨b - 1, by omega⟩ := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      have hl2 : Fin.append (Fin.append u v) w3 ⟨a + b + c - 1, by omega⟩ = w3 ⟨c - 1, by omega⟩ := by
        have : (⟨a + b + c - 1, by omega⟩ : Fin (a + b + c)) = Fin.natAdd (a + b) ⟨c - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hl1, hl2]; omega
    rw [hhd, hjp]
    by_cases h1 : wt u + wt v + wt w3 + (e - wt w4) ≤ d <;>
      by_cases h2 : jumps u + jumps v + jumps w3 + jumps w4 +
        (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
        (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
        (if v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 <;>
      simp [h1]
  have hdiff_nn : 0 ≤ (volume (a + b + c + e) (2 * m + 1) d y' : ℤ) -
      (volume (a + b + c + e) (2 * m + 1) d y : ℤ) := by
    rw [hvol_y', hvol_y]
    -- Subtract pointwise and push `v` inside `(u, w3, w4)`:
    have hsub : (∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
          if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
             jumps u + jumps v + jumps w3 + jumps w4 +
               (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
               (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
        (∑ u : Fin a → Fin 2, ∑ v : Fin b → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
          if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
             jumps u + jumps v + jumps w3 + jumps w4 +
               (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
               (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
               (if v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) =
        ∑ u : Fin a → Fin 2, ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
          ∑ r2 ∈ range (m + 1), ∑ w2 ∈ range (b + 1),
            if (wt u + wt w3 + (e - wt w4)) + w2 ≤ d ∧
               (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 = m - r2 ∧
               u ⟨a - 1, by omega⟩ = w3 ⟨0, by omega⟩ then
              (if w3 ⟨0, by omega⟩ = 1 then (1 : ℤ) else -1) * B b r2 w2
            else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ v : Fin b → Fin 2,
          (∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
            if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
               jumps u + jumps v + jumps w3 + jumps w4 +
                 (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
                 (if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ then 1 else 0) +
                 (if v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) -
          (∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
            if wt u + wt v + wt w3 + (e - wt w4) ≤ d ∧
               jumps u + jumps v + jumps w3 + jumps w4 +
                 (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0) +
                 (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ then 1 else 0) +
                 (if v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then 1 else 0) ≤ 2 * m + 1 then (1 : ℤ) else 0) =
          ∑ w3 : Fin c → Fin 2, ∑ w4 : Fin e → Fin 2,
            if (wt u + wt w3 + (e - wt w4)) + wt v ≤ d ∧
               ((jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) + jumps v) / 2 = m then
              (if u ⟨a - 1, by omega⟩ = v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ = w3 ⟨0, by omega⟩ then (1 : ℤ)
               else if u ⟨a - 1, by omega⟩ ≠ v ⟨0, by omega⟩ ∧ v ⟨b - 1, by omega⟩ ≠ w3 ⟨0, by omega⟩ then -1
               else 0)
            else 0 := by
        intro v
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w3 _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w4 _
        have hw' : (wt u + wt w3 + (e - wt w4)) + wt v ≤ d ↔ wt u + wt v + wt w3 + (e - wt w4) ≤ d := by omega
        have hj' : ((jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) + jumps v) / 2 =
            (jumps u + jumps v + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0)) / 2 := by
          congr 1; omega
        by_cases hw : wt u + wt v + wt w3 + (e - wt w4) ≤ d
        · simp only [hw, hw', true_and, hj']
          exact seam_diff_odd
            (jumps u + jumps v + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0))
            m (u ⟨a - 1, by omega⟩) (v ⟨0, by omega⟩) (v ⟨b - 1, by omega⟩) (w3 ⟨0, by omega⟩)
        · simp [hw, hw']
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w3 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w4 _
      exact sum_middle_block hb m d (wt u + wt w3 + (e - wt w4))
        (jumps u + jumps w3 + jumps w4 + (if w3 ⟨c - 1, by omega⟩ ≠ w4 ⟨0, by omega⟩ then 1 else 0))
        (u ⟨a - 1, by omega⟩) (w3 ⟨0, by omega⟩)
    rw [hsub, case_jumps_three_odd_reord ha hc he]
    apply Finset.sum_nonneg; intro r2 _
    exact antisym_pair_sum_nonneg (isAntiSym_G_ac (by omega) hc (m - r2)) (isAntiSym_B b r2) (by omega)
  exact Int.ofNat_le.mp (by linarith [hdiff_nn])

/-- Combined pair-difference function for two blocks `(a, c)` with jump counts `(j1, j3)`:
`P_pair a c j1 j3 u = ∑_{w1 + w3 = u} (p(a, j1, w1) p(c, j3, w3) - q(a, j1, w1) q(c, j3, w3))`. -/
private def P_pair (a c j1 j3 u : ℕ) : ℤ :=
  if j1 % 2 = 0 ∧ j3 % 2 = 0 then F_EE a c (j1 / 2) (j3 / 2) u
  else if j1 % 2 = 0 ∧ j3 % 2 = 1 then F_BO a c (j1 / 2) (j3 / 2) u
  else if j1 % 2 = 1 ∧ j3 % 2 = 0 then F_OB a c (j1 / 2) (j3 / 2) u
  else 0

private lemma isAntiSym_P_pair {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (j1 j3 : ℕ) :
    IsAntiSym (a + c) (P_pair a c j1 j3) := by
  unfold P_pair
  split_ifs
  · exact isAntiSym_F_EE ha hc (j1 / 2) (j3 / 2)
  · exact isAntiSym_F_BO a c (j1 / 2) (j3 / 2)
  · exact isAntiSym_F_OB a c (j1 / 2) (j3 / 2)
  · exact isAntiSym_zero (a + c)

private def wt4Bit (jeven : Bool) (e1 s2 e2 s3 e3 s4 : Fin 2) : ℤ :=
  let S := (if e1 ≠ s2 then 1 else 0) + (if e2 ≠ s3 then 1 else 0) + (if e3 ≠ s4 then 1 else 0)
  if jeven then (if S = 0 then 1 else if S = 3 then -1 else 0)
  else (if S ≤ 1 then 1 else -1)

private lemma four_block_alg (p1 p2 p3 p4 : Bool)
    (e1_1 e0_1 o_1 e1_2 e0_2 o_2 e1_3 e0_3 o_3 e1_4 e0_4 o_4 : ℤ) :
    let jeven : Bool := (!(p1 ^^ p2 ^^ p3 ^^ p4))
    let c (p : Bool) (e1 e0 o : ℤ) (s e : Fin 2) : ℤ :=
      if p then (if s = 1 ∧ e = 1 then e1 else if s = 0 ∧ e = 0 then e0 else 0)
      else (if s ≠ e then o else 0)
    let p_ (p : Bool) (e1 o : ℤ) : ℤ := if p then e1 else o
    let q_ (p : Bool) (e0 o : ℤ) : ℤ := if p then e0 else o
    (∑ a1 : Fin 2 × Fin 2, ∑ a2 : Fin 2 × Fin 2, ∑ a3 : Fin 2 × Fin 2, ∑ a4 : Fin 2 × Fin 2,
      c p1 e1_1 e0_1 o_1 a1.1 a1.2 * c p2 e1_2 e0_2 o_2 a2.1 a2.2 *
      c p3 e1_3 e0_3 o_3 a3.1 a3.2 * c p4 e1_4 e0_4 o_4 a4.1 a4.2 *
      wt4Bit jeven a1.2 a2.1 a2.2 a3.1 a3.2 a4.1) =
    (if jeven then (1 : ℤ) else 2) *
    (p_ p1 e1_1 o_1 * p_ p3 e1_3 o_3 - q_ p1 e0_1 o_1 * q_ p3 e0_3 o_3) *
    (p_ p2 e1_2 o_2 * p_ p4 e1_4 o_4 - q_ p2 e0_2 o_2 * q_ p4 e0_4 o_4) := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, wt4Bit, Bool.xor_true, Bool.xor_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true,
      and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add,
      Nat.reduceEqDiff, Nat.reduceLeDiff]; ring)

/-- Pointwise 4-block factorization identity for fixed `(j1, j2, j3, j4, w1, w2, w3, w4)`:
for `J = j1 + j2 + j3 + j4`:
- when `J` is even, `(S = 0) - (S = 3)` equals `(p1 p3 - q1 q3) * (p2 p4 - q2 q4)`;
- when `J` is odd, `(S ≤ 1) - (S ≥ 2)` equals `2 * (p1 p3 - q1 q3) * (p2 p4 - q2 q4)`. -/
private lemma four_block_factor {a b c e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (j1 j2 j3 j4 w1 w2 w3 w4 : ℕ) :
    let wt4 (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2) (z4 : Fin e → Fin 2) : ℤ :=
      let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
               (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
               (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
      if (j1 + j2 + j3 + j4) % 2 = 0 then
        (if S = 0 then 1 else if S = 3 then -1 else 0)
      else
        (if S ≤ 1 then 1 else -1)
    let p (L j w : ℕ) : ℤ := if j % 2 = 0 then E1 L (j / 2) w else O L (j / 2) w
    let q (L j w : ℕ) : ℤ := if j % 2 = 0 then E0 L (j / 2) w else O L (j / 2) w
    (∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => wt z = w1 ∧ jumps z = j1),
      ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
        ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
          ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4),
            wt4 z1 z2 z3 z4) =
    (if (j1 + j2 + j3 + j4) % 2 = 0 then (1 : ℤ) else 2) *
    (p a j1 w1 * p c j3 w3 - q a j1 w1 * q c j3 w3) *
    (p b j2 w2 * p e j4 w4 - q b j2 w2 * q e j4 w4) := by
  dsimp only
  have hsplit_block : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ) (f : Fin 2 × Fin 2 → ℤ),
      (∑ z ∈ Finset.univ.filter (fun z : Fin L → Fin 2 => wt z = w ∧ jumps z = j),
        f (z ⟨0, by omega⟩, z ⟨L - 1, by omega⟩)) =
      ∑ a : Fin 2 × Fin 2, (cntEnd L j w hL a.1 a.2 : ℤ) * f a := by
    intro L hL j w f
    let S := Finset.univ.filter (fun z : Fin L → Fin 2 => wt z = w ∧ jumps z = j)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin 2 × Fin 2)))
      (g := fun z => (z ⟨0, by omega⟩, z ⟨L - 1, by omega⟩))
      (f := fun z => f (z ⟨0, by omega⟩, z ⟨L - 1, by omega⟩)) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro p _
    have hsub : S.filter (fun z => (z ⟨0, by omega⟩, z ⟨L - 1, by omega⟩) = p) =
        Finset.univ.filter (fun z : Fin L → Fin 2 =>
          wt z = w ∧ jumps z = j ∧ z ⟨0, by omega⟩ = p.1 ∧ z ⟨L - 1, by omega⟩ = p.2) := by
      ext z; simp [S, Prod.ext_iff, and_assoc]
    rw [hsub]
    have hconst : ∀ z ∈ Finset.univ.filter (fun z : Fin L → Fin 2 =>
          wt z = w ∧ jumps z = j ∧ z ⟨0, by omega⟩ = p.1 ∧ z ⟨L - 1, by omega⟩ = p.2),
        f (z ⟨0, by omega⟩, z ⟨L - 1, by omega⟩) = f p := by
      intro z hz; rcases p with ⟨s, t⟩
      simp only [(Finset.mem_filter.mp hz).2.2.2.1, (Finset.mem_filter.mp hz).2.2.2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
  have hcnt_eval : ∀ (L : ℕ) (hL : 1 ≤ L) (j w : ℕ) (s t : Fin 2),
      (cntEnd L j w hL s t : ℤ) =
      if decide (j % 2 = 0) then
        (if s = 1 ∧ t = 1 then E1 L (j / 2) w else if s = 0 ∧ t = 0 then E0 L (j / 2) w else 0)
      else (if s ≠ t then O L (j / 2) w else 0) := by
    intro L hL j w s t
    by_cases hp : j % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r := ⟨j / 2, by omega⟩
      have hd : 2 * r / 2 = r := by omega
      fin_cases s <;> fin_cases t
      · simp [hp, hd, cntEnd_00 hL]
      · simp [hp, cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 0 1 (by simp)]
      · simp [hp, cntEnd_eq_zero_of_bad_parity hL (j := 2 * r) (w := w) 1 0 (by simp)]
      · simp [hp, hd, (cntEnd_formulas L hL r w).1]
    · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
      have hd : (2 * r + 1) / 2 = r := by omega
      fin_cases s <;> fin_cases t
      · simp [cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 0 0 (by simp)]
      · simp [hd, cntEnd_01 hL]
      · simp [hd, (cntEnd_formulas L hL r w).2]
      · simp [cntEnd_eq_zero_of_bad_parity hL (j := 2 * r + 1) (w := w) 1 1 (by simp)]
  let jeven : Bool := decide ((j1 + j2 + j3 + j4) % 2 = 0)
  have hjeven : jeven = !(decide (j1 % 2 = 0) ^^ decide (j2 % 2 = 0) ^^ decide (j3 % 2 = 0) ^^ decide (j4 % 2 = 0)) := by
    dsimp only [jeven]
    by_cases h1 : j1 % 2 = 0 <;> by_cases h2 : j2 % 2 = 0 <;>
      by_cases h3 : j3 % 2 = 0 <;> by_cases h4 : j4 % 2 = 0 <;>
      simp [h1, h2, h3, h4] <;> omega
  have hwt_eq : ∀ (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2) (z4 : Fin e → Fin 2),
      (let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
       if (j1 + j2 + j3 + j4) % 2 = 0 then (if S = 0 then (1 : ℤ) else if S = 3 then -1 else 0)
       else (if S ≤ 1 then 1 else -1)) =
      wt4Bit jeven (z1 ⟨a - 1, by omega⟩) (z2 ⟨0, by omega⟩) (z2 ⟨b - 1, by omega⟩)
        (z3 ⟨0, by omega⟩) (z3 ⟨c - 1, by omega⟩) (z4 ⟨0, by omega⟩) := by
    intro z1 z2 z3 z4; unfold wt4Bit; dsimp only [jeven]; simp
  have hstep : (∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => wt z = w1 ∧ jumps z = j1),
      ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
        ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
          ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4),
            wt4Bit jeven (z1 ⟨a - 1, by omega⟩) (z2 ⟨0, by omega⟩) (z2 ⟨b - 1, by omega⟩)
              (z3 ⟨0, by omega⟩) (z3 ⟨c - 1, by omega⟩) (z4 ⟨0, by omega⟩)) =
      ∑ a1 : Fin 2 × Fin 2, ∑ a2 : Fin 2 × Fin 2, ∑ a3 : Fin 2 × Fin 2, ∑ a4 : Fin 2 × Fin 2,
        (cntEnd a j1 w1 ha a1.1 a1.2 : ℤ) * (cntEnd b j2 w2 hb a2.1 a2.2 : ℤ) *
        (cntEnd c j3 w3 hc a3.1 a3.2 : ℤ) * (cntEnd e j4 w4 he a4.1 a4.2 : ℤ) *
        wt4Bit jeven a1.2 a2.1 a2.2 a3.1 a3.2 a4.1 := by
    simp_rw [fun (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2) => hsplit_block e he j4 w4 (fun a4 =>
      wt4Bit jeven (z1 ⟨a - 1, by omega⟩) (z2 ⟨0, by omega⟩) (z2 ⟨b - 1, by omega⟩)
        (z3 ⟨0, by omega⟩) (z3 ⟨c - 1, by omega⟩) a4.1)]
    simp_rw [fun (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) => hsplit_block c hc j3 w3 (fun a3 =>
      ∑ a4 : Fin 2 × Fin 2, (cntEnd e j4 w4 he a4.1 a4.2 : ℤ) *
        wt4Bit jeven (z1 ⟨a - 1, by omega⟩) (z2 ⟨0, by omega⟩) (z2 ⟨b - 1, by omega⟩) a3.1 a3.2 a4.1)]
    simp_rw [fun (z1 : Fin a → Fin 2) => hsplit_block b hb j2 w2 (fun a2 =>
      ∑ a3 : Fin 2 × Fin 2, (cntEnd c j3 w3 hc a3.1 a3.2 : ℤ) *
        ∑ a4 : Fin 2 × Fin 2, (cntEnd e j4 w4 he a4.1 a4.2 : ℤ) *
          wt4Bit jeven (z1 ⟨a - 1, by omega⟩) a2.1 a2.2 a3.1 a3.2 a4.1)]
    rw [hsplit_block a ha j1 w1 (fun a1 =>
      ∑ a2 : Fin 2 × Fin 2, (cntEnd b j2 w2 hb a2.1 a2.2 : ℤ) *
        ∑ a3 : Fin 2 × Fin 2, (cntEnd c j3 w3 hc a3.1 a3.2 : ℤ) *
          ∑ a4 : Fin 2 × Fin 2, (cntEnd e j4 w4 he a4.1 a4.2 : ℤ) *
            wt4Bit jeven a1.2 a2.1 a2.2 a3.1 a3.2 a4.1)]
    apply Finset.sum_congr rfl; intro a1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a3 _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a4 _
    ring
  simp_rw [hwt_eq]
  rw [hstep]
  simp_rw [hcnt_eval]
  have halg := four_block_alg (decide (j1 % 2 = 0)) (decide (j2 % 2 = 0)) (decide (j3 % 2 = 0)) (decide (j4 % 2 = 0))
    (E1 a (j1 / 2) w1) (E0 a (j1 / 2) w1) (O a (j1 / 2) w1)
    (E1 b (j2 / 2) w2) (E0 b (j2 / 2) w2) (O b (j2 / 2) w2)
    (E1 c (j3 / 2) w3) (E0 c (j3 / 2) w3) (O c (j3 / 2) w3)
    (E1 e (j4 / 2) w4) (E0 e (j4 / 2) w4) (O e (j4 / 2) w4)
  dsimp only at halg
  rw [← hjeven] at halg
  rw [halg]
  simp [jeven]

private lemma P_pair_eq_double_sum (L1 L2 ja jb u : ℕ) :
    P_pair L1 L2 ja jb u =
    ∑ w1 ∈ range (L1 + 1), ∑ w2 ∈ range (L2 + 1),
      if w1 + w2 = u then
        ((if ja % 2 = 0 then E1 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
         (if jb % 2 = 0 then E1 L2 (jb / 2) w2 else O L2 (jb / 2) w2) -
         (if ja % 2 = 0 then E0 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
         (if jb % 2 = 0 then E0 L2 (jb / 2) w2 else O L2 (jb / 2) w2))
      else 0 := by
  have hinner : ∀ w1 ∈ range (L1 + 1),
      (∑ w2 ∈ range (L2 + 1),
        if w1 + w2 = u then
          ((if ja % 2 = 0 then E1 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
           (if jb % 2 = 0 then E1 L2 (jb / 2) w2 else O L2 (jb / 2) w2) -
           (if ja % 2 = 0 then E0 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
           (if jb % 2 = 0 then E0 L2 (jb / 2) w2 else O L2 (jb / 2) w2))
        else 0) =
      if w1 ≤ u then
        ((if ja % 2 = 0 then E1 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
         (if jb % 2 = 0 then E1 L2 (jb / 2) (u - w1) else O L2 (jb / 2) (u - w1)) -
         (if ja % 2 = 0 then E0 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
         (if jb % 2 = 0 then E0 L2 (jb / 2) (u - w1) else O L2 (jb / 2) (u - w1)))
      else 0 := by
    intro w1 _
    by_cases hw1 : w1 ≤ u
    · rw [if_pos hw1]
      by_cases hsub : u - w1 ≤ L2
      · rw [Finset.sum_eq_single (u - w1)]
        · rw [if_pos (by omega)]
        · intro w2 _ hne; rw [if_neg (by omega)]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · have hgt : L2 < u - w1 := by omega
        have hLHS0 : ∑ w2 ∈ range (L2 + 1),
            (if w1 + w2 = u then
              ((if ja % 2 = 0 then E1 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
               (if jb % 2 = 0 then E1 L2 (jb / 2) w2 else O L2 (jb / 2) w2) -
               (if ja % 2 = 0 then E0 L1 (ja / 2) w1 else O L1 (ja / 2) w1) *
               (if jb % 2 = 0 then E0 L2 (jb / 2) w2 else O L2 (jb / 2) w2))
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro w2 hw2
          have := Finset.mem_range.mp hw2; rw [if_neg (by omega)]
        rw [hLHS0, E1_eq_zero_of_gt hgt, E0_eq_zero_of_gt hgt, O_eq_zero_of_gt hgt]
        split_ifs <;> ring
    · rw [if_neg hw1]
      apply Finset.sum_eq_zero; intro w2 _; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner]
  unfold P_pair F_EE F_BO F_OB B
  by_cases pa : ja % 2 = 0 <;> by_cases pb : jb % 2 = 0
  · simp only [pa, pb, and_self, if_true]
  · have pb1 : jb % 2 = 1 := by omega
    simp only [pa, pb1, Nat.one_ne_zero, Nat.zero_ne_one, and_true, and_false, if_true, if_false]
    apply Finset.sum_congr rfl; intro w1 _; split_ifs <;> ring
  · have pa1 : ja % 2 = 1 := by omega
    simp only [pb, pa1, Nat.one_ne_zero, Nat.zero_ne_one, true_and, false_and, if_true, if_false]
    apply Finset.sum_congr rfl; intro w1 _; split_ifs <;> ring
  · have pa1 : ja % 2 = 1 := by omega
    have pb1 : jb % 2 = 1 := by omega
    simp only [pa1, pb1, Nat.one_ne_zero, and_false, false_and, if_false]
    symm; apply Finset.sum_eq_zero; intro w1 _; split_ifs <;> ring

private lemma case_jumps_three_even_term {a b c e m d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (j1 j2 j3 j4 : ℕ) :
    let k := 2 * m + 2
    (if 2 * m ≤ j1 + j2 + j3 + j4 ∧ j1 + j2 + j3 + j4 ≤ k then
      (if (j1 + j2 + j3 + j4) % 2 = 0 then (1 : ℤ) else 2) *
      ∑ u ∈ range (a + c + 1), ∑ v ∈ range (b + e + 1),
        if u + v ≤ d then P_pair a c j1 j3 u * P_pair b e j2 j4 v else 0
    else 0) =
    ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
      ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
        ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
          ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4),
            let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                     (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                     (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
            (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + S ≤ k then (1 : ℤ) else 0) -
            (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + (3 - S) ≤ k then (1 : ℤ) else 0) := by
  dsimp only
  let k := 2 * m + 2
  by_cases hJ : 2 * m ≤ j1 + j2 + j3 + j4 ∧ j1 + j2 + j3 + j4 ≤ k
  · rw [if_pos hJ]
    have hRHS_w : (∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
          ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4),
                let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                         (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                         (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
                (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + S ≤ k then (1 : ℤ) else 0) -
                (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + (3 - S) ≤ k then (1 : ℤ) else 0)) =
        ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
          if w1 + w2 + w3 + w4 ≤ d then
            (if (j1 + j2 + j3 + j4) % 2 = 0 then (1 : ℤ) else 2) *
            ((if j1 % 2 = 0 then E1 a (j1 / 2) w1 else O a (j1 / 2) w1) *
             (if j3 % 2 = 0 then E1 c (j3 / 2) w3 else O c (j3 / 2) w3) -
             (if j1 % 2 = 0 then E0 a (j1 / 2) w1 else O a (j1 / 2) w1) *
             (if j3 % 2 = 0 then E0 c (j3 / 2) w3 else O c (j3 / 2) w3)) *
            ((if j2 % 2 = 0 then E1 b (j2 / 2) w2 else O b (j2 / 2) w2) *
             (if j4 % 2 = 0 then E1 e (j4 / 2) w4 else O e (j4 / 2) w4) -
             (if j2 % 2 = 0 then E0 b (j2 / 2) w2 else O b (j2 / 2) w2) *
             (if j4 % 2 = 0 then E0 e (j4 / 2) w4 else O e (j4 / 2) w4))
          else 0 := by
      let F (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2) (z4 : Fin e → Fin 2) : ℤ :=
        let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                 (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                 (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
        (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + S ≤ k then (1 : ℤ) else 0) -
        (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + (3 - S) ≤ k then (1 : ℤ) else 0)
      change (∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
        ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
          ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4) = _
      have hfib4 : ∀ (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2),
          (∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4) =
          ∑ w4 ∈ range (e + 1), ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4), F z1 z2 z3 z4 := by
        intro z1 z2 z3
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4))
          (t := range (e + 1)) (g := wt) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le z)))]
        apply Finset.sum_congr rfl; intro w4 _; congr 1; ext z; simp [and_comm]
      have hfib3 : ∀ (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2),
          (∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4) =
          ∑ w3 ∈ range (c + 1), ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4 := by
        intro z1 z2
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3))
          (t := range (c + 1)) (g := wt) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le z)))]
        apply Finset.sum_congr rfl; intro w3 _; congr 1; ext z; simp [and_comm]
      have hfib2 : ∀ (z1 : Fin a → Fin 2),
          (∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4) =
          ∑ w2 ∈ range (b + 1), ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4 := by
        intro z1
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2))
          (t := range (b + 1)) (g := wt) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le z)))]
        apply Finset.sum_congr rfl; intro w2 _; congr 1; ext z; simp [and_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1))
        (t := range (a + 1)) (g := wt) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le z)))]
      apply Finset.sum_congr rfl; intro w1 _
      have hf1 : (Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1)).filter (fun z => wt z = w1) =
          Finset.univ.filter (fun z : Fin a → Fin 2 => wt z = w1 ∧ jumps z = j1) := by ext z; simp [and_comm]
      rw [hf1]
      simp_rw [hfib2]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w2 _
      simp_rw [hfib3]
      have hsw3 : ∀ (z1 : Fin a → Fin 2), (∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
          ∑ w3 ∈ range (c + 1), ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4) =
          ∑ w3 ∈ range (c + 1), ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), F z1 z2 z3 z4 := fun _ => Finset.sum_comm
      simp_rw [hsw3]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w3 _
      simp_rw [hfib4]
      have hsw4 : ∀ (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2),
          (∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
            ∑ w4 ∈ range (e + 1), ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4), F z1 z2 z3 z4) =
          ∑ w4 ∈ range (e + 1), ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4), F z1 z2 z3 z4 := fun _ _ => Finset.sum_comm
      simp_rw [hsw4]
      have hsw4' : ∀ (z1 : Fin a → Fin 2), (∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
          ∑ w4 ∈ range (e + 1), ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
            ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4), F z1 z2 z3 z4) =
          ∑ w4 ∈ range (e + 1), ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => wt z = w2 ∧ jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => wt z = w3 ∧ jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => wt z = w4 ∧ jumps z = j4), F z1 z2 z3 z4 := fun _ => Finset.sum_comm
      simp_rw [hsw4']; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w4 _
      by_cases hwd : w1 + w2 + w3 + w4 ≤ d
      · rw [if_pos hwd, ← four_block_factor ha hb hc he j1 j2 j3 j4 w1 w2 w3 w4]
        apply Finset.sum_congr rfl; intro z1 hz1
        apply Finset.sum_congr rfl; intro z2 hz2
        apply Finset.sum_congr rfl; intro z3 hz3
        apply Finset.sum_congr rfl; intro z4 hz4
        dsimp only [F, k] at hJ ⊢
        rw [(Finset.mem_filter.mp hz1).2.1, (Finset.mem_filter.mp hz2).2.1,
            (Finset.mem_filter.mp hz3).2.1, (Finset.mem_filter.mp hz4).2.1]
        simp only [hwd, true_and]
        have hJ_cases : j1 + j2 + j3 + j4 = 2 * m ∨ j1 + j2 + j3 + j4 = 2 * m + 1 ∨
            j1 + j2 + j3 + j4 = 2 * m + 2 := by omega
        rcases hJ_cases with hJv | hJv | hJv <;> rw [hJv] <;>
          (by_cases h12 : z1 ⟨a - 1, by omega⟩ = z2 ⟨0, by omega⟩ <;>
           by_cases h23 : z2 ⟨b - 1, by omega⟩ = z3 ⟨0, by omega⟩ <;>
           by_cases h34 : z3 ⟨c - 1, by omega⟩ = z4 ⟨0, by omega⟩ <;>
           simp [h12, h23, h34])
      · rw [if_neg hwd]
        apply Finset.sum_eq_zero; intro z1 hz1
        apply Finset.sum_eq_zero; intro z2 hz2
        apply Finset.sum_eq_zero; intro z3 hz3
        apply Finset.sum_eq_zero; intro z4 hz4
        dsimp only [F]
        rw [(Finset.mem_filter.mp hz1).2.1, (Finset.mem_filter.mp hz2).2.1,
            (Finset.mem_filter.mp hz3).2.1, (Finset.mem_filter.mp hz4).2.1]
        simp [hwd]
    rw [hRHS_w]
    have hLHS_w : (∑ u ∈ range (a + c + 1), ∑ v ∈ range (b + e + 1),
          if u + v ≤ d then P_pair a c j1 j3 u * P_pair b e j2 j4 v else 0) =
        ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
          if w1 + w2 + w3 + w4 ≤ d then
            ((if j1 % 2 = 0 then E1 a (j1 / 2) w1 else O a (j1 / 2) w1) *
             (if j3 % 2 = 0 then E1 c (j3 / 2) w3 else O c (j3 / 2) w3) -
             (if j1 % 2 = 0 then E0 a (j1 / 2) w1 else O a (j1 / 2) w1) *
             (if j3 % 2 = 0 then E0 c (j3 / 2) w3 else O c (j3 / 2) w3)) *
            ((if j2 % 2 = 0 then E1 b (j2 / 2) w2 else O b (j2 / 2) w2) *
             (if j4 % 2 = 0 then E1 e (j4 / 2) w4 else O e (j4 / 2) w4) -
             (if j2 % 2 = 0 then E0 b (j2 / 2) w2 else O b (j2 / 2) w2) *
             (if j4 % 2 = 0 then E0 e (j4 / 2) w4 else O e (j4 / 2) w4))
          else 0 := by
      simp_rw [P_pair_eq_double_sum a c j1 j3, P_pair_eq_double_sum b e j2 j4]
      let f13 : ℕ → ℕ → ℤ := fun w1 w3 =>
        (if j1 % 2 = 0 then E1 a (j1 / 2) w1 else O a (j1 / 2) w1) *
        (if j3 % 2 = 0 then E1 c (j3 / 2) w3 else O c (j3 / 2) w3) -
        (if j1 % 2 = 0 then E0 a (j1 / 2) w1 else O a (j1 / 2) w1) *
        (if j3 % 2 = 0 then E0 c (j3 / 2) w3 else O c (j3 / 2) w3)
      let f24 : ℕ → ℕ → ℤ := fun w2 w4 =>
        (if j2 % 2 = 0 then E1 b (j2 / 2) w2 else O b (j2 / 2) w2) *
        (if j4 % 2 = 0 then E1 e (j4 / 2) w4 else O e (j4 / 2) w4) -
        (if j2 % 2 = 0 then E0 b (j2 / 2) w2 else O b (j2 / 2) w2) *
        (if j4 % 2 = 0 then E0 e (j4 / 2) w4 else O e (j4 / 2) w4)
      change (∑ u ∈ range (a + c + 1), ∑ v ∈ range (b + e + 1),
        if u + v ≤ d then
          (∑ w1 ∈ range (a + 1), ∑ w3 ∈ range (c + 1), if w1 + w3 = u then f13 w1 w3 else 0) *
          (∑ w2 ∈ range (b + 1), ∑ w4 ∈ range (e + 1), if w2 + w4 = v then f24 w2 w4 else 0)
        else 0) =
        ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
          if w1 + w2 + w3 + w4 ≤ d then f13 w1 w3 * f24 w2 w4 else 0
      have hdist : ∀ u v, (if u + v ≤ d then
          (∑ w1 ∈ range (a + 1), ∑ w3 ∈ range (c + 1), if w1 + w3 = u then f13 w1 w3 else 0) *
          (∑ w2 ∈ range (b + 1), ∑ w4 ∈ range (e + 1), if w2 + w4 = v then f24 w2 w4 else 0)
        else 0) =
        ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
          if w1 + w3 = u ∧ w2 + w4 = v ∧ u + v ≤ d then f13 w1 w3 * f24 w2 w4 else 0 := by
        intro u v
        by_cases hwd : u + v ≤ d
        · rw [if_pos hwd, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro w1 _
          symm
          calc ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
                (if w1 + w3 = u ∧ w2 + w4 = v ∧ u + v ≤ d then f13 w1 w3 * f24 w2 w4 else 0)
              = ∑ w3 ∈ range (c + 1), ∑ w2 ∈ range (b + 1), ∑ w4 ∈ range (e + 1),
                  (if w1 + w3 = u then f13 w1 w3 else 0) * (if w2 + w4 = v then f24 w2 w4 else 0) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w3 _
                apply Finset.sum_congr rfl; intro w2 _
                apply Finset.sum_congr rfl; intro w4 _
                by_cases h1 : w1 + w3 = u <;> by_cases h2 : w2 + w4 = v <;> simp [h1, h2, hwd]
            _ = ∑ w3 ∈ range (c + 1), (if w1 + w3 = u then f13 w1 w3 else 0) *
                  (∑ w2 ∈ range (b + 1), ∑ w4 ∈ range (e + 1), if w2 + w4 = v then f24 w2 w4 else 0) := by
                apply Finset.sum_congr rfl; intro w3 _
                simp_rw [← Finset.mul_sum]
            _ = _ := by rw [← Finset.sum_mul]
        · rw [if_neg hwd]; symm
          apply Finset.sum_eq_zero; intro w1 _
          apply Finset.sum_eq_zero; intro w2 _
          apply Finset.sum_eq_zero; intro w3 _
          apply Finset.sum_eq_zero; intro w4 _
          rw [if_neg (by tauto)]
      simp_rw [hdist]
      have hpull_v : ∀ u, (∑ v ∈ range (b + e + 1),
          ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
            if w1 + w3 = u ∧ w2 + w4 = v ∧ u + v ≤ d then f13 w1 w3 * f24 w2 w4 else 0) =
          ∑ w1 ∈ range (a + 1), ∑ w2 ∈ range (b + 1), ∑ w3 ∈ range (c + 1), ∑ w4 ∈ range (e + 1),
            if w1 + w3 = u ∧ w1 + w2 + w3 + w4 ≤ d then f13 w1 w3 * f24 w2 w4 else 0 := by
        intro u
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w1 hw1
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w2 hw2
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w3 hw3
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w4 hw4
        rw [Finset.sum_eq_single (w2 + w4)]
        · by_cases h13 : w1 + w3 = u
          · subst h13
            have : w1 + w3 + (w2 + w4) ≤ d ↔ w1 + w2 + w3 + w4 ≤ d := by omega
            simp [this]
          · simp [h13]
        · intro v _ hne; rw [if_neg (by tauto)]
        · intro hnot; exfalso; apply hnot
          have h2 := Finset.mem_range.mp hw2; have h4 := Finset.mem_range.mp hw4
          exact Finset.mem_range.mpr (by omega)
      simp_rw [hpull_v]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w1 hw1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w2 hw2
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w3 hw3
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w4 hw4
      rw [Finset.sum_eq_single (w1 + w3)]
      · simp
      · intro u _ hne; rw [if_neg (by tauto)]
      · intro hnot; exfalso; apply hnot
        have h1 := Finset.mem_range.mp hw1; have h3 := Finset.mem_range.mp hw3
        exact Finset.mem_range.mpr (by omega)
    rw [hLHS_w, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w3 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w4 _
    split_ifs <;> ring
  · rw [if_neg hJ]; symm
    apply Finset.sum_eq_zero; intro z1 _
    apply Finset.sum_eq_zero; intro z2 _
    apply Finset.sum_eq_zero; intro z3 _
    apply Finset.sum_eq_zero; intro z4 _
    have hS_le : (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
        (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
        (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0) ≤ 3 := by split_ifs <;> omega
    generalize (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
        (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
        (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0) = S at hS_le ⊢
    split_ifs <;> omega

/-- Case `jumps y = 3`, `k` even (`k = 2*m + 2`): `y = 0^a 1^b 0^c 1^e`. -/
private lemma case_jumps_three_even {a b c e m d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hd : 2 * d < a + b + c + e) :
    volume (a + b + c + e) (2 * m + 2) d
      (Fin.append (Fin.append (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2)))
        (fun _ : Fin c => (0 : Fin 2))) (fun _ : Fin e => (1 : Fin 2))) ≤
    volume (a + b + c + e) (2 * m + 2) d (fun _ => 1) := by
  let y := Fin.append (Fin.append (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2)))
    (fun _ : Fin c => (0 : Fin 2))) (fun _ : Fin e => (1 : Fin 2))
  let k := 2 * m + 2
  -- Flip blocks `a` and `c` (`z1 ↦ z1 + 1`, `z3 ↦ z3 + 1`) so both `vol(1)` and `vol(y)` sum over `wt ≤ d`:
  have hvol_y : (volume (a + b + c + e) k d y : ℤ) =
      ∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
        let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                 (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                 (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
        if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧
           jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    rw [← Equiv.sum_comp (flipWord (L := a))]
    apply Finset.sum_congr rfl; intro z1 _
    apply Finset.sum_congr rfl; intro z2 _
    rw [← Equiv.sum_comp (flipWord (L := c))]
    apply Finset.sum_congr rfl; intro z3 _
    apply Finset.sum_congr rfl; intro z4 _
    simp only [flipWord_apply]
    have hhd : hammingDist (Fin.append (Fin.append (Fin.append (fun i => z1 i + 1) z2) (fun i => z3 i + 1)) z4) y =
        wt z1 + wt z2 + wt z3 + wt z4 := by
      rw [hammingDist_append, hammingDist_append, hammingDist_append,
        ← wt_eq_hammingDist_one z2, ← wt_eq_hammingDist_one z4]
      have hf : ∀ {L} (u : Fin L → Fin 2), hammingDist (fun i => u i + 1) (fun _ => 0) = wt u := by
        intro L u; unfold hammingDist wt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize u i = p; fin_cases p <;> decide
      rw [hf z1, hf z3]
    have hjp : jumps (Fin.append (Fin.append (Fin.append (fun i => z1 i + 1) z2) (fun i => z3 i + 1)) z4) =
        jumps z1 + jumps z2 + jumps z3 + jumps z4 +
        (3 - ((if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
              (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
              (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0))) := by
      rw [jumps_append (by omega) he, jumps_append (by omega) hc, jumps_append ha hb,
        jumps_complement, jumps_complement]
      have hl1 : Fin.append (fun i => z1 i + 1) z2 ⟨a + b - 1, by omega⟩ = z2 ⟨b - 1, by omega⟩ := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      have hl2 : Fin.append (Fin.append (fun i => z1 i + 1) z2) (fun i => z3 i + 1) ⟨a + b + c - 1, by omega⟩ =
          z3 ⟨c - 1, by omega⟩ + 1 := by
        have : (⟨a + b + c - 1, by omega⟩ : Fin (a + b + c)) = Fin.natAdd (a + b) ⟨c - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hl1, hl2]
      have h1 : (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
          (if z1 ⟨a - 1, by omega⟩ + 1 ≠ z2 ⟨0, by omega⟩ then 1 else 0) = 1 := by
        generalize z1 ⟨a - 1, by omega⟩ = p; generalize z2 ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      have h2 : (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
          (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ + 1 then 1 else 0) = 1 := by
        generalize z2 ⟨b - 1, by omega⟩ = p; generalize z3 ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      have h3 : (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0) +
          (if z3 ⟨c - 1, by omega⟩ + 1 ≠ z4 ⟨0, by omega⟩ then 1 else 0) = 1 := by
        generalize z3 ⟨c - 1, by omega⟩ = p; generalize z4 ⟨0, by omega⟩ = q; fin_cases p <;> fin_cases q <;> decide
      omega
    simp only [hhd, hjp]
    by_cases h1 : wt z1 + wt z2 + wt z3 + wt z4 ≤ d <;>
      by_cases h2 : jumps z1 + jumps z2 + jumps z3 + jumps z4 +
        (3 - ((if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
              (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
              (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0))) ≤ k <;>
      simp [h1]
  have hvol_1 : (volume (a + b + c + e) k d (fun _ => 1) : ℤ) =
      ∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
        let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                 (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                 (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
        if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧
           jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k
        then (1 : ℤ) else 0 := by
    unfold volume
    rw [Finset.card_filter, Nat.cast_sum, sum_append_equiv]
    simp_rw [sum_append_equiv]
    apply Finset.sum_congr rfl; intro z1 _
    apply Finset.sum_congr rfl; intro z2 _
    apply Finset.sum_congr rfl; intro z3 _
    apply Finset.sum_congr rfl; intro z4 _
    have hhd : hammingDist (Fin.append (Fin.append (Fin.append z1 z2) z3) z4) (fun _ => 1) =
        wt z1 + wt z2 + wt z3 + wt z4 := by
      rw [← wt_eq_hammingDist_one, wt_append, wt_append, wt_append]
    have hjp : jumps (Fin.append (Fin.append (Fin.append z1 z2) z3) z4) =
        jumps z1 + jumps z2 + jumps z3 + jumps z4 +
        ((if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
         (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
         (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)) := by
      rw [jumps_append (by omega) he, jumps_append (by omega) hc, jumps_append ha hb]
      have hl1 : Fin.append z1 z2 ⟨a + b - 1, by omega⟩ = z2 ⟨b - 1, by omega⟩ := by
        have : (⟨a + b - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨b - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      have hl2 : Fin.append (Fin.append z1 z2) z3 ⟨a + b + c - 1, by omega⟩ = z3 ⟨c - 1, by omega⟩ := by
        have : (⟨a + b + c - 1, by omega⟩ : Fin (a + b + c)) = Fin.natAdd (a + b) ⟨c - 1, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
      rw [hl1, hl2]; omega
    simp only [hhd, hjp]
    by_cases h1 : wt z1 + wt z2 + wt z3 + wt z4 ≤ d <;>
      by_cases h2 : jumps z1 + jumps z2 + jumps z3 + jumps z4 +
        ((if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
         (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
         (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)) ≤ k <;>
      simp [h1]
  -- Prove `0 ≤ vol(1) - vol(y)` by grouping over `(j1, j2, j3, j4)` with `J ∈ {k-2, k-1, k}` and applying `four_block_factor` + `antisym_pair_sum_nonneg`!
  have hdiff_nn : 0 ≤ (volume (a + b + c + e) k d (fun _ => 1) : ℤ) -
      (volume (a + b + c + e) k d y : ℤ) := by
    rw [hvol_1, hvol_y]
    -- Collapse the difference into a sum over `(j1, j2, j3, j4) ∈ (range (k + 1))^4` with `k - 2 ≤ J ≤ k`:
    have hsum_eq : (∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
          let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                   (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                   (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
          if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k then (1 : ℤ) else 0) -
        (∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
          let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                   (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                   (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
          if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k then (1 : ℤ) else 0) =
        ∑ j1 ∈ range (k + 1), ∑ j2 ∈ range (k + 1), ∑ j3 ∈ range (k + 1), ∑ j4 ∈ range (k + 1),
          if 2 * m ≤ j1 + j2 + j3 + j4 ∧ j1 + j2 + j3 + j4 ≤ k then
            (if (j1 + j2 + j3 + j4) % 2 = 0 then (1 : ℤ) else 2) *
            ∑ u ∈ range (a + c + 1), ∑ v ∈ range (b + e + 1),
              if u + v ≤ d then P_pair a c j1 j3 u * P_pair b e j2 j4 v else 0
          else 0 := by
      -- Now collapse the 4-fold `j1, j2, j3, j4` sum on RHS back to `(z1, z2, z3, z4)`!
      symm
      rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j2 _ =>
        Finset.sum_congr rfl (fun j3 _ => Finset.sum_congr rfl (fun j4 _ =>
          case_jumps_three_even_term (m := m) (d := d) ha hb hc he j1 j2 j3 j4))))]
      -- First rewrite LHS difference as a single 4-fold sum over `(z1, z2, z3, z4)`:
      have hLHS_comb : (∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
            let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                     (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                     (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
            if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k then (1 : ℤ) else 0) -
          (∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
            let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                     (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                     (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
            if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k then (1 : ℤ) else 0) =
          ∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2,
            let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                     (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                     (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
            (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k then (1 : ℤ) else 0) -
            (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z1 _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z2 _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z3 _
        rw [← Finset.sum_sub_distrib]
      rw [hLHS_comb]
      -- Helper to collapse `∑ j ∈ range (k + 1), ∑ z ∈ univ.filter (jumps z = j), f z = ∑ z, f z` when `jumps z > k ⇒ f z = 0`:
      have hcol : ∀ {L : ℕ} (f : (Fin L → Fin 2) → ℤ),
          (∀ z, k < jumps z → f z = 0) →
          (∑ j ∈ range (k + 1), ∑ z ∈ Finset.univ.filter (fun z : Fin L → Fin 2 => jumps z = j), f z) =
          ∑ z : Fin L → Fin 2, f z := by
        intro L f hf
        have h1 : ∀ j ∈ range (k + 1),
            Finset.univ.filter (fun z : Fin L → Fin 2 => jumps z = j) =
            (Finset.univ.filter (fun z : Fin L → Fin 2 => jumps z ≤ k)).filter (fun z => jumps z = j) := by
          intro j hj; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
        rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
        rw [Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun z : Fin L → Fin 2 => jumps z ≤ k))
          (t := range (k + 1)) (g := jumps)
          (fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2))]
        refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ (fun _ _ => rfl)
        intro z hz; rw [Finset.mem_sdiff, Finset.mem_filter] at hz
        exact hf z (by by_contra hle; exact hz.2 ⟨Finset.mem_univ _, by omega⟩)
      -- First rewrite `j1, j2, j3, j4` back to `jumps z_i` inside the summand:
      have hsub_j : ∀ j1 j2 j3 j4,
          (∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
            ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
              ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
                ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4),
                  let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                           (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                           (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
                  (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + S ≤ k then (1 : ℤ) else 0) -
                  (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ j1 + j2 + j3 + j4 + (3 - S) ≤ k then (1 : ℤ) else 0)) =
          ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
            ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
              ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
                ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4),
                  let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                           (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                           (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
                  (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k then (1 : ℤ) else 0) -
                  (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k then (1 : ℤ) else 0) := by
        intro j1 j2 j3 j4
        apply Finset.sum_congr rfl; intro z1 hz1
        apply Finset.sum_congr rfl; intro z2 hz2
        apply Finset.sum_congr rfl; intro z3 hz3
        apply Finset.sum_congr rfl; intro z4 hz4
        rw [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2,
            (Finset.mem_filter.mp hz3).2, (Finset.mem_filter.mp hz4).2]
      rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j2 _ =>
        Finset.sum_congr rfl (fun j3 _ => Finset.sum_congr rfl (fun j4 _ => hsub_j j1 j2 j3 j4))))]
      -- Pull `j4` inside `z1, z2, z3` and collapse `j4`, then `j3`, then `j2`, then `j1`:
      let G (z1 : Fin a → Fin 2) (z2 : Fin b → Fin 2) (z3 : Fin c → Fin 2) (z4 : Fin e → Fin 2) : ℤ :=
        let S := (if z1 ⟨a - 1, by omega⟩ ≠ z2 ⟨0, by omega⟩ then 1 else 0) +
                 (if z2 ⟨b - 1, by omega⟩ ≠ z3 ⟨0, by omega⟩ then 1 else 0) +
                 (if z3 ⟨c - 1, by omega⟩ ≠ z4 ⟨0, by omega⟩ then 1 else 0)
        (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + S ≤ k then (1 : ℤ) else 0) -
        (if wt z1 + wt z2 + wt z3 + wt z4 ≤ d ∧ jumps z1 + jumps z2 + jumps z3 + jumps z4 + (3 - S) ≤ k then (1 : ℤ) else 0)
      change (∑ j1 ∈ range (k + 1), ∑ j2 ∈ range (k + 1), ∑ j3 ∈ range (k + 1), ∑ j4 ∈ range (k + 1),
        ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
          ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
            ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
              ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), G z1 z2 z3 z4) =
        ∑ z1 : Fin a → Fin 2, ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4
      have hcol4 : ∀ j1 j2 j3,
          (∑ j4 ∈ range (k + 1),
            ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
              ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
                ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
                  ∑ z4 ∈ Finset.univ.filter (fun z : Fin e → Fin 2 => jumps z = j4), G z1 z2 z3 z4) =
          ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
            ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
              ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
                ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4 := by
        intro j1 j2 j3
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z2 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z3 _
        exact hcol _ (fun z4 hgt => by dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), sub_self])
      simp_rw [hcol4]
      have hcol3 : ∀ j1 j2,
          (∑ j3 ∈ range (k + 1),
            ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
              ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
                ∑ z3 ∈ Finset.univ.filter (fun z : Fin c → Fin 2 => jumps z = j3),
                  ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4) =
          ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
            ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
              ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4 := by
        intro j1 j2
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z2 _
        exact hcol _ (fun z3 hgt => Finset.sum_eq_zero (fun z4 _ => by
          dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), sub_self]))
      simp_rw [hcol3]
      have hcol2 : ∀ j1,
          (∑ j2 ∈ range (k + 1),
            ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
              ∑ z2 ∈ Finset.univ.filter (fun z : Fin b → Fin 2 => jumps z = j2),
                ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4) =
          ∑ z1 ∈ Finset.univ.filter (fun z : Fin a → Fin 2 => jumps z = j1),
            ∑ z2 : Fin b → Fin 2, ∑ z3 : Fin c → Fin 2, ∑ z4 : Fin e → Fin 2, G z1 z2 z3 z4 := by
        intro j1
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z1 _
        exact hcol _ (fun z2 hgt => Finset.sum_eq_zero (fun z3 _ => Finset.sum_eq_zero (fun z4 _ => by
          dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), sub_self])))
      simp_rw [hcol2]
      exact hcol _ (fun z1 hgt => Finset.sum_eq_zero (fun z2 _ => Finset.sum_eq_zero (fun z3 _ =>
        Finset.sum_eq_zero (fun z4 _ => by dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), sub_self]))))
    rw [hsum_eq]
    apply Finset.sum_nonneg; intro j1 _
    apply Finset.sum_nonneg; intro j2 _
    apply Finset.sum_nonneg; intro j3 _
    apply Finset.sum_nonneg; intro j4 _
    by_cases hJ : 2 * m ≤ j1 + j2 + j3 + j4 ∧ j1 + j2 + j3 + j4 ≤ k
    · rw [if_pos hJ]
      apply mul_nonneg (by split_ifs <;> omega)
      exact antisym_pair_sum_nonneg (isAntiSym_P_pair ha hc j1 j3) (isAntiSym_P_pair hb he j2 j4) (by omega)
    · rw [if_neg hJ]
  exact Int.ofNat_le.mp (by linarith [hdiff_nn])

/-! ### Part 5: Extracting run-block decompositions for `jumps y ∈ {0, 1, 2, 3, 4}` -/

/-- The set of jump positions `i : Fin n` with `i.val + 1 < n` and `y i ≠ y (i + 1)`. -/
private def jumpPos {n : ℕ} (y : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ y i ≠ y j)

private lemma jumpPos_card {n : ℕ} (y : Fin n → Fin 2) : (jumpPos y).card = jumps y := rfl

private lemma constant_on_interval {n : ℕ} (y : Fin n → Fin 2) {p q : ℕ}
    (hq : q < n) (hpq : p ≤ q)
    (hno : ∀ t : ℕ, p ≤ t → t < q → ∀ ht : t < n, ⟨t, ht⟩ ∉ jumpPos y) :
    y ⟨p, by omega⟩ = y ⟨q, hq⟩ := by
  induction hpq with
  | refl => rfl
  | @step m hpm ih =>
    have hprev := ih (by omega) (fun t hpt htm ht => hno t hpt (by omega) ht)
    rw [hprev]
    by_contra hne
    apply hno m hpm (by omega) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨m + 1, hq⟩, rfl, hne⟩⟩

/-- Rotate an even-jump center (`jumps y ≥ 2` even) by its first jump position `i + 1`,
reducing `jumps` by 1 while keeping `volume` invariant when `k` is even. -/
private lemma exists_rot_dec_jumps {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Fin 2)
    (hpos : 0 < jumps y) (hev : jumps y % 2 = 0) :
    ∃ s : ℕ, jumps (rot hn s y) + 1 = jumps y := by
  have hne : (jumpPos y).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨i, hi⟩ := hne
  rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hij⟩
  refine ⟨i.val + 1, ?_⟩
  have hcj : cjumps hn y = jumps y := by
    unfold cjumps
    have hp := jumps_mod_two hn y
    split_ifs at hp ⊢ <;> omega
  have hcj_rot : cjumps hn (rot hn (i.val + 1) y) = jumps y := by
    rw [cjumps_rot hn, hcj]
  have hwrap : rot hn (i.val + 1) y ⟨0, by omega⟩ ≠ rot hn (i.val + 1) y ⟨n - 1, by omega⟩ := by
    unfold rot
    have h0 : (⟨(0 + (i.val + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
      ext; dsimp only; rw [zero_add, ← hj, Nat.mod_eq_of_lt j.isLt]
    have h1 : (⟨(n - 1 + (i.val + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
      ext; dsimp only
      have : n - 1 + (i.val + 1) = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [h0, h1]
    exact hij.symm
  unfold cjumps at hcj_rot
  rw [if_pos hwrap] at hcj_rot
  exact hcj_rot

/-- Decomposition of any `y` with `jumps y ≤ 3` into canonical form and `volume y ≤ volume 1`. -/
private lemma volume_le_of_jumps_le_three {n k d : ℕ} (y : Fin n → Fin 2)
    (hd : 2 * d < n) (hj : jumps y ≤ 3) :
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  have hn : 1 ≤ n := by omega
  by_cases hk0 : k = 0
  · subst hk0; exact case_k_zero hd y
  -- Normalize `y 0` via complementation:
  have hstep_le3 : ∀ (y : Fin n → Fin 2), jumps y ≤ 3 → volume n k d y ≤ volume n k d (fun _ => 1) := by
    intro y hj
    have hcard : (jumpPos y).card = jumps y := rfl
    interval_cases hjv : jumps y
    · -- `jumps y = 0`: `y` is constant `0` or `1`.
      have hconst : ∀ i : Fin n, y i = y ⟨0, by omega⟩ := fun i =>
        (constant_on_interval y i.isLt (Nat.zero_le _) (fun t _ _ ht hm => by
          have : 0 < (jumpPos y).card := Finset.card_pos.mpr ⟨_, hm⟩; omega)).symm
      generalize hy0 : y ⟨0, by omega⟩ = b
      fin_cases b
      · have hy : y = (fun _ => 0) := by funext i; rw [hconst i, hy0]; rfl
        rw [hy, ← volume_complement]
        have : (fun _ : Fin n => (0 : Fin 2) + 1) = (fun _ => 1) := rfl
        rw [this]
      · have hy : y = (fun _ => 1) := by funext i; rw [hconst i, hy0]; rfl
        rw [hy]
    · -- `jumps y = 1`: extract unique jump position `p`.
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
      have hp_mem : p ∈ jumpPos y := hp_eq ▸ Finset.mem_singleton_self p
      rcases (Finset.mem_filter.mp hp_mem).2 with ⟨p', hp', hpp'⟩
      let a := p.val + 1
      let b := n - a
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by have := p'.isLt; omega
      have hab : a + b = n := by omega
      have hleft : ∀ i : ℕ, (hi : i < a) → y ⟨i, by omega⟩ = y ⟨0, by omega⟩ := fun i hi =>
        (constant_on_interval y (by omega) (Nat.zero_le _) (fun t _ htlt ht hm => by
          rw [hp_eq, Finset.mem_singleton] at hm
          have := congrArg Fin.val hm; dsimp only at this; omega)).symm
      have hright : ∀ i : ℕ, (hi : a ≤ i) → (hin : i < n) → y ⟨i, hin⟩ = y ⟨a, by omega⟩ := fun i hi hin =>
        (constant_on_interval y hin hi (fun t hpt _ ht hm => by
          rw [hp_eq, Finset.mem_singleton] at hm
          have := congrArg Fin.val hm; dsimp only at this; omega)).symm
      have hdiff : y ⟨0, by omega⟩ ≠ y ⟨a, by omega⟩ := by
        have h1 := hleft p.val (by omega)
        have hp_fin : (⟨p.val, by omega⟩ : Fin n) = p := Fin.ext rfl
        have hp'_fin : (⟨a, by omega⟩ : Fin n) = p' := Fin.ext hp'.symm
        rw [hp_fin] at h1; rw [hp'_fin, ← h1]; exact hpp'
      -- WLOG `y 0 = 0` and `y a = 1` (else complement):
      have hcan : ∃ y0 : Fin n → Fin 2, volume n k d y0 = volume n k d y ∧
          y0 = fun i => (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2))) (Fin.cast hab.symm i) := by
        generalize hy0 : y ⟨0, by omega⟩ = c0 at hdiff
        generalize hya : y ⟨a, by omega⟩ = c1 at hdiff
        fin_cases c0 <;> fin_cases c1
        · exact absurd rfl hdiff
        · refine ⟨y, rfl, ?_⟩
          funext i
          by_cases hia : i.val < a
          · have hc : Fin.cast hab.symm i = Fin.castAdd b ⟨i.val, hia⟩ := by ext; rfl
            rw [hc, Fin.append_left, hleft i.val hia, hy0]; rfl
          · have hc : Fin.cast hab.symm i = Fin.natAdd a ⟨i.val - a, by omega⟩ := by ext; simp; omega
            rw [hc, Fin.append_right, hright i.val (by omega) i.isLt, hya]; rfl
        · refine ⟨fun i => y i + 1, volume_complement n k d y, ?_⟩
          funext i
          by_cases hia : i.val < a
          · have hc : Fin.cast hab.symm i = Fin.castAdd b ⟨i.val, hia⟩ := by ext; rfl
            rw [hc, Fin.append_left, hleft i.val hia, hy0]; decide
          · have hc : Fin.cast hab.symm i = Fin.natAdd a ⟨i.val - a, by omega⟩ := by ext; simp; omega
            rw [hc, Fin.append_right, hright i.val (by omega) i.isLt, hya]; decide
        · exact absurd rfl hdiff
      rcases hcan with ⟨y0, hvol0, hy0⟩
      rw [← hvol0, hy0, volume_cast hab]
      have h1_cast : volume n k d (fun _ => 1) = volume (a + b) k d (fun _ => 1) := by
        rw [← volume_cast hab]
      rw [h1_cast]
      exact (case_jumps_one ha hb (by omega)).1
    · -- `jumps y = 2`: if `k` even, rotate to `jumps = 1`; if `k` odd, extract 3 blocks `(a, b, c)`.
      by_cases hke : k % 2 = 0
      · obtain ⟨s, hs⟩ := exists_rot_dec_jumps hn y (by omega) (by omega)
        rw [← volume_rot_of_even hn hke s y]
        -- Now `jumps (rot hn s y) = 1`: reuse `jumps = 1`!
        let y' := rot hn s y
        have hj1 : (jumpPos y').card = 1 := by rw [jumpPos_card]; change jumps (rot hn s y) = 1; omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hj1
        have hp_mem : p ∈ jumpPos y' := hp_eq ▸ Finset.mem_singleton_self p
        rcases (Finset.mem_filter.mp hp_mem).2 with ⟨p', hp', hpp'⟩
        let a := p.val + 1; let b := n - a
        have ha : 1 ≤ a := by omega
        have hb : 1 ≤ b := by have := p'.isLt; omega
        have hab : a + b = n := by omega
        have hleft : ∀ i : ℕ, (hi : i < a) → y' ⟨i, by omega⟩ = y' ⟨0, by omega⟩ := fun i hi =>
          (constant_on_interval y' (by omega) (Nat.zero_le _) (fun t _ htlt ht hm => by
            rw [hp_eq, Finset.mem_singleton] at hm; have := congrArg Fin.val hm; dsimp only at this; omega)).symm
        have hright : ∀ i : ℕ, (hi : a ≤ i) → (hin : i < n) → y' ⟨i, hin⟩ = y' ⟨a, by omega⟩ := fun i hi hin =>
          (constant_on_interval y' hin hi (fun t hpt _ ht hm => by
            rw [hp_eq, Finset.mem_singleton] at hm; have := congrArg Fin.val hm; dsimp only at this; omega)).symm
        have hdiff : y' ⟨0, by omega⟩ ≠ y' ⟨a, by omega⟩ := by
          have h1 := hleft p.val (by omega)
          have hp_fin : (⟨p.val, by omega⟩ : Fin n) = p := Fin.ext rfl
          have hp'_fin : (⟨a, by omega⟩ : Fin n) = p' := Fin.ext hp'.symm
          rw [hp_fin] at h1; rw [hp'_fin, ← h1]; exact hpp'
        have hcan : ∃ y0 : Fin n → Fin 2, volume n k d y0 = volume n k d y' ∧
            y0 = fun i => (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2))) (Fin.cast hab.symm i) := by
          generalize hy0 : y' ⟨0, by omega⟩ = c0 at hdiff
          generalize hya : y' ⟨a, by omega⟩ = c1 at hdiff
          fin_cases c0 <;> fin_cases c1
          · exact absurd rfl hdiff
          · refine ⟨y', rfl, ?_⟩; funext i; by_cases hia : i.val < a
            · have hc : Fin.cast hab.symm i = Fin.castAdd b ⟨i.val, hia⟩ := by ext; rfl
              rw [hc, Fin.append_left, hleft i.val hia, hy0]; rfl
            · have hc : Fin.cast hab.symm i = Fin.natAdd a ⟨i.val - a, by omega⟩ := by ext; simp; omega
              rw [hc, Fin.append_right, hright i.val (by omega) i.isLt, hya]; rfl
          · refine ⟨fun i => y' i + 1, volume_complement n k d y', ?_⟩; funext i; by_cases hia : i.val < a
            · have hc : Fin.cast hab.symm i = Fin.castAdd b ⟨i.val, hia⟩ := by ext; rfl
              rw [hc, Fin.append_left, hleft i.val hia, hy0]; decide
            · have hc : Fin.cast hab.symm i = Fin.natAdd a ⟨i.val - a, by omega⟩ := by ext; simp; omega
              rw [hc, Fin.append_right, hright i.val (by omega) i.isLt, hya]; decide
          · exact absurd rfl hdiff
        rcases hcan with ⟨y0, hvol0, hy0⟩
        rw [← hvol0, hy0, volume_cast hab]
        have h1_cast : volume n k d (fun _ => 1) = volume (a + b) k d (fun _ => 1) := by rw [← volume_cast hab]
        rw [h1_cast]
        exact (case_jumps_one ha hb (by omega)).1
      · -- `k` odd (`k = 2*m + 1`) and `jumps y = 2`: extract 2 jump positions `p1 < p2`.
        obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        obtain ⟨q1, q2, hqne, hq_eq⟩ := Finset.card_eq_two.mp hcard
        let p1 : Fin n := min q1 q2
        let p2 : Fin n := max q1 q2
        have hp_lt : p1.val < p2.val := by
          dsimp only [p1, p2]
          rcases lt_or_gt_of_ne hqne with h | h
          · simp [le_of_lt h, h]
          · simp [le_of_lt h, h]
        have hp_set : jumpPos y = {p1, p2} := by
          rw [hq_eq]; dsimp only [p1, p2]
          rcases le_total q1 q2 with h | h
          · simp [h]
          · simp [h, Finset.pair_comm]
        have hp1_mem : p1 ∈ jumpPos y := hp_set ▸ Finset.mem_insert_self p1 {p2}
        have hp2_mem : p2 ∈ jumpPos y := hp_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
        rcases (Finset.mem_filter.mp hp1_mem).2 with ⟨p1', hp1', hpp1⟩
        rcases (Finset.mem_filter.mp hp2_mem).2 with ⟨p2', hp2', hpp2⟩
        let a := p1.val + 1
        let b := p2.val - p1.val
        let c := n - (p2.val + 1)
        have ha : 1 ≤ a := by omega
        have hb : 1 ≤ b := by omega
        have hc : 1 ≤ c := by have := p2'.isLt; omega
        have habc : a + b + c = n := by omega
        have hseg1 : ∀ i : ℕ, (hi : i < a) → y ⟨i, by omega⟩ = y ⟨0, by omega⟩ := fun i hi =>
          (constant_on_interval y (by omega) (Nat.zero_le _) (fun t _ htlt ht hm => by
            rw [hp_set, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
        have hseg2 : ∀ i : ℕ, a ≤ i → (hi : i < a + b) → y ⟨i, by omega⟩ = y ⟨a, by omega⟩ := fun i hlo hi =>
          (constant_on_interval y (by omega) hlo (fun t hpt htlt ht hm => by
            rw [hp_set, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
        have hseg3 : ∀ i : ℕ, a + b ≤ i → (hi : i < n) → y ⟨i, hi⟩ = y ⟨a + b, by omega⟩ := fun i hlo hi =>
          (constant_on_interval y hi hlo (fun t hpt _ ht hm => by
            rw [hp_set, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
        have hd1 : y ⟨0, by omega⟩ ≠ y ⟨a, by omega⟩ := by
          have h1 := hseg1 p1.val (by omega)
          have hf1 : (⟨p1.val, by omega⟩ : Fin n) = p1 := Fin.ext rfl
          have hf2 : (⟨a, by omega⟩ : Fin n) = p1' := Fin.ext hp1'.symm
          rw [hf1] at h1; rw [hf2, ← h1]; exact hpp1
        have hd2 : y ⟨a, by omega⟩ ≠ y ⟨a + b, by omega⟩ := by
          have h1 := hseg2 p2.val (by omega) (by omega)
          have hf1 : (⟨p2.val, by omega⟩ : Fin n) = p2 := Fin.ext rfl
          have hf2 : (⟨a + b, by omega⟩ : Fin n) = p2' := Fin.ext (by dsimp [a, b]; omega)
          rw [hf1] at h1; rw [hf2, ← h1]; exact hpp2
        have hcan : ∃ y0 : Fin n → Fin 2, volume n (2 * m + 1) d y0 = volume n (2 * m + 1) d y ∧
            y0 = fun i => (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
              (fun _ : Fin c => (1 : Fin 2))) (Fin.cast habc.symm i) := by
          generalize hc0 : y ⟨0, by omega⟩ = c0 at hd1
          generalize hc1 : y ⟨a, by omega⟩ = c1 at hd1 hd2
          generalize hc2 : y ⟨a + b, by omega⟩ = c2 at hd2
          fin_cases c0 <;> fin_cases c1 <;> fin_cases c2
          all_goals first | exact absurd rfl hd1 | exact absurd rfl hd2 | skip
          · refine ⟨fun i => y i + 1, volume_complement n (2 * m + 1) d y, ?_⟩
            funext i
            by_cases h1 : i.val < a
            · have hca : Fin.cast habc.symm i = Fin.castAdd c (Fin.castAdd b ⟨i.val, h1⟩) := by ext; rfl
              rw [hca, Fin.append_left, Fin.append_left, hseg1 i.val h1, hc0]; decide
            · by_cases h2 : i.val < a + b
              · have hca : Fin.cast habc.symm i = Fin.castAdd c (Fin.natAdd a ⟨i.val - a, by omega⟩) := by ext; simp; omega
                rw [hca, Fin.append_left, Fin.append_right, hseg2 i.val (by omega) h2, hc1]; decide
              · have hca : Fin.cast habc.symm i = Fin.natAdd (a + b) ⟨i.val - (a + b), by omega⟩ := by ext; simp; omega
                rw [hca, Fin.append_right, hseg3 i.val (by omega) i.isLt, hc2]; decide
          · refine ⟨y, rfl, ?_⟩
            funext i
            by_cases h1 : i.val < a
            · have hca : Fin.cast habc.symm i = Fin.castAdd c (Fin.castAdd b ⟨i.val, h1⟩) := by ext; rfl
              rw [hca, Fin.append_left, Fin.append_left, hseg1 i.val h1, hc0]; rfl
            · by_cases h2 : i.val < a + b
              · have hca : Fin.cast habc.symm i = Fin.castAdd c (Fin.natAdd a ⟨i.val - a, by omega⟩) := by ext; simp; omega
                rw [hca, Fin.append_left, Fin.append_right, hseg2 i.val (by omega) h2, hc1]; rfl
              · have hca : Fin.cast habc.symm i = Fin.natAdd (a + b) ⟨i.val - (a + b), by omega⟩ := by ext; simp; omega
                rw [hca, Fin.append_right, hseg3 i.val (by omega) i.isLt, hc2]; rfl
        rcases hcan with ⟨y0, hvol0, hy0⟩
        rw [← hvol0, hy0, volume_cast habc]
        have h1_cast : volume n (2 * m + 1) d (fun _ => 1) = volume (a + b + c) (2 * m + 1) d (fun _ => 1) := by
          rw [← volume_cast habc]
        rw [h1_cast]
        exact case_jumps_two_odd ha hb hc (by omega)
    · -- `jumps y = 3`: extract 3 sorted jump positions `p1 < p2 < p3` via `Finset.sort`.
      have hL_len : ((jumpPos y).sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hcard]
      have hL_nd : ((jumpPos y).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hL_sr : ((jumpPos y).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      rcases hL_eq : (jumpPos y).sort (· ≤ ·) with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp [hL_eq] at hL_len
      rw [hL_eq] at hL_nd hL_sr
      have hp_lt1 : p1.val < p2.val := by
        have h12 : p1 ≤ p2 := (List.pairwise_cons.mp hL_sr).1 p2 (by simp)
        have hne : p1 ≠ p2 := fun h => (List.nodup_cons.mp hL_nd).1 (by simp [h])
        exact lt_of_le_of_ne h12 (fun h => hne (Fin.ext h))
      have hp_lt2 : p2.val < p3.val := by
        have h23 : p2 ≤ p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sr).2).1 p3 (by simp)
        have hne : p2 ≠ p3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hL_nd).2).1 (by simp [h])
        exact lt_of_le_of_ne h23 (fun h => hne (Fin.ext h))
      have hmem_iff : ∀ x : Fin n, x ∈ jumpPos y ↔ x = p1 ∨ x = p2 ∨ x = p3 := by
        intro x
        rw [← Finset.mem_sort (· ≤ ·), hL_eq]
        simp
      rcases (Finset.mem_filter.mp ((hmem_iff p1).mpr (Or.inl rfl))).2 with ⟨p1', hp1', hpp1⟩
      rcases (Finset.mem_filter.mp ((hmem_iff p2).mpr (Or.inr (Or.inl rfl)))).2 with ⟨p2', hp2', hpp2⟩
      rcases (Finset.mem_filter.mp ((hmem_iff p3).mpr (Or.inr (Or.inr rfl)))).2 with ⟨p3', hp3', hpp3⟩
      let a := p1.val + 1
      let b := p2.val - p1.val
      let c := p3.val - p2.val
      let e := n - (p3.val + 1)
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hc : 1 ≤ c := by omega
      have he : 1 ≤ e := by have := p3'.isLt; omega
      have habce : a + b + c + e = n := by omega
      have hseg1 : ∀ i : ℕ, (hi : i < a) → y ⟨i, by omega⟩ = y ⟨0, by omega⟩ := fun i hi =>
        (constant_on_interval y (by omega) (Nat.zero_le _) (fun t _ htlt ht hm => by
          rcases (hmem_iff _).mp hm with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
      have hseg2 : ∀ i : ℕ, a ≤ i → (hi : i < a + b) → y ⟨i, by omega⟩ = y ⟨a, by omega⟩ := fun i hlo hi =>
        (constant_on_interval y (by omega) hlo (fun t hpt htlt ht hm => by
          rcases (hmem_iff _).mp hm with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
      have hseg3 : ∀ i : ℕ, a + b ≤ i → (hi : i < a + b + c) → y ⟨i, by omega⟩ = y ⟨a + b, by omega⟩ := fun i hlo hi =>
        (constant_on_interval y (by omega) hlo (fun t hpt htlt ht hm => by
          rcases (hmem_iff _).mp hm with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
      have hseg4 : ∀ i : ℕ, a + b + c ≤ i → (hi : i < n) → y ⟨i, hi⟩ = y ⟨a + b + c, by omega⟩ := fun i hlo hi =>
        (constant_on_interval y hi hlo (fun t hpt _ ht hm => by
          rcases (hmem_iff _).mp hm with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega))).symm
      have hd1 : y ⟨0, by omega⟩ ≠ y ⟨a, by omega⟩ := by
        have h1 := hseg1 p1.val (by omega)
        have hf1 : (⟨p1.val, by omega⟩ : Fin n) = p1 := Fin.ext rfl
        have hf2 : (⟨a, by omega⟩ : Fin n) = p1' := Fin.ext hp1'.symm
        rw [hf1] at h1; rw [hf2, ← h1]; exact hpp1
      have hd2 : y ⟨a, by omega⟩ ≠ y ⟨a + b, by omega⟩ := by
        have h1 := hseg2 p2.val (by omega) (by omega)
        have hf1 : (⟨p2.val, by omega⟩ : Fin n) = p2 := Fin.ext rfl
        have hf2 : (⟨a + b, by omega⟩ : Fin n) = p2' := Fin.ext (by dsimp [a, b]; omega)
        rw [hf1] at h1; rw [hf2, ← h1]; exact hpp2
      have hd3 : y ⟨a + b, by omega⟩ ≠ y ⟨a + b + c, by omega⟩ := by
        have h1 := hseg3 p3.val (by omega) (by omega)
        have hf1 : (⟨p3.val, by omega⟩ : Fin n) = p3 := Fin.ext rfl
        have hf2 : (⟨a + b + c, by omega⟩ : Fin n) = p3' := Fin.ext (by dsimp [a, b, c]; omega)
        rw [hf1] at h1; rw [hf2, ← h1]; exact hpp3
      have hcan0101 : ∃ y0 : Fin n → Fin 2, volume n k d y0 = volume n k d y ∧
          y0 = fun i => (Fin.append (Fin.append (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2)))
            (fun _ : Fin c => (0 : Fin 2))) (fun _ : Fin e => (1 : Fin 2))) (Fin.cast habce.symm i) := by
        generalize hc0 : y ⟨0, by omega⟩ = c0 at hd1
        generalize hc1 : y ⟨a, by omega⟩ = c1 at hd1 hd2
        generalize hc2 : y ⟨a + b, by omega⟩ = c2 at hd2 hd3
        generalize hc3 : y ⟨a + b + c, by omega⟩ = c3 at hd3
        fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3
        all_goals first | exact absurd rfl hd1 | exact absurd rfl hd2 | exact absurd rfl hd3 | skip
        · refine ⟨y, rfl, ?_⟩
          funext i
          by_cases h1 : i.val < a
          · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.castAdd c (Fin.castAdd b ⟨i.val, h1⟩)) := by ext; rfl
            rw [hca, Fin.append_left, Fin.append_left, Fin.append_left, hseg1 i.val h1, hc0]; rfl
          · by_cases h2 : i.val < a + b
            · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.castAdd c (Fin.natAdd a ⟨i.val - a, by omega⟩)) := by ext; simp; omega
              rw [hca, Fin.append_left, Fin.append_left, Fin.append_right, hseg2 i.val (by omega) h2, hc1]; rfl
            · by_cases h3 : i.val < a + b + c
              · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.natAdd (a + b) ⟨i.val - (a + b), by omega⟩) := by ext; simp; omega
                rw [hca, Fin.append_left, Fin.append_right, hseg3 i.val (by omega) h3, hc2]; rfl
              · have hca : Fin.cast habce.symm i = Fin.natAdd (a + b + c) ⟨i.val - (a + b + c), by omega⟩ := by ext; simp; omega
                rw [hca, Fin.append_right, hseg4 i.val (by omega) i.isLt, hc3]; rfl
        · refine ⟨fun i => y i + 1, volume_complement n k d y, ?_⟩
          funext i
          by_cases h1 : i.val < a
          · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.castAdd c (Fin.castAdd b ⟨i.val, h1⟩)) := by ext; rfl
            rw [hca, Fin.append_left, Fin.append_left, Fin.append_left, hseg1 i.val h1, hc0]; decide
          · by_cases h2 : i.val < a + b
            · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.castAdd c (Fin.natAdd a ⟨i.val - a, by omega⟩)) := by ext; simp; omega
              rw [hca, Fin.append_left, Fin.append_left, Fin.append_right, hseg2 i.val (by omega) h2, hc1]; decide
            · by_cases h3 : i.val < a + b + c
              · have hca : Fin.cast habce.symm i = Fin.castAdd e (Fin.natAdd (a + b) ⟨i.val - (a + b), by omega⟩) := by ext; simp; omega
                rw [hca, Fin.append_left, Fin.append_right, hseg3 i.val (by omega) h3, hc2]; decide
              · have hca : Fin.cast habce.symm i = Fin.natAdd (a + b + c) ⟨i.val - (a + b + c), by omega⟩ := by ext; simp; omega
                rw [hca, Fin.append_right, hseg4 i.val (by omega) i.isLt, hc3]; decide
      rcases hcan0101 with ⟨y0, hvol0, hy0⟩
      by_cases hke : k % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := ⟨(k - 2) / 2, by omega⟩
        rw [← hvol0, hy0, volume_cast habce]
        have h1_cast : volume n (2 * m + 2) d (fun _ => 1) = volume (a + b + c + e) (2 * m + 2) d (fun _ => 1) := by
          rw [← volume_cast habce]
        rw [h1_cast]
        exact case_jumps_three_even ha hb hc he (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [← hvol0, ← volume_complement n (2 * m + 1) d y0, hy0]
        have hcomp : (fun i => (Fin.append (Fin.append (Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => (1 : Fin 2)))
            (fun _ : Fin c => (0 : Fin 2))) (fun _ : Fin e => (1 : Fin 2))) (Fin.cast habce.symm i) + 1) =
            fun i => (Fin.append (Fin.append (Fin.append (fun _ : Fin a => (1 : Fin 2)) (fun _ : Fin b => (0 : Fin 2)))
            (fun _ : Fin c => (1 : Fin 2))) (fun _ : Fin e => (0 : Fin 2))) (Fin.cast habce.symm i) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast habce.symm i)
          · simp only [Fin.append_left]
            refine Fin.addCases (fun j2 => ?_) (fun j2 => ?_) j
            · simp only [Fin.append_left]
              refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j2
            · simp
          · simp
        rw [hcomp, volume_cast habce]
        have h1_cast : volume n (2 * m + 1) d (fun _ => 1) = volume (a + b + c + e) (2 * m + 1) d (fun _ => 1) := by
          rw [← volume_cast habce]
        rw [h1_cast]
        exact case_jumps_three_odd ha hb hc he (by omega)
  exact hstep_le3 y hj

end OMA.MO491521H1

theorem OMA.solution : OMA.R_mo_491521_R2.H1 := by
  intro n k d y _ hd hcase
  have hn : 1 ≤ n := by omega
  rcases hcase with hle3 | ⟨hke, hle4⟩
  · exact OMA.MO491521H1.volume_le_of_jumps_le_three y hd hle3
  · by_cases h4 : OMA.S_mo_491521.jumps y = 4
    · obtain ⟨s, hs⟩ := OMA.MO491521H1.exists_rot_dec_jumps hn y (by omega) (by omega)
      rw [← OMA.MO491521H1.volume_rot_of_even hn hke s y]
      exact OMA.MO491521H1.volume_le_of_jumps_le_three _ hd (by omega)
    · exact OMA.MO491521H1.volume_le_of_jumps_le_three y hd (by omega)
