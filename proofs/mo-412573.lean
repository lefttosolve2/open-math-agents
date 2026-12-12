import OMAStatements.S_mo_412573

namespace OMA.P_mo_412573

open OMA.S_mo_412573

local instance {R : Type} [CommRing R] : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
local instance {R : Type} [CommRing R] : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩

/-! ## 1. Finite Range Sums, List Sums, and Formal Power Series Algebra -/

private theorem finRangeSum_congr {R : Type} [CommRing R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : finRangeSum n f = finRangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finRangeSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finRangeSum_zero {R : Type} [CommRing R] (n : Nat) :
    finRangeSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finRangeSum, ih, add_zero]

private theorem finRangeSum_add {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    finRangeSum n (fun i => f i + g i) = finRangeSum n f + finRangeSum n g := by
  induction n with
  | zero => simp only [finRangeSum, add_zero]
  | succ n ih =>
    simp only [finRangeSum, ih]
    ac_rfl

private theorem finRangeSum_mul_left {R : Type} [CommRing R] (n : Nat) (a : R) (f : Nat → R) :
    a * finRangeSum n f = finRangeSum n (fun i => a * f i) := by
  induction n with
  | zero => simp only [finRangeSum, mul_zero]
  | succ n ih => simp only [finRangeSum, mul_add, ih]

private theorem finRangeSum_mul_right {R : Type} [CommRing R] (n : Nat) (f : Nat → R) (a : R) :
    finRangeSum n f * a = finRangeSum n (fun i => f i * a) := by
  induction n with
  | zero => simp only [finRangeSum, zero_mul]
  | succ n ih => simp only [finRangeSum, add_mul, ih]

private theorem finRangeSum_succ_shift {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    finRangeSum (n + 1) f = f 0 + finRangeSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [finRangeSum, zero_add, add_zero]
  | succ n ih =>
    show finRangeSum (n + 1) f + f (n + 1) = f 0 + (finRangeSum n (fun i => f (i + 1)) + f (n + 1))
    rw [ih, add_assoc]

private theorem finRangeSum_rev {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    finRangeSum (n + 1) f = finRangeSum (n + 1) (fun i => f (n - i)) := by
  induction n generalizing f with
  | zero => simp only [finRangeSum, Nat.sub_self]
  | succ n ih =>
    rw [finRangeSum_succ_shift (n + 1) f, ih (fun i => f (i + 1))]
    have h1 : finRangeSum (n + 1) (fun i => f (n - i + 1)) =
        finRangeSum (n + 1) (fun i => f (n + 1 - i)) := by
      apply finRangeSum_congr
      intro i hi
      congr 1; omega
    rw [h1, add_comm]
    simp only [finRangeSum, Nat.sub_self]

private theorem finRangeSum_eq_single {R : Type} [CommRing R] {n k : Nat} (hk : k < n)
    (f : Nat → R) (hzero : ∀ i, i < n → i ≠ k → f i = 0) :
    finRangeSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finRangeSum]
    by_cases hkn : k = n
    · subst hkn
      have h0 : finRangeSum k f = 0 := by
        rw [finRangeSum_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega)),
            finRangeSum_zero]
      rw [h0, zero_add]
    · have hklt : k < n := by omega
      rw [ih hklt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero n (Nat.lt_succ_self n) (fun h => hkn h.symm), add_zero]

private theorem finRangeSum_swap_rect {R : Type} [CommRing R] (m n : Nat) (f : Nat → Nat → R) :
    finRangeSum m (fun i => finRangeSum n (fun j => f i j)) =
    finRangeSum n (fun j => finRangeSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finRangeSum, finRangeSum_zero]
  | succ m ih =>
    simp only [finRangeSum, ih, ← finRangeSum_add]

private theorem finRangeSum_tri_swap {R : Type} [CommRing R] (n : Nat) (f : Nat → Nat → R) :
    finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f i j)) =
    finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f i (k - i))) := by
  induction n with
  | zero => simp only [finRangeSum, Nat.sub_self]
  | succ n ih =>
    have hL : finRangeSum (n + 2) (fun i => finRangeSum (n + 2 - i) (fun j => f i j)) =
        finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f i j)) +
        finRangeSum (n + 2) (fun i => f i (n + 1 - i)) := by
      show finRangeSum (n + 1) (fun i => finRangeSum (n + 2 - i) (fun j => f i j)) +
          finRangeSum (n + 2 - (n + 1)) (fun j => f (n + 1) j) =
        finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f i j)) +
          (finRangeSum (n + 1) (fun i => f i (n + 1 - i)) + f (n + 1) (n + 1 - (n + 1)))
      have hsplit : finRangeSum (n + 1) (fun i => finRangeSum (n + 2 - i) (fun j => f i j)) =
          finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f i j) + f i (n + 1 - i)) := by
        apply finRangeSum_congr
        intro i hi
        have hsub : n + 2 - i = (n + 1 - i) + 1 := by omega
        rw [hsub]; rfl
      have hlast : finRangeSum (n + 2 - (n + 1)) (fun j => f (n + 1) j) = f (n + 1) (n + 1 - (n + 1)) := by
        have h1 : n + 2 - (n + 1) = 1 := by omega
        rw [h1, Nat.sub_self]
        simp only [finRangeSum, zero_add]
      rw [hsplit, finRangeSum_add, hlast, add_assoc]
    rw [hL, ih]
    rfl

private theorem fpsMul_comm {R : Type} [CommRing R] (f g : Nat → R) :
    fpsMul f g = fpsMul g f := by
  funext n
  unfold fpsMul
  rw [finRangeSum_rev]
  apply finRangeSum_congr
  intro i hi
  have hsub : n - (n - i) = i := by omega
  rw [hsub, mul_comm]

private theorem fpsMul_assoc {R : Type} [CommRing R] (f g h : Nat → R) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext n
  unfold fpsMul
  have hL : finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f i * g (k - i)) * h (n - k)) =
      finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f i * (g (k - i) * h (n - k)))) := by
    apply finRangeSum_congr; intro k _
    rw [finRangeSum_mul_right]
    apply finRangeSum_congr; intro i _
    exact mul_assoc _ _ _
  have hR : finRangeSum (n + 1) (fun i => f i * finRangeSum (n - i + 1) (fun j => g j * h (n - i - j))) =
      finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f i * (g j * h (n - (i + j))))) := by
    apply finRangeSum_congr; intro i hi
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [hsub, finRangeSum_mul_left]
    apply finRangeSum_congr; intro j _
    rw [Nat.sub_add_eq]
  rw [hL, hR, finRangeSum_tri_swap]
  apply finRangeSum_congr; intro k hk
  apply finRangeSum_congr; intro i hi
  have hki : i + (k - i) = k := by omega
  rw [hki]

private theorem fpsMul_one_left {R : Type} [CommRing R] (f : Nat → R) :
    fpsMul fpsOne f = f := by
  funext n
  unfold fpsMul
  rw [finRangeSum_eq_single (k := 0) (Nat.zero_lt_succ n)]
  · simp only [fpsOne, one_mul, Nat.sub_zero]
  · intro i _ hi
    cases i with
    | zero => exact False.elim (hi rfl)
    | succ m => simp only [fpsOne, zero_mul]

private theorem fpsMul_one_right {R : Type} [CommRing R] (f : Nat → R) :
    fpsMul f fpsOne = f := by
  rw [fpsMul_comm, fpsMul_one_left]

private theorem fpsMul_fpsX_left {R : Type} [CommRing R] (f : Nat → R) :
    fpsMul fpsX f = fpsShift f := by
  funext n
  cases n with
  | zero => simp only [fpsMul, finRangeSum, fpsX, zero_mul, zero_add, fpsShift]
  | succ m =>
    unfold fpsMul
    rw [finRangeSum_eq_single (k := 1) (by omega)]
    · simp only [fpsX, one_mul, Nat.succ_sub_one, fpsShift]
    · intro i _ hi
      cases i with
      | zero => simp only [fpsX, zero_mul]
      | succ j =>
        cases j with
        | zero => exact False.elim (hi rfl)
        | succ _ => simp only [fpsX, zero_mul]

private theorem fpsMul_shift_left {R : Type} [CommRing R] (f g : Nat → R) :
    fpsMul (fpsShift f) g = fpsShift (fpsMul f g) := by
  rw [← fpsMul_fpsX_left f, fpsMul_assoc, fpsMul_fpsX_left]

private theorem fpsMul_shift_right {R : Type} [CommRing R] (f g : Nat → R) :
    fpsMul f (fpsShift g) = fpsShift (fpsMul f g) := by
  rw [fpsMul_comm, fpsMul_shift_left, fpsMul_comm]

private theorem fpsPow_add {R : Type} [CommRing R] (f : Nat → R) (a b : Nat) :
    fpsPow f (a + b) = fpsMul (fpsPow f a) (fpsPow f b) := by
  induction b with
  | zero => simp only [Nat.add_zero, fpsPow, fpsMul_one_right]
  | succ b ih =>
    rw [← Nat.add_assoc, fpsPow, ih, fpsPow, fpsMul_assoc]

private theorem fpsPow_shift {R : Type} [CommRing R] (f : Nat → R) (k n : Nat) :
    fpsPow (fpsShift f) k n = if k ≤ n then fpsPow f k (n - k) else 0 := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, fpsPow]
  | succ k ih =>
    rw [fpsPow, fpsMul_shift_right]
    cases n with
    | zero =>
      have hnot0 : ¬ (k + 1 ≤ 0) := by omega
      simp only [fpsShift, hnot0, ↓reduceIte]
    | succ m =>
      simp only [fpsShift]
      by_cases hkm : k ≤ m
      · have hle : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
        rw [if_pos hle]
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]
        unfold fpsMul
        have h1 : finRangeSum (m + 1) (fun i => fpsPow (fpsShift f) k i * f (m - i)) =
            finRangeSum (m + 1) (fun i => (if k ≤ i then fpsPow f k (i - k) else 0) * f (m - i)) := by
          apply finRangeSum_congr; intro i _; rw [ih i]
        rw [h1]
        have hsplit : ∀ t : Nat,
            finRangeSum (k + t + 1) (fun i => (if k ≤ i then fpsPow f k (i - k) else 0) * f (k + t - i)) =
            finRangeSum (t + 1) (fun j => fpsPow f k j * f (t - j)) := by
          intro t
          have hstep : ∀ s : Nat,
              finRangeSum (k + (s + 1)) (fun i => (if k ≤ i then fpsPow f k (i - k) else 0) * f (k + t - i)) =
              finRangeSum (s + 1) (fun j => fpsPow f k j * f (t - j)) := by
            intro s
            induction s with
            | zero =>
              rw [finRangeSum_eq_single (k := k) (by omega)]
              · simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, finRangeSum, zero_add, Nat.sub_zero]
                have hkt : k + t - k = t := by omega
                rw [hkt]
              · intro i hi hne
                have hlt : ¬ k ≤ i := by omega
                simp only [hlt, ↓reduceIte, zero_mul]
            | succ s ihs =>
              have hadd : k + (s + 1 + 1) = (k + (s + 1)) + 1 := by omega
              rw [hadd]
              show finRangeSum (k + (s + 1)) (fun i => (if k ≤ i then fpsPow f k (i - k) else 0) * f (k + t - i)) +
                  (if k ≤ k + (s + 1) then fpsPow f k (k + (s + 1) - k) else 0) * f (k + t - (k + (s + 1))) =
                finRangeSum (s + 1) (fun j => fpsPow f k j * f (t - j)) +
                  fpsPow f k (s + 1) * f (t - (s + 1))
              rw [ihs]
              have hle' : k ≤ k + (s + 1) := by omega
              rw [if_pos hle']
              have hs1 : k + (s + 1) - k = s + 1 := by omega
              have hs2 : k + t - (k + (s + 1)) = t - (s + 1) := by omega
              rw [hs1, hs2]
          have hka : k + t + 1 = k + (t + 1) := by omega
          rw [hka]
          exact hstep t
        have hm : m = k + (m - k) := by omega
        have hgoal := hsplit (m - k)
        rw [← hm] at hgoal
        exact hgoal
      · have hnot : ¬ (k + 1 ≤ m + 1) := by omega
        rw [if_neg hnot]
        unfold fpsMul
        have h0 : finRangeSum (m + 1) (fun i => fpsPow (fpsShift f) k i * f (m - i)) =
            finRangeSum (m + 1) (fun _ => (0 : R)) := by
          apply finRangeSum_congr; intro i hi
          rw [ih i, if_neg (by omega), zero_mul]
        rw [h0, finRangeSum_zero]

private theorem fpsPow_zero_of_lt {R : Type} [CommRing R] {g : Nat → R} (hg0 : g 0 = 0)
    {k n : Nat} (h : n < k) : fpsPow g k n = 0 := by
  have hgshift : g = fpsShift (fun m => g (m + 1)) := by
    funext m; cases m with | zero => exact hg0 | succ m => rfl
  rw [hgshift, fpsPow_shift, if_neg (by omega)]

private theorem fpsComp_ext_range {R : Type} [CommRing R] {f g : Nat → R} (hg0 : g 0 = 0)
    {n N : Nat} (hN : n ≤ N) :
    finRangeSum (N + 1) (fun k => f k * fpsPow g k n) = fpsComp f g n := by
  induction N with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ N ih =>
    by_cases hEq : n = N + 1
    · subst hEq; rfl
    · have hle : n ≤ N := by omega
      show finRangeSum (N + 1) (fun k => f k * fpsPow g k n) + f (N + 1) * fpsPow g (N + 1) n = fpsComp f g n
      rw [ih hle, fpsPow_zero_of_lt hg0 (by omega), mul_zero, add_zero]

private theorem fpsComp_one_left {R : Type} [CommRing R] (g : Nat → R) :
    fpsComp fpsOne g = fpsOne := by
  funext n
  unfold fpsComp
  rw [finRangeSum_eq_single (k := 0) (Nat.zero_lt_succ n)]
  · simp only [fpsOne, one_mul, fpsPow]
  · intro k _ hk
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ _ => simp only [fpsOne, zero_mul]

private theorem fpsComp_fpsX_left {R : Type} [CommRing R] {g : Nat → R} (hg0 : g 0 = 0) :
    fpsComp fpsX g = g := by
  funext n
  cases n with
  | zero => simp only [fpsComp, finRangeSum, fpsX, zero_mul, zero_add, hg0]
  | succ m =>
    unfold fpsComp
    rw [finRangeSum_eq_single (k := 1) (by omega)]
    · simp only [fpsX, one_mul, fpsPow, fpsMul_one_left]
    · intro k _ hk
      cases k with
      | zero => simp only [fpsX, zero_mul]
      | succ j =>
        cases j with
        | zero => exact False.elim (hk rfl)
        | succ _ => simp only [fpsX, zero_mul]

private theorem fpsComp_fpsX_right {R : Type} [CommRing R] (f : Nat → R) :
    fpsComp f fpsX = f := by
  have hx : (fpsX : Nat → R) = fpsShift fpsOne := by
    funext n; cases n with
    | zero => rfl
    | succ m => cases m with | zero => rfl | succ _ => rfl
  have hpow : ∀ k n, fpsPow (fpsX : Nat → R) k n = if k = n then 1 else 0 := by
    intro k n
    rw [hx, fpsPow_shift]
    have h1 : fpsPow (fpsOne : Nat → R) k = fpsOne := by
      induction k with
      | zero => rfl
      | succ k ih => rw [fpsPow, ih, fpsMul_one_left]
    rw [h1]
    by_cases hkn : k = n
    · subst hkn; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, fpsOne]
    · by_cases hle : k ≤ n
      · rw [if_pos hle, if_neg hkn]
        have hpos : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
        obtain ⟨d, hd⟩ := hpos; rw [hd]; rfl
      · rw [if_neg hle, if_neg hkn]
  funext n
  unfold fpsComp
  rw [finRangeSum_eq_single (k := n) (Nat.lt_succ_self n)]
  · rw [hpow n n, if_pos rfl, mul_one]
  · intro k _ hne
    rw [hpow k n, if_neg hne, mul_zero]

private theorem fpsComp_mul {R : Type} [CommRing R] {f₁ f₂ g : Nat → R} (hg0 : g 0 = 0) :
    fpsComp (fpsMul f₁ f₂) g = fpsMul (fpsComp f₁ g) (fpsComp f₂ g) := by
  funext n
  unfold fpsComp fpsMul
  have hL : finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f₁ i * f₂ (k - i)) * fpsPow g k n) =
      finRangeSum (n + 1) (fun i => finRangeSum (n + 1 - i) (fun j => f₁ i * f₂ j * fpsPow g (i + j) n)) := by
    have h1 : finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f₁ i * f₂ (k - i)) * fpsPow g k n) =
        finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f₁ i * f₂ (k - i) * fpsPow g k n)) := by
      apply finRangeSum_congr; intro k _; rw [finRangeSum_mul_right]
    have h1' : finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f₁ i * f₂ (k - i) * fpsPow g k n)) =
        finRangeSum (n + 1) (fun k => finRangeSum (k + 1) (fun i => f₁ i * f₂ (k - i) * fpsPow g (i + (k - i)) n)) := by
      apply finRangeSum_congr; intro k _
      apply finRangeSum_congr; intro i hi
      have hki : i + (k - i) = k := by omega
      rw [hki]
    rw [h1, h1', ← finRangeSum_tri_swap n (fun i j => f₁ i * f₂ j * fpsPow g (i + j) n)]
  rw [hL]
  have hR : finRangeSum (n + 1) (fun r => finRangeSum (r + 1) (fun i => f₁ i * fpsPow g i r) *
        finRangeSum (n - r + 1) (fun j => f₂ j * fpsPow g j (n - r))) =
      finRangeSum (n + 1) (fun r => finRangeSum (n + 1) (fun i => f₁ i * fpsPow g i r) *
        finRangeSum (n + 1) (fun j => f₂ j * fpsPow g j (n - r))) := by
    apply finRangeSum_congr; intro r hr
    rw [fpsComp_ext_range hg0 (by omega : r ≤ n), fpsComp_ext_range hg0 (by omega : n - r ≤ n)]
    rfl
  rw [hR]
  have hR2 : finRangeSum (n + 1) (fun r => finRangeSum (n + 1) (fun i => f₁ i * fpsPow g i r) *
        finRangeSum (n + 1) (fun j => f₂ j * fpsPow g j (n - r))) =
      finRangeSum (n + 1) (fun i => finRangeSum (n + 1) (fun j =>
        f₁ i * f₂ j * finRangeSum (n + 1) (fun r => fpsPow g i r * fpsPow g j (n - r)))) := by
    have hstep1 : finRangeSum (n + 1) (fun r => finRangeSum (n + 1) (fun i => f₁ i * fpsPow g i r) *
          finRangeSum (n + 1) (fun j => f₂ j * fpsPow g j (n - r))) =
        finRangeSum (n + 1) (fun r => finRangeSum (n + 1) (fun i =>
          finRangeSum (n + 1) (fun j => f₁ i * f₂ j * (fpsPow g i r * fpsPow g j (n - r))))) := by
      apply finRangeSum_congr; intro r _
      rw [finRangeSum_mul_right]
      apply finRangeSum_congr; intro i _
      rw [finRangeSum_mul_left]
      apply finRangeSum_congr; intro j _
      rw [mul_assoc, ← mul_assoc (fpsPow g i r) (f₂ j), mul_comm (fpsPow g i r) (f₂ j),
          mul_assoc, ← mul_assoc (f₁ i) (f₂ j)]
    rw [hstep1, finRangeSum_swap_rect]
    apply finRangeSum_congr; intro i _
    rw [finRangeSum_swap_rect]
    apply finRangeSum_congr; intro j _
    rw [finRangeSum_mul_left]
  rw [hR2]
  have hR3 : finRangeSum (n + 1) (fun i => finRangeSum (n + 1) (fun j =>
        f₁ i * f₂ j * finRangeSum (n + 1) (fun r => fpsPow g i r * fpsPow g j (n - r)))) =
      finRangeSum (n + 1) (fun i => finRangeSum (n + 1) (fun j => f₁ i * f₂ j * fpsPow g (i + j) n)) := by
    apply finRangeSum_congr; intro i _
    apply finRangeSum_congr; intro j _
    rw [fpsPow_add g i j]; rfl
  rw [hR3]
  apply finRangeSum_congr; intro i hi
  have htrunc : ∀ M, n + 1 - i ≤ M →
      finRangeSum M (fun j => f₁ i * f₂ j * fpsPow g (i + j) n) =
      finRangeSum (n + 1 - i) (fun j => f₁ i * f₂ j * fpsPow g (i + j) n) := by
    intro M hM
    induction M with
    | zero =>
      have : n + 1 - i = 0 := by omega
      rw [this]
    | succ M ih =>
      by_cases hEq : n + 1 - i = M + 1
      · rw [hEq]
      · simp only [finRangeSum]
        rw [ih (by omega), fpsPow_zero_of_lt hg0 (by omega), mul_zero, add_zero]
  exact (htrunc (n + 1) (by omega)).symm

private theorem fpsComp_pow {R : Type} [CommRing R] {f g : Nat → R} (hg0 : g 0 = 0) (k : Nat) :
    fpsComp (fpsPow f k) g = fpsPow (fpsComp f g) k := by
  induction k with
  | zero => exact fpsComp_one_left g
  | succ k ih => rw [fpsPow, fpsComp_mul hg0, ih, fpsPow]

private theorem fpsComp_assoc {R : Type} [CommRing R] {f g h : Nat → R}
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    fpsComp f (fpsComp g h) = fpsComp (fpsComp f g) h := by
  have hgh0 : fpsComp g h 0 = 0 := by
    simp only [fpsComp, finRangeSum, zero_add, hg0, zero_mul]
  funext n
  change finRangeSum (n + 1) (fun k => f k * fpsPow (fpsComp g h) k n) =
      finRangeSum (n + 1) (fun j => fpsComp f g j * fpsPow h j n)
  have hL : finRangeSum (n + 1) (fun k => f k * fpsPow (fpsComp g h) k n) =
      finRangeSum (n + 1) (fun k => finRangeSum (n + 1) (fun j => f k * (fpsPow g k j * fpsPow h j n))) := by
    apply finRangeSum_congr; intro k _
    rw [← fpsComp_pow hh0 k]
    change f k * finRangeSum (n + 1) (fun j => fpsPow g k j * fpsPow h j n) = _
    rw [finRangeSum_mul_left]
  rw [hL, finRangeSum_swap_rect]
  apply finRangeSum_congr; intro j hj
  rw [← fpsComp_ext_range hg0 (by omega : j ≤ n), finRangeSum_mul_right]
  apply finRangeSum_congr; intro k _
  exact (mul_assoc _ _ _).symm

/-! ## 2. Voiculescu Recurrence Characterization -/

private theorem voiculescu_iff_rec {R : Type} [CommRing R] {m c : Nat → R}
    (hm0 : m 0 = 1) (hc0 : c 0 = 1) :
    fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) ↔
      ∀ n : Nat, m (n + 1) = finRangeSum (n + 1) (fun j => c (j + 1) * fpsPow m (j + 1) (n - j)) := by
  rw [fpsMul_fpsX_left]
  constructor
  · intro h n
    have hn := congrFun h (n + 2)
    simp only [fpsShift, fpsComp] at hn
    rw [finRangeSum_succ_shift (n + 1)] at hn
    have h0 : c 0 * fpsPow (fpsShift m) 0 (n + 1) = 0 := by
      simp only [fpsPow, fpsOne, mul_zero]
    rw [h0, zero_add] at hn
    rw [hn]
    apply finRangeSum_congr
    intro j hj
    rw [fpsPow_shift, if_pos (by omega)]
    congr 2; omega
  · intro hrec
    funext k
    cases k with
    | zero => rfl
    | succ r =>
      cases r with
      | zero =>
        simp only [fpsShift, fpsComp, finRangeSum, zero_add, fpsPow, fpsOne, hm0, hc0, mul_one]
      | succ n =>
        simp only [fpsShift, fpsComp]
        rw [finRangeSum_succ_shift (n + 1)]
        have h0 : c 0 * fpsPow (fpsShift m) 0 (n + 1) = 0 := by
          simp only [fpsPow, fpsOne, mul_zero]
        rw [h0, zero_add, hrec n]
        apply finRangeSum_congr
        intro j hj
        rw [fpsPow_shift, if_pos (by omega)]
        congr 2; omega

/-! ## 3. Master Combinatorial Forest Enumeration Lemma -/

private theorem listSum_append {R : Type} [CommRing R] (xs ys : List R) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, zero_add]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, add_assoc]

private theorem listSum_flatMap {α R : Type} [CommRing R] (xs : List α) (f : α → List R) :
    listSum (xs.flatMap f) = listSum (xs.map (fun x => listSum (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, listSum_append, listSum, ih]

private theorem listSum_map_mul_left {α R : Type} [CommRing R] (a : R) (xs : List α) (f : α → R) :
    listSum (xs.map (fun x => a * f x)) = a * listSum (xs.map f) := by
  induction xs with
  | nil => simp only [List.map_nil, listSum, mul_zero]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, mul_add]

private theorem listSum_map_mul_right {α R : Type} [CommRing R] (xs : List α) (f : α → R) (a : R) :
    listSum (xs.map (fun x => f x * a)) = listSum (xs.map f) * a := by
  induction xs with
  | nil => simp only [List.map_nil, listSum, zero_mul]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, add_mul]

private theorem listSum_range {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    listSum ((List.range n).map f) = finRangeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, listSum_append, ih, List.map_singleton]
    simp only [listSum, add_zero, finRangeSum]

private theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem forestEnum_congr {α : Type} {f₁ f₂ : Nat → List α} (k s : Nat)
    (h : ∀ i, i ≤ s → f₁ i = f₂ i) :
    forestEnum f₁ k s = forestEnum f₂ k s := by
  induction k generalizing s with
  | zero => cases s <;> rfl
  | succ k ih =>
    simp only [forestEnum]
    have hmem : ∀ i ∈ List.range (s + 1),
        (f₁ i).flatMap (fun t => (forestEnum f₁ k (s - i)).map (fun ts => t :: ts)) =
        (f₂ i).flatMap (fun t => (forestEnum f₂ k (s - i)).map (fun ts => t :: ts)) := by
      intro i hi
      have hle : i ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      rw [h i hle, ih (s - i) (fun j hj => h j (by omega))]
    exact list_flatMap_congr hmem

private theorem forestEnum_weight_sum {α R : Type} [CommRing R]
    (ofSize : Nat → List α) (w : α → R) (fw : List α → R)
    (hfw_nil : fw [] = 1) (hfw_cons : ∀ t ts, fw (t :: ts) = w t * fw ts)
    (k s : Nat) :
    listSum ((forestEnum ofSize k s).map fw) =
      fpsPow (fun i => listSum ((ofSize i).map w)) k s := by
  let W : Nat → R := fun i => listSum ((ofSize i).map w)
  induction k generalizing s with
  | zero =>
    cases s with
    | zero => simp only [forestEnum, List.map_cons, List.map_nil, listSum, hfw_nil, add_zero, fpsPow, fpsOne]
    | succ s => simp only [forestEnum, List.map_nil, listSum, fpsPow, fpsOne]
  | succ k ih =>
    simp only [forestEnum, List.map_flatMap, listSum_flatMap, List.map_map]
    have hstep : listSum ((List.range (s + 1)).map (fun i =>
          listSum ((ofSize i).map (fun t =>
            listSum ((forestEnum ofSize k (s - i)).map (fw ∘ fun ts => t :: ts)))))) =
        listSum ((List.range (s + 1)).map (fun i => W i * fpsPow W k (s - i))) := by
      congr 1
      apply List.map_congr_left
      intro i _
      have hinner : (ofSize i).map (fun t =>
            listSum ((forestEnum ofSize k (s - i)).map (fw ∘ fun ts => t :: ts))) =
          (ofSize i).map (fun t => w t * fpsPow W k (s - i)) := by
        apply List.map_congr_left
        intro t _
        have hcomp : (fw ∘ fun ts => t :: ts) = (fun ts => w t * fw ts) :=
          funext (fun ts => hfw_cons t ts)
        rw [hcomp, listSum_map_mul_left, ih (s - i)]
      rw [hinner, listSum_map_mul_right]
    rw [hstep, listSum_range]
    have hcomm : fpsMul W (fpsPow W k) s = fpsMul (fpsPow W k) W s :=
      congrFun (fpsMul_comm W (fpsPow W k)) s
    exact hcomm

/-! ## 4. Forward Plane-Tree Model (Part 2) -/

private theorem freeMomentPoly_zero {R : Type} [CommRing R] {c : Nat → R} (hc0 : c 0 = 1) :
    freeMomentPoly c 0 = 1 := by
  simp only [freeMomentPoly, planeTreesOfSize, List.map_cons, List.map_nil, listSum,
    planeTreeWeight, planeTreeWeight.planeForestWeight, List.length_nil, hc0, mul_one, add_zero]

private theorem freeMomentPoly_rec {R : Type} [CommRing R] (c : Nat → R) (n : Nat) :
    freeMomentPoly c (n + 1) =
      finRangeSum (n + 1) (fun j => c (j + 1) * fpsPow (freeMomentPoly c) (j + 1) (n - j)) := by
  simp only [freeMomentPoly, planeTreesOfSize, List.map_flatMap, listSum_flatMap, List.map_map]
  have h1 : (List.range (n + 1)).map (fun j =>
        listSum ((forestEnum (fun i => if i ≤ n then planeTreesOfSize i else []) (j + 1) (n - j)).map
          (planeTreeWeight c ∘ PlaneTree.node))) =
      (List.range (n + 1)).map (fun j => c (j + 1) * fpsPow (freeMomentPoly c) (j + 1) (n - j)) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < n + 1 := List.mem_range.mp hj
    rw [forestEnum_congr (j + 1) (n - j) (fun i hi => by rw [if_pos (by omega)])]
    have hlen : ∀ cs ∈ forestEnum planeTreesOfSize (j + 1) (n - j), cs.length = j + 1 := by
      have hgen : ∀ (k s : Nat) (cs : List PlaneTree),
          cs ∈ forestEnum planeTreesOfSize k s → cs.length = k := by
        intro k
        induction k with
        | zero =>
          intro s cs hcs
          cases s with
          | zero =>
            simp only [forestEnum, List.mem_singleton] at hcs
            rw [hcs]; rfl
          | succ s => simp only [forestEnum, List.not_mem_nil] at hcs
        | succ k ihk =>
          intro s cs hcs
          simp only [forestEnum, List.mem_flatMap, List.mem_map] at hcs
          obtain ⟨i, _, t, _, ts, hts, rfl⟩ := hcs
          simp only [List.length_cons, ihk (s - i) ts hts]
      exact hgen (j + 1) (n - j)
    have hmap : (forestEnum planeTreesOfSize (j + 1) (n - j)).map
          (planeTreeWeight c ∘ PlaneTree.node) =
        (forestEnum planeTreesOfSize (j + 1) (n - j)).map
          (fun cs => c (j + 1) * planeTreeWeight.planeForestWeight c cs) := by
      apply List.map_congr_left
      intro cs hcs
      show c cs.length * planeTreeWeight.planeForestWeight c cs = _
      rw [hlen cs hcs]
    rw [hmap, listSum_map_mul_left,
        forestEnum_weight_sum planeTreesOfSize (planeTreeWeight c)
          (planeTreeWeight.planeForestWeight c) rfl (fun _ _ => rfl) (j + 1) (n - j)]
    rfl
  rw [h1, listSum_range]

private theorem part2 (R : Type) [CommRing R] (c : Nat → R) (hc0 : c 0 = 1) :
    freeMomentPoly c 0 = 1 ∧
    fpsShift (freeMomentPoly c) = fpsMul fpsX (fpsComp c (fpsShift (freeMomentPoly c))) ∧
    ∀ m : Nat → R, m 0 = 1 →
      fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → m = freeMomentPoly c := by
  have hm0 : freeMomentPoly c 0 = 1 := freeMomentPoly_zero hc0
  have hvoic : fpsShift (freeMomentPoly c) = fpsMul fpsX (fpsComp c (fpsShift (freeMomentPoly c))) :=
    (voiculescu_iff_rec hm0 hc0).mpr (freeMomentPoly_rec c)
  refine ⟨hm0, hvoic, ?_⟩
  intro m hm0' hvoic'
  have hrec := (voiculescu_iff_rec hm0' hc0).mp hvoic'
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hm0'.trans hm0.symm
    | succ k =>
      rw [hrec k, freeMomentPoly_rec c k]
      apply finRangeSum_congr
      intro j hj
      congr 1
      have hpow_eq : ∀ (p r : Nat), r ≤ k → fpsPow m p r = fpsPow (freeMomentPoly c) p r := by
        intro p
        induction p with
        | zero => intro _ _; rfl
        | succ p ihp =>
          intro r hr
          unfold fpsPow fpsMul
          apply finRangeSum_congr
          intro i hi
          rw [ihp i (by omega), ih (r - i) (by omega)]
      exact hpow_eq (j + 1) (k - j) (by omega)

/-! ## 5. Inverse Full-Tree & Forest Models (Part 3 & Part 1) -/

private theorem compInvShiftPoly_zero {R : Type} [CommRing R] (m : Nat → R) :
    compInvShiftPoly m 0 = 1 := by
  simp only [compInvShiftPoly, fullTreesOfRank, List.map_cons, List.map_nil, listSum,
    fullTreeWeight, add_zero]

private theorem compInvShiftPoly_rec {R : Type} [CommRing R] (m : Nat → R) (n : Nat) :
    compInvShiftPoly m (n + 1) =
      finRangeSum (n + 1) (fun j => (-m (j + 1)) * fpsPow (compInvShiftPoly m) (j + 2) (n - j)) := by
  simp only [compInvShiftPoly, fullTreesOfRank, List.map_flatMap, listSum_flatMap, List.map_map]
  have h1 : (List.range (n + 1)).map (fun j =>
        listSum ((forestEnum (fun i => if i ≤ n then fullTreesOfRank i else []) (j + 2) (n - j)).map
          (fullTreeWeight m ∘ FullTree.branch))) =
      (List.range (n + 1)).map (fun j =>
        (-m (j + 1)) * fpsPow (compInvShiftPoly m) (j + 2) (n - j)) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < n + 1 := List.mem_range.mp hj
    rw [forestEnum_congr (j + 2) (n - j) (fun i hi => by rw [if_pos (by omega)])]
    have hlen : ∀ cs ∈ forestEnum fullTreesOfRank (j + 2) (n - j), cs.length = j + 2 := by
      have hgen : ∀ (k s : Nat) (cs : List FullTree),
          cs ∈ forestEnum fullTreesOfRank k s → cs.length = k := by
        intro k
        induction k with
        | zero =>
          intro s cs hcs
          cases s with
          | zero =>
            simp only [forestEnum, List.mem_singleton] at hcs
            rw [hcs]; rfl
          | succ s => simp only [forestEnum, List.not_mem_nil] at hcs
        | succ k ihk =>
          intro s cs hcs
          simp only [forestEnum, List.mem_flatMap, List.mem_map] at hcs
          obtain ⟨i, _, t, _, ts, hts, rfl⟩ := hcs
          simp only [List.length_cons, ihk (s - i) ts hts]
      exact hgen (j + 2) (n - j)
    have hmap : (forestEnum fullTreesOfRank (j + 2) (n - j)).map
          (fullTreeWeight m ∘ FullTree.branch) =
        (forestEnum fullTreesOfRank (j + 2) (n - j)).map
          (fun cs => (-m (j + 1)) * fullTreeWeight.fullForestWeight m cs) := by
      apply List.map_congr_left
      intro cs hcs
      show (-m (cs.length - 1)) * fullTreeWeight.fullForestWeight m cs = _
      rw [hlen cs hcs]; rfl
    rw [hmap, listSum_map_mul_left,
        forestEnum_weight_sum fullTreesOfRank (fullTreeWeight m)
          (fullTreeWeight.fullForestWeight m) rfl (fun _ _ => rfl) (j + 2) (n - j)]
    rfl
  rw [h1, listSum_range]

private theorem freeCumulantPoly_eq_comp {R : Type} [CommRing R] {m : Nat → R} (hm0 : m 0 = 1) :
    freeCumulantPoly m = fpsComp m (fpsShift (compInvShiftPoly m)) := by
  funext n
  cases n with
  | zero =>
    simp only [freeCumulantPoly, fpsComp, finRangeSum, zero_add, fpsPow, fpsOne, hm0, mul_one]
  | succ n =>
    simp only [freeCumulantPoly, fpsComp]
    rw [finRangeSum_succ_shift (n + 1)]
    have h0 : m 0 * fpsPow (fpsShift (compInvShiftPoly m)) 0 (n + 1) = 0 := by
      simp only [fpsPow, fpsOne, mul_zero]
    rw [h0, zero_add]
    apply finRangeSum_congr
    intro j hj
    rw [fpsPow_shift, if_pos (by omega)]
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, forestEnum_weight_sum fullTreesOfRank (fullTreeWeight m)
      (fullTreeWeight.fullForestWeight m) rfl (fun _ _ => rfl) (j + 1) (n - j)]
    rfl

private theorem compInv_mul_cumulant {R : Type} [CommRing R] {m : Nat → R} (hm0 : m 0 = 1) :
    fpsMul (compInvShiftPoly m) (freeCumulantPoly m) = fpsOne := by
  let A := compInvShiftPoly m
  rw [freeCumulantPoly_eq_comp hm0]
  funext n
  cases n with
  | zero =>
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, fpsComp, fpsPow, fpsOne,
      compInvShiftPoly_zero, hm0, mul_one]
  | succ n =>
    have hmul : fpsMul A (fpsComp m (fpsShift A)) (n + 1) =
        A (n + 1) + finRangeSum (n + 1) (fun j => m (j + 1) * fpsPow A (j + 2) (n - j)) := by
      have hm_split : fpsComp m (fpsShift A) = fun r =>
          fpsOne r + if r = 0 then 0 else finRangeSum r (fun j => m (j + 1) * fpsPow A (j + 1) (r - 1 - j)) := by
        funext r
        cases r with
        | zero => simp only [fpsComp, finRangeSum, zero_add, fpsPow, fpsOne, hm0, mul_one, ↓reduceIte, add_zero]
        | succ r =>
          simp only [fpsComp, fpsOne, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
          rw [finRangeSum_succ_shift (r + 1)]
          have h0 : m 0 * fpsPow (fpsShift A) 0 (r + 1) = 0 := by simp only [fpsPow, fpsOne, mul_zero]
          rw [h0, zero_add]
          apply finRangeSum_congr; intro j hj
          rw [fpsPow_shift, if_pos (by omega)]
          congr 2; omega
      have hterm : fpsMul A (fpsComp m (fpsShift A)) (n + 1) =
          A (n + 1) + finRangeSum (n + 1) (fun r => A (n - r) *
            finRangeSum (r + 1) (fun j => m (j + 1) * fpsPow A (j + 1) (r - j))) := by
        unfold fpsMul
        rw [finRangeSum_rev (n + 1)]
        rw [finRangeSum_succ_shift (n + 1)]
        have hsub0 : n + 1 - (n + 1 - 0) = 0 := by omega
        have h0 : A (n + 1 - 0) * fpsComp m (fpsShift A) 0 = A (n + 1) := by
          simp only [Nat.sub_zero, fpsComp, finRangeSum, zero_add, fpsPow, fpsOne, hm0, mul_one]
        rw [hsub0, h0]
        congr 1
        apply finRangeSum_congr; intro r hr
        have hsub1 : n + 1 - (r + 1) = n - r := by omega
        have hsub2 : n + 1 - (n - r) = r + 1 := by omega
        rw [hsub1, hsub2, hm_split]
        simp only [fpsOne, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add, Nat.add_sub_cancel]
      rw [hterm]
      congr 1
      have hswap : finRangeSum (n + 1) (fun r => A (n - r) *
            finRangeSum (r + 1) (fun j => m (j + 1) * fpsPow A (j + 1) (r - j))) =
          finRangeSum (n + 1) (fun j => m (j + 1) *
            finRangeSum (n + 1 - j) (fun t => fpsPow A (j + 1) t * A (n - j - t))) := by
        have h1 : finRangeSum (n + 1) (fun r => A (n - r) *
              finRangeSum (r + 1) (fun j => m (j + 1) * fpsPow A (j + 1) (r - j))) =
            finRangeSum (n + 1) (fun r => finRangeSum (r + 1) (fun j =>
              m (j + 1) * (fpsPow A (j + 1) (r - j) * A (n - r)))) := by
          apply finRangeSum_congr; intro r _
          rw [finRangeSum_mul_left]
          apply finRangeSum_congr; intro j _
          rw [mul_comm (A (n - r)), mul_assoc]
        rw [h1]
        have h1' : finRangeSum (n + 1) (fun r => finRangeSum (r + 1) (fun j =>
              m (j + 1) * (fpsPow A (j + 1) (r - j) * A (n - r)))) =
            finRangeSum (n + 1) (fun r => finRangeSum (r + 1) (fun j =>
              m (j + 1) * (fpsPow A (j + 1) (r - j) * A (n - (j + (r - j)))))) := by
          apply finRangeSum_congr; intro r _
          apply finRangeSum_congr; intro j hj
          congr 3; omega
        rw [h1', ← finRangeSum_tri_swap n (fun j t => m (j + 1) * (fpsPow A (j + 1) t * A (n - (j + t))))]
        apply finRangeSum_congr; intro j _
        rw [finRangeSum_mul_left]
        apply finRangeSum_congr; intro t _
        rw [Nat.sub_add_eq]
      rw [hswap]
      apply finRangeSum_congr; intro j hj
      congr 1
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      rfl
    have hArec : A (n + 1) = finRangeSum (n + 1) (fun j => (-m (j + 1)) * fpsPow A (j + 2) (n - j)) :=
      compInvShiftPoly_rec m n
    rw [hmul, hArec]
    have hneg : finRangeSum (n + 1) (fun j => (-m (j + 1)) * fpsPow A (j + 2) (n - j)) +
        finRangeSum (n + 1) (fun j => m (j + 1) * fpsPow A (j + 2) (n - j)) = 0 := by
      rw [← finRangeSum_add]
      have h0 : finRangeSum (n + 1) (fun j =>
            (-m (j + 1)) * fpsPow A (j + 2) (n - j) + m (j + 1) * fpsPow A (j + 2) (n - j)) =
          finRangeSum (n + 1) (fun _ => (0 : R)) := by
        apply finRangeSum_congr; intro j _
        rw [← add_mul, neg_add_cancel, zero_mul]
      rw [h0, finRangeSum_zero]
    exact hneg

private theorem compInv_right {R : Type} [CommRing R] {m : Nat → R} (hm0 : m 0 = 1) :
    fpsComp (fpsShift m) (fpsShift (compInvShiftPoly m)) = fpsX := by
  have hshift : fpsShift m = fpsMul fpsX m := (fpsMul_fpsX_left m).symm
  rw [hshift, fpsComp_mul rfl, fpsComp_fpsX_left rfl, ← freeCumulantPoly_eq_comp hm0,
      fpsMul_shift_left, compInv_mul_cumulant hm0]
  funext n; cases n with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => rfl

private theorem compInv_left {R : Type} [CommRing R] {m : Nat → R} (hm0 : m 0 = 1) :
    fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX := by
  let A := compInvShiftPoly m
  have hA0 : A 0 = 1 := compInvShiftPoly_zero m
  let B := compInvShiftPoly A
  have hMA : fpsComp (fpsShift m) (fpsShift A) = fpsX := compInv_right hm0
  have hAB : fpsComp (fpsShift A) (fpsShift B) = fpsX := compInv_right hA0
  have hmB : fpsShift m = fpsShift B := by
    calc fpsShift m = fpsComp (fpsShift m) fpsX := (fpsComp_fpsX_right _).symm
      _ = fpsComp (fpsShift m) (fpsComp (fpsShift A) (fpsShift B)) := by rw [hAB]
      _ = fpsComp (fpsComp (fpsShift m) (fpsShift A)) (fpsShift B) := fpsComp_assoc rfl rfl
      _ = fpsComp fpsX (fpsShift B) := by rw [hMA]
      _ = fpsShift B := fpsComp_fpsX_left rfl
  rw [hmB]
  exact hAB

private theorem part3 (R : Type) [CommRing R] (m : Nat → R) (hm0 : m 0 = 1) :
    compInvShiftPoly m 0 = 1 ∧
    freeCumulantPoly m 0 = 1 ∧
    fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX ∧
    fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m) = fpsX ∧
    fpsShift m = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) ∧
    ∀ c : Nat → R, c 0 = 1 →
      fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → c = freeCumulantPoly m := by
  have hA0 : compInvShiftPoly m 0 = 1 := compInvShiftPoly_zero m
  have hC0 : freeCumulantPoly m 0 = 1 := rfl
  have hL : fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX := compInv_left hm0
  have hmul : fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m) = fpsX := by
    rw [fpsMul_shift_left, compInv_mul_cumulant hm0]
    funext n; cases n with
    | zero => rfl
    | succ k => cases k with | zero => rfl | succ _ => rfl
  have hvoic : fpsShift m = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) := by
    calc fpsShift m = fpsComp fpsX (fpsShift m) := (fpsComp_fpsX_left rfl).symm
      _ = fpsComp (fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m)) (fpsShift m) := by
          rw [hmul]
      _ = fpsMul (fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m))
            (fpsComp (freeCumulantPoly m) (fpsShift m)) := fpsComp_mul rfl
      _ = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) := by rw [hL]
  refine ⟨hA0, hC0, hL, hmul, hvoic, ?_⟩
  intro c hc0 hvoic'
  have hrec := (voiculescu_iff_rec hm0 hc0).mp hvoic'
  have hrecC := (voiculescu_iff_rec hm0 hC0).mp hvoic
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hc0
    | succ k =>
      have hk := (hrec k).symm.trans (hrecC k)
      simp only [finRangeSum, Nat.sub_self] at hk
      have hpow0 : fpsPow m (k + 1) 0 = 1 := by
        have hgen : ∀ p, fpsPow m p 0 = 1 := by
          intro p; induction p with
          | zero => rfl
          | succ p ihp => simp only [fpsPow, fpsMul, finRangeSum, zero_add, Nat.sub_zero, ihp, hm0, mul_one]
        exact hgen (k + 1)
      have hsum_eq : finRangeSum k (fun j => c (j + 1) * fpsPow m (j + 1) (k - j)) =
          finRangeSum k (fun j => freeCumulantPoly m (j + 1) * fpsPow m (j + 1) (k - j)) := by
        apply finRangeSum_congr
        intro j hj
        rw [ih (j + 1) (by omega)]
      rw [hpow0, mul_one, mul_one, hsum_eq] at hk
      exact add_left_cancel hk

private theorem part1 (R : Type) [CommRing R] (m c : Nat → R) (hm0 : m 0 = 1) (hc0 : c 0 = 1) :
    fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) ↔
      ∃ o : Nat → R, o 0 = 0 ∧ o 1 = 1 ∧
        fpsComp o (fpsShift m) = fpsX ∧ fpsMul o c = fpsX := by
  constructor
  · intro hvoic
    have hc_eq : c = freeCumulantPoly m := (part3 R m hm0).2.2.2.2.2 c hc0 hvoic
    refine ⟨fpsShift (compInvShiftPoly m), rfl, compInvShiftPoly_zero m,
      (part3 R m hm0).2.2.1, ?_⟩
    rw [hc_eq]
    exact (part3 R m hm0).2.2.2.1
  · rintro ⟨o, _, _, hcomp, hmul⟩
    calc fpsShift m = fpsComp fpsX (fpsShift m) := (fpsComp_fpsX_left rfl).symm
      _ = fpsComp (fpsMul o c) (fpsShift m) := by rw [hmul]
      _ = fpsMul (fpsComp o (fpsShift m)) (fpsComp c (fpsShift m)) := fpsComp_mul rfl
      _ = fpsMul fpsX (fpsComp c (fpsShift m)) := by rw [hcomp]

/-! ## 6. Explicit Degree 1–4 Partition Polynomials & Catalan Specialization (Part 4) -/

private theorem ring_two_mul {R : Type} [CommRing R] (x : R) : (2 : R) * x = x + x := by
  have h2 : (2 : R) = 1 + 1 := by
    rw [← Nat.cast_one]
    change ((2 : Nat) : R) = ((1 : Nat) : R) + ((1 : Nat) : R)
    rw [← Nat.cast_add]
  rw [h2, add_mul, one_mul]

private theorem ring_three_mul {R : Type} [CommRing R] (x : R) : (3 : R) * x = x + x + x := by
  have h3 : (3 : R) = 2 + 1 := by
    rw [← Nat.cast_one]
    change ((3 : Nat) : R) = ((2 : Nat) : R) + ((1 : Nat) : R)
    rw [← Nat.cast_add]
  rw [h3, add_mul, ring_two_mul, one_mul]

private theorem ring_four_mul {R : Type} [CommRing R] (x : R) : (4 : R) * x = x + x + x + x := by
  have h4 : (4 : R) = 3 + 1 := by
    rw [← Nat.cast_one]
    change ((4 : Nat) : R) = ((3 : Nat) : R) + ((1 : Nat) : R)
    rw [← Nat.cast_add]
  rw [h4, add_mul, ring_three_mul, one_mul]

private theorem fpsPow_one {R : Type} [CommRing R] (f : Nat → R) : fpsPow f 1 = f :=
  fpsMul_one_left f

private theorem fpsPow_eval_0 {R : Type} [CommRing R] {f : Nat → R} (hf0 : f 0 = 1) (k : Nat) :
    fpsPow f k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fpsPow, fpsMul, finRangeSum, zero_add, Nat.sub_zero, ih, hf0, mul_one]

private theorem fpsPow_eval_1 {R : Type} [CommRing R] {f : Nat → R} (hf0 : f 0 = 1) (k : Nat) :
    fpsPow f k 1 = (k : R) * f 1 := by
  induction k with
  | zero => simp only [fpsPow, fpsOne, Nat.cast_zero, zero_mul]
  | succ k ih =>
    simp only [fpsPow, fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
      fpsPow_eval_0 hf0, hf0, mul_one, one_mul, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem ring_five32 {R : Type} [CommRing R] : (5 : R) = 3 + 2 := by
  change ((5 : Nat) : R) = ((3 : Nat) : R) + ((2 : Nat) : R); rw [← Nat.cast_add]

private theorem ring_six33 {R : Type} [CommRing R] : (6 : R) = 3 + 3 := by
  change ((6 : Nat) : R) = ((3 : Nat) : R) + ((3 : Nat) : R); rw [← Nat.cast_add]

private theorem ring_eq_neg_of_add_eq_zero {R : Type} [CommRing R] {x y : R}
    (h : x + y = 0) : y = -x := by
  have h1 : -x + (x + y) = -x + 0 := congrArg (-x + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private theorem ring_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  symm
  apply ring_eq_neg_of_add_eq_zero
  calc a + b + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
    _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]

private theorem ring_neg_neg {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  (ring_eq_neg_of_add_eq_zero (neg_add_cancel a)).symm

private theorem part4a_moments {R : Type} [CommRing R] (c : Nat → R) (hc0 : c 0 = 1) :
    freeMomentPoly c 1 = c 1 ∧
    freeMomentPoly c 2 = c 2 + c 1 * c 1 ∧
    freeMomentPoly c 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 ∧
    freeMomentPoly c 4 =
      c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1 := by
  let m := freeMomentPoly c
  have hm0 : m 0 = 1 := freeMomentPoly_zero hc0
  have hm1 : m 1 = c 1 := by
    have h : m 1 = finRangeSum 1 (fun i => c (i + 1) * fpsPow m (i + 1) (0 - i)) :=
      freeMomentPoly_rec c 0
    simp only [finRangeSum, zero_add, Nat.sub_self, fpsPow_eval_0 hm0, mul_one] at h
    exact h
  have hm2 : m 2 = c 2 + c 1 * c 1 := by
    have h : m 2 = finRangeSum 2 (fun i => c (i + 1) * fpsPow m (i + 1) (1 - i)) :=
      freeMomentPoly_rec c 1
    simp only [finRangeSum, Nat.zero_add, zero_add, Nat.sub_zero, Nat.sub_self,
      fpsPow_eval_0 hm0, fpsPow_eval_1 hm0, Nat.cast_one, one_mul, mul_one, hm1] at h
    rw [h, add_comm]
  have hp2_2 : fpsPow m 2 2 = 2 * m 2 + m 1 * m 1 := by
    change fpsMul (fpsPow m 1) m 2 = 2 * m 2 + m 1 * m 1
    rw [fpsPow_one]
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self, hm0, mul_one, one_mul]
    have h21 : (2 : Nat) - 1 = 1 := rfl
    rw [h21, ring_two_mul]
    ac_rfl
  have hm3 : m 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 := by
    have h : m 3 = finRangeSum 3 (fun i => c (i + 1) * fpsPow m (i + 1) (2 - i)) :=
      freeMomentPoly_rec c 2
    simp only [finRangeSum, Nat.zero_add, zero_add, Nat.sub_zero, Nat.sub_self,
      fpsPow_one, fpsPow_eval_0 hm0, mul_one] at h
    have h21 : (2 : Nat) - 1 = 1 := rfl
    rw [h21, fpsPow_eval_1 hm0, hm1, hm2] at h
    have hc2 : ((2 : Nat) : R) = 2 := rfl
    rw [hc2] at h
    rw [h]
    simp only [ring_two_mul, ring_three_mul, mul_add, add_mul]
    rw [mul_comm (c 1) (c 2), ← mul_assoc (c 1) (c 1) (c 1)]
    ac_rfl
  have hm4 : m 4 = c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1 := by
    have h : m 4 = finRangeSum 4 (fun i => c (i + 1) * fpsPow m (i + 1) (3 - i)) :=
      freeMomentPoly_rec c 3
    simp only [finRangeSum, Nat.zero_add, zero_add, Nat.sub_zero, Nat.sub_self,
      fpsPow_one, fpsPow_eval_0 hm0, mul_one] at h
    have h11 : (1 : Nat) + 1 = 2 := rfl
    have h21 : (2 : Nat) + 1 = 3 := rfl
    have h31' : (3 : Nat) + 1 = 4 := rfl
    have h31 : (3 : Nat) - 1 = 2 := rfl
    have h32 : (3 : Nat) - 2 = 1 := rfl
    rw [h11, h21, h31', h31, h32, hp2_2, fpsPow_eval_1 hm0, hm1, hm2, hm3] at h
    have hc3 : ((3 : Nat) : R) = 3 := rfl
    have h6 : (6 : R) = 3 + 3 := ring_six33
    rw [hc3] at h
    rw [h, h6]
    simp only [ring_two_mul, ring_three_mul, ring_four_mul, mul_add, add_mul]
    have hab : c 1 * c 3 = c 3 * c 1 := mul_comm _ _
    have hac : c 1 * (c 2 * c 1) = c 2 * c 1 * c 1 := by rw [mul_comm (c 1), mul_assoc]
    have had : c 1 * (c 1 * c 1 * c 1) = c 1 * c 1 * c 1 * c 1 := by rw [mul_assoc, mul_assoc, mul_assoc]
    have hae : c 2 * (c 1 * c 1) = c 2 * c 1 * c 1 := (mul_assoc _ _ _).symm
    rw [hab, hac, had, hae]
    ac_rfl
  exact ⟨hm1, hm2, hm3, hm4⟩

private theorem part4a_inv_and_cum {R : Type} [CommRing R] (m : Nat → R) (hm0 : m 0 = 1) :
    (compInvShiftPoly m 1 = -m 1 ∧
     compInvShiftPoly m 2 = 2 * m 1 * m 1 - m 2 ∧
     compInvShiftPoly m 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 ∧
     compInvShiftPoly m 4 =
       14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
         6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4) ∧
    (freeCumulantPoly m 1 = m 1 ∧
     freeCumulantPoly m 2 = m 2 - m 1 * m 1 ∧
     freeCumulantPoly m 3 = m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1 ∧
     freeCumulantPoly m 4 =
       m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 -
         5 * m 1 * m 1 * m 1 * m 1) := by
  let a := compInvShiftPoly m
  let c := freeCumulantPoly m
  have ha0 : a 0 = 1 := compInvShiftPoly_zero m
  have hc0 : c 0 = 1 := rfl
  have hvoic : fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) := (part3 R m hm0).2.2.2.2.1
  have hm_eq : m = freeMomentPoly c := (part2 R c hc0).2.2 m hm0 hvoic
  obtain ⟨hm1, hm2, hm3, hm4⟩ := part4a_moments c hc0
  rw [← hm_eq] at hm1 hm2 hm3 hm4
  have hc1 : c 1 = m 1 := hm1.symm
  have hc2 : c 2 = m 2 - m 1 * m 1 := by
    rw [hm2, hc1, add_sub_cancel_right]
  have hc3 : c 3 = m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1 := by
    have hsub : m 3 - (3 * c 2 * c 1 + c 1 * c 1 * c 1) = c 3 := by
      rw [hm3, add_assoc, add_sub_cancel_right]
    rw [← hsub, hc1, hc2]
    simp only [sub_eq_add_neg, ring_two_mul, ring_three_mul, mul_add, add_mul,
      ring_neg_add, mul_neg, neg_mul, ring_neg_neg]
    have h1 : m 2 * m 1 = m 1 * m 2 := mul_comm _ _
    rw [h1]
    simp only [add_assoc, add_neg_cancel, add_zero]
  have hcast : ∀ a b : Nat, ((a : R) + (b : R)) = ((a + b : Nat) : R) := fun a b => (Nat.cast_add a b).symm
  have h10 : (10 : R) + (6 : R) = (4 : R) + (12 : R) := by
    change ((10 : Nat) : R) + ((6 : Nat) : R) = ((4 : Nat) : R) + ((12 : Nat) : R)
    rw [hcast, hcast]
  have hW : (5 : R) + (6 : R) = (2 : R) + (8 : R) + (1 : R) := by
    rw [← Nat.cast_one]
    change ((5 : Nat) : R) + ((6 : Nat) : R) = ((2 : Nat) : R) + ((8 : Nat) : R) + ((1 : Nat) : R)
    rw [hcast, hcast, hcast]
  have hcastmul : ∀ a b : Nat, ((a : R) * (b : R)) = ((a * b : Nat) : R) := by
    intro a b
    induction a with
    | zero => simp only [Nat.cast_zero, zero_mul, Nat.zero_mul]
    | succ a ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.succ_mul, Nat.cast_add]
  have h4x3 : (4 : R) * (3 : R) = (12 : R) := by
    change ((4 : Nat) : R) * ((3 : Nat) : R) = ((12 : Nat) : R); rw [hcastmul]
  have h4x2 : (4 : R) * (2 : R) = (8 : R) := by
    change ((4 : Nat) : R) * ((2 : Nat) : R) = ((8 : Nat) : R); rw [hcastmul]
  have h2x2 : (2 : R) * (2 : R) = (4 : R) := by
    change ((2 : Nat) : R) * ((2 : Nat) : R) = ((4 : Nat) : R); rw [hcastmul]
  have hc4 : c 4 = m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 -
      5 * m 1 * m 1 * m 1 * m 1 := by
    have hsum : c 4 + (2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1) = m 4 := by
      rw [hm4]; ac_rfl
    have hsub : c 4 = m 4 - (2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1) := by
      rw [← hsum, add_sub_cancel_right]
    rw [hsub, hc1, hc2, hc3]
    let X := m 1 * m 3
    let Y := m 2 * m 2
    let Z := m 1 * m 1 * m 2
    let W := m 1 * m 1 * m 1 * m 1
    have h13 : m 3 * m 1 = X := mul_comm _ _
    have h211 : m 2 * (m 1 * m 1) = Z := mul_comm _ _
    have h112 : m 1 * m 2 * m 1 = Z := by rw [mul_comm (m 1 * m 2), ← mul_assoc]
    have h1111 : m 1 * m 1 * (m 1 * m 1) = W := (mul_assoc _ _ _).symm
    have ht1 : 2 * (m 2 - m 1 * m 1) * (m 2 - m 1 * m 1) = 2 * Y - 4 * Z + 2 * W := by
      simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, ring_neg_add, ring_neg_neg]
      rw [mul_assoc (2 : R), mul_assoc (2 : R), mul_assoc (2 : R),
          mul_assoc (2 : R), h211, h1111]
      have h22 : -((2 : R) * Z) + -((2 : R) * Z) = -((4 : R) * Z) := by
        rw [← ring_neg_add, ← add_mul, ← h2x2, ring_two_mul, add_mul]
      calc 2 * Y + -(2 * Z) + (-(2 * Z) + 2 * W)
          = 2 * Y + (-(2 * Z) + -(2 * Z)) + 2 * W := by ac_rfl
        _ = 2 * Y + -(4 * Z) + 2 * W := by rw [h22]
    have ht2 : 4 * (m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1) * m 1 = 4 * X - 12 * Z + 8 * W := by
      simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul]
      have hA : 4 * (3 * m 1 * m 2) * m 1 = 12 * Z := by
        rw [mul_assoc (3 : R) (m 1), ← mul_assoc (4 : R) (3 : R), h4x3, mul_assoc (12 : R), h112]
      have hB : 4 * (2 * m 1 * m 1 * m 1) * m 1 = 8 * W := by
        rw [mul_assoc (2 : R) (m 1), mul_assoc (2 : R) (m 1 * m 1),
            ← mul_assoc (4 : R) (2 : R), h4x2, mul_assoc (8 : R)]
      rw [mul_assoc (4 : R), h13, hA, hB]
    have ht3 : 6 * (m 2 - m 1 * m 1) * m 1 * m 1 = 6 * Z - 6 * W := by
      simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul]
      rw [mul_assoc (6 : R), mul_assoc (6 : R), mul_assoc (m 2), h211,
          mul_assoc (6 : R), mul_assoc (6 : R), mul_assoc (m 1 * m 1), h1111]
    rw [ht1, ht2, ht3]
    have hlhs : 4 * m 1 * m 3 = 4 * X := mul_assoc _ _ _
    have hlhs2 : 2 * m 2 * m 2 = 2 * Y := mul_assoc _ _ _
    have hlhs3 : 10 * m 1 * m 1 * m 2 = 10 * Z := by rw [mul_assoc (10 : R), mul_assoc (10 : R)]
    have hlhs4 : 5 * m 1 * m 1 * m 1 * m 1 = 5 * W := by
      rw [mul_assoc (5 : R), mul_assoc (5 : R), mul_assoc (5 : R)]
    rw [hlhs, hlhs2, hlhs3, hlhs4]
    have hZeq : -(4 * Z) + -(12 * Z) + 6 * Z = -(10 * Z) := by
      apply ring_eq_neg_of_add_eq_zero
      calc 10 * Z + (-(4 * Z) + -(12 * Z) + 6 * Z)
          = (10 * Z + 6 * Z) + -(4 * Z + 12 * Z) := by rw [ring_neg_add]; ac_rfl
        _ = (10 + 6) * Z + -((4 + 12) * Z) := by rw [← add_mul, ← add_mul]
        _ = 0 := by rw [h10, add_neg_cancel]
    have hWeq : 2 * W + 8 * W + -(6 * W) + W = 5 * W := by
      have hadd : 5 * W + 6 * W = 2 * W + 8 * W + W := by
        calc 5 * W + 6 * W = (5 + 6) * W := (add_mul _ _ _).symm
          _ = (2 + 8 + 1) * W := by rw [hW]
          _ = 2 * W + 8 * W + W := by rw [add_mul, add_mul, one_mul]
      calc 2 * W + 8 * W + -(6 * W) + W
          = (2 * W + 8 * W + W) + -(6 * W) := by ac_rfl
        _ = (5 * W + 6 * W) + -(6 * W) := by rw [← hadd]
        _ = 5 * W + (6 * W + -(6 * W)) := by rw [add_assoc]
        _ = 5 * W := by rw [add_neg_cancel, add_zero]
    simp only [sub_eq_add_neg]
    have hinner : 2 * Y + -(4 * Z) + 2 * W + (4 * X + -(12 * Z) + 8 * W) + (6 * Z + -(6 * W)) + W =
        4 * X + 2 * Y + -(10 * Z) + 5 * W := by
      calc 2 * Y + -(4 * Z) + 2 * W + (4 * X + -(12 * Z) + 8 * W) + (6 * Z + -(6 * W)) + W
          = 4 * X + 2 * Y + (-(4 * Z) + -(12 * Z) + 6 * Z) + (2 * W + 8 * W + -(6 * W) + W) := by ac_rfl
        _ = 4 * X + 2 * Y + -(10 * Z) + 5 * W := by rw [hZeq, hWeq]
    rw [hinner]
    simp only [ring_neg_add, ring_neg_neg]
    ac_rfl
  have hac : fpsMul a c = fpsOne := compInv_mul_cumulant hm0
  have ha1 : a 1 = -m 1 := by
    have h := congrFun hac 1
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
      ha0, hc0, hc1, one_mul, mul_one, fpsOne] at h
    exact ring_eq_neg_of_add_eq_zero h
  have ha2 : a 2 = 2 * m 1 * m 1 - m 2 := by
    have h := congrFun hac 2
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
      ha0, hc0, hc1, hc2, ha1, one_mul, mul_one, fpsOne] at h
    have h' : a 2 = -(m 2 - m 1 * m 1 + (-m 1) * m 1) := ring_eq_neg_of_add_eq_zero h
    rw [h']
    simp only [sub_eq_add_neg, ring_two_mul, ring_neg_add, ring_neg_neg, neg_mul, add_mul]
    ac_rfl
  have ha3 : a 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 := by
    have h := congrFun hac 3
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
      ha0, hc0, hc1, hc2, hc3, ha1, ha2, one_mul, mul_one, fpsOne] at h
    have h' : a 3 = -((m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1) +
        (-m 1) * (m 2 - m 1 * m 1) + (2 * m 1 * m 1 - m 2) * m 1) :=
      ring_eq_neg_of_add_eq_zero h
    have h5' : (5 : R) = 3 + 2 := ring_five32
    rw [h', h5']
    simp only [sub_eq_add_neg, ring_two_mul, ring_three_mul, mul_add, add_mul,
      ring_neg_add, ring_neg_neg, mul_neg, neg_mul]
    have h21 : m 2 * m 1 = m 1 * m 2 := mul_comm _ _
    have h111 : m 1 * (m 1 * m 1) = m 1 * m 1 * m 1 := (mul_assoc _ _ _).symm
    rw [h21, h111]
    generalize (-m 3) = NM3
    generalize (-(m 1 * m 1 * m 1)) = NQ
    generalize (m 1 * m 2) = P
    ac_rfl
  have ha4 : a 4 = 14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
      6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4 := by
    have h := congrFun hac 4
    simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
      ha0, hc0, hc1, hc2, hc3, hc4, ha1, ha2, ha3, one_mul, mul_one, fpsOne] at h
    have h' : a 4 = -(c 4 + a 1 * c 3 + a 2 * c 2 + a 3 * c 1) := by
      have h'' := ring_eq_neg_of_add_eq_zero h
      simpa only [hc1, hc2, hc3, hc4, ha1, ha2, ha3] using h''
    rw [h', hc1, hc2, hc3, hc4, ha1, ha2, ha3]
    let X := m 1 * m 3
    let Y := m 2 * m 2
    let Z := m 1 * m 1 * m 2
    let W := m 1 * m 1 * m 1 * m 1
    have h13 : m 3 * m 1 = X := mul_comm _ _
    have h211 : m 2 * (m 1 * m 1) = Z := mul_comm _ _
    have h112b : m 1 * m 2 * m 1 = Z := by rw [mul_comm (m 1 * m 2), ← mul_assoc]
    have h1111b : m 1 * m 1 * (m 1 * m 1) = W := (mul_assoc _ _ _).symm
    have hc4_rw : m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 - 5 * m 1 * m 1 * m 1 * m 1 =
        m 4 + -(4 * X) + -(2 * Y) + 10 * Z + -(5 * W) := by
      simp only [sub_eq_add_neg]
      rw [mul_assoc (4 : R), mul_assoc (2 : R), mul_assoc (10 : R), mul_assoc (10 : R),
          mul_assoc (5 : R), mul_assoc (5 : R), mul_assoc (5 : R)]
    have ha1c3 : (-m 1) * (m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1) = -X + 3 * Z + -(2 * W) := by
      simp only [sub_eq_add_neg, mul_add, mul_neg, neg_mul, ring_neg_neg]
      rw [mul_comm (m 1) (3 * m 1 * m 2), mul_assoc (3 : R), mul_assoc (3 : R), h112b,
          mul_comm (m 1) (2 * m 1 * m 1 * m 1), mul_assoc (2 : R), mul_assoc (2 : R),
          mul_assoc (2 : R)]
    have ha2c2 : (2 * m 1 * m 1 - m 2) * (m 2 - m 1 * m 1) = 3 * Z + -(2 * W) + -Y := by
      simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, ring_neg_add, ring_neg_neg]
      rw [mul_assoc (2 : R) (m 1), mul_assoc (2 : R), mul_assoc (2 : R) (m 1 * m 1), h1111b, h211]
      have h21Z : 2 * Z + Z = 3 * Z := by rw [ring_two_mul, ring_three_mul]
      calc 2 * Z + -Y + (-(2 * W) + Z) = (2 * Z + Z) + -(2 * W) + -Y := by ac_rfl
        _ = 3 * Z + -(2 * W) + -Y := by rw [h21Z]
    have ha3c1 : (-5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3) * m 1 = -(5 * W) + 5 * Z + -X := by
      simp only [sub_eq_add_neg, add_mul, neg_mul]
      have hA : 5 * m 1 * m 1 * m 1 * m 1 = 5 * W := by
        rw [mul_assoc (5 : R), mul_assoc (5 : R), mul_assoc (5 : R)]
      have hB : 5 * m 1 * m 2 * m 1 = 5 * Z := by
        rw [mul_assoc (5 : R) (m 1), mul_assoc (5 : R) (m 1 * m 2), h112b]
      rw [hA, hB, h13]
    rw [hc4_rw, ha1c3, ha2c2, ha3c1]
    have hX6 : 4 * X + X + X = 6 * X := by
      calc 4 * X + X + X = (4 + 1 + 1) * X := by rw [add_mul, add_mul, one_mul]
        _ = 6 * X := by
          congr 1; rw [← Nat.cast_one]
          change ((4 : Nat) : R) + ((1 : Nat) : R) + ((1 : Nat) : R) = ((6 : Nat) : R)
          rw [hcast, hcast]
    have hY3 : 2 * Y + Y = 3 * Y := by
      calc 2 * Y + Y = (2 + 1) * Y := by rw [add_mul, one_mul]
        _ = 3 * Y := by
          congr 1; rw [← Nat.cast_one]
          change ((2 : Nat) : R) + ((1 : Nat) : R) = ((3 : Nat) : R)
          rw [hcast]
    have hZ21 : 10 * Z + 3 * Z + 3 * Z + 5 * Z = 21 * Z := by
      calc 10 * Z + 3 * Z + 3 * Z + 5 * Z = (10 + 3 + 3 + 5) * Z := by rw [add_mul, add_mul, add_mul]
        _ = 21 * Z := by
          congr 1
          change ((10 : Nat) : R) + ((3 : Nat) : R) + ((3 : Nat) : R) + ((5 : Nat) : R) = ((21 : Nat) : R)
          rw [hcast, hcast, hcast]
    have hW14 : 5 * W + 2 * W + 2 * W + 5 * W = 14 * W := by
      calc 5 * W + 2 * W + 2 * W + 5 * W = (5 + 2 + 2 + 5) * W := by rw [add_mul, add_mul, add_mul]
        _ = 14 * W := by
          congr 1
          change ((5 : Nat) : R) + ((2 : Nat) : R) + ((2 : Nat) : R) + ((5 : Nat) : R) = ((14 : Nat) : R)
          rw [hcast, hcast, hcast]
    have hrhs : 14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 + 6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4 =
        14 * W + -(21 * Z) + 6 * X + 3 * Y + -m 4 := by
      simp only [sub_eq_add_neg]
      rw [mul_assoc (14 : R), mul_assoc (14 : R), mul_assoc (14 : R),
          mul_assoc (21 : R), mul_assoc (21 : R), mul_assoc (6 : R), mul_assoc (3 : R)]
    rw [hrhs]
    simp only [ring_neg_add, ring_neg_neg]
    calc -m 4 + 4 * X + 2 * Y + -(10 * Z) + 5 * W + (X + -(3 * Z) + 2 * W) +
          (-(3 * Z) + 2 * W + Y) + (5 * W + -(5 * Z) + X)
        = (5 * W + 2 * W + 2 * W + 5 * W) + -(10 * Z + 3 * Z + 3 * Z + 5 * Z) +
          (4 * X + X + X) + (2 * Y + Y) + -m 4 := by
            simp only [ring_neg_add]; ac_rfl
      _ = 14 * W + -(21 * Z) + 6 * X + 3 * Y + -m 4 := by rw [hW14, hZ21, hX6, hY3]
  exact ⟨⟨ha1, ha2, ha3, ha4⟩, ⟨hc1, hc2, hc3, hc4⟩⟩

mutual
private theorem planeTreeWeight_ones {R : Type} [CommRing R] :
    (t : PlaneTree) → planeTreeWeight (fun _ => (1 : R)) t = 1
  | .node cs => by
    show (1 : R) * planeTreeWeight.planeForestWeight (fun _ => (1 : R)) cs = 1
    rw [one_mul]
    exact planeForestWeight_ones cs

private theorem planeForestWeight_ones {R : Type} [CommRing R] :
    (cs : List PlaneTree) → planeTreeWeight.planeForestWeight (fun _ => (1 : R)) cs = 1
  | [] => rfl
  | x :: xs => by
    show planeTreeWeight (fun _ => (1 : R)) x *
      planeTreeWeight.planeForestWeight (fun _ => (1 : R)) xs = 1
    rw [planeTreeWeight_ones x, planeForestWeight_ones xs, mul_one]
end

private theorem listSum_ones {R : Type} [CommRing R] {α : Type} (xs : List α) :
    listSum (xs.map (fun _ => (1 : R))) = (xs.length : R) := by
  induction xs with
  | nil => simp only [List.map_nil, listSum, List.length_nil, Nat.cast_zero]
  | cons _ xs ih =>
    simp only [List.map_cons, listSum, ih, List.length_cons, Nat.cast_succ, add_comm]

private theorem part4b (R : Type) [CommRing R] :
    (∀ n : Nat, freeMomentPoly (fun _ => (1 : R)) n = ((planeTreesOfSize n).length : R)) ∧
    compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) 1 = -1 ∧
    ∀ n : Nat, 2 ≤ n → compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) n = 0 := by
  let c : Nat → R := fun _ => 1
  let m := freeMomentPoly c
  have hcat : ∀ n : Nat, m n = ((planeTreesOfSize n).length : R) := by
    intro n
    unfold m freeMomentPoly
    have hmap : (planeTreesOfSize n).map (planeTreeWeight c) =
        (planeTreesOfSize n).map (fun _ => (1 : R)) :=
      List.map_congr_left (fun t _ => planeTreeWeight_ones t)
    rw [hmap, listSum_ones]
  let aTarget : Nat → R
    | 0 => 1
    | 1 => -1
    | _ + 2 => 0
  have hm0 : m 0 = 1 := freeMomentPoly_zero rfl
  have hc_eq : freeCumulantPoly m = c :=
    ((part3 R m hm0).2.2.2.2.2 c rfl (part2 R c rfl).2.1).symm
  have hmul1 : fpsMul (compInvShiftPoly m) c = fpsOne := by
    rw [← hc_eq]
    exact compInv_mul_cumulant hm0
  have hmul2 : fpsMul aTarget c = fpsOne := by
    funext n
    cases n with
    | zero =>
      simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, aTarget, c, mul_one, fpsOne]
    | succ k =>
      cases k with
      | zero =>
        simp only [fpsMul, finRangeSum, zero_add, Nat.sub_zero, Nat.sub_self,
          aTarget, c, mul_one, add_neg_cancel, fpsOne]
      | succ r =>
        unfold fpsMul
        rw [finRangeSum_succ_shift (r + 2), finRangeSum_succ_shift (r + 1)]
        have h0 : finRangeSum (r + 1) (fun i => aTarget (i + 2) * c (r + 2 - (i + 2))) = 0 := by
          trans finRangeSum (r + 1) (fun _ => (0 : R))
          · exact finRangeSum_congr (fun i _ => by simp only [aTarget, zero_mul])
          · exact finRangeSum_zero (r + 1)
        rw [h0, add_zero]
        simp only [aTarget, c, mul_one, add_neg_cancel, fpsOne]
  have ha_eq : compInvShiftPoly m = aTarget := by
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h1 := congrFun hmul1 n
      have h2 := congrFun hmul2 n
      have heq := h1.trans h2.symm
      simp only [fpsMul, finRangeSum, c, mul_one] at heq
      have hprev : finRangeSum n (fun i => compInvShiftPoly m i) =
          finRangeSum n (fun i => aTarget i) :=
        finRangeSum_congr (fun i hi => ih i hi)
      rw [hprev] at heq
      exact add_left_cancel heq
  refine ⟨hcat, ?_, ?_⟩
  · rw [ha_eq]
  · intro n hn
    rw [ha_eq]
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ _ => rfl

private theorem main_proof : type_of% @OMA.S_mo_412573.main := by
  refine ⟨part1, part2, part3, ?_, part4b⟩
  intro R _ c m hc0 hm0
  have h1 := part4a_moments c hc0
  have h2 := part4a_inv_and_cum m hm0
  exact ⟨h1, h2.1, h2.2⟩

end OMA.P_mo_412573

theorem OMA.solution : type_of% @OMA.S_mo_412573.main := OMA.P_mo_412573.main_proof
