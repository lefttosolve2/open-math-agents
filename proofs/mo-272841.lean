import OMAStatements.S_mo_272841

namespace OMA.P_mo_272841

open OMA.S_mo_272841

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma fin7_elim {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ i : Fin 7, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6

private lemma sumNat_zero {k : Type} [Field k] (m : ℕ) :
    sumNat m (fun _ => (0 : k)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumNat, ih]

private lemma sumNat_add {k : Type} [Field k] (m : ℕ) (f g : ℕ → k) :
    sumNat m (fun r => f r + g r) = sumNat m f + sumNat m g := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih => simp [sumNat, ih]; ring

private lemma sumNat_smul_left {k : Type} [Field k] (m : ℕ) (a : k) (f : ℕ → k) :
    sumNat m (fun r => a * f r) = a * sumNat m f := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih => simp [sumNat, ih]; ring

private lemma sumNat_if_smul {k : Type} [Field k] (n : ℕ) (a : k) (A : ∀ r, r < n → k) :
    sumNat n (fun r => if hr : r < n then a * A r hr else 0) =
    a * sumNat n (fun r => if hr : r < n then A r hr else 0) := by
  rw [← sumNat_smul_left]
  congr 1; funext r
  by_cases hr : r < n <;> simp [hr]

private lemma sumNat_if_add {k : Type} [Field k] (n : ℕ) (A : ∀ r, r < n → k) (B : ∀ r, r < n → k) :
    sumNat n (fun r => if hr : r < n then A r hr + B r hr else 0) =
    sumNat n (fun r => if hr : r < n then A r hr else 0) + sumNat n (fun r => if hr : r < n then B r hr else 0) := by
  rw [← sumNat_add]
  congr 1; funext r
  by_cases hr : r < n <;> simp [hr]

private lemma sumNat_swap {k : Type} [Field k] (m n : ℕ) (h : ℕ → ℕ → k) :
    sumNat m (fun r => sumNat n (fun s => h r s)) =
    sumNat n (fun s => sumNat m (fun r => h r s)) := by
  induction m with
  | zero => simp [sumNat, sumNat_zero]
  | succ m ih => simp [sumNat, ih, sumNat_add]

private lemma sumNat_single {k : Type} [Field k] (m j : ℕ) (hj : j < m) (f : ℕ → k)
    (hf : ∀ r : ℕ, r < m → r ≠ j → f r = 0) :
    sumNat m f = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hjm : j = m
    · subst hjm
      have h0 : ∀ r ≤ j, sumNat r f = 0 := by
        intro r hrj
        induction r with
        | zero => rfl
        | succ r ihr =>
          simp only [sumNat]
          have hlt : r < j := hrj
          rw [ihr (Nat.le_of_lt hlt), hf r (Nat.lt_succ_of_lt hlt) (Nat.ne_of_lt hlt), zero_add]
      rw [h0 j (le_refl j), zero_add]
    · have hlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
      have hfm : f m = 0 := hf m (Nat.lt_succ_self m) (Ne.symm hjm)
      rw [ih hlt (fun r hr hne => hf r (Nat.lt_trans hr (Nat.lt_succ_self m)) hne), hfm, add_zero]

private def prefixVec {k : Type} [Field k] (n m : ℕ) (v : Fin n → k) : Fin n → k :=
  fun i => if i.1 < m then v i else 0

private lemma prefixVec_zero {k : Type} [Field k] (n : ℕ) (v : Fin n → k) :
    prefixVec n 0 v = fun _ => 0 := by
  funext i; simp [prefixVec]

private lemma prefixVec_full {k : Type} [Field k] (n : ℕ) (v : Fin n → k) :
    prefixVec n n v = v := by
  funext i; simp [prefixVec, i.2]

private lemma prefixVec_succ {k : Type} [Field k] (n m : ℕ) (hm : m < n) (v : Fin n → k) :
    prefixVec n (m + 1) v = fun i => prefixVec n m v i + v ⟨m, hm⟩ * stdBasis n ⟨m, hm⟩ i := by
  funext i
  simp only [prefixVec, stdBasis]
  by_cases h1 : i.1 < m
  · have h2 : i.1 < m + 1 := Nat.lt_succ_of_lt h1
    have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, h2, hne]
  · by_cases h2 : i.1 = m
    · have hlt : i.1 < m + 1 := by omega
      have heq : i = ⟨m, hm⟩ := Fin.ext h2
      simp [heq]
    · have hlt : ¬ i.1 < m + 1 := by omega
      have hne : i ≠ ⟨m, hm⟩ := fun h => h2 (congrArg Fin.val h)
      simp [h1, hlt, hne]

private lemma linear_map_zero {k : Type} [Field k] {n : ℕ}
    (L : (Fin n → k) → (Fin n → k))
    (hsmul : ∀ x : Fin n → k, ∀ a : k, L (fun i => a * x i) = fun i => a * L x i) :
    L (fun _ => 0) = fun _ => 0 := by
  have h1 : (fun _ : Fin n => (0 : k)) = fun i => (0 : k) * (fun _ => 0) i := by
    funext i; ring
  rw [h1, hsmul]
  funext i; ring

private lemma linear_expand {k : Type} [Field k] {n : ℕ}
    (L : (Fin n → k) → (Fin n → k))
    (hsmul : ∀ x : Fin n → k, ∀ a : k, L (fun i => a * x i) = fun i => a * L x i)
    (hadd : ∀ x y : Fin n → k, L (fun i => x i + y i) = fun i => L x i + L y i)
    (v : Fin n → k) (r : Fin n) :
    L v r = sumNat n (fun s => if hs : s < n then v ⟨s, hs⟩ * L (stdBasis n ⟨s, hs⟩) r else 0) := by
  suffices h : ∀ m : ℕ, m ≤ n →
      L (prefixVec n m v) r = sumNat m (fun s => if hs : s < n then v ⟨s, hs⟩ * L (stdBasis n ⟨s, hs⟩) r else 0) by
    simpa [prefixVec_full] using h n (le_refl n)
  intro m hm
  induction m with
  | zero =>
    rw [prefixVec_zero, linear_map_zero L hsmul]
    rfl
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    rw [prefixVec_succ n m hm' v, hadd, hsmul]
    simp only [sumNat, hm', ↓reduceDIte]
    rw [ih (Nat.le_of_lt hm')]

private lemma mulB_expand_left {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))
    (hsmulL : ∀ x y : Fin n → k, ∀ a : k, mulB (fun i => a * x i) y = fun i => a * mulB x y i)
    (haddL : ∀ x y z : Fin n → k, mulB (fun i => x i + y i) z = fun i => mulB x z i + mulB y z i)
    (v w : Fin n → k) (r : Fin n) :
    mulB v w r = sumNat n (fun s => if hs : s < n then v ⟨s, hs⟩ * mulB (stdBasis n ⟨s, hs⟩) w r else 0) :=
  linear_expand (fun x => mulB x w) (fun x a => hsmulL x w a) (fun x y => haddL x y w) v r

private lemma mulB_expand_right {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))
    (hsmulR : ∀ x y : Fin n → k, ∀ a : k, mulB x (fun i => a * y i) = fun i => a * mulB x y i)
    (haddR : ∀ x y z : Fin n → k, mulB x (fun i => y i + z i) = fun i => mulB x y i + mulB x z i)
    (w v : Fin n → k) (r : Fin n) :
    mulB w v r = sumNat n (fun s => if hs : s < n then v ⟨s, hs⟩ * mulB w (stdBasis n ⟨s, hs⟩) r else 0) :=
  linear_expand (fun y => mulB w y) (fun y a => hsmulR w y a) (fun y z => haddR w y z) v r

private lemma dual_eval_assoc_left {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))
    (hsmulR : ∀ x y : Fin n → k, ∀ a : k, mulB x (fun i => a * y i) = fun i => a * mulB x y i)
    (haddR : ∀ x y z : Fin n → k, mulB x (fun i => y i + z i) = fun i => mulB x y i + mulB x z i)
    (hassoc : ∀ x y z : Fin n → k, mulB (mulB x y) z = mulB x (mulB y z))
    (f u v w : Fin n → k) :
    sumNat n (fun r => if hr : r < n then
      f ⟨r, hr⟩ * mulB u (mulB v w) ⟨r, hr⟩ else 0) =
    sumNat n (fun s => if hs : s < n then
      w ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
        f ⟨r, hr⟩ * mulB (mulB u v) (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) else 0) := by
  have h1 : ∀ r : ℕ, (if hr : r < n then f ⟨r, hr⟩ * mulB u (mulB v w) ⟨r, hr⟩ else 0) =
      sumNat n (fun s => if hs : s < n then
        if hr : r < n then w ⟨s, hs⟩ * (f ⟨r, hr⟩ * mulB (mulB u v) (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩)
        else 0 else 0) := by
    intro r
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]
      rw [← hassoc u v w, mulB_expand_right mulB hsmulR haddR (mulB u v) w ⟨r, hr⟩, ← sumNat_if_smul]
      congr 1; funext s
      by_cases hs : s < n
      · simp only [hs, ↓reduceDIte]; ring
      · simp [hs]
    · simp [hr, sumNat_zero]
  have h1' : sumNat n (fun r => if hr : r < n then f ⟨r, hr⟩ * mulB u (mulB v w) ⟨r, hr⟩ else 0) =
      sumNat n (fun r => sumNat n (fun s => if hs : s < n then
        if hr : r < n then w ⟨s, hs⟩ * (f ⟨r, hr⟩ * mulB (mulB u v) (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩)
        else 0 else 0)) := by
    congr 1; funext r; exact h1 r
  rw [h1', sumNat_swap]
  congr 1; funext s
  by_cases hs : s < n
  · simp only [hs, ↓reduceDIte, sumNat_if_smul]
  · simp [hs, sumNat_zero]

private lemma dual_eval_assoc_right {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))
    (hsmulL : ∀ x y : Fin n → k, ∀ a : k, mulB (fun i => a * x i) y = fun i => a * mulB x y i)
    (haddL : ∀ x y z : Fin n → k, mulB (fun i => x i + y i) z = fun i => mulB x z i + mulB y z i)
    (hassoc : ∀ x y z : Fin n → k, mulB (mulB x y) z = mulB x (mulB y z))
    (f u v w : Fin n → k) :
    sumNat n (fun r => if hr : r < n then
      f ⟨r, hr⟩ * mulB (mulB u v) w ⟨r, hr⟩ else 0) =
    sumNat n (fun s => if hs : s < n then
      u ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
        f ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) (mulB v w) ⟨r, hr⟩ else 0) else 0) := by
  have h1 : ∀ r : ℕ, (if hr : r < n then f ⟨r, hr⟩ * mulB (mulB u v) w ⟨r, hr⟩ else 0) =
      sumNat n (fun s => if hs : s < n then
        if hr : r < n then u ⟨s, hs⟩ * (f ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) (mulB v w) ⟨r, hr⟩)
        else 0 else 0) := by
    intro r
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]
      rw [hassoc u v w, mulB_expand_left mulB hsmulL haddL u (mulB v w) ⟨r, hr⟩, ← sumNat_if_smul]
      congr 1; funext s
      by_cases hs : s < n
      · simp only [hs, ↓reduceDIte]; ring
      · simp [hs]
    · simp [hr, sumNat_zero]
  have h1' : sumNat n (fun r => if hr : r < n then f ⟨r, hr⟩ * mulB (mulB u v) w ⟨r, hr⟩ else 0) =
      sumNat n (fun r => sumNat n (fun s => if hs : s < n then
        if hr : r < n then u ⟨s, hs⟩ * (f ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) (mulB v w) ⟨r, hr⟩)
        else 0 else 0)) := by
    congr 1; funext r; exact h1 r
  rw [h1', sumNat_swap]
  congr 1; funext s
  by_cases hs : s < n
  · simp only [hs, ↓reduceDIte, sumNat_if_smul]
  · simp [hs, sumNat_zero]

private lemma trivExt_symmetric {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (oneB : Fin n → k)
    (hB : isAssocUnitalAlg mulB oneB) :
    isSymmetricAlg (trivExtMul mulB (stdBasis n)) (trivExtOne oneB) (trivExtForm oneB) := by
  rcases hB with ⟨hsmulL, hsmulR, haddL, haddR, hassoc, hone⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- smul left
    intro x y a
    funext idx
    by_cases h : idx.1 < n
    · conv_lhs => rw [trivExtMul]
      conv_rhs => rw [trivExtMul]
      simp only [h, ↓reduceDIte]
      have hx : (fun i : Fin n => a * x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          fun i => a * (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) i := rfl
      rw [hx, hsmulL]
    · simp only [trivExtMul, h, ↓reduceDIte]
      have hx : (fun i : Fin n => a * x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          fun i => a * (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) i := rfl
      rw [hx, hsmulR, ← sumNat_smul_left]
      congr 1; funext r
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]; ring
      · simp [hr]
  · -- smul right
    intro x y a
    funext idx
    by_cases h : idx.1 < n
    · simp only [trivExtMul, h, ↓reduceDIte]
      have hy : (fun i : Fin n => a * y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          fun i => a * (fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) i := rfl
      rw [hy, hsmulR]
    · simp only [trivExtMul, h, ↓reduceDIte]
      have hy : (fun i : Fin n => a * y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          fun i => a * (fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) i := rfl
      rw [hy, hsmulL, ← sumNat_smul_left]
      congr 1; funext r
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]; ring
      · simp [hr]
  · -- add left
    intro x y z
    funext idx
    by_cases h : idx.1 < n
    · simp only [trivExtMul, h, ↓reduceDIte]
      rw [haddL]
    · simp only [trivExtMul, h, ↓reduceDIte]
      rw [haddR, ← sumNat_add]
      congr 1; funext r
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]; ring
      · simp [hr]
  · -- add right
    intro x y z
    funext idx
    by_cases h : idx.1 < n
    · simp only [trivExtMul, h, ↓reduceDIte]
      rw [haddR]
    · simp only [trivExtMul, h, ↓reduceDIte]
      rw [haddL, ← sumNat_add]
      congr 1; funext r
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]; ring
      · simp [hr]
  · -- assoc
    intro x y z
    let b1 : Fin n → k := fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let b2 : Fin n → k := fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let b3 : Fin n → k := fun i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let f1 : Fin n → k := fun i => x ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    let f2 : Fin n → k := fun i => y ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    let f3 : Fin n → k := fun i => z ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    funext idx
    by_cases h : idx.1 < n
    · have houter : ∀ u v : Fin (n + n) → k,
          trivExtMul mulB (stdBasis n) u v idx =
          mulB (fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩)
               (fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) ⟨idx.1, h⟩ :=
        fun u v => by simp [trivExtMul, h]
      have hL : (fun i : Fin n => trivExtMul mulB (stdBasis n) x y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          mulB b1 b2 := by
        funext i; simp [trivExtMul, i.2, b1, b2]
      have hR : (fun i : Fin n => trivExtMul mulB (stdBasis n) y z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          mulB b2 b3 := by
        funext i; simp [trivExtMul, i.2, b2, b3]
      rw [houter, houter, hL, hR, hassoc]
    · conv_lhs => rw [trivExtMul]
      conv_rhs => rw [trivExtMul]
      simp only [h, ↓reduceDIte]
      let j : Fin n := ⟨idx.1 - n, by omega⟩
      have hnot : ∀ s : ℕ, ¬ (n + s < n) := fun s hs => by omega
      have hsub : ∀ (s : ℕ) (hs : s < n), (⟨n + s - n, by omega⟩ : Fin n) = ⟨s, hs⟩ :=
        fun s hs => Fin.ext (Nat.add_sub_cancel_left n s)
      have hL_b : (fun i : Fin n => trivExtMul mulB (stdBasis n) x y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          mulB b1 b2 := by
        funext i; simp [trivExtMul, i.2, b1, b2]
      have hR_b : (fun i : Fin n => trivExtMul mulB (stdBasis n) y z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) =
          mulB b2 b3 := by
        funext i; simp [trivExtMul, i.2, b2, b3]
      have hL_f : ∀ (s : ℕ) (hs : s < n), trivExtMul mulB (stdBasis n) x y ⟨n + s, Nat.add_lt_add_left hs n⟩ =
          sumNat n (fun r => if hr : r < n then
            f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b1 ⟨r, hr⟩ + f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) := by
        intro s hs
        simp only [trivExtMul, hnot s, ↓reduceDIte, hsub s hs]; rfl
      have hR_f : ∀ (s : ℕ) (hs : s < n), trivExtMul mulB (stdBasis n) y z ⟨n + s, Nat.add_lt_add_left hs n⟩ =
          sumNat n (fun r => if hr : r < n then
            f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b2 ⟨r, hr⟩ + f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) := by
        intro s hs
        simp only [trivExtMul, hnot s, ↓reduceDIte, hsub s hs]; rfl
      rw [hL_b, hR_b]
      have hL_f' : ∀ (s : ℕ) (hs : s < n),
          (if hs' : s < n then
            f3 ⟨s, hs'⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs'⟩ +
            trivExtMul mulB (stdBasis n) x y ⟨n + s, Nat.add_lt_add_left hs' n⟩ * mulB b3 (stdBasis n j) ⟨s, hs'⟩
          else 0) =
          (if hs' : s < n then
            f3 ⟨s, hs'⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs'⟩ +
            sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs'⟩) b1 ⟨r, hr⟩ +
              f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs'⟩) ⟨r, hr⟩ else 0) *
              mulB b3 (stdBasis n j) ⟨s, hs'⟩ else 0) := by
        intro s hs; simp only [hs, ↓reduceDIte, hL_f s hs]
      have hR_f' : ∀ (s : ℕ) (hs : s < n),
          (if hs' : s < n then
            trivExtMul mulB (stdBasis n) y z ⟨n + s, Nat.add_lt_add_left hs' n⟩ * mulB (stdBasis n j) b1 ⟨s, hs'⟩ +
            f1 ⟨s, hs'⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs'⟩
          else 0) =
          (if hs' : s < n then
            sumNat n (fun r => if hr : r < n then
              f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs'⟩) b2 ⟨r, hr⟩ +
              f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs'⟩) ⟨r, hr⟩ else 0) *
              mulB (stdBasis n j) b1 ⟨s, hs'⟩ +
            f1 ⟨s, hs'⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs'⟩ else 0) := by
        intro s hs; simp only [hs, ↓reduceDIte, hR_f s hs]
      have hL_sum :
          sumNat n (fun s => if hs : s < n then
            f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ +
            trivExtMul mulB (stdBasis n) x y ⟨n + s, Nat.add_lt_add_left hs n⟩ * mulB b3 (stdBasis n j) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then
            f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ +
            sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b1 ⟨r, hr⟩ +
              f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) *
              mulB b3 (stdBasis n j) ⟨s, hs⟩ else 0) := by
        congr 1; funext s; by_cases hs : s < n
        · exact hL_f' s hs
        · simp [hs]
      have hR_sum :
          sumNat n (fun s => if hs : s < n then
            trivExtMul mulB (stdBasis n) y z ⟨n + s, Nat.add_lt_add_left hs n⟩ * mulB (stdBasis n j) b1 ⟨s, hs⟩ +
            f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then
            sumNat n (fun r => if hr : r < n then
              f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b2 ⟨r, hr⟩ +
              f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) *
              mulB (stdBasis n j) b1 ⟨s, hs⟩ +
            f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0) := by
        congr 1; funext s; by_cases hs : s < n
        · exact hR_f' s hs
        · simp [hs]
      change sumNat n (fun s => if hs : s < n then
            f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ +
            trivExtMul mulB (stdBasis n) x y ⟨n + s, Nat.add_lt_add_left hs n⟩ * mulB b3 (stdBasis n j) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then
            trivExtMul mulB (stdBasis n) y z ⟨n + s, Nat.add_lt_add_left hs n⟩ * mulB (stdBasis n j) b1 ⟨s, hs⟩ +
            f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0)
      rw [hL_sum, hR_sum]
      have hsplitL :
          sumNat n (fun s => if hs : s < n then
            f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ +
            sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b1 ⟨r, hr⟩ +
              f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) *
              mulB b3 (stdBasis n j) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ else 0) +
          sumNat n (fun s => if hs : s < n then
            mulB b3 (stdBasis n j) ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b1 ⟨r, hr⟩ else 0) else 0) +
          sumNat n (fun s => if hs : s < n then
            mulB b3 (stdBasis n j) ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) else 0) := by
        simp only [← sumNat_add]
        congr 1; funext s
        by_cases hs : s < n
        · simp only [hs, ↓reduceDIte]; rw [sumNat_if_add]; ring
        · simp [hs]
      have hsplitR :
          sumNat n (fun s => if hs : s < n then
            sumNat n (fun r => if hr : r < n then
              f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b2 ⟨r, hr⟩ +
              f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) *
              mulB (stdBasis n j) b1 ⟨s, hs⟩ +
            f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then
            mulB (stdBasis n j) b1 ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b2 ⟨r, hr⟩ else 0) else 0) +
          sumNat n (fun s => if hs : s < n then
            mulB (stdBasis n j) b1 ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) else 0) +
          sumNat n (fun s => if hs : s < n then f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0) := by
        simp only [← sumNat_add]
        congr 1; funext s
        by_cases hs : s < n
        · simp only [hs, ↓reduceDIte]; rw [sumNat_if_add]; ring
        · simp [hs]
      rw [hsplitL, hsplitR]
      have e1_raw := dual_eval_assoc_right mulB hsmulL haddL hassoc f3 (mulB (stdBasis n j) b1) oneB b2
      have e2_raw := dual_eval_assoc_right mulB hsmulL haddL hassoc f2 (mulB b3 (stdBasis n j)) oneB b1
      have e2'_raw := dual_eval_assoc_left mulB hsmulR haddR hassoc f2 b3 oneB (mulB (stdBasis n j) b1)
      have e3_raw := dual_eval_assoc_left mulB hsmulR haddR hassoc f1 b2 oneB (mulB b3 (stdBasis n j))
      have hterm1 :
          sumNat n (fun s => if hs : s < n then f3 ⟨s, hs⟩ * mulB (stdBasis n j) (mulB b1 b2) ⟨s, hs⟩ else 0) =
          sumNat n (fun s => if hs : s < n then
            mulB (stdBasis n j) b1 ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f3 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b2 ⟨r, hr⟩ else 0) else 0) := by
        have h1 : ∀ s, mulB (stdBasis n s) (mulB oneB b2) = mulB (stdBasis n s) b2 := fun s => by rw [(hone b2).1]
        have h2 : mulB (mulB (mulB (stdBasis n j) b1) oneB) b2 = mulB (stdBasis n j) (mulB b1 b2) := by
          rw [(hone (mulB (stdBasis n j) b1)).2, hassoc]
        simpa only [h1, h2] using e1_raw
      have hterm2 :
          sumNat n (fun s => if hs : s < n then
            mulB b3 (stdBasis n j) ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB (stdBasis n ⟨s, hs⟩) b1 ⟨r, hr⟩ else 0) else 0) =
          sumNat n (fun s => if hs : s < n then
            mulB (stdBasis n j) b1 ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f2 ⟨r, hr⟩ * mulB b3 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) else 0) := by
        have h1 : ∀ s, mulB (stdBasis n s) (mulB oneB b1) = mulB (stdBasis n s) b1 := fun s => by rw [(hone b1).1]
        have h2 : mulB (mulB (mulB b3 (stdBasis n j)) oneB) b1 = mulB b3 (mulB oneB (mulB (stdBasis n j) b1)) := by
          rw [(hone (mulB b3 (stdBasis n j))).2, (hone (mulB (stdBasis n j) b1)).1, hassoc]
        have h3 : ∀ s, mulB (mulB b3 oneB) (stdBasis n s) = mulB b3 (stdBasis n s) := fun s => by rw [(hone b3).2]
        have he2 := e2_raw
        simp only [h1, h2] at he2
        have he2' := e2'_raw
        simp only [h3] at he2'
        exact he2.symm.trans he2'
      have hterm3 :
          sumNat n (fun s => if hs : s < n then
            mulB b3 (stdBasis n j) ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              f1 ⟨r, hr⟩ * mulB b2 (stdBasis n ⟨s, hs⟩) ⟨r, hr⟩ else 0) else 0) =
          sumNat n (fun s => if hs : s < n then f1 ⟨s, hs⟩ * mulB (mulB b2 b3) (stdBasis n j) ⟨s, hs⟩ else 0) := by
        have h1 : ∀ s, mulB (mulB b2 oneB) (stdBasis n s) = mulB b2 (stdBasis n s) := by
          intro s; rw [(hone b2).2]
        have h2 : mulB b2 (mulB oneB (mulB b3 (stdBasis n j))) = mulB (mulB b2 b3) (stdBasis n j) := by
          rw [(hone (mulB b3 (stdBasis n j))).1, hassoc]
        simpa only [h1, h2] using e3_raw.symm
      rw [hterm1, hterm2, hterm3]
  · -- one
    intro x
    constructor <;>
    · funext idx
      by_cases h : idx.1 < n
      · simp only [trivExtMul, trivExtOne, h, ↓reduceDIte]
        have h1 : (fun i : Fin n => if hi : i.1 < n then oneB ⟨i.1, hi⟩ else 0) = oneB := by
          funext i; simp [i.2]
        rw [h1]
        first | exact congrFun (hone _).1 ⟨idx.1, h⟩ | exact congrFun (hone _).2 ⟨idx.1, h⟩
      · conv_lhs => rw [trivExtMul]
        simp only [h, ↓reduceDIte]
        let j : Fin n := ⟨idx.1 - n, by omega⟩
        have h0'' : ∀ (r : ℕ) (hr : r < n), trivExtOne oneB ⟨n + r, Nat.add_lt_add_left hr n⟩ = (0 : k) :=
          fun r hr => by simp [trivExtOne, show ¬ n + r < n by omega]
        have h1'' : (fun i : Fin n => trivExtOne oneB ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) = oneB := by
          funext i; simp [trivExtOne, i.2]
        rw [h1'']
        have idx_eq : idx = ⟨n + j.1, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h)).symm
        first
        | (have hsum : sumNat n (fun r => if hr : r < n then
              x ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (stdBasis n j) oneB ⟨r, hr⟩ +
              trivExtOne oneB ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) (stdBasis n j) ⟨r, hr⟩ else 0) =
              x idx := by
            have hsimp : (fun r => if hr : r < n then
                x ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (stdBasis n j) oneB ⟨r, hr⟩ +
                trivExtOne oneB ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) (stdBasis n j) ⟨r, hr⟩ else 0) =
                (fun r => if hr : r < n then x ⟨n + r, Nat.add_lt_add_left hr n⟩ * stdBasis n j ⟨r, hr⟩ else 0) := by
              funext r
              by_cases hr : r < n
              · simp only [hr, ↓reduceDIte, h0'' r hr, (hone (stdBasis n j)).2]; ring
              · simp [hr]
            rw [hsimp, sumNat_single n j.1 j.2]
            · simp only [j.2, ↓reduceDIte, stdBasis, ↓reduceIte, mul_one, ← idx_eq]
            · intro r hr hne
              simp only [hr, ↓reduceDIte, stdBasis]
              have hne' : (⟨r, hr⟩ : Fin n) ≠ j := fun hh => hne (congrArg Fin.val hh)
              simp [hne']
           exact hsum)
        | (have hsum : sumNat n (fun r => if hr : r < n then
              trivExtOne oneB ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (stdBasis n j) (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) ⟨r, hr⟩ +
              x ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB oneB (stdBasis n j) ⟨r, hr⟩ else 0) =
              x idx := by
            have hsimp : (fun r => if hr : r < n then
                trivExtOne oneB ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB (stdBasis n j) (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩) ⟨r, hr⟩ +
                x ⟨n + r, Nat.add_lt_add_left hr n⟩ * mulB oneB (stdBasis n j) ⟨r, hr⟩ else 0) =
                (fun r => if hr : r < n then x ⟨n + r, Nat.add_lt_add_left hr n⟩ * stdBasis n j ⟨r, hr⟩ else 0) := by
              funext r
              by_cases hr : r < n
              · simp only [hr, ↓reduceDIte, h0'' r hr, (hone (stdBasis n j)).1]; ring
              · simp [hr]
            rw [hsimp, sumNat_single n j.1 j.2]
            · simp only [j.2, ↓reduceDIte, stdBasis, ↓reduceIte, mul_one, ← idx_eq]
            · intro r hr hne
              simp only [hr, ↓reduceDIte, stdBasis]
              have hne' : (⟨r, hr⟩ : Fin n) ≠ j := fun hh => hne (congrArg Fin.val hh)
              simp [hne']
           exact hsum)
  · -- form smul
    intro x a
    simp only [trivExtForm, ← sumNat_smul_left]
    congr 1; funext r
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]; ring
    · simp [hr]
  · -- form add
    intro x y
    simp only [trivExtForm, ← sumNat_add]
    congr 1; funext r
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]; ring
    · simp [hr]
  · -- form symmetric
    intro x y
    let b1 : Fin n → k := fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let b2 : Fin n → k := fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let f1 : Fin n → k := fun i => x ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    let f2 : Fin n → k := fun i => y ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    have eval_form : ∀ u v : Fin (n + n) → k,
        trivExtForm oneB (trivExtMul mulB (stdBasis n) u v) =
        sumNat n (fun r => if hr : r < n then
          v ⟨n + r, Nat.add_lt_add_left hr n⟩ * u ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ +
          u ⟨n + r, Nat.add_lt_add_left hr n⟩ * v ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ else 0) := by
      intro u v
      let bu : Fin n → k := fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
      let bv : Fin n → k := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
      let fu : Fin n → k := fun i => u ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
      let fv : Fin n → k := fun i => v ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
      have hnot : ∀ r : ℕ, r < n → ¬ (n + r < n) := fun r _ h => by omega
      have hsub : ∀ r (hr : r < n), (⟨n + r - n, by omega⟩ : Fin n) = ⟨r, hr⟩ := fun r hr => Fin.ext (Nat.add_sub_cancel_left n r)
      simp only [trivExtForm, trivExtMul]
      have hinner : ∀ r : ℕ,
          (if hr : r < n then
            oneB ⟨r, hr⟩ *
              (if h : n + r < n then mulB bu bv ⟨n + r, h⟩
               else sumNat n (fun s => if hs : s < n then
                 fv ⟨s, hs⟩ * mulB (stdBasis n ⟨n + r - n, by omega⟩) bu ⟨s, hs⟩ +
                 fu ⟨s, hs⟩ * mulB bv (stdBasis n ⟨n + r - n, by omega⟩) ⟨s, hs⟩ else 0))
          else 0) =
          sumNat n (fun s => if hr : r < n then if hs : s < n then
            fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
            fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩)
          else 0 else 0) := by
        intro r
        by_cases hr : r < n
        · simp only [hr, hnot r hr, ↓reduceDIte, hsub r hr]; rw [← sumNat_smul_left]
          congr 1; funext s
          by_cases hs : s < n
          · simp only [hs, ↓reduceDIte]; ring
          · simp [hs]
        · simp [hr, sumNat_zero]
      have hswap :
          sumNat n (fun r => if hr : r < n then
            oneB ⟨r, hr⟩ *
              (if h : n + r < n then mulB bu bv ⟨n + r, h⟩
               else sumNat n (fun s => if hs : s < n then
                 fv ⟨s, hs⟩ * mulB (stdBasis n ⟨n + r - n, by omega⟩) bu ⟨s, hs⟩ +
                 fu ⟨s, hs⟩ * mulB bv (stdBasis n ⟨n + r - n, by omega⟩) ⟨s, hs⟩ else 0))
          else 0) =
          sumNat n (fun s => sumNat n (fun r => if hr : r < n then if hs : s < n then
            fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
            fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩)
          else 0 else 0)) := by
        rw [← sumNat_swap]
        congr 1; funext r; exact hinner r
      rw [hswap]
      congr 1; funext s
      by_cases hs : s < n
      · simp only [hs, ↓reduceDIte]
        have hadd' :
            sumNat n (fun r => if hr : r < n then
              fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
              fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩) else 0) =
            fv ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩ else 0) +
            fu ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩ else 0) := by
          rw [← sumNat_smul_left, ← sumNat_smul_left, ← sumNat_add]
          congr 1; funext r
          by_cases hr : r < n <;> simp [hr]
        rw [hadd']
        rw [← mulB_expand_left mulB hsmulL haddL oneB bu ⟨s, hs⟩, (hone bu).1]
        rw [← mulB_expand_right mulB hsmulR haddR bv oneB ⟨s, hs⟩, (hone bv).2]
      · simp [hs, sumNat_zero]
    rw [eval_form x y, eval_form y x]
    congr 1; funext r
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]; ring
    · simp [hr]
  · -- nondegenerate
    intro x ⟨idx, hne⟩
    have eval_form : ∀ u v : Fin (n + n) → k,
        trivExtForm oneB (trivExtMul mulB (stdBasis n) u v) =
        sumNat n (fun r => if hr : r < n then
          v ⟨n + r, Nat.add_lt_add_left hr n⟩ * u ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ +
          u ⟨n + r, Nat.add_lt_add_left hr n⟩ * v ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ else 0) := by
      intro u v
      let bu : Fin n → k := fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
      let bv : Fin n → k := fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
      let fu : Fin n → k := fun i => u ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
      let fv : Fin n → k := fun i => v ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
      have hnot : ∀ r : ℕ, r < n → ¬ (n + r < n) := fun r _ h => by omega
      have hsub : ∀ r (hr : r < n), (⟨n + r - n, by omega⟩ : Fin n) = ⟨r, hr⟩ := fun r hr => Fin.ext (Nat.add_sub_cancel_left n r)
      simp only [trivExtForm, trivExtMul]
      have hinner : ∀ r : ℕ,
          (if hr : r < n then
            oneB ⟨r, hr⟩ *
              (if h : n + r < n then mulB bu bv ⟨n + r, h⟩
               else sumNat n (fun s => if hs : s < n then
                 fv ⟨s, hs⟩ * mulB (stdBasis n ⟨n + r - n, by omega⟩) bu ⟨s, hs⟩ +
                 fu ⟨s, hs⟩ * mulB bv (stdBasis n ⟨n + r - n, by omega⟩) ⟨s, hs⟩ else 0))
          else 0) =
          sumNat n (fun s => if hr : r < n then if hs : s < n then
            fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
            fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩)
          else 0 else 0) := by
        intro r
        by_cases hr : r < n
        · simp only [hr, hnot r hr, ↓reduceDIte, hsub r hr]; rw [← sumNat_smul_left]
          congr 1; funext s
          by_cases hs : s < n
          · simp only [hs, ↓reduceDIte]; ring
          · simp [hs]
        · simp [hr, sumNat_zero]
      have hswap :
          sumNat n (fun r => if hr : r < n then
            oneB ⟨r, hr⟩ *
              (if h : n + r < n then mulB bu bv ⟨n + r, h⟩
               else sumNat n (fun s => if hs : s < n then
                 fv ⟨s, hs⟩ * mulB (stdBasis n ⟨n + r - n, by omega⟩) bu ⟨s, hs⟩ +
                 fu ⟨s, hs⟩ * mulB bv (stdBasis n ⟨n + r - n, by omega⟩) ⟨s, hs⟩ else 0))
          else 0) =
          sumNat n (fun s => sumNat n (fun r => if hr : r < n then if hs : s < n then
            fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
            fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩)
          else 0 else 0)) := by
        rw [← sumNat_swap]
        congr 1; funext r; exact hinner r
      rw [hswap]
      congr 1; funext s
      by_cases hs : s < n
      · simp only [hs, ↓reduceDIte]
        have hadd' :
            sumNat n (fun r => if hr : r < n then
              fv ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩) +
              fu ⟨s, hs⟩ * (oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩) else 0) =
            fv ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              oneB ⟨r, hr⟩ * mulB (stdBasis n ⟨r, hr⟩) bu ⟨s, hs⟩ else 0) +
            fu ⟨s, hs⟩ * sumNat n (fun r => if hr : r < n then
              oneB ⟨r, hr⟩ * mulB bv (stdBasis n ⟨r, hr⟩) ⟨s, hs⟩ else 0) := by
          rw [← sumNat_smul_left, ← sumNat_smul_left, ← sumNat_add]
          congr 1; funext r
          by_cases hr : r < n <;> simp [hr]
        rw [hadd']
        rw [← mulB_expand_left mulB hsmulL haddL oneB bu ⟨s, hs⟩, (hone bu).1]
        rw [← mulB_expand_right mulB hsmulR haddR bv oneB ⟨s, hs⟩, (hone bv).2]
      · simp [hs, sumNat_zero]
    by_cases h : idx.1 < n
    · refine ⟨stdBasis (n + n) ⟨n + idx.1, by omega⟩, ?_⟩
      rw [eval_form]
      have hsingle : sumNat n (fun r => if hr : r < n then
          stdBasis (n + n) ⟨n + idx.1, by omega⟩ ⟨n + r, Nat.add_lt_add_left hr n⟩ *
            x ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ +
          x ⟨n + r, Nat.add_lt_add_left hr n⟩ *
            stdBasis (n + n) ⟨n + idx.1, by omega⟩ ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ else 0) =
          x idx := by
        rw [sumNat_single n idx.1 h]
        · simp only [h, ↓reduceDIte, stdBasis]
          have h1 : (⟨n + idx.1, Nat.add_lt_add_left h n⟩ : Fin (n + n)) = ⟨n + idx.1, by omega⟩ := rfl
          have h2 : (⟨idx.1, Nat.lt_of_lt_of_le h (Nat.le_add_right n n)⟩ : Fin (n + n)) ≠ ⟨n + idx.1, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          simp [h1, h2]
        · intro r hr hrne
          simp only [hr, ↓reduceDIte, stdBasis]
          have h1 : (⟨n + r, Nat.add_lt_add_left hr n⟩ : Fin (n + n)) ≠ ⟨n + idx.1, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          have h2 : (⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ : Fin (n + n)) ≠ ⟨n + idx.1, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          simp [h1, h2]
      rw [hsingle]; exact hne
    · have hlt : idx.1 - n < n := by omega
      refine ⟨stdBasis (n + n) ⟨idx.1 - n, by omega⟩, ?_⟩
      rw [eval_form]
      have hsingle : sumNat n (fun r => if hr : r < n then
          stdBasis (n + n) ⟨idx.1 - n, by omega⟩ ⟨n + r, Nat.add_lt_add_left hr n⟩ *
            x ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ +
          x ⟨n + r, Nat.add_lt_add_left hr n⟩ *
            stdBasis (n + n) ⟨idx.1 - n, by omega⟩ ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ else 0) =
          x idx := by
        rw [sumNat_single n (idx.1 - n) hlt]
        · simp only [hlt, ↓reduceDIte, stdBasis]
          have h1 : (⟨n + (idx.1 - n), Nat.add_lt_add_left hlt n⟩ : Fin (n + n)) ≠ ⟨idx.1 - n, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          have h2 : (⟨idx.1 - n, Nat.lt_of_lt_of_le hlt (Nat.le_add_right n n)⟩ : Fin (n + n)) = ⟨idx.1 - n, by omega⟩ := rfl
          simp [h1, h2]
          exact congrArg x (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h)))
        · intro r hr hrne
          simp only [hr, ↓reduceDIte, stdBasis]
          have h1 : (⟨n + r, Nat.add_lt_add_left hr n⟩ : Fin (n + n)) ≠ ⟨idx.1 - n, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          have h2 : (⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right n n)⟩ : Fin (n + n)) ≠ ⟨idx.1 - n, by omega⟩ := by
            intro hh; have hval := congrArg Fin.val hh; simp only at hval; omega
          simp [h1, h2]
      rw [hsingle]; exact hne

private lemma nakayama3_symmetric {k : Type} [Field k] :
    isSymmetricAlg (@nakayama3Mul k _) (@nakayama3One k _) (@nakayama3Form k _) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul]; try ring)
  · intro x y a; funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul]; try ring)
  · intro x y z; funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul]; try ring)
  · intro x y z; funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul]; try ring)
  · intro x y z; funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul]; try ring)
  · intro x; constructor <;> (funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;> (simp [nakayama3Mul, nakayama3One]; try ring))
  · intro x a; simp [nakayama3Form]
  · intro x y; simp [nakayama3Form]
  · intro x y; simp [nakayama3Form, nakayama3Mul]; ring
  · intro x ⟨i, hi⟩
    revert hi; revert i
    refine fin3_elim ?_ ?_ ?_
    · intro h0; exact ⟨stdBasis 3 2, by simp [nakayama3Form, nakayama3Mul, stdBasis, h0]⟩
    · intro h1; exact ⟨stdBasis 3 1, by simp [nakayama3Form, nakayama3Mul, stdBasis, h1]⟩
    · intro h2; exact ⟨stdBasis 3 0, by simp [nakayama3Form, nakayama3Mul, stdBasis, h2]⟩

private lemma penny_symmetric {k : Type} [Field k] :
    isSymmetricAlg (@pennyMul k _) (@pennyOne k _) (@pennyForm k _) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul]; try ring)
  · intro x y a; funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul]; try ring)
  · intro x y z; funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul]; try ring)
  · intro x y z; funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul]; try ring)
  · intro x y z; funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul]; try ring)
  · intro x; constructor <;> (funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [pennyMul, pennyOne]; try ring))
  · intro x a; simp [pennyForm]; ring
  · intro x y; simp [pennyForm]; ring
  · intro x y; simp [pennyForm, pennyMul]; ring
  · intro x ⟨i, hi⟩
    revert hi; revert i
    refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact ⟨stdBasis 7 2, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 1, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 0, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 4, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 3, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 6, by simp [pennyForm, pennyMul, stdBasis, h]⟩
    · intro h; exact ⟨stdBasis 7 5, by simp [pennyForm, pennyMul, stdBasis, h]⟩

private lemma penny_idempotents {k : Type} [Field k] :
    let e1 : Fin 7 → k := stdBasis 7 0
    let e2 : Fin 7 → k := stdBasis 7 3
    (∀ i : Fin 7, e1 i + e2 i = pennyOne i) ∧
    pennyMul e1 e1 = e1 ∧ pennyMul e2 e2 = e2 ∧
    pennyMul e1 e2 = (fun _ => 0) ∧ pennyMul e2 e1 = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [stdBasis, pennyOne]
  · funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [pennyMul, stdBasis]
  · funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [pennyMul, stdBasis]
  · funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [pennyMul, stdBasis]
  · funext i; revert i; refine fin7_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [pennyMul, stdBasis]

private lemma quat_assoc_unital : isAssocUnitalAlg quatMul quatOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y a; funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul]; try ring)
  · intro x y a; funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul]; try ring)
  · intro x y z; funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul]; try ring)
  · intro x y z; funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul]; try ring)
  · intro x y z; funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul]; try ring)
  · intro x; constructor <;> (funext i; revert i; refine fin4_elim ?_ ?_ ?_ ?_ <;> (simp [quatMul, quatOne]; try ring))

private lemma quat_norm_zero {x : Fin 4 → ℚ}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0) : x = fun _ => 0 := by
  have s0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have s1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have s2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have s3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  have le0 : x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have := add_nonneg (add_nonneg s1 s2) s3
    simpa [add_assoc] using le_add_of_nonneg_right (a := x 0 ^ 2) this
  have le1 : x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have h1 : x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_add_of_nonneg_left s0
    have h2 : x 0 ^ 2 + x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) :=
      le_add_of_nonneg_right (add_nonneg s2 s3)
    simpa [add_assoc] using le_trans h1 h2
  have le2 : x 2 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have h1 : x 2 ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := le_add_of_nonneg_left (add_nonneg s0 s1)
    exact le_trans h1 (le_add_of_nonneg_right s3)
  have le3 : x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg s0 s1) s2)
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (h ▸ le0) s0)
  have h1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (h ▸ le1) s1)
  have h2 : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (h ▸ le2) s2)
  have h3 : x 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (h ▸ le3) s3)
  funext i; revert i; exact fin4_elim h0 h1 h2 h3

private lemma quat_symmetric : isSymmetricAlg quatMul quatOne quatForm := by
  refine ⟨quat_assoc_unital, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x a; simp [quatForm]
  · intro x y; simp [quatForm]
  · intro x y; simp [quatForm, quatMul]; ring
  · intro x ⟨i, hi⟩
    refine ⟨fun j => if j = 0 then x 0 else -x j, ?_⟩
    simp only [quatForm, quatMul]; simp only [↓reduceIte]
    have hsum : (x 0 * x 0 -
        x 1 * (if (1 : Fin 4) = 0 then x 0 else -x 1) -
        x 2 * (if (2 : Fin 4) = 0 then x 0 else -x 2) -
        x 3 * (if (3 : Fin 4) = 0 then x 0 else -x 3)) =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by simp; ring
    rw [hsum]
    intro h0
    exact hi (congrFun (quat_norm_zero h0) i)

private lemma quat_no_zero_divisors (x y : Fin 4 → ℚ)
    (hxy : quatMul x y = fun _ => 0) : x = (fun _ => 0) ∨ y = (fun _ => 0) := by
  let nx := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  let ny := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  have heuler :
      quatMul x y 0 ^ 2 + quatMul x y 1 ^ 2 + quatMul x y 2 ^ 2 + quatMul x y 3 ^ 2 = nx * ny := by
    simp only [quatMul, nx, ny]; ring
  have hz : nx * ny = 0 := by
    rw [← heuler, hxy]; ring
  rcases mul_eq_zero.mp hz with hnx | hny
  · exact Or.inl (quat_norm_zero hnx)
  · exact Or.inr (quat_norm_zero hny)

private lemma quat_no_nontrivial_idempotents (e : Fin 4 → ℚ)
    (he : quatMul e e = e) : e = (fun _ => 0) ∨ e = quatOne := by
  let d : Fin 4 → ℚ := fun i => e i - quatOne i
  have hd : quatMul e d = fun _ => 0 := by
    funext i
    have hi := congrFun he i
    revert hi; revert i
    refine fin4_elim ?_ ?_ ?_ ?_
    · intro h; simp only [quatMul, d, quatOne] at h ⊢
      calc e 0 * (e 0 - 1) - e 1 * (e 1 - 0) - e 2 * (e 2 - 0) - e 3 * (e 3 - 0)
          = (e 0 * e 0 - e 1 * e 1 - e 2 * e 2 - e 3 * e 3) - e 0 := by ring
        _ = e 0 - e 0 := by rw [h]
        _ = 0 := sub_self _
    · intro h; simp only [quatMul, d, quatOne] at h ⊢
      calc e 0 * (e 1 - 0) + e 1 * (e 0 - 1) + e 2 * (e 3 - 0) - e 3 * (e 2 - 0)
          = (e 0 * e 1 + e 1 * e 0 + e 2 * e 3 - e 3 * e 2) - e 1 := by ring
        _ = e 1 - e 1 := by rw [h]
        _ = 0 := sub_self _
    · intro h; simp only [quatMul, d, quatOne] at h ⊢
      calc e 0 * (e 2 - 0) - e 1 * (e 3 - 0) + e 2 * (e 0 - 1) + e 3 * (e 1 - 0)
          = (e 0 * e 2 - e 1 * e 3 + e 2 * e 0 + e 3 * e 1) - e 2 := by ring
        _ = e 2 - e 2 := by rw [h]
        _ = 0 := sub_self _
    · intro h; simp only [quatMul, d, quatOne] at h ⊢
      calc e 0 * (e 3 - 0) + e 1 * (e 2 - 0) - e 2 * (e 1 - 0) + e 3 * (e 0 - 1)
          = (e 0 * e 3 + e 1 * e 2 - e 2 * e 1 + e 3 * e 0) - e 3 := by ring
        _ = e 3 - e 3 := by rw [h]
        _ = 0 := sub_self _
  rcases quat_no_zero_divisors e d hd with h0 | h1
  · exact Or.inl h0
  · right
    funext i
    have hi := congrFun h1 i
    simp only [d] at hi
    exact sub_eq_zero.mp hi

end OMA.P_mo_272841

theorem OMA.solution : type_of% @OMA.S_mo_272841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ n mulB oneB hB
    exact OMA.P_mo_272841.trivExt_symmetric mulB oneB hB
  · intro k _; exact OMA.P_mo_272841.nakayama3_symmetric
  · intro k _; exact ⟨OMA.P_mo_272841.penny_symmetric, OMA.P_mo_272841.penny_idempotents⟩
  · exact ⟨OMA.P_mo_272841.quat_symmetric, OMA.P_mo_272841.quat_no_zero_divisors,
      OMA.P_mo_272841.quat_no_nontrivial_idempotents,
      OMA.P_mo_272841.trivExt_symmetric OMA.S_mo_272841.quatMul OMA.S_mo_272841.quatOne
        OMA.P_mo_272841.quat_assoc_unital⟩
