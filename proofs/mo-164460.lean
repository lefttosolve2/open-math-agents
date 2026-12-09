import OMAStatements.S_mo_164460

/-!
# Proof of MO 164460: Automorphisms of Nilmanifolds

Self-contained formalization of Dynkin's finite Baker-Campbell-Hausdorff (BCH) group law via
formal noncommutative power series, the Specht-Wever Lie-element theorem, smoothness of the
exponential-coordinate real Lie group `(Fin n → ℝ, realBCH b s)`, construction of the uniform
diagonal BCH sublattice `Γ₀ = M · ℤ^n` (simultaneously a `ℤ`-Lie subalgebra, discrete cocompact
BCH subgroup, and unconditionally `GL(n, ℤ)`-invariant with `m = 1`), finite-order congruence
invariance of arbitrary positive-integer diagonal sublattices under `A^[m]`, and refutation of
the fixed-vector remark `A^m(q) = q` for hyperbolic automorphisms.
-/

namespace MO164460Proof

open OMA.S_mo_164460
open scoped TensorProduct Matrix Pointwise

/-! ### Block 1: Formal noncommutative power series `Series α` and scalar `FPS` -/

abbrev Series (α : Type*) := List α → ℚ

lemma double_sum_eq_sigma {α : Type*} {β : α → Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : ∀ a, Finset (β a)) (f : ∀ a, β a → M) :
    ∑ a ∈ s, ∑ b ∈ t a, f a b = ∑ p ∈ s.sigma t, f p.1 p.2 :=
  Finset.sum_sigma' s t f

lemma length_take_add_drop {α : Type*} (i : ℕ) (w : List α) :
    (w.take i).length + (w.drop i).length = w.length := by
  rw [← List.length_append, List.take_append_drop]

def oneS {α : Type*} : Series α := fun w => if w = [] then 1 else 0

def singleS {α : Type*} [DecidableEq α] (a : α) : Series α :=
  fun w => if w = [a] then 1 else 0

def commS {α : Type*} (f g : Series α) : Series α :=
  fun w => wordMul f g w - wordMul g f w

def adS {α : Type*} (u : Series α) : ℕ → Series α → Series α
  | 0, v => v
  | m + 1, v => commS u (adS u m v)

def projDeg {α : Type*} (k : ℕ) (f : Series α) : Series α :=
  fun w => if w.length = k then f w else 0

lemma wordMul_zero {α : Type*} (f : Series α) : wordMul f 0 = 0 := by
  ext w; simp [wordMul]

lemma zero_wordMul {α : Type*} (g : Series α) : wordMul 0 g = 0 := by
  ext w; simp [wordMul]

lemma wordMul_add {α : Type*} (f g h : Series α) :
    wordMul f (g + h) = wordMul f g + wordMul f h := by
  ext w; simp [wordMul, mul_add, Finset.sum_add_distrib]

lemma add_wordMul {α : Type*} (f g h : Series α) :
    wordMul (f + g) h = wordMul f h + wordMul g h := by
  ext w; simp [wordMul, add_mul, Finset.sum_add_distrib]

lemma wordMul_sub {α : Type*} (f g h : Series α) :
    wordMul f (g - h) = wordMul f g - wordMul f h := by
  ext w; simp [wordMul, mul_sub, Finset.sum_sub_distrib]

lemma sub_wordMul {α : Type*} (f g h : Series α) :
    wordMul (f - g) h = wordMul f h - wordMul g h := by
  ext w; simp [wordMul, sub_mul, Finset.sum_sub_distrib]

lemma wordMul_neg {α : Type*} (f g : Series α) :
    wordMul f (-g) = -wordMul f g := by
  ext w; simp [wordMul, Finset.sum_neg_distrib]

lemma neg_wordMul {α : Type*} (f g : Series α) :
    wordMul (-f) g = -wordMul f g := by
  ext w; simp [wordMul, Finset.sum_neg_distrib]

lemma smul_wordMul {α : Type*} (c : ℚ) (f g : Series α) :
    wordMul (c • f) g = c • wordMul f g := by
  ext w; simp [wordMul, Finset.mul_sum, mul_assoc]

lemma wordMul_smul {α : Type*} (c : ℚ) (f g : Series α) :
    wordMul f (c • g) = c • wordMul f g := by
  ext w; simp [wordMul, Finset.mul_sum, mul_left_comm]

lemma wordMul_sum_left {α ι : Type*} (s : Finset ι) (f : ι → Series α) (g : Series α) :
    wordMul (∑ i ∈ s, f i) g = ∑ i ∈ s, wordMul (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_wordMul]
  | insert a s ha ih => simp [Finset.sum_insert ha, add_wordMul, ih]

lemma wordMul_sum_right {α ι : Type*} (s : Finset ι) (f : Series α) (g : ι → Series α) :
    wordMul f (∑ i ∈ s, g i) = ∑ i ∈ s, wordMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordMul_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, wordMul_add, ih]

lemma wordMul_oneS {α : Type*} (f : Series α) : wordMul f oneS = f := by
  ext w
  simp only [wordMul, oneS]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hne
    have hlt : i < w.length := by rw [Finset.mem_range] at hi; omega
    have hdrop : w.drop i ≠ [] := by
      intro hd; have := congrArg List.length hd; simp at this; omega
    simp [hdrop]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

lemma oneS_wordMul {α : Type*} (g : Series α) : wordMul oneS g = g := by
  ext w
  simp only [wordMul, oneS]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hpos : 0 < i := Nat.pos_of_ne_zero hne
    have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htake : w.take i ≠ [] := by
      intro ht; have := congrArg List.length ht; rw [List.length_take, Nat.min_eq_left hle] at this
      simp at this; omega
    simp [htake]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma wordMul_assoc {α : Type*} (f g h : Series α) :
    wordMul (wordMul f g) h = wordMul f (wordMul g h) := by
  ext w
  simp only [wordMul, Finset.sum_mul, Finset.mul_sum]
  rw [double_sum_eq_sigma, double_sum_eq_sigma]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take, List.length_drop] at hp ⊢
    omega
  · rintro ⟨i, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take, List.length_drop] at hq ⊢
    omega
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨i, k⟩ _
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take] at hp
    have hij : i ≤ j := by omega
    have h1 : (w.take j).take i = w.take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    have h2 : (w.take j).drop i = (w.drop i).take (j - i) := by
      rw [List.drop_take]
    have h3 : (w.drop i).drop (j - i) = w.drop j := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, h2, h3, mul_assoc]

lemma wordPow_zero {α : Type*} (f : Series α) : wordPow f 0 = oneS := rfl

lemma wordPow_one {α : Type*} (f : Series α) : wordPow f 1 = f :=
  wordMul_oneS f

lemma wordPow_add {α : Type*} (f : Series α) (m n : ℕ) :
    wordPow f (m + n) = wordMul (wordPow f m) (wordPow f n) := by
  induction m with
  | zero => simp [wordPow_zero, oneS_wordMul]
  | succ m ih =>
    rw [Nat.succ_add, wordPow, wordPow, ih, wordMul_assoc]

lemma wordPow_eq_zero_of_lt {α : Type*} {f : Series α} (hf : f [] = 0) :
    ∀ {n : ℕ} {w : List α}, w.length < n → wordPow f n w = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    simp only [wordPow, wordMul]
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; simp [hf]
    · have hdrop : (w.drop i).length < n := by simp; omega
      rw [wordPow_eq_zero_of_lt hf hdrop, mul_zero]

lemma wordMul_nil {α : Type*} (f g : Series α) : wordMul f g [] = f [] * g [] := by
  simp [wordMul]

lemma wordPow_nil_pos {α : Type*} {f : Series α} (hf : f [] = 0) {n : ℕ} (hn : 0 < n) :
    wordPow f n [] = 0 :=
  wordPow_eq_zero_of_lt hf (by simpa using hn)

lemma wordPow_neg {α : Type*} (f : Series α) (n : ℕ) :
    wordPow (-f) n = ((-1 : ℚ) ^ n) • wordPow f n := by
  induction n with
  | zero => ext w; simp [wordPow]
  | succ n ih =>
    rw [wordPow, wordPow, ih, neg_wordMul, wordMul_smul, pow_succ']
    ext w; simp

lemma wordMul_congr_le {α : Type*} {f₁ f₂ g₁ g₂ : Series α} {s : ℕ}
    (hf : ∀ w, w.length ≤ s → f₁ w = f₂ w) (hg : ∀ w, w.length ≤ s → g₁ w = g₂ w)
    {w : List α} (hw : w.length ≤ s) :
    wordMul f₁ g₁ w = wordMul f₂ g₂ w := by
  simp only [wordMul]
  apply Finset.sum_congr rfl; intro i _
  rw [hf _ (by simp; omega), hg _ (by simp; omega)]

lemma wordPow_congr_le {α : Type*} {f₁ f₂ : Series α} {s : ℕ}
    (hf : ∀ w, w.length ≤ s → f₁ w = f₂ w) :
    ∀ (n : ℕ) {w : List α}, w.length ≤ s → wordPow f₁ n w = wordPow f₂ n w
  | 0, _, _ => rfl
  | n + 1, _, hw => wordMul_congr_le hf (fun _ hu => wordPow_congr_le hf n hu) hw

/-! #### Scalar formal power series `FPS := ℕ → ℚ` -/

abbrev FPS := ℕ → ℚ

def fpsMul (F G : FPS) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), F i * G (n - i)

def fpsOne : FPS := fun n => if n = 0 then 1 else 0
def fpsX : FPS := fun n => if n = 1 then 1 else 0

def fpsPow (F : FPS) : ℕ → FPS
  | 0 => fpsOne
  | k + 1 => fpsMul F (fpsPow F k)

def fpsDeriv (F : FPS) (n : ℕ) : ℚ := ((n + 1 : ℕ) : ℚ) * F (n + 1)

def fpsComp (F G : FPS) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), F k * fpsPow G k n

def fpsExp : FPS := fun n => (1 : ℚ) / (n.factorial : ℚ)
def fpsExpNeg : FPS := fun n => (-1 : ℚ) ^ n / (n.factorial : ℚ)
def fpsExpPos : FPS := fun n => if n = 0 then 0 else fpsExp n
def fpsLog : FPS := fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / (n : ℚ)

lemma fpsMul_comm (F G : FPS) : fpsMul F G = fpsMul G F := by
  ext n; simp only [fpsMul]
  refine Finset.sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_range] at hi; omega
  · intro i hi; simp only [Finset.mem_range] at hi; omega
  · intro i hi; simp only [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega), mul_comm]

lemma fpsMul_one (F : FPS) : fpsMul F fpsOne = F := by
  ext n; simp only [fpsMul, fpsOne]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne; simp only [Finset.mem_range] at hi
    have : n - i ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

lemma one_fpsMul (F : FPS) : fpsMul fpsOne F = F := by
  rw [fpsMul_comm, fpsMul_one]

lemma fpsMul_add (F G H : FPS) : fpsMul F (G + H) = fpsMul F G + fpsMul F H := by
  ext n; simp [fpsMul, mul_add, Finset.sum_add_distrib]

lemma add_fpsMul (F G H : FPS) : fpsMul (F + G) H = fpsMul F H + fpsMul G H := by
  ext n; simp [fpsMul, add_mul, Finset.sum_add_distrib]

lemma smul_fpsMul (c : ℚ) (F G : FPS) : fpsMul (c • F) G = c • fpsMul F G := by
  ext n; simp [fpsMul, Finset.mul_sum, mul_assoc]

lemma fpsMul_smul (c : ℚ) (F G : FPS) : fpsMul F (c • G) = c • fpsMul F G := by
  ext n; simp [fpsMul, Finset.mul_sum, mul_left_comm]

lemma fpsMul_assoc (F G H : FPS) : fpsMul (fpsMul F G) H = fpsMul F (fpsMul G H) := by
  ext n; simp only [fpsMul, Finset.sum_mul, Finset.mul_sum]
  rw [double_sum_eq_sigma, double_sum_eq_sigma]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp; simp at hp ⊢; omega
  · rintro ⟨i, k⟩ hq; simp at hq ⊢; omega
  · rintro ⟨j, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨i, k⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨j, i⟩ hp
    simp at hp
    have hsub : n - i - (j - i) = n - j := by omega
    rw [hsub, mul_assoc]

lemma fpsPow_add (F : FPS) (m n : ℕ) :
    fpsPow F (m + n) = fpsMul (fpsPow F m) (fpsPow F n) := by
  induction m with
  | zero => simp [fpsPow, one_fpsMul]
  | succ m ih => rw [Nat.succ_add, fpsPow, fpsPow, ih, fpsMul_assoc]

lemma fpsPow_eq_zero_of_lt {G : FPS} (hG : G 0 = 0) :
    ∀ {k n : ℕ}, n < k → fpsPow G k n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    simp only [fpsPow, fpsMul]
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; simp [hG]
    · rw [fpsPow_eq_zero_of_lt hG (by omega), mul_zero]

lemma fpsDeriv_mul (F G : FPS) :
    fpsDeriv (fpsMul F G) = fpsMul (fpsDeriv F) G + fpsMul F (fpsDeriv G) := by
  ext n; simp only [fpsDeriv, fpsMul, Pi.add_apply]
  have hL : ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), F i * G (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 2), (i : ℚ) * F i * G (n + 1 - i) +
      ∑ i ∈ Finset.range (n + 2), F i * ((n + 1 - i : ℕ) : ℚ) * G (n + 1 - i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    have hcast : ((n + 1 : ℕ) : ℚ) = (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le (by omega : i ≤ n + 1)).symm
    rw [hcast]; ring
  rw [hL]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    have : n + 1 - i = (n - i) + 1 := by omega
    rw [this]; ring

lemma fpsDeriv_pow (G : FPS) (k : ℕ) :
    fpsDeriv (fpsPow G k) = (k : ℚ) • fpsMul (fpsPow G (k - 1)) (fpsDeriv G) := by
  induction k with
  | zero => ext n; simp [fpsDeriv, fpsPow, fpsOne]
  | succ k ih =>
    rw [fpsPow, fpsDeriv_mul, ih]
    cases k with
    | zero =>
      ext n
      have hz : fpsMul G 0 = 0 := by ext m; simp [fpsMul]
      simp [fpsPow, fpsMul_one, one_fpsMul, hz]
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hk : fpsMul G (fpsPow G k) = fpsPow G (k + 1) := rfl
      rw [fpsMul_smul, ← fpsMul_assoc, hk, fpsMul_comm (fpsDeriv G)]
      ext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring

lemma fpsDeriv_comp (F G : FPS) (hG : G 0 = 0) :
    fpsDeriv (fpsComp F G) = fpsMul (fpsComp (fpsDeriv F) G) (fpsDeriv G) := by
  ext n; simp only [fpsDeriv, fpsComp, fpsMul]
  have h1 : ((n + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (n + 2), F k * fpsPow G k (n + 1) =
      ∑ k ∈ Finset.range (n + 2), F k * fpsDeriv (fpsPow G k) n := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; simp only [fpsDeriv]; ring
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (n + 2), F k * fpsDeriv (fpsPow G k) n =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * F (k + 1) *
          ∑ i ∈ Finset.range (n + 1), fpsPow G k i * fpsDeriv G (n - i) := by
    rw [Finset.sum_range_succ']
    simp only [fpsDeriv_pow, Nat.cast_zero, zero_smul, Pi.zero_apply, mul_zero, add_zero]
    apply Finset.sum_congr rfl; intro k _
    simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, fpsMul]; ring
  rw [h2]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_mul]
  have hsub : ∑ k ∈ Finset.range (i + 1),
      ((k + 1 : ℕ) : ℚ) * F (k + 1) * fpsPow G k i * fpsDeriv G (n - i) =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * F (k + 1) * fpsPow G k i * fpsDeriv G (n - i) := by
    apply Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [fpsPow_eq_zero_of_lt hG (by omega)]; ring
  simp_rw [← mul_assoc]
  rw [← hsub]
  apply Finset.sum_congr rfl; intro k _; simp only [fpsDeriv]; ring

lemma fpsComp_mul (F₁ F₂ G : FPS) (hG : G 0 = 0) :
    fpsComp (fpsMul F₁ F₂) G = fpsMul (fpsComp F₁ G) (fpsComp F₂ G) := by
  ext n; simp only [fpsComp, fpsMul]
  have hL : ∑ k ∈ Finset.range (n + 1),
      (∑ a ∈ Finset.range (k + 1), F₁ a * F₂ (k - a)) * fpsPow G k n =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        F₁ a * F₂ b * fpsPow G (a + b) n := by
    simp_rw [Finset.sum_mul]
    rw [double_sum_eq_sigma, double_sum_eq_sigma]
    let S₁ := (Finset.range (n + 1)).sigma fun k => Finset.range (k + 1)
    let S₂ := ((Finset.range (n + 1)).sigma fun _ => Finset.range (n + 1)).filter
      (fun p => p.1 + p.2 ≤ n)
    have hfilt : ∑ p ∈ (Finset.range (n + 1)).sigma (fun _ => Finset.range (n + 1)),
        F₁ p.1 * F₂ p.2 * fpsPow G (p.1 + p.2) n =
        ∑ p ∈ S₂, F₁ p.1 * F₂ p.2 * fpsPow G (p.1 + p.2) n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      simp only [Finset.mem_filter, not_and, not_le] at hp
      have hgt : n < p.1 + p.2 := hp ‹_›
      rw [fpsPow_eq_zero_of_lt hG hgt, mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1 - q.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, a⟩ hq; simp [S₂] at hq ⊢; omega
    · rintro ⟨a, b⟩ hp; simp [S₂] at hp ⊢; omega
    · rintro ⟨k, a⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨a, b⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rintro ⟨k, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have : a + (k - a) = k := by omega
      rw [this]
  rw [hL]
  have hR : ∑ i ∈ Finset.range (n + 1),
      (∑ a ∈ Finset.range (i + 1), F₁ a * fpsPow G a i) *
      (∑ b ∈ Finset.range (n - i + 1), F₂ b * fpsPow G b (n - i)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        F₁ a * F₂ b * ∑ i ∈ Finset.range (n + 1), fpsPow G a i * fpsPow G b (n - i) := by
    have hstep : ∀ i ∈ Finset.range (n + 1),
        (∑ a ∈ Finset.range (i + 1), F₁ a * fpsPow G a i) *
        (∑ b ∈ Finset.range (n - i + 1), F₂ b * fpsPow G b (n - i)) =
        (∑ a ∈ Finset.range (n + 1), F₁ a * fpsPow G a i) *
        (∑ b ∈ Finset.range (n + 1), F₂ b * fpsPow G b (n - i)) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      congr 1
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro a _ ha; simp at ha; rw [fpsPow_eq_zero_of_lt hG (by omega), mul_zero]
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro b _ hb; simp at hb; rw [fpsPow_eq_zero_of_lt hG (by omega), mul_zero]
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hR]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [fpsPow_add]; rfl

lemma fpsComp_one (G : FPS) : fpsComp fpsOne G = fpsOne := by
  ext n; simp only [fpsComp, fpsOne]
  rw [Finset.sum_eq_single 0]
  · simp [fpsPow, fpsOne]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma fpsComp_X (G : FPS) (hG : G 0 = 0) : fpsComp fpsX G = G := by
  ext n; simp only [fpsComp, fpsX]
  cases n with
  | zero => simp [hG]
  | succ n =>
    rw [Finset.sum_eq_single 1]
    · simp [fpsPow, fpsMul_one]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma fpsComp_add (F₁ F₂ G : FPS) : fpsComp (F₁ + F₂) G = fpsComp F₁ G + fpsComp F₂ G := by
  ext n; simp [fpsComp, add_mul, Finset.sum_add_distrib]

lemma fps_ext_of_deriv {F G : FPS} (h0 : F 0 = G 0) (hd : fpsDeriv F = fpsDeriv G) : F = G := by
  ext n
  cases n with
  | zero => exact h0
  | succ n =>
    have h := congrFun hd n
    simp only [fpsDeriv] at h
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_left_cancel₀ hne h

lemma fpsDeriv_exp : fpsDeriv fpsExp = fpsExp := by
  ext n
  simp only [fpsDeriv, fpsExp, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

lemma fpsDeriv_expPos : fpsDeriv fpsExpPos = fpsExp := by
  ext n
  simp only [fpsDeriv, fpsExpPos, Nat.succ_ne_zero, ↓reduceIte]
  exact congrFun fpsDeriv_exp n

lemma fpsMul_deriv_log : fpsMul (fpsDeriv fpsLog) (fpsOne + fpsX) = fpsOne := by
  ext n
  simp only [fpsMul, fpsDeriv, fpsLog, fpsOne, fpsX, Pi.add_apply]
  cases n with
  | zero => simp
  | succ n =>
    have hsum : ∑ i ∈ Finset.range (n + 2),
        ((i + 1 : ℕ) : ℚ) *
          (if i + 1 = 0 then (0 : ℚ) else (-1) ^ (i + 1 - 1) / ((i + 1 : ℕ) : ℚ)) *
        ((if n + 1 - i = 0 then (1 : ℚ) else 0) + if n + 1 - i = 1 then 1 else 0) =
        (-1 : ℚ) ^ (n + 1) + (-1 : ℚ) ^ n := by
      have hterm : ∀ i ∈ Finset.range (n + 2),
          ((i + 1 : ℕ) : ℚ) *
          (if i + 1 = 0 then (0 : ℚ) else (-1) ^ (i + 1 - 1) / ((i + 1 : ℕ) : ℚ)) *
          ((if n + 1 - i = 0 then (1 : ℚ) else 0) + if n + 1 - i = 1 then 1 else 0) =
          (-1 : ℚ) ^ i * (if i = n + 1 then 1 else 0) +
          (-1 : ℚ) ^ i * (if i = n then 1 else 0) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        have hne : ((i + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
        have h1 : (n + 1 - i = 0) ↔ (i = n + 1) := by omega
        have h2 : (n + 1 - i = 1) ↔ (i = n) := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1, h2]
        have hdiv : ((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ i / ((i + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ i := by
          field_simp [hne]
        rw [hdiv]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (n + 1), Finset.sum_eq_single n]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hsum ⊢
    rw [hsum, pow_succ]; ring

lemma fpsComp_log_expPos : fpsComp fpsLog fpsExpPos = fpsX := by
  apply fps_ext_of_deriv
  · simp [fpsComp, fpsLog, fpsX]
  · have hE : fpsOne + fpsExpPos = fpsExp := by
      ext n; cases n <;> simp [fpsOne, fpsExpPos, fpsExp]
    have hcomp := fpsComp_mul (fpsDeriv fpsLog) (fpsOne + fpsX) fpsExpPos (by simp [fpsExpPos])
    rw [fpsMul_deriv_log, fpsComp_one, fpsComp_add, fpsComp_one,
      fpsComp_X _ (by simp [fpsExpPos]), hE] at hcomp
    rw [fpsDeriv_comp _ _ (by simp [fpsExpPos]), fpsDeriv_expPos, ← hcomp]
    ext n; cases n <;> simp [fpsDeriv, fpsX, fpsOne]

lemma fpsComp_exp_log : fpsComp fpsExp fpsLog = fpsOne + fpsX := by
  set C := fpsComp fpsExp fpsLog
  have hode : fpsMul (fpsDeriv C) (fpsOne + fpsX) = C := by
    rw [fpsDeriv_comp _ _ (by simp [fpsLog]), fpsDeriv_exp, fpsMul_assoc,
      fpsMul_deriv_log, fpsMul_one]
  have hC0 : C 0 = 1 := by simp [C, fpsComp, fpsExp, fpsPow, fpsOne]
  have hrec : ∀ n, ((n + 1 : ℕ) : ℚ) * C (n + 1) + (n : ℚ) * C n = C n := by
    intro n
    have h := congrFun hode n
    simp only [fpsMul, fpsOne, fpsX, Pi.add_apply] at h
    cases n with
    | zero => simpa [fpsDeriv] using h
    | succ n =>
      have hterm : ∀ i ∈ Finset.range (n + 2),
          fpsDeriv C i * ((if n + 1 - i = 0 then (1 : ℚ) else 0) +
            if n + 1 - i = 1 then 1 else 0) =
          fpsDeriv C i * (if i = n + 1 then 1 else 0) +
          fpsDeriv C i * (if i = n then 1 else 0) := by
        intro i hi; simp only [Finset.mem_range] at hi
        have h1 : (n + 1 - i = 0) ↔ (i = n + 1) := by omega
        have h2 : (n + 1 - i = 1) ↔ (i = n) := by omega
        simp [h1, h2, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h
      rw [Finset.sum_eq_single (n + 1), Finset.sum_eq_single n] at h
      · simpa [fpsDeriv] using h
      · intro i _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      · intro i _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  have hC1 : C 1 = 1 := by
    have := hrec 0; rw [hC0] at this; norm_num at this; linarith
  have hCge2 : ∀ k, C (k + 2) = 0 := by
    intro k
    induction k with
    | zero => have := hrec 1; push_cast at this; linarith
    | succ k ih =>
      have h := hrec (k + 2)
      rw [ih] at h
      have hne : ((k + 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 2)
      have : ((k + 3 : ℕ) : ℚ) * C (k + 3) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
  ext n
  cases n with
  | zero => simp [hC0, fpsOne, fpsX]
  | succ n =>
    cases n with
    | zero => simp [hC1, fpsOne, fpsX]
    | succ n => simp [hCge2 n, fpsOne, fpsX]

lemma fpsMul_exp_expNeg : fpsMul fpsExp fpsExpNeg = fpsOne := by
  ext n
  simp only [fpsMul, fpsExp, fpsExpNeg, fpsOne]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hbin : (0 : ℚ) = (1 + (-1 : ℚ)) ^ (n + 1) := by simp
    rw [add_pow] at hbin
    have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hsum : ∑ i ∈ Finset.range (n + 2),
        (1 / (i.factorial : ℚ)) * ((-1 : ℚ) ^ (n + 1 - i) / ((n + 1 - i).factorial : ℚ)) =
        (1 / ((n + 1).factorial : ℚ)) *
          ∑ i ∈ Finset.range (n + 2),
            (1 : ℚ) ^ i * (-1 : ℚ) ^ (n + 1 - i) * ((n + 1).choose i : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      have hle : i ≤ n + 1 := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      have hchQ : ((n + 1).choose i : ℚ) * (i.factorial : ℚ) * ((n + 1 - i).factorial : ℚ) =
          ((n + 1).factorial : ℚ) := by exact_mod_cast hch
      have h1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      have h2 : ((n + 1 - i).factorial : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (n + 1 - i)
      rw [one_pow, one_mul]
      field_simp [hfac, h1, h2]
      linarith [mul_comm (((n + 1).choose i : ℚ)) ((-1 : ℚ) ^ (n + 1 - i))]
    rw [hsum, ← hbin, mul_zero]

/-! #### Evaluating `FPS` on `Series α` and `expS`/`logS`/`starS` -/

def evalFPS {α : Type*} (F : FPS) (u : Series α) (w : List α) : ℚ :=
  ∑ n ∈ Finset.range (w.length + 1), F n * wordPow u n w

def expS {α : Type*} (u : Series α) : Series α := evalFPS fpsExp u
def logS {α : Type*} (v : Series α) : Series α := evalFPS fpsLog v

def starS {α : Type*} (u v : Series α) : Series α :=
  logS (wordMul (expS u) (expS v) - oneS)

lemma evalFPS_congr_le {α : Type*} (F : FPS) {u₁ u₂ : Series α} {s : ℕ}
    (hu : ∀ w, w.length ≤ s → u₁ w = u₂ w) {w : List α} (hw : w.length ≤ s) :
    evalFPS F u₁ w = evalFPS F u₂ w := by
  simp only [evalFPS]
  apply Finset.sum_congr rfl; intro n _
  rw [wordPow_congr_le hu n hw]

lemma evalFPS_one {α : Type*} (u : Series α) : evalFPS fpsOne u = oneS := by
  ext w; simp only [evalFPS, fpsOne]
  rw [Finset.sum_eq_single 0]
  · simp [wordPow_zero]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma evalFPS_X {α : Type*} {u : Series α} (hu : u [] = 0) : evalFPS fpsX u = u := by
  ext w; simp only [evalFPS, fpsX]
  cases w with
  | nil => simp [hu]
  | cons a as =>
    rw [Finset.sum_eq_single 1]
    · simp [wordPow_one]
    · intro n _ hn; simp [hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by simp)) h

lemma evalFPS_add {α : Type*} (F G : FPS) (u : Series α) :
    evalFPS (F + G) u = evalFPS F u + evalFPS G u := by
  ext w; simp [evalFPS, add_mul, Finset.sum_add_distrib]

lemma evalFPS_mul {α : Type*} (F G : FPS) {u : Series α} (hu : u [] = 0) :
    evalFPS (fpsMul F G) u = wordMul (evalFPS F u) (evalFPS G u) := by
  ext w
  simp only [evalFPS, fpsMul, wordMul]
  have hL : ∑ n ∈ Finset.range (w.length + 1),
      (∑ i ∈ Finset.range (n + 1), F i * G (n - i)) * wordPow u n w =
      ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (w.length + 1),
        F i * G j * wordPow u (i + j) w := by
    simp_rw [Finset.sum_mul]
    rw [double_sum_eq_sigma, double_sum_eq_sigma]
    let S₂ := ((Finset.range (w.length + 1)).sigma fun _ => Finset.range (w.length + 1)).filter
      (fun p => p.1 + p.2 ≤ w.length)
    have hfilt : ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun _ => Finset.range (w.length + 1)),
        F p.1 * G p.2 * wordPow u (p.1 + p.2) w =
        ∑ p ∈ S₂, F p.1 * G p.2 * wordPow u (p.1 + p.2) w := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
      rw [wordPow_eq_zero_of_lt hu (hp ‹_›), mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1 - q.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, i⟩ hq; simp [S₂] at hq ⊢; omega
    · rintro ⟨i, j⟩ hp; simp [S₂] at hp ⊢; omega
    · rintro ⟨n, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨i, j⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rintro ⟨n, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      dsimp only
      have hni : i + (n - i) = n := by omega
      rw [hni]
  rw [hL]
  have hR : ∑ r ∈ Finset.range (w.length + 1),
      (∑ i ∈ Finset.range ((w.take r).length + 1), F i * wordPow u i (w.take r)) *
      (∑ j ∈ Finset.range ((w.drop r).length + 1), G j * wordPow u j (w.drop r)) =
      ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (w.length + 1),
        F i * G j * ∑ r ∈ Finset.range (w.length + 1),
          wordPow u i (w.take r) * wordPow u j (w.drop r) := by
    have hstep : ∀ r ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take r).length + 1), F i * wordPow u i (w.take r)) *
        (∑ j ∈ Finset.range ((w.drop r).length + 1), G j * wordPow u j (w.drop r)) =
        (∑ i ∈ Finset.range (w.length + 1), F i * wordPow u i (w.take r)) *
        (∑ j ∈ Finset.range (w.length + 1), G j * wordPow u j (w.drop r)) := by
      intro r hr; simp only [Finset.mem_range] at hr
      congr 1
      · apply Finset.sum_subset (Finset.range_mono (by simp))
        intro i _ hi; simp at hi; rw [wordPow_eq_zero_of_lt hu (by simp; omega), mul_zero]
      · apply Finset.sum_subset (Finset.range_mono (by simp))
        intro j _ hj; simp at hj; rw [wordPow_eq_zero_of_lt hu (by simp; omega), mul_zero]
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hR]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [wordPow_add]; rfl

lemma evalFPS_pow {α : Type*} (G : FPS) {u : Series α} (hu : u [] = 0) (k : ℕ) :
    evalFPS (fpsPow G k) u = wordPow (evalFPS G u) k := by
  induction k with
  | zero => exact evalFPS_one u
  | succ k ih => rw [fpsPow, wordPow, evalFPS_mul _ _ hu, ih]

lemma evalFPS_comp {α : Type*} (F G : FPS) (hG : G 0 = 0) {u : Series α} (hu : u [] = 0) :
    evalFPS (fpsComp F G) u = evalFPS F (evalFPS G u) := by
  ext w
  simp only [evalFPS, fpsComp]
  simp_rw [Finset.sum_mul]
  rw [double_sum_eq_sigma]
  have hswap : ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun n => Finset.range (n + 1)),
      F p.2 * fpsPow G p.2 p.1 * wordPow u p.1 w =
      ∑ k ∈ Finset.range (w.length + 1),
        F k * ∑ n ∈ Finset.range (w.length + 1), fpsPow G k n * wordPow u n w := by
    let S₂ := ((Finset.range (w.length + 1)).sigma fun _ => Finset.range (w.length + 1)).filter
      (fun p => p.1 ≤ p.2)
    have hR : ∑ k ∈ Finset.range (w.length + 1),
        F k * ∑ n ∈ Finset.range (w.length + 1), fpsPow G k n * wordPow u n w =
        ∑ p ∈ S₂, F p.1 * fpsPow G p.1 p.2 * wordPow u p.2 w := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [double_sum_eq_sigma]
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
      rw [fpsPow_eq_zero_of_lt hG (hp ‹_›), mul_zero, zero_mul]
    rw [hR]
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hq; simp [S₂] at hq ⊢; omega
    · rintro ⟨k, n⟩ hp; simp [S₂] at hp ⊢; omega
    · rintro ⟨n, k⟩ _; rfl
    · rintro ⟨k, n⟩ _; rfl
    · rintro ⟨n, k⟩ _; rfl
  rw [hswap]
  apply Finset.sum_congr rfl; intro k _
  rw [← evalFPS_pow G hu k]; rfl

lemma expS_nil {α : Type*} (u : Series α) : expS u [] = 1 := by
  simp [expS, evalFPS, fpsExp, wordPow_zero, oneS]

lemma logS_nil {α : Type*} (v : Series α) : logS v [] = 0 := by
  simp [logS, evalFPS, fpsLog]

lemma expS_neg {α : Type*} (u : Series α) : expS (-u) = evalFPS fpsExpNeg u := by
  ext w; simp only [expS, evalFPS, fpsExp, fpsExpNeg, wordPow_neg, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro n _; ring

lemma expS_mul_expS_neg {α : Type*} {u : Series α} (hu : u [] = 0) :
    wordMul (expS u) (expS (-u)) = oneS := by
  rw [expS_neg, expS, ← evalFPS_mul _ _ hu, fpsMul_exp_expNeg, evalFPS_one]

lemma expS_neg_mul_expS {α : Type*} {u : Series α} (hu : u [] = 0) :
    wordMul (expS (-u)) (expS u) = oneS := by
  rw [expS_neg, expS, ← evalFPS_mul _ _ hu, fpsMul_comm, fpsMul_exp_expNeg, evalFPS_one]

lemma logS_expS_sub_one {α : Type*} {u : Series α} (hu : u [] = 0) :
    logS (expS u - oneS) = u := by
  have hsub : expS u - oneS = evalFPS fpsExpPos u := by
    have hE : fpsExp = fpsOne + fpsExpPos := by
      ext n; cases n <;> simp [fpsOne, fpsExpPos, fpsExp]
    rw [expS, hE, evalFPS_add, evalFPS_one]; ext w; simp
  rw [hsub, logS, ← evalFPS_comp _ _ (by simp [fpsExpPos]) hu, fpsComp_log_expPos, evalFPS_X hu]

lemma expS_logS {α : Type*} {v : Series α} (hv : v [] = 0) :
    expS (logS v) = oneS + v := by
  rw [expS, logS, ← evalFPS_comp _ _ (by simp [fpsLog]) hv, fpsComp_exp_log,
    evalFPS_add, evalFPS_one, evalFPS_X hv]

lemma expS_zero {α : Type*} : expS (0 : Series α) = oneS := by
  ext w; simp only [expS, evalFPS, fpsExp]
  rw [Finset.sum_eq_single 0]
  · simp [wordPow_zero, oneS]
  · intro n _ hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => simp [wordPow, zero_wordMul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma logS_zero {α : Type*} : logS (0 : Series α) = 0 := by
  ext w; simp only [logS, evalFPS, fpsLog]
  apply Finset.sum_eq_zero; intro n _
  cases n with
  | zero => simp
  | succ n => simp [wordPow, zero_wordMul]

lemma starS_nil {α : Type*} (u v : Series α) : starS u v [] = 0 := logS_nil _

lemma expS_starS {α : Type*} {u v : Series α} :
    expS (starS u v) = wordMul (expS u) (expS v) := by
  have h0 : (wordMul (expS u) (expS v) - oneS : Series α) [] = 0 := by
    change wordMul (expS u) (expS v) [] - oneS [] = 0
    simp [wordMul_nil, expS_nil, oneS]
  rw [starS, expS_logS h0]; ext w; simp

lemma starS_assoc {α : Type*} (u v w : Series α) :
    starS (starS u v) w = starS u (starS v w) := by
  have h1 : starS (starS u v) w = logS (wordMul (expS (starS u v)) (expS w) - oneS) := rfl
  have h2 : starS u (starS v w) = logS (wordMul (expS u) (expS (starS v w)) - oneS) := rfl
  rw [h1, h2, expS_starS, expS_starS, wordMul_assoc]

lemma starS_zero_right {α : Type*} {u : Series α} (hu : u [] = 0) : starS u 0 = u := by
  rw [starS, expS_zero, wordMul_oneS, logS_expS_sub_one hu]

lemma starS_zero_left {α : Type*} {v : Series α} (hv : v [] = 0) : starS 0 v = v := by
  rw [starS, expS_zero, oneS_wordMul, logS_expS_sub_one hv]

lemma starS_neg_right {α : Type*} {u : Series α} (hu : u [] = 0) : starS u (-u) = 0 := by
  rw [starS, expS_mul_expS_neg hu, sub_self, logS_zero]

lemma starS_neg_left {α : Type*} {u : Series α} (hu : u [] = 0) : starS (-u) u = 0 := by
  rw [starS, expS_neg_mul_expS hu, sub_self, logS_zero]

lemma starS_congr_le {α : Type*} {u₁ u₂ v₁ v₂ : Series α} {s : ℕ}
    (hu : ∀ w, w.length ≤ s → u₁ w = u₂ w) (hv : ∀ w, w.length ≤ s → v₁ w = v₂ w)
    {w : List α} (hw : w.length ≤ s) :
    starS u₁ v₁ w = starS u₂ v₂ w := by
  apply evalFPS_congr_le fpsLog (s := s) _ hw
  intro z hz
  change wordMul (expS u₁) (expS v₁) z - oneS z = wordMul (expS u₂) (expS v₂) z - oneS z
  simp only [expS]
  rw [wordMul_congr_le (fun a ha => evalFPS_congr_le fpsExp hu ha)
    (fun a ha => evalFPS_congr_le fpsExp hv ha) hz]

lemma wordPow_singleS {α : Type*} [DecidableEq α] (a : α) :
    ∀ (n : ℕ) (w : List α), wordPow (singleS a) n w = if w = List.replicate n a then 1 else 0
  | 0, w => by simp [wordPow, List.replicate_zero]
  | n + 1, w => by
    simp only [wordPow, wordMul, singleS]
    cases w with
    | nil => simp
    | cons x xs =>
      rw [Finset.sum_eq_single 1]
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.cons.injEq, and_true, wordPow_singleS a n xs, List.replicate_succ]
        by_cases hx : x = a
        · subst hx; simp
        · simp [hx]
      · intro i hi hne
        simp only [Finset.mem_range] at hi
        have htake : (x :: xs).take i ≠ [a] := by
          intro ht; have := congrArg List.length ht
          rw [List.length_take, Nat.min_eq_left (by simp at hi ⊢; omega)] at this
          simp at this; exact hne this
        simp [htake]
      · intro h; exact absurd (Finset.mem_range.mpr (by simp)) h

lemma expS_singleS_bool (b : Bool) : expS (singleS b) = expGen b := by
  ext w
  simp only [expS, evalFPS, fpsExp, expGen, wordPow_singleS]
  rw [Finset.sum_eq_single w.length]
  · have hiff : w = List.replicate w.length b ↔ w.all (· == b) = true := by
      constructor
      · intro hw; rw [hw]; simp
      · intro hall
        apply List.ext_getElem (by simp)
        intro i hi1 _
        rw [List.getElem_replicate]
        have := List.all_eq_true.mp hall w[i] (List.getElem_mem hi1)
        simpa using this
    by_cases h : w.all (· == b) = true
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · have hne : w ≠ List.replicate w.length b := fun he => h (hiff.mp he)
      rw [if_neg hne, if_neg h, mul_zero]
  · intro n _ hne
    have : w ≠ List.replicate n b := fun hw => hne (by rw [hw]; simp)
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

lemma starS_singleS_eq_logExpProd : starS (singleS false) (singleS true) = logExpProd := by
  ext w
  have hexp : wordMul (expS (singleS false)) (expS (singleS true)) - oneS = expProdPos := by
    rw [expS_singleS_bool false, expS_singleS_bool true]
    ext u
    simp only [Pi.sub_apply, expProdPos, expProd, oneS]
    by_cases hu : u = []
    · subst hu; simp [wordMul, expGen]
    · simp [hu]
  rw [starS, hexp, logS, evalFPS, logExpProd]
  rw [Finset.sum_range_succ']
  simp only [fpsLog, ↓reduceIte, zero_mul, add_zero]
  refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
  · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
  · intro k _; simp
  · intro n hn; simp only [Finset.mem_Icc] at hn; omega
  · intro k _; simp

/-! ### Block 2: Specht-Wever, Differential Equation, and `bch` Group Law -/

/-! #### Part 2A: `TSeries` (formal power series in `t` with coefficients in `Series α`) -/

abbrev TSeries (α : Type*) := ℕ → Series α

def tOne {α : Type*} : TSeries α := fun k => if k = 0 then oneS else 0
def constT {α : Type*} (u : Series α) : TSeries α := fun k => if k = 0 then u else 0
def linT {α : Type*} (v : Series α) : TSeries α := fun k => if k = 1 then v else 0

def tMul {α : Type*} (A B : TSeries α) (k : ℕ) : Series α :=
  ∑ i ∈ Finset.range (k + 1), wordMul (A i) (B (k - i))

def tPow {α : Type*} (A : TSeries α) : ℕ → TSeries α
  | 0 => tOne
  | n + 1 => tMul A (tPow A n)

def tDeriv {α : Type*} (A : TSeries α) (k : ℕ) : Series α :=
  ((k + 1 : ℕ) : ℚ) • A (k + 1)

def tComm {α : Type*} (A B : TSeries α) (k : ℕ) : Series α :=
  tMul A B k - tMul B A k

def tAd {α : Type*} (A : TSeries α) : ℕ → TSeries α → TSeries α
  | 0, B => B
  | m + 1, B => tComm A (tAd A m B)

def tEvalFPS {α : Type*} (F : FPS) (A : TSeries α) (k : ℕ) (w : List α) : ℚ :=
  ∑ n ∈ Finset.range (w.length + 1), F n * tPow A n k w

def tExp {α : Type*} (A : TSeries α) : TSeries α := tEvalFPS fpsExp A
def tLog {α : Type*} (B : TSeries α) : TSeries α := tEvalFPS fpsLog B

lemma tMul_zero {α : Type*} (A : TSeries α) : tMul A 0 = 0 := by
  ext k w; simp [tMul, wordMul_zero]

lemma zero_tMul {α : Type*} (B : TSeries α) : tMul 0 B = 0 := by
  ext k w; simp [tMul, zero_wordMul]

lemma tMul_add {α : Type*} (A B C : TSeries α) : tMul A (B + C) = tMul A B + tMul A C := by
  ext k w; simp [tMul, wordMul_add, Finset.sum_add_distrib]

lemma add_tMul {α : Type*} (A B C : TSeries α) : tMul (A + B) C = tMul A C + tMul B C := by
  ext k w; simp [tMul, add_wordMul, Finset.sum_add_distrib]

lemma tMul_sub {α : Type*} (A B C : TSeries α) : tMul A (B - C) = tMul A B - tMul A C := by
  ext k w; simp [tMul, wordMul_sub, Finset.sum_sub_distrib]

lemma sub_tMul {α : Type*} (A B C : TSeries α) : tMul (A - B) C = tMul A C - tMul B C := by
  ext k w; simp [tMul, sub_wordMul, Finset.sum_sub_distrib]

lemma tMul_neg {α : Type*} (A B : TSeries α) : tMul A (-B) = -tMul A B := by
  ext k w; simp [tMul, wordMul_neg, Finset.sum_neg_distrib]

lemma neg_tMul {α : Type*} (A B : TSeries α) : tMul (-A) B = -tMul A B := by
  ext k w; simp [tMul, neg_wordMul, Finset.sum_neg_distrib]

lemma smul_tMul {α : Type*} (c : ℚ) (A B : TSeries α) : tMul (c • A) B = c • tMul A B := by
  ext k w; simp [tMul, smul_wordMul, Finset.mul_sum]

lemma tMul_smul {α : Type*} (c : ℚ) (A B : TSeries α) : tMul A (c • B) = c • tMul A B := by
  ext k w; simp [tMul, wordMul_smul, Finset.mul_sum]

lemma tMul_one {α : Type*} (A : TSeries α) : tMul A tOne = A := by
  ext k w; simp only [tMul, tOne, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp [wordMul_oneS]
  · intro i hi hne; simp only [Finset.mem_range] at hi
    have : k - i ≠ 0 := by omega
    simp [this, wordMul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

lemma one_tMul {α : Type*} (B : TSeries α) : tMul tOne B = B := by
  ext k w; simp only [tMul, tOne, Finset.sum_apply]
  rw [Finset.sum_eq_single 0]
  · simp [oneS_wordMul]
  · intro i _ hne; simp [hne, zero_wordMul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma tMul_assoc {α : Type*} (A B C : TSeries α) :
    tMul (tMul A B) C = tMul A (tMul B C) := by
  ext k w
  simp only [tMul, wordMul_sum_left, wordMul_sum_right, Finset.sum_apply]
  rw [double_sum_eq_sigma, double_sum_eq_sigma]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp; simp at hp ⊢; omega
  · rintro ⟨i, m⟩ hq; simp at hq ⊢; omega
  · rintro ⟨j, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨i, m⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨j, i⟩ hp
    simp at hp
    have hsub : k - i - (j - i) = k - j := by omega
    rw [hsub, wordMul_assoc]

lemma tPow_add {α : Type*} (A : TSeries α) (m n : ℕ) :
    tPow A (m + n) = tMul (tPow A m) (tPow A n) := by
  induction m with
  | zero => simp [tPow, one_tMul]
  | succ m ih => rw [Nat.succ_add, tPow, tPow, ih, tMul_assoc]

lemma tPow_neg {α : Type*} (A : TSeries α) (n : ℕ) :
    tPow (-A) n = ((-1 : ℚ) ^ n) • tPow A n := by
  induction n with
  | zero => ext k w; simp [tPow]
  | succ n ih =>
    rw [tPow, tPow, ih, neg_tMul, tMul_smul, pow_succ']
    ext k w; simp

lemma tPow_eq_zero_of_lt {α : Type*} {A : TSeries α} (hA : ∀ k, A k [] = 0) :
    ∀ {n k : ℕ} {w : List α}, w.length < n → tPow A n k w = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, w, h => by
    simp only [tPow, tMul, Finset.sum_apply, wordMul]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro r hr
    simp only [Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0; simp [hA]
    · have hdrop : (w.drop r).length < n := by simp; omega
      rw [tPow_eq_zero_of_lt hA hdrop, mul_zero]

lemma tEvalFPS_one {α : Type*} (A : TSeries α) : tEvalFPS fpsOne A = tOne := by
  ext k w; simp only [tEvalFPS, fpsOne]
  rw [Finset.sum_eq_single 0]
  · simp [tPow]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma tEvalFPS_X {α : Type*} {A : TSeries α} (hA : ∀ k, A k [] = 0) : tEvalFPS fpsX A = A := by
  ext k w; simp only [tEvalFPS, fpsX]
  cases w with
  | nil => simp [hA]
  | cons a as =>
    rw [Finset.sum_eq_single 1]
    · simp [tPow, tMul_one]
    · intro n _ hn; simp [hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by simp)) h

lemma tEvalFPS_add {α : Type*} (F G : FPS) (A : TSeries α) :
    tEvalFPS (F + G) A = tEvalFPS F A + tEvalFPS G A := by
  ext k w; simp [tEvalFPS, add_mul, Finset.sum_add_distrib]

lemma tEvalFPS_mul {α : Type*} (F G : FPS) {A : TSeries α} (hA : ∀ k, A k [] = 0) :
    tEvalFPS (fpsMul F G) A = tMul (tEvalFPS F A) (tEvalFPS G A) := by
  ext k w
  simp only [tEvalFPS, fpsMul, tMul, Finset.sum_apply, wordMul]
  have hL : ∑ n ∈ Finset.range (w.length + 1),
      (∑ i ∈ Finset.range (n + 1), F i * G (n - i)) * tPow A n k w =
      ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (w.length + 1),
        F i * G j * tPow A (i + j) k w := by
    simp_rw [Finset.sum_mul]
    rw [double_sum_eq_sigma, double_sum_eq_sigma]
    let S₂ := ((Finset.range (w.length + 1)).sigma fun _ => Finset.range (w.length + 1)).filter
      (fun p => p.1 + p.2 ≤ w.length)
    have hfilt : ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun _ => Finset.range (w.length + 1)),
        F p.1 * G p.2 * tPow A (p.1 + p.2) k w =
        ∑ p ∈ S₂, F p.1 * G p.2 * tPow A (p.1 + p.2) k w := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
      rw [tPow_eq_zero_of_lt hA (hp ‹_›), mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1 - q.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, i⟩ hq; simp [S₂] at hq ⊢; omega
    · rintro ⟨i, j⟩ hp; simp [S₂] at hp ⊢; omega
    · rintro ⟨n, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨i, j⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rintro ⟨n, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      dsimp only
      have hni : i + (n - i) = n := by omega
      rw [hni]
  rw [hL]
  have hR : ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (w.length + 1),
      (∑ i ∈ Finset.range ((w.take r).length + 1), F i * tPow A i m (w.take r)) *
      (∑ j ∈ Finset.range ((w.drop r).length + 1), G j * tPow A j (k - m) (w.drop r)) =
      ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (w.length + 1),
        F i * G j * ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (w.length + 1),
          tPow A i m (w.take r) * tPow A j (k - m) (w.drop r) := by
    have hstep : ∀ m ∈ Finset.range (k + 1), ∀ r ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take r).length + 1), F i * tPow A i m (w.take r)) *
        (∑ j ∈ Finset.range ((w.drop r).length + 1), G j * tPow A j (k - m) (w.drop r)) =
        (∑ i ∈ Finset.range (w.length + 1), F i * tPow A i m (w.take r)) *
        (∑ j ∈ Finset.range (w.length + 1), G j * tPow A j (k - m) (w.drop r)) := by
      intro m _ r hr; simp only [Finset.mem_range] at hr
      congr 1
      · apply Finset.sum_subset (Finset.range_mono (by simp))
        intro i _ hi; simp at hi; rw [tPow_eq_zero_of_lt hA (by simp; omega), mul_zero]
      · apply Finset.sum_subset (Finset.range_mono (by simp))
        intro j _ hj; simp at hj; rw [tPow_eq_zero_of_lt hA (by simp; omega), mul_zero]
    have hcongr : ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take r).length + 1), F i * tPow A i m (w.take r)) *
        (∑ j ∈ Finset.range ((w.drop r).length + 1), G j * tPow A j (k - m) (w.drop r)) =
        ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range (w.length + 1), F i * tPow A i m (w.take r)) *
        (∑ j ∈ Finset.range (w.length + 1), G j * tPow A j (k - m) (w.drop r)) := by
      apply Finset.sum_congr rfl; intro m hm
      exact Finset.sum_congr rfl (hstep m hm)
    rw [hcongr]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hswap1 : ∀ m, ∑ r ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range (w.length + 1),
        ∑ j ∈ Finset.range (w.length + 1),
          F i * tPow A i m (w.take r) * (G j * tPow A j (k - m) (w.drop r)) =
        ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (w.length + 1),
          ∑ r ∈ Finset.range (w.length + 1),
            F i * tPow A i m (w.take r) * (G j * tPow A j (k - m) (w.drop r)) := by
      intro m
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hR]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [tPow_add]; simp [tMul, wordMul]

lemma tEvalFPS_pow {α : Type*} (G : FPS) {A : TSeries α} (hA : ∀ k, A k [] = 0) (m : ℕ) :
    tEvalFPS (fpsPow G m) A = tPow (tEvalFPS G A) m := by
  induction m with
  | zero => exact tEvalFPS_one A
  | succ m ih => rw [fpsPow, tPow, tEvalFPS_mul _ _ hA, ih]

lemma tEvalFPS_comp {α : Type*} (F G : FPS) (hG : G 0 = 0) {A : TSeries α}
    (hA : ∀ k, A k [] = 0) :
    tEvalFPS (fpsComp F G) A = tEvalFPS F (tEvalFPS G A) := by
  ext k w; simp only [tEvalFPS, fpsComp]
  simp_rw [Finset.sum_mul]
  rw [double_sum_eq_sigma]
  have hswap : ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun n => Finset.range (n + 1)),
      F p.2 * fpsPow G p.2 p.1 * tPow A p.1 k w =
      ∑ m ∈ Finset.range (w.length + 1),
        F m * ∑ n ∈ Finset.range (w.length + 1), fpsPow G m n * tPow A n k w := by
    let S₂ := ((Finset.range (w.length + 1)).sigma fun _ => Finset.range (w.length + 1)).filter
      (fun p => p.1 ≤ p.2)
    have hR : ∑ m ∈ Finset.range (w.length + 1),
        F m * ∑ n ∈ Finset.range (w.length + 1), fpsPow G m n * tPow A n k w =
        ∑ p ∈ S₂, F p.1 * fpsPow G p.1 p.2 * tPow A p.2 k w := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [double_sum_eq_sigma]
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
      rw [fpsPow_eq_zero_of_lt hG (hp ‹_›), mul_zero, zero_mul]
    rw [hR]
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, m⟩ hq; simp [S₂] at hq ⊢; omega
    · rintro ⟨m, n⟩ hp; simp [S₂] at hp ⊢; omega
    · rintro ⟨n, m⟩ _; rfl
    · rintro ⟨m, n⟩ _; rfl
    · rintro ⟨n, m⟩ _; rfl
  rw [hswap]
  apply Finset.sum_congr rfl; intro m _
  rw [← tEvalFPS_pow G hA m]; rfl

lemma tExp_neg {α : Type*} (A : TSeries α) : tExp (-A) = tEvalFPS fpsExpNeg A := by
  ext k w; simp only [tExp, tEvalFPS, fpsExp, fpsExpNeg, tPow_neg, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro n _; ring

lemma tExp_mul_tExp_neg {α : Type*} {A : TSeries α} (hA : ∀ k, A k [] = 0) :
    tMul (tExp A) (tExp (-A)) = tOne := by
  rw [tExp_neg, tExp, ← tEvalFPS_mul _ _ hA, fpsMul_exp_expNeg, tEvalFPS_one]

lemma tExp_tLog {α : Type*} {B : TSeries α} (hB : ∀ k, B k [] = 0) :
    tExp (tLog B) = tOne + B := by
  rw [tExp, tLog, ← tEvalFPS_comp _ _ (by simp [fpsLog]) hB, fpsComp_exp_log,
    tEvalFPS_add, tEvalFPS_one, tEvalFPS_X hB]

lemma tDeriv_add {α : Type*} (A B : TSeries α) : tDeriv (A + B) = tDeriv A + tDeriv B := by
  ext k w; simp [tDeriv, mul_add]

lemma tDeriv_smul {α : Type*} (c : ℚ) (A : TSeries α) : tDeriv (c • A) = c • tDeriv A := by
  ext k w; simp [tDeriv]; ring

lemma tDeriv_constT {α : Type*} (u : Series α) : tDeriv (constT u) = 0 := by
  ext k w; simp [tDeriv, constT]

lemma tDeriv_mul {α : Type*} (A B : TSeries α) :
    tDeriv (tMul A B) = tMul (tDeriv A) B + tMul A (tDeriv B) := by
  ext k w
  simp only [tDeriv, tMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    smul_wordMul, wordMul_smul]
  have hL : ((k + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (k + 2), wordMul (A i) (B (k + 1 - i)) w =
      ∑ i ∈ Finset.range (k + 2), (i : ℚ) * wordMul (A i) (B (k + 1 - i)) w +
      ∑ i ∈ Finset.range (k + 2), ((k + 1 - i : ℕ) : ℚ) * wordMul (A i) (B (k + 1 - i)) w := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi; simp only [Finset.mem_range] at hi
    have hcast : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le (by omega : i ≤ k + 1)).symm
    rw [hcast]; ring
  rw [hL]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i hi; simp only [Finset.mem_range] at hi
    have : k + 1 - (i + 1) = k - i := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro i hi; simp only [Finset.mem_range] at hi
    have : k + 1 - i = (k - i) + 1 := by omega
    rw [this]

lemma tDeriv_pow {α : Type*} (A : TSeries α) :
    ∀ n : ℕ, tDeriv (tPow A n) =
      ∑ a ∈ Finset.range n, tMul (tPow A a) (tMul (tDeriv A) (tPow A (n - 1 - a)))
  | 0 => by ext k w; simp [tDeriv, tPow, tOne]
  | n + 1 => by
    rw [tPow, tDeriv_mul, tDeriv_pow A n]
    rw [Finset.sum_range_succ']
    simp only [tPow, one_tMul, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
    congr 1
    have hsumR : ∀ (s : Finset ℕ) (f : ℕ → TSeries α),
        tMul A (∑ i ∈ s, f i) = ∑ i ∈ s, tMul A (f i) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [tMul_zero]
      | insert x s hx ih => simp [Finset.sum_insert hx, tMul_add, ih]
    rw [hsumR]
    apply Finset.sum_congr rfl; intro a _
    have hsub : n - (a + 1) = n - 1 - a := by omega
    rw [hsub, ← tMul_assoc]

lemma tPow_constT {α : Type*} (u : Series α) (n : ℕ) :
    tPow (constT u) n = constT (wordPow u n) := by
  induction n with
  | zero => ext k w; simp [tPow, tOne, constT, wordPow_zero]
  | succ n ih =>
    rw [tPow, ih, wordPow]
    ext k w; simp only [tMul, constT, Finset.sum_apply]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      by_cases hi : i = 0
      · subst hi; simp [wordMul_zero]
      · simp [hi, zero_wordMul]

lemma tExp_constT {α : Type*} (u : Series α) : tExp (constT u) = constT (expS u) := by
  ext k w; simp only [tExp, tEvalFPS, expS, tPow_constT, constT]
  cases k with
  | zero => simp [evalFPS]
  | succ k => simp

lemma tPow_linT {α : Type*} (v : Series α) (n : ℕ) :
    tPow (linT v) n = fun k => if k = n then wordPow v n else 0 := by
  induction n with
  | zero => ext k w; simp [tPow, tOne, wordPow_zero]
  | succ n ih =>
    rw [tPow, ih, wordPow]
    ext k w; simp only [tMul, linT, Finset.sum_apply]
    by_cases hk : k = n + 1
    · subst hk
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hne; simp [hne, zero_wordMul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      by_cases hi : i = 1
      · subst hi
        by_cases hk0 : k = 0
        · subst hk0; simp at *
        · have hne : k - 1 ≠ n := by omega
          simp [hne, wordMul_zero]
      · simp [hi, zero_wordMul]

lemma tExp_linT {α : Type*} {v : Series α} (hv : v [] = 0) :
    tExp (linT v) = fun k => (1 / (k.factorial : ℚ)) • wordPow v k := by
  ext k w
  simp only [tExp, tEvalFPS, fpsExp, tPow_linT, Pi.smul_apply, smul_eq_mul]
  by_cases hkw : k ≤ w.length
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [wordPow_eq_zero_of_lt hv (by omega), mul_zero]
    apply Finset.sum_eq_zero; intro n hn
    simp only [Finset.mem_range] at hn
    have hne : k ≠ n := by omega
    simp [hne]

lemma tDeriv_tExp_linT {α : Type*} {v : Series α} (hv : v [] = 0) :
    tDeriv (tExp (linT v)) = tMul (constT v) (tExp (linT v)) := by
  rw [tExp_linT hv]
  ext k w
  simp only [tDeriv, tMul, constT, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, Nat.sub_zero, wordMul_smul, Pi.smul_apply, smul_eq_mul]
    rw [wordPow, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hne]
  · intro i _ hi; simp [hi, zero_wordMul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

lemma alt_choose_sum (m c : ℕ) (hcm : c ≤ m) :
    ∑ r ∈ Finset.range (c + 1), (-1 : ℚ) ^ r * ((m + 1).choose r : ℚ) =
      (-1 : ℚ) ^ c * (m.choose c : ℚ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma adS_eq_sum {α : Type*} (u v : Series α) :
    ∀ m : ℕ, adS u m v =
      ∑ a ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - a) * (m.choose a : ℚ)) •
          wordMul (wordPow u a) (wordMul v (wordPow u (m - a)))
  | 0 => by
    ext w; simp [adS, wordPow_zero, oneS_wordMul, wordMul_oneS]
  | m + 1 => by
    rw [adS, adS_eq_sum u v m]
    ext w
    simp only [commS, wordMul_sum_right, wordMul_sum_left, Finset.sum_apply,
      wordMul_smul, smul_wordMul, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ a ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ) *
          wordMul u (wordMul (wordPow u a) (wordMul v (wordPow u (m - a)))) w =
        ∑ a ∈ Finset.range (m + 2),
          (if a = 0 then 0 else (-1 : ℚ) ^ (m + 1 - a) * (m.choose (a - 1) : ℚ)) *
            wordMul (wordPow u a) (wordMul v (wordPow u (m + 1 - a))) w := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro a _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : m + 1 - (a + 1) = m - a := by omega
      rw [hsub, wordPow, wordMul_assoc]
    have h2 : ∑ a ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ) *
          wordMul (wordMul (wordPow u a) (wordMul v (wordPow u (m - a)))) u w =
        ∑ a ∈ Finset.range (m + 2),
          (if a = m + 1 then 0 else (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ)) *
            wordMul (wordPow u a) (wordMul v (wordPow u (m + 1 - a))) w := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro a ha
      simp only [Finset.mem_range] at ha
      have hne : a ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hpow : wordMul (wordPow u (m - a)) u = wordPow u (m + 1 - a) := by
        have : m + 1 - a = (m - a) + 1 := by omega
        rw [this, wordPow_add, wordPow_one]
      rw [wordMul_assoc, wordMul_assoc, hpow]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · subst ha0; simp [pow_succ]
    · by_cases ham : a = m + 1
      · subst ham; simp
      · simp only [ha0, ham, ↓reduceIte]
        have hlt : a ≤ m := by omega
        have hpos : 1 ≤ a := by omega
        have hch : ((m + 1).choose a : ℚ) = (m.choose (a - 1) : ℚ) + (m.choose a : ℚ) := by
          obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          simp [Nat.choose_succ_succ]
        have hpow : (-1 : ℚ) ^ (m + 1 - a) = -((-1 : ℚ) ^ (m - a)) := by
          have : m + 1 - a = (m - a) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hch, hpow]; ring

lemma tAd_eq_sum {α : Type*} (A B : TSeries α) :
    ∀ m : ℕ, tAd A m B =
      ∑ a ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - a) * (m.choose a : ℚ)) •
          tMul (tPow A a) (tMul B (tPow A (m - a)))
  | 0 => by
    ext k w; simp [tAd, tPow, one_tMul, tMul_one]
  | m + 1 => by
    rw [tAd, tAd_eq_sum A B m]
    ext k w
    have hsumR : ∀ (s : Finset ℕ) (f : ℕ → TSeries α),
        tMul A (∑ i ∈ s, f i) = ∑ i ∈ s, tMul A (f i) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [tMul_zero]
      | insert a s ha ih => simp [Finset.sum_insert ha, tMul_add, ih]
    have hsumL : ∀ (s : Finset ℕ) (f : ℕ → TSeries α),
        tMul (∑ i ∈ s, f i) A = ∑ i ∈ s, tMul (f i) A := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [zero_tMul]
      | insert a s ha ih => simp [Finset.sum_insert ha, add_tMul, ih]
    simp only [tComm, hsumR, hsumL, Pi.sub_apply, Finset.sum_apply, tMul_smul, smul_tMul,
      Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ a ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ) *
          tMul A (tMul (tPow A a) (tMul B (tPow A (m - a)))) k w =
        ∑ a ∈ Finset.range (m + 2),
          (if a = 0 then 0 else (-1 : ℚ) ^ (m + 1 - a) * (m.choose (a - 1) : ℚ)) *
            tMul (tPow A a) (tMul B (tPow A (m + 1 - a))) k w := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro a _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : m + 1 - (a + 1) = m - a := by omega
      rw [hsub, tPow, tMul_assoc]
    have h2 : ∑ a ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ) *
          tMul (tMul (tPow A a) (tMul B (tPow A (m - a)))) A k w =
        ∑ a ∈ Finset.range (m + 2),
          (if a = m + 1 then 0 else (-1 : ℚ) ^ (m - a) * (m.choose a : ℚ)) *
            tMul (tPow A a) (tMul B (tPow A (m + 1 - a))) k w := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro a ha
      simp only [Finset.mem_range] at ha
      have hne : a ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hpow : tMul (tPow A (m - a)) A = tPow A (m + 1 - a) := by
        have : m + 1 - a = (m - a) + 1 := by omega
        rw [this, tPow_add, tPow, tPow, tMul_one]
      rw [tMul_assoc, tMul_assoc, hpow]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · subst ha0; simp [pow_succ]
    · by_cases ham : a = m + 1
      · subst ham; simp
      · simp only [ha0, ham, ↓reduceIte]
        have hch : ((m + 1).choose a : ℚ) = (m.choose (a - 1) : ℚ) + (m.choose a : ℚ) := by
          obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          simp [Nat.choose_succ_succ]
        have hpow : (-1 : ℚ) ^ (m + 1 - a) = -((-1 : ℚ) ^ (m - a)) := by
          have : m + 1 - a = (m - a) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hch, hpow]; ring

lemma exp_conj_eq_adS {α : Type*} {u v : Series α} (hu : u [] = 0) (w : List α) :
    wordMul (expS u) (wordMul v (expS (-u))) w =
      ∑ m ∈ Finset.range (w.length + 1), (1 / (m.factorial : ℚ)) * adS u m v w := by
  have hRHS : ∑ m ∈ Finset.range (w.length + 1), (1 / (m.factorial : ℚ)) * adS u m v w =
      ∑ m ∈ Finset.range (w.length + 1), ∑ a ∈ Finset.range (m + 1),
        (1 / (a.factorial : ℚ)) * ((-1 : ℚ) ^ (m - a) / ((m - a).factorial : ℚ)) *
          wordMul (wordPow u a) (wordMul v (wordPow u (m - a))) w := by
    apply Finset.sum_congr rfl; intro m _
    rw [adS_eq_sum u v m, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_range] at ha
    have hch : (m.choose a : ℚ) * (a.factorial : ℚ) * ((m - a).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have ha' : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    have hb' : ((m - a).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - a)
    simp only [Pi.smul_apply, smul_eq_mul]
    have hcoeff : (1 / (m.factorial : ℚ)) * ((-1 : ℚ) ^ (m - a) * (m.choose a : ℚ)) =
        (1 / (a.factorial : ℚ)) * ((-1 : ℚ) ^ (m - a) / ((m - a).factorial : ℚ)) := by
      field_simp [hm, ha', hb']; linarith [mul_comm (m.choose a : ℚ) ((-1 : ℚ) ^ (m - a))]
    rw [← mul_assoc, hcoeff]
  rw [hRHS]
  have hLHS : wordMul (expS u) (wordMul v (expS (-u))) w =
      ∑ a ∈ Finset.range (w.length + 1), ∑ b ∈ Finset.range (w.length + 1),
        (1 / (a.factorial : ℚ)) * ((-1 : ℚ) ^ b / (b.factorial : ℚ)) *
          wordMul (wordPow u a) (wordMul v (wordPow u b)) w := by
    -- Truncate expS u and expS (-u) to range (w.length + 1)
    let E1 : Series α := ∑ a ∈ Finset.range (w.length + 1), (1 / (a.factorial : ℚ)) • wordPow u a
    let E2 : Series α := ∑ b ∈ Finset.range (w.length + 1),
      ((-1 : ℚ) ^ b / (b.factorial : ℚ)) • wordPow u b
    have hE1 : ∀ z, z.length ≤ w.length → expS u z = E1 z := by
      intro z hz
      simp only [expS, evalFPS, fpsExp, E1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha; simp at ha; rw [wordPow_eq_zero_of_lt hu (by omega), mul_zero]
    have hE2 : ∀ z, z.length ≤ w.length → expS (-u) z = E2 z := by
      intro z hz; rw [expS_neg]
      simp only [evalFPS, fpsExpNeg, E2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro b _ hb; simp at hb; rw [wordPow_eq_zero_of_lt hu (by omega), mul_zero]
    have hcongr : wordMul (expS u) (wordMul v (expS (-u))) w =
        wordMul E1 (wordMul v E2) w :=
      wordMul_congr_le hE1 (fun z hz => wordMul_congr_le (fun _ _ => rfl) hE2 hz) le_rfl
    rw [hcongr]
    simp only [E1, E2, wordMul_sum_left, wordMul_sum_right, Finset.sum_apply,
      smul_wordMul, wordMul_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hLHS]
  rw [double_sum_eq_sigma, double_sum_eq_sigma]
  let S₂ := ((Finset.range (w.length + 1)).sigma fun _ => Finset.range (w.length + 1)).filter
    (fun p => p.1 + p.2 ≤ w.length)
  have hfilt : ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun _ => Finset.range (w.length + 1)),
      (1 / (p.1.factorial : ℚ)) * ((-1 : ℚ) ^ p.2 / (p.2.factorial : ℚ)) *
        wordMul (wordPow u p.1) (wordMul v (wordPow u p.2)) w =
      ∑ p ∈ S₂, (1 / (p.1.factorial : ℚ)) * ((-1 : ℚ) ^ p.2 / (p.2.factorial : ℚ)) *
        wordMul (wordPow u p.1) (wordMul v (wordPow u p.2)) w := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
    have hgt : w.length < p.1 + p.2 := hp ‹_›
    have hz : wordMul (wordPow u p.1) (wordMul v (wordPow u p.2)) w = 0 := by
      simp only [wordMul]
      apply Finset.sum_eq_zero; intro i _
      by_cases h1 : (w.take i).length < p.1
      · rw [wordPow_eq_zero_of_lt hu h1, zero_mul]
      · rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro j _
        have h2 : ((w.drop i).drop j).length < p.2 := by simp at h1 ⊢; omega
        rw [wordPow_eq_zero_of_lt hu h2, mul_zero]
    rw [hz, mul_zero]
  rw [hfilt]
  refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; simp [S₂] at hp ⊢; omega
  · rintro ⟨m, a⟩ hq; simp [S₂] at hq ⊢; omega
  · rintro ⟨a, b⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨m, a⟩ hq; simp at hq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨a, b⟩ _; simp

lemma tDeriv_tExp_mul_tExp_neg {α : Type*} {A : TSeries α} (hA : ∀ k, A k [] = 0)
    (k : ℕ) (w : List α) :
    tMul (tDeriv (tExp A)) (tExp (-A)) k w =
      ∑ m ∈ Finset.range (w.length + 1),
        (1 / ((m + 1).factorial : ℚ)) * tAd A m (tDeriv A) k w := by
  let L := w.length
  let E1 : TSeries α := ∑ n ∈ Finset.range (L + 2), (1 / (n.factorial : ℚ)) • tPow A n
  let E2 : TSeries α := ∑ b ∈ Finset.range (L + 1),
    ((-1 : ℚ) ^ b / (b.factorial : ℚ)) • tPow A b
  have hE1 : ∀ j z, z.length ≤ L → tExp A j z = E1 j z := by
    intro j z hz
    simp only [tExp, tEvalFPS, fpsExp, E1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn; simp at hn; rw [tPow_eq_zero_of_lt hA (by omega), mul_zero]
  have hE2 : ∀ j z, z.length ≤ L → tExp (-A) j z = E2 j z := by
    intro j z hz; rw [tExp_neg]
    simp only [tEvalFPS, fpsExpNeg, E2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro b _ hb; simp at hb; rw [tPow_eq_zero_of_lt hA (by omega), mul_zero]
  have hcongr : tMul (tDeriv (tExp A)) (tExp (-A)) k w = tMul (tDeriv E1) E2 k w := by
    simp only [tMul, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    exact wordMul_congr_le (fun z hz => by simp [tDeriv, hE1 (i + 1) z hz]) (hE2 (k - i)) le_rfl
  rw [hcongr]
  have hdE1 : tDeriv E1 = ∑ n ∈ Finset.range (L + 2),
      (1 / (n.factorial : ℚ)) •
        ∑ a ∈ Finset.range n, tMul (tPow A a) (tMul (tDeriv A) (tPow A (n - 1 - a))) := by
    have hdsum : ∀ (s : Finset ℕ) (f : ℕ → TSeries α),
        tDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, tDeriv (f i) := by
      intro s f; induction s using Finset.induction_on with
      | empty => ext j z; simp [tDeriv]
      | insert x s hx ih => simp [Finset.sum_insert hx, tDeriv_add, ih]
    rw [hdsum]
    apply Finset.sum_congr rfl; intro n _
    rw [tDeriv_smul, tDeriv_pow]
  have hsumL : ∀ (s : Finset ℕ) (f : ℕ → TSeries α) (B : TSeries α),
      tMul (∑ i ∈ s, f i) B = ∑ i ∈ s, tMul (f i) B := by
    intro s f B; induction s using Finset.induction_on with
    | empty => simp [zero_tMul]
    | insert x s hx ih => simp [Finset.sum_insert hx, add_tMul, ih]
  have hsumR : ∀ (s : Finset ℕ) (B : TSeries α) (f : ℕ → TSeries α),
      tMul B (∑ i ∈ s, f i) = ∑ i ∈ s, tMul B (f i) := by
    intro s B f; induction s using Finset.induction_on with
    | empty => simp [tMul_zero]
    | insert x s hx ih => simp [Finset.sum_insert hx, tMul_add, ih]
  have hLHS : tMul (tDeriv E1) E2 k w =
      ∑ n ∈ Finset.range (L + 2), ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (L + 1),
        (1 / (n.factorial : ℚ)) * ((-1 : ℚ) ^ b / (b.factorial : ℚ)) *
          tMul (tPow A a) (tMul (tDeriv A) (tPow A (n - 1 - a + b))) k w := by
    rw [hdE1, hsumL]
    simp only [Finset.sum_apply, smul_tMul, hsumL, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [E2, hsumR, Finset.sum_apply, tMul_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [tMul_assoc, tMul_assoc, ← tPow_add]; ring
  rw [hLHS]
  have hRHS : ∑ m ∈ Finset.range (L + 1), (1 / ((m + 1).factorial : ℚ)) * tAd A m (tDeriv A) k w =
      ∑ m ∈ Finset.range (L + 1), ∑ a ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - a + 1),
        (1 / ((m + 1 - r).factorial : ℚ)) * ((-1 : ℚ) ^ r / (r.factorial : ℚ)) *
          tMul (tPow A a) (tMul (tDeriv A) (tPow A (m - a))) k w := by
    apply Finset.sum_congr rfl; intro m _
    rw [tAd_eq_sum A (tDeriv A) m, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.mem_range, Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hsum_r : ∑ r ∈ Finset.range (m - a + 1),
        (1 / ((m + 1 - r).factorial : ℚ)) * ((-1 : ℚ) ^ r / (r.factorial : ℚ)) =
        (1 / ((m + 1).factorial : ℚ)) *
          ∑ r ∈ Finset.range (m - a + 1), (-1 : ℚ) ^ r * ((m + 1).choose r : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_range] at hr
      have hle : r ≤ m + 1 := by omega
      have hch : ((m + 1).choose r : ℚ) * (r.factorial : ℚ) * ((m + 1 - r).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have h1 : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
      have h2 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      have h3 : ((m + 1 - r).factorial : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m + 1 - r)
      field_simp [h1, h2, h3]
      linarith [mul_comm (((m + 1).choose r : ℚ)) ((-1 : ℚ) ^ r)]
    rw [hsum_r, alt_choose_sum m (m - a) (Nat.sub_le m a), Nat.choose_symm (by omega)]
  rw [hRHS]
  have hvanish : ∀ a c, L < a + c →
      tMul (tPow A a) (tMul (tDeriv A) (tPow A c)) k w = 0 := by
    intro a c hgt
    simp only [tMul, Finset.sum_apply, wordMul]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro r1 _
    by_cases h1 : (w.take r1).length < a
    · rw [tPow_eq_zero_of_lt hA h1, zero_mul]
    · rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro r2 _
      have h2 : ((w.drop r1).drop r2).length < c := by simp at h1 ⊢; omega
      rw [tPow_eq_zero_of_lt hA h2, mul_zero]
  let T1 := (((Finset.range (L + 2)).sigma fun n => Finset.range n).sigma
    fun _ => Finset.range (L + 1))
  let T1' := T1.filter (fun p => p.1.1 - 1 + p.2 ≤ L)
  let T2 := (((Finset.range (L + 1)).sigma fun m => Finset.range (m + 1)).sigma
    fun q => Finset.range (q.1 - q.2 + 1))
  have hL_sig : ∑ n ∈ Finset.range (L + 2), ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (L + 1),
      (1 / (n.factorial : ℚ)) * ((-1 : ℚ) ^ b / (b.factorial : ℚ)) *
        tMul (tPow A a) (tMul (tDeriv A) (tPow A (n - 1 - a + b))) k w =
      ∑ p ∈ T1', (1 / (p.1.1.factorial : ℚ)) * ((-1 : ℚ) ^ p.2 / (p.2.factorial : ℚ)) *
        tMul (tPow A p.1.2) (tMul (tDeriv A) (tPow A (p.1.1 - 1 - p.1.2 + p.2))) k w := by
    have hs1 : ∑ n ∈ Finset.range (L + 2), ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (L + 1),
        (1 / (n.factorial : ℚ)) * ((-1 : ℚ) ^ b / (b.factorial : ℚ)) *
          tMul (tPow A a) (tMul (tDeriv A) (tPow A (n - 1 - a + b))) k w =
        ∑ p ∈ T1, (1 / (p.1.1.factorial : ℚ)) * ((-1 : ℚ) ^ p.2 / (p.2.factorial : ℚ)) *
          tMul (tPow A p.1.2) (tMul (tDeriv A) (tPow A (p.1.1 - 1 - p.1.2 + p.2))) k w := by
      rw [double_sum_eq_sigma, double_sum_eq_sigma]
    rw [hs1]
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnp
    simp only [T1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, not_and, not_le] at hp hnp
    have hgt : L < p.1.1 - 1 + p.2 := hnp hp
    have ha : p.1.2 < p.1.1 := hp.1.2
    rw [hvanish p.1.2 (p.1.1 - 1 - p.1.2 + p.2) (by omega), mul_zero]
  have hR_sig : ∑ m ∈ Finset.range (L + 1), ∑ a ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (m - a + 1),
      (1 / ((m + 1 - r).factorial : ℚ)) * ((-1 : ℚ) ^ r / (r.factorial : ℚ)) *
        tMul (tPow A a) (tMul (tDeriv A) (tPow A (m - a))) k w =
      ∑ q ∈ T2, (1 / ((q.1.1 + 1 - q.2).factorial : ℚ)) * ((-1 : ℚ) ^ q.2 / (q.2.factorial : ℚ)) *
        tMul (tPow A q.1.2) (tMul (tDeriv A) (tPow A (q.1.1 - q.1.2))) k w := by
    rw [double_sum_eq_sigma, double_sum_eq_sigma]
  rw [hL_sig, hR_sig]
  refine Finset.sum_nbij'
    (fun p => ⟨⟨p.1.1 - 1 + p.2, p.1.2⟩, p.2⟩)
    (fun q => ⟨⟨q.1.1 + 1 - q.2, q.1.2⟩, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨n, a⟩, b⟩ hp
    simp only [T1', T1, T2, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨⟨m, a⟩, r⟩ hq
    simp only [T1', T1, T2, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · rintro ⟨⟨n, a⟩, b⟩ hp
    simp only [T1', T1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    have : n - 1 + b + 1 - b = n := by omega
    simp [this]
  · rintro ⟨⟨m, a⟩, r⟩ hq
    simp only [T2, Finset.mem_sigma, Finset.mem_range] at hq
    have : m + 1 - r - 1 + r = m := by omega
    simp [this]
  · rintro ⟨⟨n, a⟩, b⟩ hp
    simp only [T1', T1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : n - 1 + b + 1 - b = n := by omega
    have h2 : n - 1 - a + b = n - 1 + b - a := by omega
    simp [h1, h2]

/-! #### Part 2B: `FreeLieAlgebra`, Specht-Wever, and `starS` Lie-element theorem -/

abbrev FL (α : Type*) := FreeLieAlgebra ℚ α

noncomputable def brFL {α : Type*} : List α → FL α
  | [] => 0
  | a :: as => as.foldl (fun acc c => ⁅acc, FreeLieAlgebra.of ℚ c⁆) (FreeLieAlgebra.of ℚ a)

lemma brFL_append_singleton {α : Type*} (w : List α) (hw : w ≠ []) (c : α) :
    brFL (w ++ [c]) = ⁅brFL w, FreeLieAlgebra.of ℚ c⁆ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a as => simp [brFL, List.foldl_append]

def wordsOfLen {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) : Finset (List α) :=
  (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset α)).image List.ofFn

lemma mem_wordsOfLen {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {w : List α} :
    w ∈ wordsOfLen k ↔ w.length = k := by
  simp only [wordsOfLen, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
    true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro h; refine ⟨fun i => w[i.1]'(by omega), ?_⟩
    apply List.ext_getElem (by simp [h])
    intro i _ _; simp

def wordsUpToAlpha {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) : Finset (List α) :=
  (Finset.Icc 1 s).biUnion wordsOfLen

lemma mem_wordsUpToAlpha {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} {w : List α} :
    w ∈ wordsUpToAlpha s ↔ 1 ≤ w.length ∧ w.length ≤ s := by
  simp only [wordsUpToAlpha, Finset.mem_biUnion, Finset.mem_Icc, mem_wordsOfLen]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨w.length, ⟨h1, h2⟩, rfl⟩

lemma wordsUpTo_eq (s : ℕ) : wordsUpTo s = wordsUpToAlpha s := rfl

/-- Wrapper structure giving `Series α` a `LieRing` and `LieAlgebra ℚ` structure via `commS`. -/
structure LieSeries (α : Type*) where
  val : Series α

instance (α : Type*) : AddCommGroup (LieSeries α) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul z f := ⟨z • f.val⟩
  nsmul_zero a := by cases a; exact congrArg LieSeries.mk (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congrArg LieSeries.mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congrArg LieSeries.mk (zero_zsmul _)
  zsmul_succ' n a := by
    cases a with | mk f =>
    apply congrArg LieSeries.mk; ext w
    change (((n + 1 : ℕ) : ℤ) • f) w = (((n : ℕ) : ℤ) • f + f) w
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
    push_cast; ring
  zsmul_neg' n a := by
    cases a with | mk f =>
    apply congrArg LieSeries.mk; ext w
    change (Int.negSucc n • f) w = -((((n + 1 : ℕ) : ℤ) • f) w)
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_negSucc]; push_cast; ring
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg LieSeries.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg LieSeries.mk (zero_add _)
  add_zero a := by cases a; exact congrArg LieSeries.mk (add_zero _)
  add_comm a b := by cases a; cases b; exact congrArg LieSeries.mk (add_comm _ _)
  neg_add_cancel a := by cases a; exact congrArg LieSeries.mk (neg_add_cancel _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg LieSeries.mk (sub_eq_add_neg _ _)

instance (α : Type*) : Module ℚ (LieSeries α) where
  smul c f := ⟨c • f.val⟩
  one_smul a := by cases a; exact congrArg LieSeries.mk (one_smul ℚ _)
  mul_smul c d a := by cases a; exact congrArg LieSeries.mk (mul_smul c d _)
  smul_zero c := congrArg LieSeries.mk (smul_zero c)
  smul_add c a b := by cases a; cases b; exact congrArg LieSeries.mk (smul_add c _ _)
  add_smul c d a := by cases a; exact congrArg LieSeries.mk (add_smul c d _)
  zero_smul a := by cases a; exact congrArg LieSeries.mk (zero_smul ℚ _)

instance (α : Type*) : LieRing (LieSeries α) where
  bracket f g := ⟨commS f.val g.val⟩
  add_lie f g h := by
    apply congrArg LieSeries.mk; ext w
    change commS (f.val + g.val) h.val w = commS f.val h.val w + commS g.val h.val w
    simp [commS, add_wordMul, wordMul_add]; ring
  lie_add f g h := by
    apply congrArg LieSeries.mk; ext w
    change commS f.val (g.val + h.val) w = commS f.val g.val w + commS f.val h.val w
    simp [commS, add_wordMul, wordMul_add]; ring
  lie_self f := by
    apply congrArg LieSeries.mk; ext w
    change commS f.val f.val w = 0
    simp [commS]
  leibniz_lie f g h := by
    apply congrArg LieSeries.mk; ext w
    change commS f.val (commS g.val h.val) w =
      commS (commS f.val g.val) h.val w + commS g.val (commS f.val h.val) w
    have h1 : commS f.val (commS g.val h.val) =
        wordMul f.val (wordMul g.val h.val - wordMul h.val g.val) -
        wordMul (wordMul g.val h.val - wordMul h.val g.val) f.val := rfl
    have h2 : commS (commS f.val g.val) h.val =
        wordMul (wordMul f.val g.val - wordMul g.val f.val) h.val -
        wordMul h.val (wordMul f.val g.val - wordMul g.val f.val) := rfl
    have h3 : commS g.val (commS f.val h.val) =
        wordMul g.val (wordMul f.val h.val - wordMul h.val f.val) -
        wordMul (wordMul f.val h.val - wordMul h.val f.val) g.val := rfl
    rw [h1, h2, h3]
    simp only [wordMul_sub, sub_wordMul, wordMul_assoc, Pi.sub_apply]
    ring

instance (α : Type*) : LieAlgebra ℚ (LieSeries α) where
  lie_smul c f g := by
    apply congrArg LieSeries.mk; ext w
    change commS f.val (c • g.val) w = (c • commS f.val g.val) w
    simp [commS, wordMul_smul, smul_wordMul, mul_sub]

/-- Canonical embedding `ι : FreeLieAlgebra ℚ α → Series α`. -/
noncomputable def iotaSHom (α : Type*) [DecidableEq α] : FL α →ₗ⁅ℚ⁆ LieSeries α :=
  FreeLieAlgebra.lift ℚ (fun a => ⟨singleS a⟩)

noncomputable def iotaS (α : Type*) [DecidableEq α] (x : FL α) : Series α :=
  (iotaSHom α x).val

lemma iotaS_of {α : Type*} [DecidableEq α] (a : α) :
    iotaS α (FreeLieAlgebra.of ℚ a) = singleS a := by
  simp [iotaS, iotaSHom]

lemma iotaS_bracket {α : Type*} [DecidableEq α] (x y : FL α) :
    iotaS α ⁅x, y⁆ = commS (iotaS α x) (iotaS α y) := by
  simp only [iotaS, LieHom.map_lie]; rfl

lemma iotaS_add {α : Type*} [DecidableEq α] (x y : FL α) :
    iotaS α (x + y) = iotaS α x + iotaS α y := by
  simp only [iotaS, map_add]; rfl

lemma iotaS_sub {α : Type*} [DecidableEq α] (x y : FL α) :
    iotaS α (x - y) = iotaS α x - iotaS α y := by
  simp only [iotaS, map_sub]; rfl

lemma iotaS_neg {α : Type*} [DecidableEq α] (x : FL α) :
    iotaS α (-x) = -iotaS α x := by
  simp only [iotaS, map_neg]; rfl

lemma iotaS_smul {α : Type*} [DecidableEq α] (c : ℚ) (x : FL α) :
    iotaS α (c • x) = c • iotaS α x := by
  simp only [iotaS, map_smul]; rfl

lemma iotaS_zero {α : Type*} [DecidableEq α] : iotaS α 0 = 0 := by
  simp only [iotaS, map_zero]; rfl

noncomputable def homogFL (α : Type*) (k : ℕ) : Submodule ℚ (FL α) :=
  Submodule.span ℚ {x | ∃ w : List α, w.length = k ∧ x = brFL w}

lemma of_mem_homogFL {α : Type*} (a : α) : FreeLieAlgebra.of ℚ a ∈ homogFL α 1 :=
  Submodule.subset_span ⟨[a], rfl, rfl⟩

lemma brFL_mem_homogFL {α : Type*} (w : List α) : brFL w ∈ homogFL α w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

lemma bracket_brFL_mem_homogFL {α : Type*} (w₁ w₂ : List α) :
    ⁅brFL w₁, brFL w₂⁆ ∈ homogFL α (w₁.length + w₂.length) := by
  induction w₂ using List.reverseRecOn generalizing w₁ with
  | nil => simp [brFL]
  | append_singleton u c ih =>
    by_cases hu : u = []
    · subst hu
      by_cases hw₁ : w₁ = []
      · subst hw₁; simp [brFL]
      · have hbr1 : brFL [c] = FreeLieAlgebra.of ℚ c := rfl
        rw [List.nil_append, hbr1, ← brFL_append_singleton w₁ hw₁ c]
        have hlen : (w₁ ++ [c]).length = w₁.length + [c].length := by simp
        rw [← hlen]; exact brFL_mem_homogFL _
    · rw [brFL_append_singleton u hu c]
      have hjac : ⁅brFL w₁, ⁅brFL u, FreeLieAlgebra.of ℚ c⁆⁆ =
          ⁅⁅brFL w₁, brFL u⁆, FreeLieAlgebra.of ℚ c⁆ -
          ⁅⁅brFL w₁, FreeLieAlgebra.of ℚ c⁆, brFL u⁆ := by
        rw [leibniz_lie, ← lie_skew (brFL u) ⁅brFL w₁, FreeLieAlgebra.of ℚ c⁆, ← sub_eq_add_neg]
      rw [hjac]
      have hlen : w₁.length + (u ++ [c]).length = (w₁.length + u.length) + 1 := by simp; omega
      rw [hlen]
      apply Submodule.sub_mem
      · have hm := ih w₁
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · rintro _ ⟨v, hvlen, rfl⟩
          by_cases hv : v = []
          · subst hv; simp [brFL]
          · rw [← brFL_append_singleton v hv c, ← hvlen]
            have : (v ++ [c]).length = v.length + 1 := by simp
            rw [← this]; exact brFL_mem_homogFL _
        · simp
        · intro x y _ _ hx hy; rw [add_lie]; exact Submodule.add_mem _ hx hy
        · intro r x _ hx; rw [smul_lie]; exact Submodule.smul_mem _ r hx
      · by_cases hw₁ : w₁ = []
        · subst hw₁; simp [brFL]
        · rw [← brFL_append_singleton w₁ hw₁ c]
          have h := ih (w₁ ++ [c])
          have : (w₁ ++ [c]).length + u.length = w₁.length + u.length + 1 := by simp; omega
          rwa [this] at h

lemma bracket_mem_homogFL {α : Type*} {a b : ℕ} {x y : FL α}
    (hx : x ∈ homogFL α a) (hy : y ∈ homogFL α b) :
    ⁅x, y⁆ ∈ homogFL α (a + b) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w₁, rfl, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w₂, rfl, rfl⟩; exact bracket_brFL_mem_homogFL w₁ w₂
    · simp
    · intro u v _ _ hu hv; rw [lie_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
  · simp
  · intro u v _ _ hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu

lemma iSup_homogFL_eq_top (α : Type*) : (⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1) = ⊤ := by
  let S : LieSubalgebra ℚ (FL α) :=
    { toSubmodule := ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1
      lie_mem' := by
        intro x y hx hy
        refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
          (motive := fun x => ⁅x, y⁆ ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1) hx ?_ ?_ ?_
        · rintro ⟨a, ha⟩ u hu
          refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
            (motive := fun y => ⁅u, y⁆ ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1) hy ?_ ?_ ?_
          · rintro ⟨b, hb⟩ v hv
            exact Submodule.mem_iSup_of_mem ⟨a + b, by omega⟩ (bracket_mem_homogFL hu hv)
          · simp
          · intro v₁ v₂ h1 h2; rw [lie_add]; exact Submodule.add_mem _ h1 h2
        · simp
        · intro u₁ u₂ h1 h2; rw [add_lie]; exact Submodule.add_mem _ h1 h2 }
  have hS : S = ⊤ := by
    rw [eq_top_iff]; intro x _
    let f : FL α →ₗ⁅ℚ⁆ S :=
      FreeLieAlgebra.lift ℚ fun a =>
        ⟨FreeLieAlgebra.of ℚ a, Submodule.mem_iSup_of_mem ⟨1, le_rfl⟩ (of_mem_homogFL a)⟩
    have hcomp : S.incl.comp f = LieHom.id := by
      apply FreeLieAlgebra.hom_ext; intro a; simp [f]
    have hx : (S.incl.comp f) x = x := by rw [hcomp]; rfl
    rw [← hx]; exact (f x).2
  exact congrArg LieSubalgebra.toSubmodule hS

lemma brFL_mem_lowerCentralSeries {α : Type*} (w : List α) (hw : 1 ≤ w.length) :
    brFL w ∈ LieModule.lowerCentralSeries ℚ (FL α) (FL α) (w.length - 1) := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton u c ih =>
    by_cases hu : u = []
    · subst hu; simp [LieModule.lowerCentralSeries_zero]
    · have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu
      rw [brFL_append_singleton u hu c]
      have hlen : (u ++ [c]).length - 1 = (u.length - 1) + 1 := by simp; omega
      rw [hlen, LieModule.lowerCentralSeries_succ, ← lie_skew, neg_mem_iff]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hu1)

lemma homogFL_le_lowerCentralSeries {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    homogFL α k ≤ (LieModule.lowerCentralSeries ℚ (FL α) (FL α) (k - 1)).toSubmodule := by
  rw [homogFL, Submodule.span_le]
  rintro _ ⟨w, rfl, rfl⟩
  exact brFL_mem_lowerCentralSeries w hk

lemma iotaS_homog_support {α : Type*} [DecidableEq α] {k : ℕ} {x : FL α}
    (hx : x ∈ homogFL α k) {w : List α} (hw : w.length ≠ k) :
    iotaS α x w = 0 := by
  have hbr : ∀ v : List α, ∀ w : List α, w.length ≠ v.length → iotaS α (brFL v) w = 0 := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro w _; simp [brFL, iotaS_zero]
    | append_singleton u c ih =>
      intro w hw
      by_cases hu : u = []
      · subst hu
        simp only [List.nil_append, brFL, List.foldl_nil, iotaS_of, singleS]
        have : w ≠ [c] := fun h => hw (by simp [h])
        simp [this]
      · rw [brFL_append_singleton u hu c, iotaS_bracket, iotaS_of]
        simp only [commS, wordMul, singleS]
        have h1 : ∑ i ∈ Finset.range (w.length + 1),
            iotaS α (brFL u) (w.take i) * (if w.drop i = [c] then (1 : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          by_cases hd : w.drop i = [c]
          · have hlen : (w.take i).length ≠ u.length := by
              have hdl := congrArg List.length hd; simp at hdl hw ⊢; omega
            rw [ih _ hlen, zero_mul]
          · simp [hd]
        have h2 : ∑ i ∈ Finset.range (w.length + 1),
            (if w.take i = [c] then (1 : ℚ) else 0) * iotaS α (brFL u) (w.drop i) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          by_cases ht : w.take i = [c]
          · have hlen : (w.drop i).length ≠ u.length := by
              have htl := congrArg List.length ht; simp at htl hw ⊢; omega
            rw [ih _ hlen, mul_zero]
          · simp [ht]
        rw [h1, h2, sub_self]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl, rfl⟩; exact hbr v w hw
  · simp [iotaS_zero]
  · intro a b _ _ ha hb; simp [iotaS_add, ha, hb]
  · intro r a _ ha; simp [iotaS_smul, ha]

/-- Degree-`k` bracketing operator `BFL k : Series α → FL α`. -/
noncomputable def BFL {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (f : Series α) : FL α :=
  ∑ w ∈ wordsOfLen k, f w • brFL w

lemma sum_lie_left {L ι : Type*} [LieRing L] (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

lemma BFL_add {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (f g : Series α) :
    BFL k (f + g) = BFL k f + BFL k g := by
  simp [BFL, add_smul, Finset.sum_add_distrib]

lemma BFL_sub {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (f g : Series α) :
    BFL k (f - g) = BFL k f - BFL k g := by
  simp [BFL, sub_smul, Finset.sum_sub_distrib]

lemma BFL_smul {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (c : ℚ) (f : Series α) :
    BFL k (c • f) = c • BFL k f := by
  simp [BFL, Finset.smul_sum, mul_smul]

lemma BFL_mul_singleS {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (f : Series α) (c : α) :
    BFL (k + 1) (wordMul f (singleS c)) = ⁅BFL k f, FreeLieAlgebra.of ℚ c⁆ := by
  simp only [BFL, sum_lie_left, smul_lie]
  have h1 : ∀ w ∈ wordsOfLen (k + 1),
      wordMul f (singleS c) w =
        if h : w.length = k + 1 ∧ w.drop k = [c] then f (w.take k) else 0 := by
    intro w hw
    have hlen : w.length = k + 1 := mem_wordsOfLen.mp hw
    simp only [wordMul, singleS]
    rw [Finset.sum_eq_single k]
    · by_cases hd : w.drop k = [c]
      · simp [hlen, hd]
      · simp [hlen, hd]
    · intro i _ hne
      have hd : w.drop i ≠ [c] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      simp [hd]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [Finset.sum_congr rfl (fun w hw => by rw [h1 w hw])]
  classical
  let S := (wordsOfLen (k + 1)).filter fun w => w.drop k = [c]
  have hfilt : ∑ w ∈ wordsOfLen (k + 1),
      (if h : w.length = k + 1 ∧ w.drop k = [c] then f (w.take k) else 0) • brFL w =
      ∑ w ∈ S, f (w.take k) • brFL w := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun w : List α => w.drop k = [c]) (wordsOfLen (k + 1)))]
    · apply Finset.sum_congr rfl; intro w hw
      simp only [Finset.mem_filter, mem_wordsOfLen] at hw
      simp [hw.1, hw.2]
    · intro w hw hns
      simp only [Finset.mem_filter, mem_wordsOfLen, not_and] at hw hns
      simp [hns hw]
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun u => u ++ [c]) (fun w => w.take k) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_wordsOfLen] at hu
    simp only [S, Finset.mem_filter, mem_wordsOfLen, List.length_append, List.length_singleton, hu,
      true_and]
    rw [List.drop_left' hu]
  · intro w hw
    simp only [S, Finset.mem_filter, mem_wordsOfLen] at hw ⊢
    simp [hw.1]
  · intro u hu
    rw [mem_wordsOfLen] at hu
    simp [hu]
  · intro w hw
    simp only [S, Finset.mem_filter, mem_wordsOfLen] at hw
    rw [← hw.2, List.take_append_drop]
  · intro u hu
    rw [mem_wordsOfLen] at hu
    have hne : u ≠ [] := by intro h; subst h; simp at hu; omega
    rw [brFL_append_singleton u hne c, List.take_left' hu]

lemma BFL_mul_iotaS_homog {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {d : ℕ} {M : FL α}, M ∈ homogFL α d → 1 ≤ d →
      ∀ {k : ℕ}, 1 ≤ k → ∀ f : Series α,
        BFL (k + d) (wordMul f (iotaS α M)) = ⁅BFL k f, M⁆ := by
  have hbr : ∀ v : List α, 1 ≤ v.length → ∀ {k : ℕ}, 1 ≤ k → ∀ f : Series α,
      BFL (k + v.length) (wordMul f (iotaS α (brFL v))) = ⁅BFL k f, brFL v⁆ := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro h; simp at h
    | append_singleton u c ih =>
      intro _ k hk f
      by_cases hu : u = []
      · subst hu
        simp only [List.nil_append, List.length_singleton, brFL, List.foldl_nil, iotaS_of]
        exact BFL_mul_singleS hk f c
      · have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu
        rw [brFL_append_singleton u hu c, iotaS_bracket, iotaS_of]
        have hlen : k + (u ++ [c]).length = (k + u.length) + 1 := by simp; omega
        have hlen2 : k + (u ++ [c]).length = (k + 1) + u.length := by simp; omega
        have hcomm : wordMul f (commS (iotaS α (brFL u)) (singleS c)) =
            wordMul (wordMul f (iotaS α (brFL u))) (singleS c) -
            wordMul (wordMul f (singleS c)) (iotaS α (brFL u)) := by
          change wordMul f (wordMul (iotaS α (brFL u)) (singleS c) -
            wordMul (singleS c) (iotaS α (brFL u))) = _
          rw [wordMul_sub, wordMul_assoc, wordMul_assoc]
        rw [hcomm, BFL_sub, hlen, BFL_mul_singleS (by omega), ih hu1 hk f]
        have hlen3 : k + u.length + 1 = (k + 1) + u.length := by omega
        rw [hlen3, ih hu1 (by omega), BFL_mul_singleS hk f c]
        have hjac := leibniz_lie (BFL k f) (brFL u) (FreeLieAlgebra.of ℚ c)
        rw [hjac, ← lie_skew (brFL u) ⁅BFL k f, FreeLieAlgebra.of ℚ c⁆, sub_eq_add_neg]
  intro d M hM hd k hk f
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨v, rfl, rfl⟩; exact hbr v hd hk f
  · simp [iotaS_zero, wordMul_zero, BFL]
  · intro x y _ _ hx hy
    rw [iotaS_add, wordMul_add, BFL_add, hx, hy, lie_add]
  · intro r x _ hx
    rw [iotaS_smul, wordMul_smul, BFL_smul, hx, lie_smul]

/-- Specht-Wever Theorem: for every homogeneous Lie polynomial `M ∈ homogFL α k` (`k ≥ 1`),
`BFL k (iotaS α M) = (k : ℚ) • M`. -/
theorem specht_wever {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {M : FL α}, M ∈ homogFL α k → BFL k (iotaS α M) = (k : ℚ) • M := by
  have hbr : ∀ v : List α, 1 ≤ v.length →
      BFL v.length (iotaS α (brFL v)) = (v.length : ℚ) • brFL v := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro h; simp at h
    | append_singleton u c ih =>
      intro _
      by_cases hu : u = []
      · subst hu
        simp only [List.nil_append, List.length_singleton, brFL, List.foldl_nil, iotaS_of,
          Nat.cast_one, one_smul, BFL]
        rw [Finset.sum_eq_single [c]]
        · simp [singleS]
        · intro w _ hne; simp [singleS, hne]
        · intro h; exact absurd (mem_wordsOfLen.mpr (by simp)) h
      · have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu
        rw [brFL_append_singleton u hu c, iotaS_bracket, iotaS_of]
        have hlen : (u ++ [c]).length = u.length + 1 := by simp
        change BFL (u ++ [c]).length
          (wordMul (iotaS α (brFL u)) (singleS c) - wordMul (singleS c) (iotaS α (brFL u))) = _
        rw [BFL_sub, hlen, BFL_mul_singleS hu1, ih hu1]
        have hlen3 : u.length + 1 = 1 + u.length := by omega
        rw [hlen3, BFL_mul_iotaS_homog (brFL_mem_homogFL u) hu1 le_rfl (singleS c)]
        have hB1 : BFL 1 (singleS c) = FreeLieAlgebra.of ℚ c := by
          simp only [BFL]
          rw [Finset.sum_eq_single [c]]
          · simp [singleS, brFL]
          · intro w _ hne; simp [singleS, hne]
          · intro h; exact absurd (mem_wordsOfLen.mpr (by simp)) h
        rw [hB1, sub_eq_add_neg, lie_skew (brFL u) (FreeLieAlgebra.of ℚ c), smul_lie,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  intro k hk M hM
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨v, rfl, rfl⟩; exact hbr v hk
  · simp [iotaS_zero, BFL]
  · intro x y _ _ hx hy; rw [iotaS_add, BFL_add, hx, hy, smul_add]
  · intro r x _ hx; rw [iotaS_smul, BFL_smul, hx, smul_comm]

/-- A formal series `f : Series α` is a Lie series if every homogeneous component `k ≥ 1`
lies in the image of `iotaS α` (and `f [] = 0`). -/
def IsLieSeries {α : Type*} [DecidableEq α] (f : Series α) : Prop :=
  f [] = 0 ∧ ∀ k : ℕ, 1 ≤ k → ∃ x ∈ homogFL α k, projDeg k f = iotaS α x

lemma isLieSeries_singleS {α : Type*} [DecidableEq α] (a : α) : IsLieSeries (singleS a) := by
  refine ⟨by simp [singleS], fun k _ => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨FreeLieAlgebra.of ℚ a, of_mem_homogFL a, ?_⟩
    rw [iotaS_of]; ext w
    by_cases h : w = [a] <;> simp [projDeg, singleS, h]
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [iotaS_zero]; ext w
    by_cases h : w = [a]
    · subst h; simp [projDeg, Ne.symm hk1]
    · simp [projDeg, singleS, h]

lemma projDeg_commS {α : Type*} (k : ℕ) (f g : Series α) :
    projDeg k (commS f g) =
      ∑ i ∈ Finset.range (k + 1), commS (projDeg i f) (projDeg (k - i) g) := by
  ext w
  simp only [projDeg, commS, wordMul, Finset.sum_apply]
  by_cases hw : w.length = k
  · rw [if_pos hw]
    have h1 : ∑ x ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (w.length + 1),
        (if (w.take i).length = x then f (w.take i) else 0) *
        (if (w.drop i).length = k - x then g (w.drop i) else 0) =
        ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      rw [Finset.sum_eq_single i]
      · have ht : (w.take i).length = i := by simp; omega
        have hd : (w.drop i).length = k - i := by simp [hw]
        simp [ht, hd]
      · intro x _ hne
        have hlen : (w.take i).length = i := by simp; omega
        simp [hlen, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have h2 : ∑ x ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (w.length + 1),
        (if (w.take i).length = k - x then g (w.take i) else 0) *
        (if (w.drop i).length = x then f (w.drop i) else 0) =
        ∑ i ∈ Finset.range (w.length + 1), g (w.take i) * f (w.drop i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      rw [Finset.sum_eq_single (k - i)]
      · have ht : (w.take i).length = k - (k - i) := by simp; omega
        have hd : (w.drop i).length = k - i := by simp [hw]
        simp [ht, hd]
      · intro x _ hne
        have hlen : (w.drop i).length = k - i := by simp [hw]
        simp [hlen, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [Finset.sum_sub_distrib, h1, h2]
  · rw [if_neg hw]
    symm
    apply Finset.sum_eq_zero; intro x hx
    simp only [Finset.mem_range] at hx
    have h1 : ∑ i ∈ Finset.range (w.length + 1),
        (if (w.take i).length = x then f (w.take i) else 0) *
        (if (w.drop i).length = k - x then g (w.drop i) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases h1 : (w.take i).length = x
      · have h2 : (w.drop i).length ≠ k - x := by
          have := length_take_add_drop i w
          omega
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    have h2 : ∑ i ∈ Finset.range (w.length + 1),
        (if (w.take i).length = k - x then g (w.take i) else 0) *
        (if (w.drop i).length = x then f (w.drop i) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases h1 : (w.take i).length = k - x
      · have h2 : (w.drop i).length ≠ x := by
          have := length_take_add_drop i w
          omega
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [h1, h2, sub_self]

lemma projDeg_eq_zero_of_nil {α : Type*} {f : Series α} (hf : f [] = 0) :
    projDeg 0 f = 0 := by
  ext w; simp only [projDeg, Pi.zero_apply]
  split_ifs with h
  · rw [List.length_eq_zero_iff.mp h, hf]
  · rfl

lemma commS_projDeg_mem_homog {α : Type*} [DecidableEq α] {f g : Series α}
    (hf : f [] = 0) (hg : g [] = 0) {d : ℕ}
    (hfd : ∀ i, 1 ≤ i → i < d → ∃ x ∈ homogFL α i, projDeg i f = iotaS α x)
    (hgd : ∀ j, 1 ≤ j → j < d → ∃ y ∈ homogFL α j, projDeg j g = iotaS α y) :
    ∃ z ∈ homogFL α d, projDeg d (commS f g) = iotaS α z := by
  rw [projDeg_commS]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ∃ z ∈ homogFL α d, commS (projDeg i f) (projDeg (d - i) g) = iotaS α z := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; rw [projDeg_eq_zero_of_nil hf]
      exact ⟨0, Submodule.zero_mem _, by
        ext w; simp [commS, zero_wordMul, wordMul_zero, iotaS_zero]⟩
    · by_cases hid : i = d
      · subst hid; rw [Nat.sub_self, projDeg_eq_zero_of_nil hg]
        exact ⟨0, Submodule.zero_mem _, by
        ext w; simp [commS, zero_wordMul, wordMul_zero, iotaS_zero]⟩
      · obtain ⟨x, hx, hxf⟩ := hfd i (by omega) (by omega)
        obtain ⟨y, hy, hyg⟩ := hgd (d - i) (by omega) (by omega)
        refine ⟨⁅x, y⁆, ?_, ?_⟩
        · have h := bracket_mem_homogFL hx hy
          have hadd : i + (d - i) = d := by omega
          rwa [hadd] at h
        · rw [hxf, hyg, ← iotaS_bracket]
  choose z hz hzeq using hterm
  refine ⟨∑ i ∈ (Finset.range (d + 1)).attach, z i.1 i.2,
    Submodule.sum_mem _ (fun i _ => hz i.1 i.2), ?_⟩
  have hmap : ∀ (s : Finset {i // i ∈ Finset.range (d + 1)})
      (F : {i // i ∈ Finset.range (d + 1)} → FL α),
      iotaS α (∑ i ∈ s, F i) = ∑ i ∈ s, iotaS α (F i) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [iotaS_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
  rw [hmap, ← Finset.sum_attach (Finset.range (d + 1))]
  apply Finset.sum_congr rfl; intro i _; exact hzeq i.1 i.2

lemma isLieSeries_commS {α : Type*} [DecidableEq α] {f g : Series α}
    (hf : IsLieSeries f) (hg : IsLieSeries g) : IsLieSeries (commS f g) := by
  refine ⟨by simp [commS, wordMul_nil, hf.1, hg.1], fun k _ => ?_⟩
  exact commS_projDeg_mem_homog hf.1 hg.1 (fun i hi _ => hf.2 i hi) (fun j hj _ => hg.2 j hj)

lemma isLieSeries_adS {α : Type*} [DecidableEq α] {u v : Series α}
    (hu : IsLieSeries u) (hv : IsLieSeries v) (m : ℕ) : IsLieSeries (adS u m v) := by
  induction m with
  | zero => exact hv
  | succ m ih => exact isLieSeries_commS hu ih

/-- Fundamental BCH Lie-Element Theorem: if `u, v` are Lie series, then `starS u v` is a Lie
series. -/
theorem isLieSeries_starS {α : Type*} [DecidableEq α] {u v : Series α}
    (hu : IsLieSeries u) (hv : IsLieSeries v) : IsLieSeries (starS u v) := by
  refine ⟨starS_nil u v, ?_⟩
  let U : TSeries α := constT u
  let tV : TSeries α := linT v
  let B : TSeries α := tMul (tExp U) (tExp tV) - tOne
  have hU0 : ∀ k, U k [] = 0 := fun k => by
    simp only [U, constT]; split_ifs <;> simp [hu.1]
  have htV0 : ∀ k, tV k [] = 0 := fun k => by
    simp only [tV, linT]; split_ifs <;> simp [hv.1]
  have hB0 : ∀ k, B k [] = 0 := fun k => by
    simp only [B, U, tV, Pi.sub_apply, tMul, tExp_constT, tExp_linT hv.1, tOne, constT,
      Finset.sum_apply]
    rw [Finset.sum_eq_single 0]
    · cases k with
      | zero => simp [wordMul_nil, expS_nil, wordPow_zero, oneS]
      | succ k => simp [wordMul_nil, wordPow_nil_pos hv.1 (Nat.succ_pos k)]
    · intro i _ hi; simp [hi, zero_wordMul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  let Z : TSeries α := tLog B
  have hZ0_nil : ∀ k, Z k [] = 0 := fun k => by
    simp only [Z, tLog, tEvalFPS, fpsLog]
    simp
  have htExpZ : tExp Z = tMul (tExp U) (tExp tV) := by
    rw [tExp_tLog hB0]; ext k w; simp [B]
  -- Differential equation: tMul (tDeriv (tExp Z)) (tExp (-Z)) = constT (expS u * v * expS (-u))
  have hODE : tMul (tDeriv (tExp Z)) (tExp (-Z)) =
      constT (wordMul (expS u) (wordMul v (expS (-u)))) := by
    have hinv : tExp (-Z) = tMul (tExp (-tV)) (tExp (-U)) := by
      have h1 : tMul (tExp Z) (tMul (tExp (-tV)) (tExp (-U))) = tOne := by
        rw [htExpZ, tMul_assoc, ← tMul_assoc (tExp tV), tExp_mul_tExp_neg htV0,
          one_tMul, tExp_mul_tExp_neg hU0]
      have h2 : tMul (tExp (-Z)) (tMul (tExp Z) (tMul (tExp (-tV)) (tExp (-U)))) =
          tMul (tExp (-Z)) tOne := by rw [h1]
      rw [← tMul_assoc, tMul_one] at h2
      have h3 : tMul (tExp (-Z)) (tExp Z) = tOne := by
        have := tExp_mul_tExp_neg (A := -Z) (fun k => by simp [hZ0_nil k])
        simpa using this
      rw [h3, one_tMul] at h2
      exact h2.symm
    rw [htExpZ, hinv, tDeriv_mul]
    have hdU : tDeriv (tExp U) = 0 := by rw [tExp_constT]; exact tDeriv_constT _
    rw [hdU, zero_tMul, zero_add, tDeriv_tExp_linT hv.1]
    rw [tMul_assoc (tExp U), tMul_assoc (constT v), ← tMul_assoc (tExp tV),
      tExp_mul_tExp_neg htV0, one_tMul]
    have hnegU : -U = constT (-u) := by
      ext k w; simp only [U, constT, Pi.neg_apply]; split_ifs <;> simp
    rw [hnegU, tExp_constT, tExp_constT]
    have hconst_mul : ∀ (a b : Series α), tMul (constT a) (constT b) = constT (wordMul a b) := by
      intro a b; ext k w
      cases k with
      | zero => simp [tMul, constT]
      | succ k =>
        simp only [tMul, constT, Finset.sum_apply, Nat.succ_ne_zero, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : i = 0
        · subst hi; simp [wordMul_zero]
        · simp [hi, zero_wordMul]
    rw [hconst_mul, hconst_mul]
  -- Z 0 = u
  have hZ_zero : Z 0 = u := by
    have hB_zero : B 0 = expS u - oneS := by
      ext w; simp [B, U, tV, tMul, tExp_constT, tExp_linT hv.1, tOne, constT,
        wordPow_zero, wordMul_oneS]
    have hpow0 : ∀ n, tPow B n 0 = wordPow (B 0) n := by
      intro n; induction n with
      | zero => ext w; simp [tPow, tOne, wordPow_zero]
      | succ n ih => ext w; simp [tPow, tMul, wordPow, ih]
    ext w
    have := congrFun (logS_expS_sub_one hu.1) w
    rw [← this]
    simp only [Z, tLog, tEvalFPS, logS, evalFPS, hpow0, hB_zero]
  -- Support bound: Z k w = 0 whenever w.length < k
  have hB_supp : ∀ k w, w.length < k → B k w = 0 := by
    intro k w hkw
    simp only [B, U, tV, Pi.sub_apply, tMul, tExp_constT, tExp_linT hv.1, tOne, constT,
      Finset.sum_apply]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, Nat.sub_zero, wordMul_smul, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, sub_zero]
      rw [mul_eq_zero]; right
      simp only [wordMul]
      apply Finset.sum_eq_zero; intro r _
      have hdrop : (w.drop r).length < k := by simp; omega
      rw [wordPow_eq_zero_of_lt hv.1 hdrop, mul_zero]
    · intro i _ hi; simp [hi, zero_wordMul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  have hpowB_supp : ∀ n k w, w.length < k → tPow B n k w = 0 := by
    intro n; induction n with
    | zero =>
      intro k w hkw
      have hk0 : k ≠ 0 := by omega
      simp [tPow, tOne, hk0]
    | succ n ih =>
      intro k w hkw
      simp only [tPow, tMul, Finset.sum_apply, wordMul]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro r _
      by_cases h1 : (w.take r).length < i
      · rw [hB_supp i _ h1, zero_mul]
      · have h2 : (w.drop r).length < k - i := by simp at h1 ⊢; omega
        rw [ih (k - i) _ h2, mul_zero]
  have hZ_supp : ∀ k w, w.length < k → Z k w = 0 := by
    intro k w hkw
    simp only [Z, tLog, tEvalFPS]
    apply Finset.sum_eq_zero; intro n _
    rw [hpowB_supp n k w hkw, mul_zero]
  -- Evaluation at t = 1 gives starS u v
  have hZ_sum : ∀ w, ∑ k ∈ Finset.range (w.length + 1), Z k w = starS u v w := by
    have heval_mul : ∀ (P Q : TSeries α),
        (∀ k w, w.length < k → P k w = 0) → (∀ k w, w.length < k → Q k w = 0) →
        ∀ w, ∑ k ∈ Finset.range (w.length + 1), tMul P Q k w =
          wordMul (fun z => ∑ k ∈ Finset.range (z.length + 1), P k z)
            (fun z => ∑ k ∈ Finset.range (z.length + 1), Q k z) w := by
      intro P Q hP hQ w
      simp only [tMul, Finset.sum_apply, wordMul]
      have hswap : ∀ k, ∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (w.length + 1),
          P i (w.take r) * Q (k - i) (w.drop r) =
          ∑ r ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range (k + 1),
            P i (w.take r) * Q (k - i) (w.drop r) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r hr
      simp only [Finset.mem_range] at hr
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [double_sum_eq_sigma, double_sum_eq_sigma]
      let S₁ := ((Finset.range (w.length + 1)).sigma fun k => Finset.range (k + 1)).filter
        (fun q => q.2 ≤ (w.take r).length ∧ q.1 - q.2 ≤ (w.drop r).length)
      let S₂ := ((Finset.range ((w.take r).length + 1)).sigma fun _ =>
        Finset.range ((w.drop r).length + 1))
      have hfilt : ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun k => Finset.range (k + 1)),
          P q.2 (w.take r) * Q (q.1 - q.2) (w.drop r) =
          ∑ q ∈ S₁, P q.2 (w.take r) * Q (q.1 - q.2) (w.drop r) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro q hq hnq
        simp only [Finset.mem_filter, not_and, not_le] at hnq
        by_cases h1 : q.2 ≤ (w.take r).length
        · rw [hQ _ _ (hnq hq h1), mul_zero]
        · rw [hP _ _ (Nat.lt_of_not_le h1), zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij' (fun q => ⟨q.2, q.1 - q.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k, i⟩ hq
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq ⊢
        omega
      · rintro ⟨i, j⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
        have hlen := length_take_add_drop r w
        omega
      · rintro ⟨k, i⟩ hq
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · rintro ⟨i, j⟩ _; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
      · rintro ⟨k, i⟩ _; rfl
    have heval_pow : ∀ n w, ∑ k ∈ Finset.range (w.length + 1), tPow B n k w =
        wordPow (fun z => ∑ k ∈ Finset.range (z.length + 1), B k z) n w := by
      intro n; induction n with
      | zero =>
        intro w
        rw [Finset.sum_eq_single 0]
        · simp [tPow, tOne, wordPow_zero]
        · intro k _ hk; simp [tPow, tOne, hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
      | succ n ih =>
        intro w
        rw [tPow, heval_mul B (tPow B n) hB_supp (hpowB_supp n) w, wordPow]
        have hfn : (fun z => ∑ k ∈ Finset.range (z.length + 1), tPow B n k z) =
            wordPow (fun z => ∑ k ∈ Finset.range (z.length + 1), B k z) n := by
          ext z; exact ih z
        rw [hfn]
    have hB_sum : (fun z => ∑ k ∈ Finset.range (z.length + 1), B k z) =
        wordMul (expS u) (expS v) - oneS := by
      ext z
      simp only [B, Pi.sub_apply, Finset.sum_sub_distrib]
      have htU_supp : ∀ k w, w.length < k → tExp U k w = 0 := by
        intro k w hkw; have hk0 : k ≠ 0 := by omega
        rw [tExp_constT]; simp [constT, hk0]
      have htV_supp : ∀ k w, w.length < k → tExp tV k w = 0 := by
        intro k w hkw; rw [tExp_linT hv.1]; simp [wordPow_eq_zero_of_lt hv.1 hkw]
      rw [heval_mul (tExp U) (tExp tV) htU_supp htV_supp z]
      have hU_sum : (fun w => ∑ k ∈ Finset.range (w.length + 1), tExp U k w) = expS u := by
        ext w; rw [tExp_constT, Finset.sum_eq_single 0]
        · simp [constT]
        · intro k _ hk; simp [constT, hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
      have hV_sum : (fun w => ∑ k ∈ Finset.range (w.length + 1), tExp tV k w) = expS v := by
        ext w; rw [tExp_linT hv.1]; simp [expS, evalFPS, fpsExp]
      have hone_sum : ∑ k ∈ Finset.range (z.length + 1), tOne k z = oneS z := by
        rw [Finset.sum_eq_single 0]
        · simp [tOne]
        · intro k _ hk; simp [tOne, hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
      rw [hU_sum, hV_sum, hone_sum]
    intro w
    simp only [Z, tLog, tEvalFPS, starS, logS, evalFPS]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [← Finset.mul_sum, heval_pow n w, hB_sum]
  -- Strong induction on word length d >= 1: for all k, projDeg d (Z k) in im(iotaS)
  have hZ_lie : ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, ∃ x ∈ homogFL α d, projDeg d (Z k) = iotaS α x := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd k
      cases k with
      | zero => rw [hZ_zero]; exact hu.2 d hd
      | succ k =>
        -- Read off degree-d part of tDeriv (tExp Z) * tExp (-Z) at index k!
        have hEq := congrFun (congrFun hODE k)
        have hLHS := fun w => tDeriv_tExp_mul_tExp_neg hZ0_nil k w
        -- From hODE and hLHS:
        -- (k + 1) • Z (k + 1) = constT (exp_conj) k - ∑_{m=1}^{d-1} (1/(m+1)!) tAd Z m (tDeriv Z) k
        -- Prove projDeg d of RHS and every m >= 1 term is in im(iotaS)!
        have hRHS_lie : ∃ y ∈ homogFL α d,
            projDeg d (constT (wordMul (expS u) (wordMul v (expS (-u)))) k) = iotaS α y := by
          cases k with
          | zero =>
            simp only [constT, ↓reduceIte]
            have hconj : projDeg d (wordMul (expS u) (wordMul v (expS (-u)))) =
                ∑ m ∈ Finset.range (d + 1), (1 / (m.factorial : ℚ)) • projDeg d (adS u m v) := by
              ext w
              simp only [projDeg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hw : w.length = d
              · simp only [hw, ↓reduceIte]; rw [exp_conj_eq_adS hu.1 w, hw]
              · simp [hw]
            rw [hconj]
            have hm : ∀ m ∈ Finset.range (d + 1),
                ∃ y ∈ homogFL α d, (1 / (m.factorial : ℚ)) • projDeg d (adS u m v) = iotaS α y := by
              intro m _
              obtain ⟨y, hy, hyeq⟩ := (isLieSeries_adS hu hv m).2 d hd
              exact ⟨(1 / (m.factorial : ℚ)) • y, Submodule.smul_mem _ _ hy,
                by rw [iotaS_smul, hyeq]⟩
            choose y hy hyeq using hm
            refine ⟨∑ m ∈ (Finset.range (d + 1)).attach, y m.1 m.2,
              Submodule.sum_mem _ (fun m _ => hy m.1 m.2), ?_⟩
            have hmap : ∀ (s : Finset {m // m ∈ Finset.range (d + 1)})
                (F : {m // m ∈ Finset.range (d + 1)} → FL α),
                iotaS α (∑ m ∈ s, F m) = ∑ m ∈ s, iotaS α (F m) := by
              intro s F; induction s using Finset.induction_on with
              | empty => simp [iotaS_zero]
              | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
            rw [hmap, ← Finset.sum_attach (Finset.range (d + 1))]
            apply Finset.sum_congr rfl; intro m _; exact hyeq m.1 m.2
          | succ k =>
            exact ⟨0, Submodule.zero_mem _, by ext w; simp [constT, projDeg, iotaS_zero]⟩
        -- For every m >= 1, projDeg d (tAd Z m (tDeriv Z) k) is in im(iotaS) by IH!
        have htAd_nil : ∀ m j, tAd Z m (tDeriv Z) j [] = 0 := by
          intro m; induction m with
          | zero => intro j; simp [tAd, tDeriv, hZ0_nil]
          | succ m ihm =>
            intro j
            simp only [tAd, tComm, tMul, Pi.sub_apply, Finset.sum_apply, wordMul_nil, hZ0_nil,
              ihm, mul_zero, Finset.sum_const_zero, sub_self]
        have htAd_lt : ∀ m d', 1 ≤ d' → d' < d → ∀ j,
            ∃ y ∈ homogFL α d', projDeg d' (tAd Z m (tDeriv Z) j) = iotaS α y := by
          intro m; induction m with
          | zero =>
            intro d' hd' hlt j
            obtain ⟨y, hy, hyeq⟩ := ih d' hlt hd' (j + 1)
            refine ⟨((j + 1 : ℕ) : ℚ) • y, Submodule.smul_mem _ _ hy, ?_⟩
            rw [iotaS_smul, ← hyeq]; ext w
            simp only [tAd, tDeriv, projDeg, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> simp
          | succ m ihm =>
            intro d' hd' hlt j
            have hcomm_eq : projDeg d' (tAd Z (m + 1) (tDeriv Z) j) =
                ∑ i ∈ Finset.range (j + 1),
                  projDeg d' (commS (Z i) (tAd Z m (tDeriv Z) (j - i))) := by
              ext w
              simp only [tAd, tComm, tMul, projDeg, commS, Pi.sub_apply, Finset.sum_apply]
              split_ifs
              · rw [Finset.sum_sub_distrib]
                apply congrArg₂ (· - ·) rfl
                refine Finset.sum_nbij' (fun i => j - i) (fun i => j - i) ?_ ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
                · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
                · intro i hi; simp only [Finset.mem_range] at hi; omega
                · intro i hi; simp only [Finset.mem_range] at hi; omega
                · intro i hi; simp only [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega)]
              · simp
            rw [hcomm_eq]
            have hterm : ∀ i ∈ Finset.range (j + 1),
                ∃ y ∈ homogFL α d',
                  projDeg d' (commS (Z i) (tAd Z m (tDeriv Z) (j - i))) = iotaS α y := by
              intro i _
              exact commS_projDeg_mem_homog (hZ0_nil i) (htAd_nil m (j - i))
                (fun r hr hrl => ih r (by omega) hr i)
                (fun r hr hrl => ihm r hr (by omega) (j - i))
            choose y hy hyeq using hterm
            refine ⟨∑ i ∈ (Finset.range (j + 1)).attach, y i.1 i.2,
              Submodule.sum_mem _ (fun i _ => hy i.1 i.2), ?_⟩
            have hmap : ∀ (s : Finset {i // i ∈ Finset.range (j + 1)})
                (F : {i // i ∈ Finset.range (j + 1)} → FL α),
                iotaS α (∑ i ∈ s, F i) = ∑ i ∈ s, iotaS α (F i) := by
              intro s F; induction s using Finset.induction_on with
              | empty => simp [iotaS_zero]
              | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
            rw [hmap, ← Finset.sum_attach (Finset.range (j + 1))]
            apply Finset.sum_congr rfl; intro i _; exact hyeq i.1 i.2
        have htAd_d : ∀ m, 1 ≤ m →
            ∃ y ∈ homogFL α d, projDeg d (tAd Z m (tDeriv Z) k) = iotaS α y := by
          intro m hm
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have hcomm_eq : projDeg d (tAd Z (m' + 1) (tDeriv Z) k) =
              ∑ i ∈ Finset.range (k + 1),
                projDeg d (commS (Z i) (tAd Z m' (tDeriv Z) (k - i))) := by
            ext w
            simp only [tAd, tComm, tMul, projDeg, commS, Pi.sub_apply, Finset.sum_apply]
            split_ifs
            · rw [Finset.sum_sub_distrib]
              apply congrArg₂ (· - ·) rfl
              refine Finset.sum_nbij' (fun i => k - i) (fun i => k - i) ?_ ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
              · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
              · intro i hi; simp only [Finset.mem_range] at hi; omega
              · intro i hi; simp only [Finset.mem_range] at hi; omega
              · intro i hi; simp only [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega)]
            · simp
          rw [hcomm_eq]
          have hterm : ∀ i ∈ Finset.range (k + 1),
              ∃ y ∈ homogFL α d,
                projDeg d (commS (Z i) (tAd Z m' (tDeriv Z) (k - i))) = iotaS α y := by
            intro i _
            exact commS_projDeg_mem_homog (hZ0_nil i) (htAd_nil m' (k - i))
              (fun r hr hrl => ih r hrl hr i)
              (fun r hr hrl => htAd_lt m' r hr hrl (k - i))
          choose y hy hyeq using hterm
          refine ⟨∑ i ∈ (Finset.range (k + 1)).attach, y i.1 i.2,
            Submodule.sum_mem _ (fun i _ => hy i.1 i.2), ?_⟩
          have hmap : ∀ (s : Finset {i // i ∈ Finset.range (k + 1)})
              (F : {i // i ∈ Finset.range (k + 1)} → FL α),
              iotaS α (∑ i ∈ s, F i) = ∑ i ∈ s, iotaS α (F i) := by
            intro s F; induction s using Finset.induction_on with
            | empty => simp [iotaS_zero]
            | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
          rw [hmap, ← Finset.sum_attach (Finset.range (k + 1))]
          apply Finset.sum_congr rfl; intro i _; exact hyeq i.1 i.2
        -- Now solve for projDeg d (Z (k + 1))!
        have hsolve : ((k + 1 : ℕ) : ℚ) • projDeg d (Z (k + 1)) =
            projDeg d (constT (wordMul (expS u) (wordMul v (expS (-u)))) k) -
            ∑ m ∈ Finset.Icc 1 d, (1 / ((m + 1).factorial : ℚ)) •
              projDeg d (tAd Z m (tDeriv Z) k) := by
          ext w
          simp only [projDeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          by_cases hw : w.length = d
          · simp only [hw, ↓reduceIte]
            have h1 := hEq w
            rw [hLHS w, hw, Finset.sum_range_succ'] at h1
            have ht0 : tAd Z 0 (tDeriv Z) k w = ((k + 1 : ℕ) : ℚ) * Z (k + 1) w := by
              simp [tAd, tDeriv]
            rw [ht0] at h1
            simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul] at h1
            have hIcc : ∑ x ∈ Finset.range d,
                (1 / ((x + 1 + 1).factorial : ℚ)) * tAd Z (x + 1) (tDeriv Z) k w =
                ∑ m ∈ Finset.Icc 1 d,
                  (1 / ((m + 1).factorial : ℚ)) * tAd Z m (tDeriv Z) k w := by
              refine Finset.sum_nbij' (fun x => x + 1) (fun m => m - 1) ?_ ?_ ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
              · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
              · intro x _; simp
              · intro m hm; simp only [Finset.mem_Icc] at hm; omega
              · intro x _; rfl
            rw [hIcc] at h1
            linarith
          · simp [hw]
        obtain ⟨yR, hyR, hyeqR⟩ := hRHS_lie
        have hsum_lie : ∃ yS ∈ homogFL α d,
            ∑ m ∈ Finset.Icc 1 d, (1 / ((m + 1).factorial : ℚ)) •
              projDeg d (tAd Z m (tDeriv Z) k) = iotaS α yS := by
          have hm : ∀ m ∈ Finset.Icc 1 d,
              ∃ y ∈ homogFL α d,
                (1 / ((m + 1).factorial : ℚ)) • projDeg d (tAd Z m (tDeriv Z) k) = iotaS α y := by
            intro m hm
            obtain ⟨y, hy, hyeq⟩ := htAd_d m (Finset.mem_Icc.mp hm).1
            exact ⟨(1 / ((m + 1).factorial : ℚ)) • y, Submodule.smul_mem _ _ hy,
              by rw [iotaS_smul, hyeq]⟩
          choose y hy hyeq using hm
          refine ⟨∑ m ∈ (Finset.Icc 1 d).attach, y m.1 m.2,
            Submodule.sum_mem _ (fun m _ => hy m.1 m.2), ?_⟩
          have hmap : ∀ (s : Finset {m // m ∈ Finset.Icc 1 d})
              (F : {m // m ∈ Finset.Icc 1 d} → FL α),
              iotaS α (∑ m ∈ s, F m) = ∑ m ∈ s, iotaS α (F m) := by
            intro s F; induction s using Finset.induction_on with
            | empty => simp [iotaS_zero]
            | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
          rw [hmap, ← Finset.sum_attach (Finset.Icc 1 d)]
          apply Finset.sum_congr rfl; intro m _; exact hyeq m.1 m.2
        obtain ⟨yS, hyS, hyeqS⟩ := hsum_lie
        have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        refine ⟨((k + 1 : ℕ) : ℚ)⁻¹ • (yR - yS),
          Submodule.smul_mem _ _ (Submodule.sub_mem _ hyR hyS), ?_⟩
        have hsub : iotaS α (yR - yS) = iotaS α yR - iotaS α yS := iotaS_sub yR yS
        rw [iotaS_smul, hsub, ← hyeqR, ← hyeqS, ← hsolve, smul_smul, inv_mul_cancel₀ hk_ne,
          one_smul]
  -- Sum over k ∈ range (d + 1)!
  intro d hd
  have hsum_d : projDeg d (starS u v) = ∑ k ∈ Finset.range (d + 1), projDeg d (Z k) := by
    ext w
    simp only [projDeg, Finset.sum_apply]
    by_cases hw : w.length = d
    · simp only [hw, ↓reduceIte]; rw [← hZ_sum w, hw]
    · simp [hw]
  rw [hsum_d]
  choose x hx hxeq using hZ_lie d hd
  refine ⟨∑ k ∈ Finset.range (d + 1), x k, Submodule.sum_mem _ (fun k _ => hx k), ?_⟩
  have hmap : ∀ (s : Finset ℕ) (F : ℕ → FL α),
      iotaS α (∑ k ∈ s, F k) = ∑ k ∈ s, iotaS α (F k) := by
    intro s F; induction s using Finset.induction_on with
    | empty => simp [iotaS_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
  rw [hmap]
  apply Finset.sum_congr rfl; intro k _; exact hxeq k

/-! #### Part 2C: Substitution homomorphism & `bch` Group Law on any nilpotent Lie algebra -/

def evalWordSeries {α : Type*} (f₀ f₁ : Series α) : List Bool → Series α
  | [] => oneS
  | b :: bs => wordMul (if b then f₁ else f₀) (evalWordSeries f₀ f₁ bs)

lemma evalWordSeries_append {α : Type*} (f₀ f₁ : Series α) (u v : List Bool) :
    evalWordSeries f₀ f₁ (u ++ v) = wordMul (evalWordSeries f₀ f₁ u) (evalWordSeries f₀ f₁ v) := by
  induction u with
  | nil => simp [evalWordSeries, oneS_wordMul]
  | cons b bs ih => simp [evalWordSeries, ih, wordMul_assoc]

lemma evalWordSeries_eq_zero_of_lt {α : Type*} {f₀ f₁ : Series α}
    (h0 : f₀ [] = 0) (h1 : f₁ [] = 0) :
    ∀ {u : List Bool} {w : List α}, w.length < u.length → evalWordSeries f₀ f₁ u w = 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, w, h => by
    simp only [evalWordSeries, wordMul]
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; cases b <;> simp [h0, h1]
    · have hdrop : (w.drop i).length < bs.length := by simp at h ⊢; omega
      rw [evalWordSeries_eq_zero_of_lt h0 h1 hdrop, mul_zero]

def wordsLe (m : ℕ) : Finset (List Bool) :=
  (Finset.range (m + 1)).biUnion wordsOfLen

lemma mem_wordsLe {m : ℕ} {u : List Bool} : u ∈ wordsLe m ↔ u.length ≤ m := by
  simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨u.length, by omega, rfl⟩

def substS {α : Type*} (f₀ f₁ : Series α) (g : Series Bool) (w : List α) : ℚ :=
  ∑ u ∈ wordsLe w.length, g u * evalWordSeries f₀ f₁ u w

lemma substS_add {α : Type*} (f₀ f₁ : Series α) (g₁ g₂ : Series Bool) :
    substS f₀ f₁ (g₁ + g₂) = substS f₀ f₁ g₁ + substS f₀ f₁ g₂ := by
  ext w; simp [substS, add_mul, Finset.sum_add_distrib]

lemma substS_sub {α : Type*} (f₀ f₁ : Series α) (g₁ g₂ : Series Bool) :
    substS f₀ f₁ (g₁ - g₂) = substS f₀ f₁ g₁ - substS f₀ f₁ g₂ := by
  ext w; simp [substS, sub_mul, Finset.sum_sub_distrib]

lemma substS_smul {α : Type*} (f₀ f₁ : Series α) (c : ℚ) (g : Series Bool) :
    substS f₀ f₁ (c • g) = c • substS f₀ f₁ g := by
  ext w; simp [substS, Finset.mul_sum, mul_assoc]

lemma substS_oneS {α : Type*} (f₀ f₁ : Series α) : substS f₀ f₁ oneS = oneS := by
  ext w; simp only [substS, oneS]
  rw [Finset.sum_eq_single []]
  · simp [evalWordSeries, oneS]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (mem_wordsLe.mpr (Nat.zero_le _)) h

lemma substS_singleS_false {α : Type*} {f₀ f₁ : Series α} (h0 : f₀ [] = 0) :
    substS f₀ f₁ (singleS false) = f₀ := by
  ext w; simp only [substS, singleS]
  cases w with
  | nil => simp [h0, wordsLe, wordsOfLen]
  | cons a as =>
    rw [Finset.sum_eq_single [false]]
    · simp [evalWordSeries, wordMul_oneS]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (mem_wordsLe.mpr (by simp)) h

lemma substS_singleS_true {α : Type*} {f₀ f₁ : Series α} (h1 : f₁ [] = 0) :
    substS f₀ f₁ (singleS true) = f₁ := by
  ext w; simp only [substS, singleS]
  cases w with
  | nil => simp [h1, wordsLe, wordsOfLen]
  | cons a as =>
    rw [Finset.sum_eq_single [true]]
    · simp [evalWordSeries, wordMul_oneS]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (mem_wordsLe.mpr (by simp)) h

lemma substS_wordMul {α : Type*} {f₀ f₁ : Series α} (h0 : f₀ [] = 0) (h1 : f₁ [] = 0)
    (g₁ g₂ : Series Bool) :
    substS f₀ f₁ (wordMul g₁ g₂) = wordMul (substS f₀ f₁ g₁) (substS f₀ f₁ g₂) := by
  ext w
  simp only [substS, wordMul]
  -- Expand LHS: ∑_{u ∈ wordsLe |w|} (∑_{i ≤ |u|} g₁ (u.take i) g₂ (u.drop i)) * eval u w
  -- = ∑_{u₁ ∈ wordsLe |w|} ∑_{u₂ ∈ wordsLe |w|} g₁ u₁ * g₂ u₂ * eval (u₁ ++ u₂) w
  have hL : ∑ u ∈ wordsLe w.length,
      (∑ i ∈ Finset.range (u.length + 1), g₁ (u.take i) * g₂ (u.drop i)) *
        evalWordSeries f₀ f₁ u w =
      ∑ u₁ ∈ wordsLe w.length, ∑ u₂ ∈ wordsLe w.length,
        g₁ u₁ * g₂ u₂ * evalWordSeries f₀ f₁ (u₁ ++ u₂) w := by
    simp_rw [Finset.sum_mul]
    rw [double_sum_eq_sigma, double_sum_eq_sigma]
    let S₂ := ((wordsLe w.length).sigma fun _ => wordsLe w.length).filter
      (fun p => p.1.length + p.2.length ≤ w.length)
    have hfilt : ∑ p ∈ (wordsLe w.length).sigma (fun _ => wordsLe w.length),
        g₁ p.1 * g₂ p.2 * evalWordSeries f₀ f₁ (p.1 ++ p.2) w =
        ∑ p ∈ S₂, g₁ p.1 * g₂ p.2 * evalWordSeries f₀ f₁ (p.1 ++ p.2) w := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp; simp only [Finset.mem_filter, not_and, not_le] at hp
      have hgt : w.length < (p.1 ++ p.2).length := by simp; exact hp ‹_›
      rw [evalWordSeries_eq_zero_of_lt h0 h1 hgt, mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun q => ⟨q.1.take q.2, q.1.drop q.2⟩)
      (fun p => ⟨p.1 ++ p.2, p.1.length⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, i⟩ hq
      simp only [S₂, Finset.mem_filter, Finset.mem_sigma, mem_wordsLe, Finset.mem_range] at hq ⊢
      have := length_take_add_drop i u
      exact ⟨⟨by simp; omega, by simp; omega⟩, by omega⟩
    · rintro ⟨u₁, u₂⟩ hp
      simp only [S₂, Finset.mem_filter, Finset.mem_sigma, mem_wordsLe, Finset.mem_range] at hp ⊢
      exact ⟨by simp; exact hp.2, by simp⟩
    · rintro ⟨u, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      dsimp only; simp only [Sigma.mk.inj_iff, heq_eq_eq, List.take_append_drop, true_and]
      simp; omega
    · rintro ⟨u₁, u₂⟩ _
      dsimp only; rw [List.take_left' rfl, List.drop_left' rfl]
    · rintro ⟨u, i⟩ _; rw [List.take_append_drop]
  rw [hL]
  have hR : ∑ r ∈ Finset.range (w.length + 1),
      (∑ u₁ ∈ wordsLe (w.take r).length, g₁ u₁ * evalWordSeries f₀ f₁ u₁ (w.take r)) *
      (∑ u₂ ∈ wordsLe (w.drop r).length, g₂ u₂ * evalWordSeries f₀ f₁ u₂ (w.drop r)) =
      ∑ u₁ ∈ wordsLe w.length, ∑ u₂ ∈ wordsLe w.length,
        g₁ u₁ * g₂ u₂ * ∑ r ∈ Finset.range (w.length + 1),
          evalWordSeries f₀ f₁ u₁ (w.take r) * evalWordSeries f₀ f₁ u₂ (w.drop r) := by
    have hstep : ∀ r ∈ Finset.range (w.length + 1),
        (∑ u₁ ∈ wordsLe (w.take r).length, g₁ u₁ * evalWordSeries f₀ f₁ u₁ (w.take r)) *
        (∑ u₂ ∈ wordsLe (w.drop r).length, g₂ u₂ * evalWordSeries f₀ f₁ u₂ (w.drop r)) =
        (∑ u₁ ∈ wordsLe w.length, g₁ u₁ * evalWordSeries f₀ f₁ u₁ (w.take r)) *
        (∑ u₂ ∈ wordsLe w.length, g₂ u₂ * evalWordSeries f₀ f₁ u₂ (w.drop r)) := by
      intro r hr; simp only [Finset.mem_range] at hr
      congr 1
      · apply Finset.sum_subset
          (fun u hu => mem_wordsLe.mpr (le_trans (mem_wordsLe.mp hu) (by simp)))
        intro u _ hu; rw [mem_wordsLe] at hu
        rw [evalWordSeries_eq_zero_of_lt h0 h1 (Nat.lt_of_not_le hu), mul_zero]
      · apply Finset.sum_subset
          (fun u hu => mem_wordsLe.mpr (le_trans (mem_wordsLe.mp hu) (by simp)))
        intro u _ hu; rw [mem_wordsLe] at hu
        rw [evalWordSeries_eq_zero_of_lt h0 h1 (Nat.lt_of_not_le hu), mul_zero]
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u₂ _
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hR]
  apply Finset.sum_congr rfl; intro u₁ _
  apply Finset.sum_congr rfl; intro u₂ _
  rw [evalWordSeries_append]; rfl

lemma substS_wordPow {α : Type*} {f₀ f₁ : Series α} (h0 : f₀ [] = 0) (h1 : f₁ [] = 0)
    (g : Series Bool) (n : ℕ) :
    substS f₀ f₁ (wordPow g n) = wordPow (substS f₀ f₁ g) n := by
  induction n with
  | zero => exact substS_oneS f₀ f₁
  | succ n ih => rw [wordPow, wordPow, substS_wordMul h0 h1, ih]

lemma substS_evalFPS {α : Type*} {f₀ f₁ : Series α} (h0 : f₀ [] = 0) (h1 : f₁ [] = 0)
    (F : FPS) {g : Series Bool} (hg : g [] = 0) :
    substS f₀ f₁ (evalFPS F g) = evalFPS F (substS f₀ f₁ g) := by
  ext w
  simp only [substS, evalFPS]
  have h1' : ∀ u ∈ wordsLe w.length,
      (∑ n ∈ Finset.range (u.length + 1), F n * wordPow g n u) * evalWordSeries f₀ f₁ u w =
      (∑ n ∈ Finset.range (w.length + 1), F n * wordPow g n u) * evalWordSeries f₀ f₁ u w := by
    intro u hu; rw [mem_wordsLe] at hu; congr 1
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn; simp at hn; rw [wordPow_eq_zero_of_lt hg (by omega), mul_zero]
  rw [Finset.sum_congr rfl h1']
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  rw [← substS_wordPow h0 h1 g n]
  simp only [substS, Finset.mul_sum, mul_assoc]

lemma substS_logExpProd {α : Type*} {f₀ f₁ : Series α} (h0 : f₀ [] = 0) (h1 : f₁ [] = 0) :
    substS f₀ f₁ logExpProd = starS f₀ f₁ := by
  rw [← starS_singleS_eq_logExpProd, starS, starS, logS, logS]
  have hsub0 :
      (wordMul (expS (singleS false)) (expS (singleS true)) - oneS : Series Bool) [] = 0 := by
    simp [wordMul_nil, expS_nil, oneS]
  rw [substS_evalFPS h0 h1 fpsLog hsub0, substS_sub, substS_oneS, substS_wordMul h0 h1,
    expS, expS, expS, expS,
    substS_evalFPS h0 h1 fpsExp (by simp [singleS]),
    substS_evalFPS h0 h1 fpsExp (by simp [singleS]),
    substS_singleS_false h0, substS_singleS_true h1]

lemma substS_iotaS {α : Type*} [DecidableEq α] (P Q : FL α) :
    ∀ x : FL Bool,
      substS (iotaS α P) (iotaS α Q) (iotaS Bool x) =
        iotaS α (FreeLieAlgebra.lift ℚ (fun b => if b then Q else P) x) := by
  have hP0 : iotaS α P [] = 0 := by
    have hm : P ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1 := by rw [iSup_homogFL_eq_top]; trivial
    refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
      (motive := fun z => iotaS α z [] = 0) hm ?_ ?_ ?_
    · rintro ⟨k, hk⟩ z hz; exact iotaS_homog_support hz (by simp; omega)
    · simp [iotaS_zero]
    · intro a b ha hb; simp [iotaS_add, ha, hb]
  have hQ0 : iotaS α Q [] = 0 := by
    have hm : Q ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1 := by rw [iSup_homogFL_eq_top]; trivial
    refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
      (motive := fun z => iotaS α z [] = 0) hm ?_ ?_ ?_
    · rintro ⟨k, hk⟩ z hz; exact iotaS_homog_support hz (by simp; omega)
    · simp [iotaS_zero]
    · intro a b ha hb; simp [iotaS_add, ha, hb]
  let φ₁ : FL Bool →ₗ⁅ℚ⁆ LieSeries α :=
    { toFun := fun x => ⟨substS (iotaS α P) (iotaS α Q) (iotaS Bool x)⟩
      map_add' := fun x y => by apply congrArg LieSeries.mk; rw [iotaS_add, substS_add]
      map_smul' := fun c x => by apply congrArg LieSeries.mk; rw [iotaS_smul, substS_smul]; rfl
      map_lie' := by
        intro x y
        apply congrArg LieSeries.mk
        rw [iotaS_bracket]
        change substS _ _ (wordMul _ _ - wordMul _ _) = commS _ _
        rw [substS_sub, substS_wordMul hP0 hQ0, substS_wordMul hP0 hQ0]; rfl }
  let φ₂ : FL Bool →ₗ⁅ℚ⁆ LieSeries α :=
    (iotaSHom α).comp (FreeLieAlgebra.lift ℚ fun b => if b then Q else P)
  have heq : φ₁ = φ₂ := by
    apply FreeLieAlgebra.hom_ext; intro b
    cases b
    · apply congrArg LieSeries.mk
      change substS (iotaS α P) (iotaS α Q) (iotaS Bool (FreeLieAlgebra.of ℚ false)) = _
      rw [iotaS_of, substS_singleS_false hP0]
      change (iotaSHom α P).val =
        (iotaSHom α (FreeLieAlgebra.lift ℚ (fun b => if b then Q else P)
          (FreeLieAlgebra.of ℚ false))).val
      rw [FreeLieAlgebra.lift_of_apply]; rfl
    · apply congrArg LieSeries.mk
      change substS (iotaS α P) (iotaS α Q) (iotaS Bool (FreeLieAlgebra.of ℚ true)) = _
      rw [iotaS_of, substS_singleS_true hQ0]
      change (iotaSHom α Q).val =
        (iotaSHom α (FreeLieAlgebra.lift ℚ (fun b => if b then Q else P)
          (FreeLieAlgebra.of ℚ true))).val
      rw [FreeLieAlgebra.lift_of_apply]; rfl
  intro x; exact congrArg LieSeries.val (LieHom.congr_fun heq x)

/-- Key identity: in `FreeLieAlgebra ℚ α`, `iotaS α (bch s P Q)` agrees with
`starS (iotaS α P) (iotaS α Q)` on every word of length `≤ s`! -/
lemma iotaS_bch_eq_starS_le {α : Type*} [DecidableEq α] (s : ℕ) (P Q : FL α)
    {w : List α} (hw : w.length ≤ s) :
    iotaS α (bch s P Q) w = starS (iotaS α P) (iotaS α Q) w := by
  have hP0 : iotaS α P [] = 0 := by
    have hm : P ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1 := by rw [iSup_homogFL_eq_top]; trivial
    refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
      (motive := fun z => iotaS α z [] = 0) hm ?_ ?_ ?_
    · rintro ⟨k, hk⟩ z hz; exact iotaS_homog_support hz (by simp; omega)
    · simp [iotaS_zero]
    · intro a b ha hb; simp [iotaS_add, ha, hb]
  have hQ0 : iotaS α Q [] = 0 := by
    have hm : Q ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1 := by rw [iSup_homogFL_eq_top]; trivial
    refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
      (motive := fun z => iotaS α z [] = 0) hm ?_ ?_ ?_
    · rintro ⟨k, hk⟩ z hz; exact iotaS_homog_support hz (by simp; omega)
    · simp [iotaS_zero]
    · intro a b ha hb; simp [iotaS_add, ha, hb]
  have hLie : IsLieSeries logExpProd := by
    rw [← starS_singleS_eq_logExpProd]
    exact isLieSeries_starS (isLieSeries_singleS false) (isLieSeries_singleS true)
  -- For each k in 1..s, projDeg k logExpProd = iotaS Bool H_k where H_k = (1/k) • BFL k logExpProd!
  have hHk : ∀ k, 1 ≤ k → projDeg k logExpProd =
      iotaS Bool (((k : ℚ)⁻¹) • BFL k logExpProd) := by
    intro k hk
    obtain ⟨H, hH, hHeq⟩ := hLie.2 k hk
    have hB : BFL k logExpProd = BFL k (projDeg k logExpProd) := by
      simp only [BFL]; apply Finset.sum_congr rfl; intro u hu
      rw [mem_wordsOfLen] at hu; simp [projDeg, hu]
    have hsw : BFL k (iotaS Bool H) = (k : ℚ) • H := specht_wever hk hH
    have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hH_eq : ((k : ℚ)⁻¹) • BFL k logExpProd = H := by
      rw [hB, hHeq, hsw, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    rw [hH_eq, hHeq]
  -- Check bch s P Q = FreeLieAlgebra.lift ℚ (Bool.rec P Q) (∑ k ∈ Icc 1 s, (1/k) • BFL k ...)
  have heval_lift : ∀ u : List Bool,
      FreeLieAlgebra.lift ℚ (fun b => if b then Q else P) (brFL u) = evalWord P Q u := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [brFL, evalWord]
    | append_singleton v c ih =>
      by_cases hv : v = []
      · subst hv; simp [brFL, evalWord]
      · rw [brFL_append_singleton v hv c, LieHom.map_lie, ih, FreeLieAlgebra.lift_of_apply]
        cases v with
        | nil => exact absurd rfl hv
        | cons a as => simp [evalWord, List.foldl_append]
  have hbch_eq : bch s P Q = FreeLieAlgebra.lift ℚ (fun b => if b then Q else P)
      (∑ k ∈ Finset.Icc 1 s, ((k : ℚ)⁻¹) • BFL k logExpProd) := by
    rw [map_sum]
    simp only [bch, wordsUpTo_eq, wordsUpToAlpha]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro k _
      simp only [BFL, map_smul, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro u hu
      rw [mem_wordsOfLen] at hu
      rw [heval_lift u, smul_smul, div_eq_mul_inv, mul_comm, hu]
    · intro i _ j _ hij; show Disjoint (wordsOfLen i) (wordsOfLen j)
      rw [Finset.disjoint_left]; intro u hui huj
      exact hij ((mem_wordsOfLen.mp hui).symm.trans (mem_wordsOfLen.mp huj))
  rw [hbch_eq, ← substS_iotaS, ← substS_logExpProd hP0 hQ0]
  have hmap : ∀ (t : Finset ℕ) (F : ℕ → FL Bool),
      iotaS Bool (∑ k ∈ t, F k) = ∑ k ∈ t, iotaS Bool (F k) := by
    intro t F; induction t using Finset.induction_on with
    | empty => simp [iotaS_zero]
    | insert a t ha ih => simp [Finset.sum_insert ha, iotaS_add, ih]
  rw [hmap]
  -- On every word u of length ≤ w.length ≤ s, (∑_{k=1}^s projDeg k logExpProd) u = logExpProd u!
  simp only [substS]
  apply Finset.sum_congr rfl; intro u hu
  rw [mem_wordsLe] at hu
  congr 1
  simp only [Finset.sum_apply]
  by_cases hu0 : u.length = 0
  · have hnil : u = [] := List.length_eq_zero_iff.mp hu0
    subst hnil
    rw [hLie.1]
    apply Finset.sum_eq_zero; intro k hk
    rw [← hHk k (Finset.mem_Icc.mp hk).1]
    simp only [projDeg, List.length_nil]
    have : 0 ≠ k := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [this]
  · rw [Finset.sum_eq_single u.length]
    · rw [← hHk u.length (by omega)]; simp [projDeg]
    · intro k hk hne
      rw [← hHk k (Finset.mem_Icc.mp hk).1]; simp [projDeg, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_trans hu hw⟩) h

/-- Map `D_L s φ` recovering `φ M` from `iotaS α M` in any step-`s` nilpotent Lie algebra `L`. -/
noncomputable def dynkinEval {α L : Type*} [Fintype α] [DecidableEq α] [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (φ : FL α →ₗ⁅ℚ⁆ L) (f : Series α) : L :=
  ∑ w ∈ wordsUpToAlpha s, (f w / (w.length : ℚ)) • φ (brFL w)

lemma dynkinEval_iotaS {α L : Type*} [Fintype α] [DecidableEq α] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (φ : FL α →ₗ⁅ℚ⁆ L) (M : FL α) :
    dynkinEval s φ (iotaS α M) = φ M := by
  have hm : M ∈ ⨆ k : {k : ℕ // 1 ≤ k}, homogFL α k.1 := by rw [iSup_homogFL_eq_top]; trivial
  refine Submodule.iSup_induction (p := fun k : {k : ℕ // 1 ≤ k} => homogFL α k.1)
    (motive := fun z => dynkinEval s φ (iotaS α z) = φ z) hm ?_ ?_ ?_
  · rintro ⟨k, hk⟩ z hz
    by_cases hks : k ≤ s
    · simp only [dynkinEval, wordsUpToAlpha]
      rw [Finset.sum_biUnion]
      · rw [Finset.sum_eq_single k]
        · have hB := specht_wever hk hz
          have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hsum : ∑ w ∈ wordsOfLen k, (iotaS α z w / (w.length : ℚ)) • φ (brFL w) =
              ((k : ℚ)⁻¹) • φ (BFL k (iotaS α z)) := by
            simp only [BFL, map_sum, map_smul, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro w hw
            rw [mem_wordsOfLen.mp hw, smul_smul, div_eq_mul_inv, mul_comm]
          rw [hsum, hB, map_smul, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
        · intro j _ hj
          apply Finset.sum_eq_zero; intro w hw
          rw [iotaS_homog_support hz (by rw [mem_wordsOfLen.mp hw]; exact hj), zero_div, zero_smul]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hk, hks⟩) h
      · intro i _ j _ hij; show Disjoint (wordsOfLen i) (wordsOfLen j)
        rw [Finset.disjoint_left]; intro u hui huj
        exact hij ((mem_wordsOfLen.mp hui).symm.trans (mem_wordsOfLen.mp huj))
    · have hLHS : dynkinEval s φ (iotaS α z) = 0 := by
        simp only [dynkinEval]
        apply Finset.sum_eq_zero; intro w hw
        have hws := (mem_wordsUpToAlpha.mp hw).2
        rw [iotaS_homog_support hz (by dsimp; omega), zero_div, zero_smul]
      have hRHS : φ z = 0 := by
        have hbr_map : ∀ v : List α, 1 ≤ v.length →
            φ (brFL v) ∈ LieModule.lowerCentralSeries ℚ L L (v.length - 1) := by
          intro v
          induction v using List.reverseRecOn with
          | nil => intro h; simp at h
          | append_singleton u c ih =>
            intro _
            by_cases hu : u = []
            · subst hu; simp [LieModule.lowerCentralSeries_zero]
            · have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu
              rw [brFL_append_singleton u hu c, LieHom.map_lie]
              have hlen : (u ++ [c]).length - 1 = (u.length - 1) + 1 := by simp; omega
              rw [hlen, LieModule.lowerCentralSeries_succ, ← lie_skew, neg_mem_iff]
              exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hu1)
        have hmem1 : φ z ∈ LieModule.lowerCentralSeries ℚ L L (k - 1) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨v, rfl, rfl⟩; exact hbr_map v hk
          · simp
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
        have hmem2 : φ z ∈ LieModule.lowerCentralSeries ℚ L L s :=
          LieModule.antitone_lowerCentralSeries ℚ L L (by omega : s ≤ k - 1) hmem1
        rw [hs] at hmem2
        exact hmem2
      rw [hLHS, hRHS]
  · simp [dynkinEval, iotaS_zero]
  · intro x y hx hy
    have hadd : dynkinEval s φ (iotaS α (x + y)) =
        dynkinEval s φ (iotaS α x) + dynkinEval s φ (iotaS α y) := by
      simp only [dynkinEval, iotaS_add, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
    rw [hadd, hx, hy, map_add]

lemma dynkinEval_congr_le {α L : Type*} [Fintype α] [DecidableEq α] [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (φ : FL α →ₗ⁅ℚ⁆ L) {f g : Series α} (h : ∀ w, w.length ≤ s → f w = g w) :
    dynkinEval s φ f = dynkinEval s φ g := by
  simp only [dynkinEval]
  apply Finset.sum_congr rfl; intro w hw
  rw [h w (mem_wordsUpToAlpha.mp hw).2]

lemma lieHom_map_bch {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁] [LieRing L₂] [LieAlgebra ℚ L₂]
    (φ : L₁ →ₗ⁅ℚ⁆ L₂) (s : ℕ) (x y : L₁) :
    φ (bch s x y) = bch s (φ x) (φ y) := by
  have heval : ∀ u : List Bool, φ (evalWord x y u) = evalWord (φ x) (φ y) u := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [evalWord]
    | append_singleton v c ih =>
      by_cases hv : v = []
      · subst hv; cases c <;> simp [evalWord]
      · cases v with
        | nil => exact absurd rfl hv
        | cons a as =>
          simp only [List.cons_append, evalWord, List.foldl_append, List.foldl_cons,
            List.foldl_nil] at ih ⊢
          rw [LieHom.map_lie, ih]
          cases c <;> rfl
  simp only [bch, map_sum, map_smul]
  apply Finset.sum_congr rfl; intro w _; rw [heval]

/-- Associativity of `bch s` on any step-`s` nilpotent `ℚ`-Lie algebra. -/
theorem bch_assoc {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x y z : L) :
    bch s (bch s x y) z = bch s x (bch s y z) := by
  let φ : FL (Fin 3) →ₗ⁅ℚ⁆ L :=
    FreeLieAlgebra.lift ℚ fun i => match i with | 0 => x | 1 => y | 2 => z
  let X : FL (Fin 3) := FreeLieAlgebra.of ℚ 0
  let Y : FL (Fin 3) := FreeLieAlgebra.of ℚ 1
  let Z : FL (Fin 3) := FreeLieAlgebra.of ℚ 2
  have hL : bch s (bch s x y) z = φ (bch s (bch s X Y) Z) := by
    rw [lieHom_map_bch, lieHom_map_bch]; simp [φ, X, Y, Z]
  have hR : bch s x (bch s y z) = φ (bch s X (bch s Y Z)) := by
    rw [lieHom_map_bch, lieHom_map_bch]; simp [φ, X, Y, Z]
  rw [hL, hR, ← dynkinEval_iotaS hs φ, ← dynkinEval_iotaS hs φ]
  apply dynkinEval_congr_le s φ
  intro w hw
  rw [iotaS_bch_eq_starS_le s _ _ hw, iotaS_bch_eq_starS_le s _ _ hw]
  have h1 : starS (iotaS (Fin 3) (bch s X Y)) (iotaS (Fin 3) Z) w =
      starS (starS (iotaS (Fin 3) X) (iotaS (Fin 3) Y)) (iotaS (Fin 3) Z) w :=
    starS_congr_le (fun u hu => iotaS_bch_eq_starS_le s X Y hu) (fun _ _ => rfl) hw
  have h2 : starS (iotaS (Fin 3) X) (iotaS (Fin 3) (bch s Y Z)) w =
      starS (iotaS (Fin 3) X) (starS (iotaS (Fin 3) Y) (iotaS (Fin 3) Z)) w :=
    starS_congr_le (fun _ _ => rfl) (fun u hu => iotaS_bch_eq_starS_le s Y Z hu) hw
  rw [h1, h2, iotaS_of, iotaS_of, iotaS_of, starS_assoc]

theorem bch_zero_right {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x : L) :
    bch s x 0 = x := by
  let φ : FL (Fin 1) →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun _ => x
  let X : FL (Fin 1) := FreeLieAlgebra.of ℚ 0
  have h : bch s x 0 = φ (bch s X 0) := by rw [lieHom_map_bch, map_zero]; simp [φ, X]
  have hx : x = φ X := by simp [φ, X]
  rw [h, hx, ← dynkinEval_iotaS hs φ, ← dynkinEval_iotaS hs φ]
  apply dynkinEval_congr_le s φ
  intro w hw
  rw [iotaS_bch_eq_starS_le s X 0 hw, iotaS_zero, iotaS_of,
    starS_zero_right (by simp [singleS])]

theorem bch_zero_left {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x : L) :
    bch s 0 x = x := by
  let φ : FL (Fin 1) →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun _ => x
  let X : FL (Fin 1) := FreeLieAlgebra.of ℚ 0
  have h : bch s 0 x = φ (bch s 0 X) := by rw [lieHom_map_bch, map_zero]; simp [φ, X]
  have hx : x = φ X := by simp [φ, X]
  rw [h, hx, ← dynkinEval_iotaS hs φ, ← dynkinEval_iotaS hs φ]
  apply dynkinEval_congr_le s φ
  intro w hw
  rw [iotaS_bch_eq_starS_le s 0 X hw, iotaS_zero, iotaS_of,
    starS_zero_left (by simp [singleS])]

theorem bch_neg_right {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x : L) :
    bch s x (-x) = 0 := by
  let φ : FL (Fin 1) →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun _ => x
  let X : FL (Fin 1) := FreeLieAlgebra.of ℚ 0
  have h : bch s x (-x) = φ (bch s X (-X)) := by rw [lieHom_map_bch, map_neg]; simp [φ, X]
  have h0 : (0 : L) = φ 0 := (map_zero φ).symm
  rw [h, h0, ← dynkinEval_iotaS hs φ, ← dynkinEval_iotaS hs φ]
  apply dynkinEval_congr_le s φ
  intro w hw
  rw [iotaS_bch_eq_starS_le s X (-X) hw, iotaS_neg, iotaS_of, iotaS_zero,
    starS_neg_right (by simp [singleS])]

theorem bch_neg_left {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x : L) :
    bch s (-x) x = 0 := by
  let φ : FL (Fin 1) →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun _ => x
  let X : FL (Fin 1) := FreeLieAlgebra.of ℚ 0
  have h : bch s (-x) x = φ (bch s (-X) X) := by rw [lieHom_map_bch, map_neg]; simp [φ, X]
  have h0 : (0 : L) = φ 0 := (map_zero φ).symm
  rw [h, h0, ← dynkinEval_iotaS hs φ, ← dynkinEval_iotaS hs φ]
  apply dynkinEval_congr_le s φ
  intro w hw
  rw [iotaS_bch_eq_starS_le s (-X) X hw, iotaS_neg, iotaS_of, iotaS_zero,
    starS_neg_left (by simp [singleS])]

/-! ### Block 3: Real Lie Group Structure, Discrete Cocompact Lattice, and `GL(n, ℤ)` Invariance -/

lemma realTensor_lowerCentralSeries_eq_bot {g : Type} [LieRing g] [LieAlgebra ℚ g] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ g g s = ⊥) :
    LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) s = ⊥ := by
  rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hs, LieSubmodule.baseChange_bot]

lemma realTensor_lowerCentralSeries_rat_eq_bot {g : Type} [LieRing g] [LieAlgebra ℚ g] {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ g g s = ⊥) :
    LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) s = ⊥ := by
  have hsR := realTensor_lowerCentralSeries_eq_bot hs
  rw [← SetLike.coe_set_eq, LieModule.coe_lowerCentralSeries_eq_int ℚ,
    ← LieModule.coe_lowerCentralSeries_eq_int ℝ, hsR]
  rfl

lemma equivFun_tmul_one {n : ℕ} {g : Type} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (x : g) :
    (b.baseChange ℝ).equivFun ((1 : ℝ) ⊗ₜ[ℚ] x) = realEmbed b x := by
  ext i
  simp [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, realEmbed, Rat.smul_def]

lemma equivFun_symm_eq_sum {n : ℕ} {g : Type} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (x : Fin n → ℝ) :
    (b.baseChange ℝ).equivFun.symm x = ∑ i : Fin n, x i • ((1 : ℝ) ⊗ₜ[ℚ] b i) := by
  apply (b.baseChange ℝ).equivFun.injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext k
  simp [map_smul, Module.Basis.baseChange_repr_tmul, Finsupp.single_apply]

lemma equivFun_rat_smul {n : ℕ} {g : Type} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (q : ℚ) (v : ℝ ⊗[ℚ] g) :
    (b.baseChange ℝ).equivFun (q • v) = (q : ℝ) • (b.baseChange ℝ).equivFun v := by
  rw [← algebraMap_smul ℝ q v, map_smul]; rfl

lemma contDiff_pair_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Y → Y → Z} (hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : Y × Y => F q.1 q.2))
    {f g : X → Y} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => F (f x) (g x)) :=
  hF.comp (hf.prodMk hg)

lemma contDiff_realBCH {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => realBCH b s p.1 p.2) := by
  let e := (b.baseChange ℝ).equivFun
  let brR : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) := fun x y => e ⁅e.symm x, e.symm y⁆
  have hbrR_formula : ∀ x y k,
      brR x y k = ∑ i : Fin n, ∑ j : Fin n, (b.repr ⁅b i, b j⁆ k : ℝ) * (x i * y j) := by
    intro x y k
    have hx := equivFun_symm_eq_sum b x
    have hy := equivFun_symm_eq_sum b y
    have hbr : ⁅e.symm x, e.symm y⁆ =
        ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • ((1 : ℝ) ⊗ₜ[ℚ] ⁅b i, b j⁆) := by
      rw [hx, hy, sum_lie_left]
      apply Finset.sum_congr rfl; intro i _
      have hsumR : ∀ (t : Finset (Fin n)) (F : Fin n → ℝ ⊗[ℚ] g) (a : ℝ ⊗[ℚ] g),
          ⁅a, ∑ j ∈ t, F j⁆ = ∑ j ∈ t, ⁅a, F j⁆ := by
        intro t F a; classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert u t hu ih => rw [Finset.sum_insert hu, lie_add, ih, Finset.sum_insert hu]
      rw [hsumR]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_lie, lie_smul, smul_smul]
      congr 1
      change ⁅(1 : ℝ) ⊗ₜ[ℚ] b i, (1 : ℝ) ⊗ₜ[ℚ] b j⁆ = (1 : ℝ) ⊗ₜ[ℚ] ⁅b i, b j⁆
      simp
    simp only [brR, hbr, map_sum, map_smul, e, equivFun_tmul_one, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, realEmbed]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hbrR_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => brR p.1 p.2) := by
    rw [contDiff_pi]; intro k
    simp_rw [hbrR_formula]
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact contDiff_const.mul
      (((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ j).comp contDiff_snd))
  have heval_cd : ∀ w : List Bool,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => e (evalWord (e.symm p.1) (e.symm p.2) w)) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => e (evalWord (e.symm p.1) (e.symm p.2) [])) =
          fun _ => 0 := by ext p; simp [evalWord]
      rw [this]; exact contDiff_const
    | append_singleton u c ih =>
      by_cases hu : u = []
      · subst hu
        cases c
        · have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              e (evalWord (e.symm p.1) (e.symm p.2) ([] ++ [false]))) = fun p => p.1 := by
            ext p
            simp only [List.nil_append, evalWord, List.foldl_nil, Bool.false_eq_true, ↓reduceIte,
              LinearEquiv.apply_symm_apply]
          rw [this]; exact contDiff_fst
        · have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              e (evalWord (e.symm p.1) (e.symm p.2) ([] ++ [true]))) = fun p => p.2 := by
            ext p
            simp only [List.nil_append, evalWord, List.foldl_nil, ↓reduceIte,
              LinearEquiv.apply_symm_apply]
          rw [this]; exact contDiff_snd
      · have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            e (evalWord (e.symm p.1) (e.symm p.2) (u ++ [c]))) =
            fun p => brR (e (evalWord (e.symm p.1) (e.symm p.2) u)) (if c then p.2 else p.1) := by
          ext p
          cases u with
          | nil => exact absurd rfl hu
          | cons a as =>
            simp only [brR, List.cons_append, evalWord, List.foldl_append, List.foldl_cons,
              List.foldl_nil, LinearEquiv.symm_apply_apply]
            cases c <;> rfl
        rw [heq]
        have hright : ContDiff ℝ (⊤ : ℕ∞)
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => if c then p.2 else p.1) := by
          cases c <;> simp [contDiff_fst, contDiff_snd]
        exact contDiff_pair_comp hbrR_cd ih hright
  have hrealBCH_eq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => realBCH b s p.1 p.2) =
      fun p => ∑ w ∈ wordsUpTo s, ((logExpProd w / (w.length : ℚ) : ℚ) : ℝ) •
        e (evalWord (e.symm p.1) (e.symm p.2) w) := by
    funext p
    change e (bch s (e.symm p.1) (e.symm p.2)) = _
    rw [bch, map_sum]
    apply Finset.sum_congr rfl; intro w _
    exact equivFun_rat_smul b _ _
  rw [hrealBCH_eq]
  exact ContDiff.sum fun w _ =>
    (heval_cd w).const_smul ((logExpProd w / (w.length : ℚ) : ℚ) : ℝ)

lemma realBCH_group_and_smooth {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (hs : LieModule.lowerCentralSeries ℚ g g s = ⊥) :
    (∀ x y z : Fin n → ℝ, realBCH b s (realBCH b s x y) z = realBCH b s x (realBCH b s y z)) ∧
    (∀ x : Fin n → ℝ, realBCH b s x 0 = x ∧ realBCH b s 0 x = x) ∧
    (∀ x : Fin n → ℝ, realBCH b s x (-x) = 0 ∧ realBCH b s (-x) x = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => realBCH b s p.1 p.2) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => -x) := by
  have hsR := realTensor_lowerCentralSeries_rat_eq_bot hs
  refine ⟨?_, ?_, ?_, contDiff_realBCH b s, contDiff_id.neg⟩
  · intro x y z; simp only [realBCH, LinearEquiv.symm_apply_apply]; rw [bch_assoc hsR]
  · intro x; simp only [realBCH, map_zero, bch_zero_right hsR, bch_zero_left hsR,
      LinearEquiv.apply_symm_apply, and_self]
  · intro x; simp only [realBCH, map_neg, bch_neg_right hsR, bch_neg_left hsR, map_zero, and_self]

lemma logExpProd_singleton (c : Bool) : logExpProd [c] = 1 := by
  cases c <;>
    simp [logExpProd, wordPow, wordMul, expProdPos, expProd, expGen, Finset.sum_range_succ]

lemma realEmbed_bch {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (x y : g) :
    realBCH b s (realEmbed b x) (realEmbed b y) = realEmbed b (bch s x y) := by
  let ι : g →ₗ⁅ℚ⁆ ℝ ⊗[ℚ] g :=
    { toFun := fun v => (1 : ℝ) ⊗ₜ[ℚ] v
      map_add' := fun u v => TensorProduct.tmul_add 1 u v
      map_smul' := fun c v => by simp [TensorProduct.tmul_smul]
      map_lie' := by intro u v; simp }
  simp only [realBCH]
  have h1 : (b.baseChange ℝ).equivFun.symm (realEmbed b x) = ι x := by
    apply (b.baseChange ℝ).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (equivFun_tmul_one b x).symm
  have h2 : (b.baseChange ℝ).equivFun.symm (realEmbed b y) = ι y := by
    apply (b.baseChange ℝ).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (equivFun_tmul_one b y).symm
  rw [h1, h2, ← lieHom_map_bch ι s x y]
  exact equivFun_tmul_one b (bch s x y)

lemma mem_diagSublattice_iff_repr {n : ℕ} {g : Type} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (q : Fin n → ℚ) (x : g) :
    x ∈ diagSublattice b q ↔ ∀ i, ∃ z : ℤ, b.repr x i = q i * (z : ℚ) := by
  constructor
  · rintro ⟨z, rfl⟩ i
    refine ⟨z i, ?_⟩
    simp [map_sum, map_smul, Finsupp.single_apply]
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    apply b.repr.injective
    ext i
    simp [map_sum, map_smul, hz i, Finsupp.single_apply]

lemma mem_diagSublattice_const_iff {n : ℕ} {g : Type} [AddCommGroup g] [Module ℚ g]
    (b : Module.Basis (Fin n) ℚ g) {M : ℕ} (x : g) :
    x ∈ diagSublattice b (fun _ => (M : ℚ)) ↔ ∃ v ∈ coordLattice b, x = (M : ℚ) • v := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨∑ i, (z i : ℚ) • b i, ?_, ?_⟩
    · intro i; refine ⟨z i, ?_⟩; simp [map_sum, map_smul, Finsupp.single_apply]
    · simp [Finset.smul_sum, mul_smul]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_diagSublattice_iff_repr]
    intro i
    obtain ⟨z, hz⟩ := hv i
    exact ⟨z, by simp [map_smul, hz]⟩

lemma rat_mul_dvd_den_is_int (q : ℚ) (D : ℕ) (h : q.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨(m : ℤ) * q.num, ?_⟩
  push_cast
  have hden : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
  calc ((q.den : ℚ) * (m : ℚ)) * q = (m : ℚ) * ((q.den : ℚ) * q) := by ring
    _ = (m : ℚ) * (q.num : ℚ) := by rw [hden]

lemma evalWord_mem_lowerCentralSeries_succ {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (d : ℕ) {a : L} (ha : a ∈ LieModule.lowerCentralSeries R L L d) (b : L) :
    ∀ (w : List Bool), 2 ≤ w.length → evalWord a b w ∈ LieModule.lowerCentralSeries R L L (d + 1)
  | [], h => by simp at h
  | [_], h => by simp at h
  | h₁ :: h₂ :: rest, _ => by
    have hstep : ⁅if h₁ then b else a, if h₂ then b else a⁆ ∈
        LieModule.lowerCentralSeries R L L (d + 1) := by
      cases h₁ <;> cases h₂
      · simp
      · rw [← lie_skew, neg_mem_iff, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) ha
      · rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) ha
      · simp
    have hfold : ∀ (cs : List Bool) (acc : L),
        acc ∈ LieModule.lowerCentralSeries R L L (d + 1) →
        cs.foldl (fun acc c => ⁅acc, if c then b else a⁆) acc ∈
          LieModule.lowerCentralSeries R L L (d + 1) := by
      intro cs
      induction cs with
      | nil => intro acc hacc; exact hacc
      | cons c cs ih =>
        intro acc hacc
        apply ih
        dsimp only
        rw [← lie_skew, neg_mem_iff, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
          (LieModule.antitone_lowerCentralSeries R L L (Nat.le_succ d) hacc)
    exact hfold rest _ hstep

lemma bch_sub_add_mem_lowerCentralSeries_succ {g : Type} [LieRing g] [LieAlgebra ℚ g]
    {s : ℕ} (hs1 : 1 ≤ s) (d : ℕ)
    {a : ℝ ⊗[ℚ] g} (ha : a ∈ LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) d)
    (b : ℝ ⊗[ℚ] g) :
    bch s a b - (a + b) ∈ LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) (d + 1) := by
  let S₂ := (wordsUpTo s).filter fun w => 2 ≤ w.length
  have hsplit : wordsUpTo s = insert [false] (insert [true] S₂) := by
    ext w
    simp only [S₂, Finset.mem_insert, Finset.mem_filter, wordsUpTo_eq, mem_wordsUpToAlpha]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hw1 : w.length = 1
      · cases w with
        | nil => simp at hw1
        | cons c cs =>
          cases cs with
          | nil => cases c <;> simp
          | cons _ _ => simp at hw1
      · right; right; exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, _⟩)
      · exact ⟨by simp, by simpa using hs1⟩
      · exact ⟨by simp, by simpa using hs1⟩
      · exact ⟨h1, h2⟩
  have hnf : [false] ∉ insert [true] S₂ := by
    simp [S₂]
  have hnt : [true] ∉ S₂ := by
    simp [S₂]
  have hbch : bch s a b = a + b +
      ∑ w ∈ S₂, (logExpProd w / (w.length : ℚ)) • evalWord a b w := by
    simp only [bch, hsplit, Finset.sum_insert hnf, Finset.sum_insert hnt]
    simp only [logExpProd_singleton, List.length_singleton, Nat.cast_one, div_one, one_smul,
      evalWord, List.foldl_nil, Bool.false_eq_true, ↓reduceIte, add_assoc]
  rw [hbch, add_sub_cancel_left]
  refine Submodule.sum_mem
    (LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) (d + 1)).toSubmodule
    fun w hw => ?_
  have hw2 : 2 ≤ w.length := (Finset.mem_filter.mp hw).2
  rw [← algebraMap_smul ℝ]
  exact Submodule.smul_mem _ _ (evalWord_mem_lowerCentralSeries_succ d ha b w hw2)

lemma compact_nilmanifold_of_full_bch_subgroup {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (hs : LieModule.lowerCentralSeries ℚ g g s = ⊥)
    {M : ℕ} (hM : 0 < M)
    (hsub : IsBCHSubgroup s (diagSublattice b (fun _ => (M : ℚ)))) :
    CompactSpace
      (Quot (nilmanifoldRel b s (realEmbed b '' diagSublattice b (fun _ => (M : ℚ))))) := by
  let Γ₀ : Set g := diagSublattice b (fun _ => (M : ℚ))
  let Γ_ℝ : Set (Fin n → ℝ) := realEmbed b '' Γ₀
  let e := (b.baseChange ℝ).equivFun
  by_cases hs0 : s = 0
  · subst hs0
    have hbot : (⊤ : LieIdeal ℚ g) = ⊥ := by simpa [LieModule.lowerCentralSeries_zero] using hs
    have hsub_g : Subsingleton g := ⟨fun x y => by
      have hx : x ∈ (⊥ : LieIdeal ℚ g) := hbot ▸ LieSubmodule.mem_top x
      have hy : y ∈ (⊥ : LieIdeal ℚ g) := hbot ▸ LieSubmodule.mem_top y
      simp only [LieSubmodule.mem_bot] at hx hy
      rw [hx, hy]⟩
    have hn0 : n = 0 := by
      by_contra hne
      have hpos : 0 < n := Nat.pos_of_ne_zero hne
      have h0 : b ⟨0, hpos⟩ = 0 := Subsingleton.elim _ _
      exact b.ne_zero ⟨0, hpos⟩ h0
    subst hn0
    have : Subsingleton (Quot (nilmanifoldRel b 0 Γ_ℝ)) :=
      ⟨fun a b => Quot.induction_on₂ a b fun x y => by
        have hxy : x = y := Subsingleton.elim x y
        rw [hxy]⟩
    exact Finite.compactSpace
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have : Module.Finite ℚ g := Module.Finite.of_basis b
  have hΓ₀_zero : (0 : g) ∈ Γ₀ := hsub.1
  have hΓ₀_add : ∀ x ∈ Γ₀, ∀ y ∈ Γ₀, x + y ∈ Γ₀ := by
    intro x hx y hy
    rw [mem_diagSublattice_iff_repr] at hx hy ⊢
    intro i; obtain ⟨zx, hzx⟩ := hx i; obtain ⟨zy, hzy⟩ := hy i
    exact ⟨zx + zy, by rw [map_add, Finsupp.add_apply, hzx, hzy]; push_cast; ring⟩
  have hΓ₀_zsmul : ∀ (z : ℤ) (x : g), x ∈ Γ₀ → z • x ∈ Γ₀ := by
    intro z x hx
    rw [mem_diagSublattice_iff_repr] at hx ⊢
    intro i; obtain ⟨zx, hzx⟩ := hx i
    exact ⟨z * zx, by rw [map_zsmul, Finsupp.smul_apply, hzx, zsmul_eq_mul]; push_cast; ring⟩
  -- Inductive claim on d = 0..s: ∃ compact C ⊆ Fin n → ℝ meeting every Γ_ℝ-coset modulo L_d_ℝ.
  let Iℝ : ℕ → Submodule ℝ (Fin n → ℝ) := fun d =>
    (LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) d).toSubmodule.map e.toLinearMap
  have hInd : ∀ d : ℕ, ∃ C : Set (Fin n → ℝ), IsCompact C ∧
      ∀ x : Fin n → ℝ, ∃ γ ∈ Γ₀, ∃ y ∈ C, ∃ z ∈ Iℝ d,
        realBCH b s (realEmbed b γ) x = y + z := by
    intro d
    induction d with
    | zero =>
      refine ⟨{0}, isCompact_singleton, fun x => ?_⟩
      refine ⟨0, hΓ₀_zero, 0, Set.mem_singleton 0, x, ?_, ?_⟩
      · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp [LieModule.lowerCentralSeries_zero]
      · have h0 : realEmbed b 0 = 0 := by ext i; simp [realEmbed]
        rw [h0, (realBCH_group_and_smooth b s hs).2.1 x |>.2, zero_add]
    | succ d ih =>
      obtain ⟨C_d, hC_d, hcov_d⟩ := ih
      let L_d : Submodule ℚ g := (LieModule.lowerCentralSeries ℚ g g d).toSubmodule
      let r : ℕ := Module.finrank ℚ L_d
      let u : Module.Basis (Fin r) ℚ L_d := Module.finBasis ℚ L_d
      -- Clear denominators of b.repr (u j) and multiply by M so (K : ℚ) • (u j : g) ∈ Γ₀
      let K : ℕ := M * ∏ j : Fin r, ∏ i : Fin n, (b.repr (u j : g) i).den
      have hK_pos : 0 < K := by
        apply Nat.mul_pos hM
        exact Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => Rat.den_pos _
      have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hKu_mem : ∀ j : Fin r, (K : ℚ) • (u j : g) ∈ Γ₀ := by
        intro j
        rw [mem_diagSublattice_iff_repr]
        intro i
        have hdvd : (b.repr (u j : g) i).den ∣
            ∏ j' : Fin r, ∏ i' : Fin n, (b.repr (u j' : g) i').den :=
          dvd_trans
            (Finset.dvd_prod_of_mem (fun i' : Fin n => (b.repr (u j : g) i').den)
              (Finset.mem_univ i))
            (Finset.dvd_prod_of_mem (fun j' : Fin r => ∏ i' : Fin n, (b.repr (u j' : g) i').den)
              (Finset.mem_univ j))
        obtain ⟨z, hz⟩ := rat_mul_dvd_den_is_int (b.repr (u j : g) i) _ hdvd
        refine ⟨z, ?_⟩
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, K, Nat.cast_mul, mul_assoc, hz]
      -- Every z ∈ Iℝ d is an ℝ-linear combination of realEmbed b (u j)
      have hIℝ_span : ∀ z ∈ Iℝ d,
          ∃ t : Fin r → ℝ, z = ∑ j : Fin r, t j • realEmbed b (u j : g) := by
        intro z hz
        obtain ⟨Z, hZ, rfl⟩ := hz
        have hZ_bc : Z ∈ ((LieModule.lowerCentralSeries ℚ g g d).baseChange ℝ).toSubmodule := by
          rwa [← LieSubmodule.lowerCentralSeries_tensor_eq_baseChange]
        have hZ_span : Z ∈
            Submodule.span ℝ (Set.range fun j : Fin r => (1 : ℝ) ⊗ₜ[ℚ] (u j : g)) := by
          rw [LieSubmodule.coe_baseChange, Submodule.baseChange_eq_span] at hZ_bc
          refine Submodule.span_induction ?_ (Submodule.zero_mem _)
            (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
            (fun c a _ ha => Submodule.smul_mem _ c ha) hZ_bc
          rintro _ ⟨v, hv, rfl⟩
          have hv_eq : v = ∑ j : Fin r, (u.repr ⟨v, hv⟩ j) • (u j : g) := by
            have h := congrArg (Subtype.val : L_d → g) (u.sum_repr ⟨v, hv⟩)
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
            exact h.symm
          rw [hv_eq, map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul, ← algebraMap_smul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have heZ_span : e Z ∈
            Submodule.span ℝ (Set.range fun j : Fin r => realEmbed b (u j : g)) := by
          have hmap : (Submodule.span ℝ (Set.range fun j : Fin r => (1 : ℝ) ⊗ₜ[ℚ] (u j : g))).map
              e.toLinearMap =
              Submodule.span ℝ (Set.range fun j : Fin r => realEmbed b (u j : g)) := by
            rw [Submodule.map_span, ← Set.range_comp]
            congr 1; apply congrArg Set.range; funext j; exact equivFun_tmul_one b (u j : g)
          rw [← hmap]; exact ⟨Z, hZ_span, rfl⟩
        obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp heZ_span
        exact ⟨t, ht.symm⟩
      -- Compact box B_d
      let box : Set (Fin r → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (K : ℝ)
      let linMap : (Fin r → ℝ) → (Fin n → ℝ) := fun c => ∑ j : Fin r, c j • realEmbed b (u j : g)
      have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
      have hlin_cont : Continuous linMap :=
        continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
      let B_d : Set (Fin n → ℝ) := linMap '' box
      have hB_d : IsCompact B_d := hbox_compact.image hlin_cont
      refine ⟨C_d + B_d, hC_d.add hB_d, fun x => ?_⟩
      obtain ⟨γ₁, hγ₁, y, hy, z, hz, hx₁⟩ := hcov_d x
      obtain ⟨t, ht⟩ := hIℝ_span z hz
      let m : Fin r → ℤ := fun j => Int.floor (t j / (K : ℝ))
      let γ₂ : g := ∑ j : Fin r, (-m j) • ((K : ℚ) • (u j : g))
      have hγ₂_Γ : γ₂ ∈ Γ₀ := by
        have hsum : ∀ (S : Finset (Fin r)) (F : Fin r → g),
            (∀ j ∈ S, F j ∈ Γ₀) → ∑ j ∈ S, F j ∈ Γ₀ := by
          intro S F hF; classical
          induction S using Finset.induction_on with
          | empty => exact hΓ₀_zero
          | insert a S ha ihS =>
            rw [Finset.sum_insert ha]
            exact hΓ₀_add _ (hF a (Finset.mem_insert_self _ _)) _
              (ihS fun j hj => hF j (Finset.mem_insert_of_mem hj))
        exact hsum Finset.univ _ fun j _ => hΓ₀_zsmul (-m j) _ (hKu_mem j)
      have hγ₂_Ld : γ₂ ∈ L_d := by
        refine Submodule.sum_mem _ fun j _ => ?_
        have h1 : (K : ℚ) • (u j : g) ∈ L_d := Submodule.smul_mem _ _ (u j).2
        have h2 : (-m j : ℤ) • ((K : ℚ) • (u j : g)) = ((-m j : ℤ) : ℚ) • ((K : ℚ) • (u j : g)) :=
          (Int.cast_smul_eq_zsmul ℚ (-m j) _).symm
        rw [h2]
        exact Submodule.smul_mem _ _ h1
      have hγ₂_R : e.symm (realEmbed b γ₂) ∈
          LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) d := by
        have hsymm : e.symm (realEmbed b γ₂) = (1 : ℝ) ⊗ₜ[ℚ] γ₂ := by
          apply e.injective; rw [e.apply_symm_apply, equivFun_tmul_one]
        rw [hsymm, LieSubmodule.lowerCentralSeries_tensor_eq_baseChange]
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.coe_baseChange,
          Submodule.baseChange_eq_span]
        exact Submodule.subset_span ⟨γ₂, hγ₂_Ld, rfl⟩
      have hγ₂_embed : realEmbed b γ₂ =
          ∑ j : Fin r, (-(m j : ℝ) * (K : ℝ)) • realEmbed b (u j : g) := by
        ext i
        simp only [γ₂, realEmbed, map_sum, map_zsmul, map_smul, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.coe_smul, Rat.cast_sum]
        apply Finset.sum_congr rfl; intro j _
        simp [Pi.smul_apply, zsmul_eq_mul, realEmbed]; ring
      -- Apply bch_sub_add_mem_lowerCentralSeries_succ
      let X₁ := realBCH b s (realEmbed b γ₁) x
      have hdiff_mem : bch s (e.symm (realEmbed b γ₂)) (e.symm X₁) -
          (e.symm (realEmbed b γ₂) + e.symm X₁) ∈
          LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] g) (ℝ ⊗[ℚ] g) (d + 1) :=
        bch_sub_add_mem_lowerCentralSeries_succ hs1 d hγ₂_R (e.symm X₁)
      let w : Fin n → ℝ := e (bch s (e.symm (realEmbed b γ₂)) (e.symm X₁) -
        (e.symm (realEmbed b γ₂) + e.symm X₁))
      have hw_mem : w ∈ Iℝ (d + 1) := ⟨_, hdiff_mem, rfl⟩
      have hX₂_eq : realBCH b s (realEmbed b (bch s γ₂ γ₁)) x =
          (y + (realEmbed b γ₂ + z)) + w := by
        have hassoc := (realBCH_group_and_smooth b s hs).1 (realEmbed b γ₂) (realEmbed b γ₁) x
        rw [← realEmbed_bch, hassoc]
        change realBCH b s (realEmbed b γ₂) X₁ = _
        have hw_eq : w = realBCH b s (realEmbed b γ₂) X₁ - (realEmbed b γ₂ + X₁) := by
          simp only [w, map_sub, map_add, LinearEquiv.apply_symm_apply, realBCH, e]
        have hX₁ : X₁ = y + z := hx₁
        rw [hw_eq, hX₁]
        abel
      have hbox_mem : realEmbed b γ₂ + z ∈ B_d := by
        refine ⟨fun j => t j - (m j : ℝ) * (K : ℝ), ?_, ?_⟩
        · intro j _
          simp only [Set.mem_Icc, m]
          have hfl1 : (Int.floor (t j / (K : ℝ)) : ℝ) ≤ t j / (K : ℝ) := Int.floor_le _
          have hfl2 : t j / (K : ℝ) < (Int.floor (t j / (K : ℝ)) : ℝ) + 1 := Int.lt_floor_add_one _
          have h1 : (Int.floor (t j / (K : ℝ)) : ℝ) * (K : ℝ) ≤ t j := by
            have := mul_le_mul_of_nonneg_right hfl1 (le_of_lt hK_real_pos)
            rwa [div_mul_cancel₀ _ (ne_of_gt hK_real_pos)] at this
          have h2 : t j < ((Int.floor (t j / (K : ℝ)) : ℝ) + 1) * (K : ℝ) := by
            have := mul_lt_mul_of_pos_right hfl2 hK_real_pos
            rwa [div_mul_cancel₀ _ (ne_of_gt hK_real_pos)] at this
          constructor <;> linarith
        · simp only [linMap, hγ₂_embed, ht, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [← add_smul]; congr 1; ring
      refine ⟨bch s γ₂ γ₁, hsub.2.2 γ₂ hγ₂_Γ γ₁ hγ₁,
        y + (realEmbed b γ₂ + z), Set.add_mem_add hy hbox_mem, w, hw_mem, hX₂_eq⟩
  obtain ⟨C, hC_compact, hC_cov⟩ := hInd s
  have hIℝ_s : Iℝ s = ⊥ := by
    simp only [Iℝ, realTensor_lowerCentralSeries_eq_bot hs, LieSubmodule.bot_toSubmodule,
      Submodule.map_bot]
  have huniv : (Set.univ : Set (Quot (nilmanifoldRel b s Γ_ℝ))) = Quot.mk _ '' C := by
    ext q
    simp only [Set.mem_univ, Set.mem_image, true_iff]
    refine Quot.induction_on q fun x => ?_
    obtain ⟨γ, hγ, y, hy, z, hz, hEq⟩ := hC_cov x
    rw [hIℝ_s, Submodule.mem_bot] at hz
    subst hz
    rw [add_zero] at hEq
    refine ⟨y, hy, ?_⟩
    symm
    exact Quot.sound ⟨realEmbed b γ, ⟨γ, hγ, rfl⟩, hEq.symm⟩
  exact ⟨by rw [huniv]; exact hC_compact.image continuous_quot_mk⟩

lemma int_unimodular_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hdet : IsUnit M.det) :
    ∃ M_inv : Matrix (Fin n) (Fin n) ℤ, M * M_inv = 1 ∧ M_inv * M = 1 := by
  obtain ⟨u, hu⟩ := hdet
  refine ⟨((u⁻¹ : ℤˣ) : ℤ) • M.adjugate, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul]
    have h1 : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := by exact_mod_cast Units.inv_mul u
    rw [h1, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul]
    have h1 : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := by exact_mod_cast Units.inv_mul u
    rw [h1, one_smul]

lemma toMatrix_symm_eq {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g)
    {M M_inv : Matrix (Fin n) (Fin n) ℤ}
    (hmat : LinearMap.toMatrix b b (A : g →ₗ[ℚ] g) = M.map (algebraMap ℤ ℚ))
    (hinv : M * M_inv = 1) :
    LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) = M_inv.map (algebraMap ℤ ℚ) := by
  have hcomp : LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) *
      LinearMap.toMatrix b b (A : g →ₗ[ℚ] g) = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hid : (A.symm : g →ₗ[ℚ] g).comp (A : g →ₗ[ℚ] g) = LinearMap.id := by
      ext x; exact A.symm_apply_apply x
    rw [hid, LinearMap.toMatrix_id]
  have hmul : M.map (algebraMap ℤ ℚ) * M_inv.map (algebraMap ℤ ℚ) = 1 := by
    change (algebraMap ℤ ℚ).mapMatrix M * (algebraMap ℤ ℚ).mapMatrix M_inv = 1
    rw [← map_mul, hinv, map_one]
  calc LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g)
      = LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) * 1 := (Matrix.mul_one _).symm
    _ = LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) *
          (M.map (algebraMap ℤ ℚ) * M_inv.map (algebraMap ℤ ℚ)) := by rw [hmul]
    _ = (LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) *
          LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)) * M_inv.map (algebraMap ℤ ℚ) := by
        rw [← Matrix.mul_assoc, hmat]
    _ = M_inv.map (algebraMap ℤ ℚ) := by rw [hcomp, Matrix.one_mul]

lemma realAuto_eq_extendScalars {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (x : Fin n → ℝ) :
    realAuto b A x =
      (b.baseChange ℝ).equivFun
        (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) A.toLieHom
          ((b.baseChange ℝ).equivFun.symm x)) := by
  let e := (b.baseChange ℝ).equivFun
  let AR : ℝ ⊗[ℚ] g →ₗ⁅ℚ⁆ ℝ ⊗[ℚ] g := LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) A.toLieHom
  have hAR_smul : ∀ (r : ℝ) (v : g), AR (r • ((1 : ℝ) ⊗ₜ[ℚ] v)) = r • ((1 : ℝ) ⊗ₜ[ℚ] A v) := by
    intro r v
    have h1 : r • ((1 : ℝ) ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] v := by simp [TensorProduct.smul_tmul']
    have h2 : r • ((1 : ℝ) ⊗ₜ[ℚ] A v) = r ⊗ₜ[ℚ] A v := by simp [TensorProduct.smul_tmul']
    rw [h1, h2]
    change TensorProduct.map (AlgHom.id ℚ ℝ).toLinearMap A.toLieHom.toLinearMap (r ⊗ₜ[ℚ] v) = _
    simp
  rw [equivFun_symm_eq_sum, map_sum]
  ext i
  simp only [realAuto, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [hAR_smul, map_smul, equivFun_tmul_one]
  simp only [Pi.smul_apply, smul_eq_mul, realEmbed, LinearMap.toMatrix_apply,
    Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one]
  change (b.repr (A (b j)) i : ℝ) * x j = x j * (b.repr (A (b j)) i : ℝ)
  ring

lemma realAuto_realEmbed {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (x : g) :
    realAuto b A (realEmbed b x) = realEmbed b (A x) := by
  rw [realAuto_eq_extendScalars]
  have hsymm : (b.baseChange ℝ).equivFun.symm (realEmbed b x) = (1 : ℝ) ⊗ₜ[ℚ] x := by
    apply (b.baseChange ℝ).equivFun.injective
    rw [LinearEquiv.apply_symm_apply, equivFun_tmul_one]
  rw [hsymm]
  change (b.baseChange ℝ).equivFun
    (TensorProduct.map (AlgHom.id ℚ ℝ).toLinearMap A.toLieHom.toLinearMap ((1 : ℝ) ⊗ₜ[ℚ] x)) = _
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.id_apply]
  exact equivFun_tmul_one b (A x)

lemma realAuto_realBCH {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (A : g ≃ₗ⁅ℚ⁆ g) (x y : Fin n → ℝ) :
    realAuto b A (realBCH b s x y) = realBCH b s (realAuto b A x) (realAuto b A y) := by
  let e := (b.baseChange ℝ).equivFun
  let AR : ℝ ⊗[ℚ] g →ₗ⁅ℚ⁆ ℝ ⊗[ℚ] g := LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) A.toLieHom
  rw [realAuto_eq_extendScalars, realAuto_eq_extendScalars, realAuto_eq_extendScalars]
  simp only [realBCH, LinearEquiv.symm_apply_apply]
  exact congrArg e (lieHom_map_bch AR s (e.symm x) (e.symm y))

lemma contDiff_realAuto {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) :
    ContDiff ℝ (⊤ : ℕ∞) (realAuto b A) := by
  rw [contDiff_pi]; intro i
  simp only [realAuto, Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)

lemma realAuto_comp_symm {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (x : Fin n → ℝ) :
    realAuto b A (realAuto b A.symm x) = x := by
  simp only [realAuto, Matrix.mulVec_mulVec]
  have hmul : (LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)).map (algebraMap ℚ ℝ) *
      (LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g)).map (algebraMap ℚ ℝ) = 1 := by
    change (algebraMap ℚ ℝ).mapMatrix _ * (algebraMap ℚ ℝ).mapMatrix _ = 1
    rw [← map_mul, ← LinearMap.toMatrix_comp]
    have hid : (A : g →ₗ[ℚ] g).comp (A.symm : g →ₗ[ℚ] g) = LinearMap.id := by
      ext v; exact A.apply_symm_apply v
    rw [hid, LinearMap.toMatrix_id, map_one]
  rw [hmul, Matrix.one_mulVec]

lemma realAuto_symm_comp {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (x : Fin n → ℝ) :
    realAuto b A.symm (realAuto b A x) = x := by
  simpa using realAuto_comp_symm b A.symm x

/-! ### Block 4: Parts (2), (3), (4) and Final Theorem `main_proved` -/

lemma part2_uniform_lattice {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (s : ℕ) (hs : LieModule.lowerCentralSeries ℚ g g s = ⊥) :
    ∃ M : ℕ, 0 < M ∧
      let q : Fin n → ℚ := fun _ => (M : ℚ)
      let Γ₀ : Set g := diagSublattice b q
      let Γ_ℝ : Set (Fin n → ℝ) := realEmbed b '' Γ₀
      Γ₀ ⊆ coordLattice b ∧
      IsIntLieSubalgebra Γ₀ ∧
      IsBCHSubgroup s Γ₀ ∧
      IsRealBCHSubgroup b s Γ_ℝ ∧
      DiscreteTopology Γ_ℝ ∧
      CompactSpace (Quot (nilmanifoldRel b s Γ_ℝ)) ∧
      ∀ A : g ≃ₗ⁅ℚ⁆ g, HasIntUnimodularMatrix b A →
        A '' Γ₀ = Γ₀ ∧
        ContDiff ℝ (⊤ : ℕ∞) (realAuto b A) ∧
        ContDiff ℝ (⊤ : ℕ∞) (realAuto b A.symm) ∧
        (∀ x : Fin n → ℝ, realAuto b A (realAuto b A.symm x) = x) ∧
        (∀ x : Fin n → ℝ, realAuto b A.symm (realAuto b A x) = x) ∧
        (∀ x y : Fin n → ℝ,
          realAuto b A (realBCH b s x y) = realBCH b s (realAuto b A x) (realAuto b A y)) ∧
        realAuto b A '' Γ_ℝ = Γ_ℝ ∧
        ∃ fA : Homeomorph (Quot (nilmanifoldRel b s Γ_ℝ)) (Quot (nilmanifoldRel b s Γ_ℝ)),
          ∀ x : Fin n → ℝ, fA (Quot.mk _ x) = Quot.mk _ (realAuto b A x) := by
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, (b.repr ⁅b i, b j⁆ k).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
    Finset.prod_pos fun _ _ => Rat.den_pos _
  let N : ℕ := ∏ w ∈ wordsUpTo s, (logExpProd w / (w.length : ℚ)).den
  have hN_pos : 0 < N := Finset.prod_pos fun _ _ => Rat.den_pos _
  let M : ℕ := N * D
  have hM_pos : 0 < M := Nat.mul_pos hN_pos hD_pos
  have hD_br : ∀ x ∈ coordLattice b, ∀ y ∈ coordLattice b, (D : ℚ) • ⁅x, y⁆ ∈ coordLattice b := by
    intro x hx y hy k
    have hx_sum : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
    have hy_sum : y = ∑ j : Fin n, b.repr y j • b j := (b.sum_repr y).symm
    have hbr_eq : ⁅x, y⁆ = ∑ i : Fin n, ∑ j : Fin n, (b.repr x i * b.repr y j) • ⁅b i, b j⁆ := by
      conv_lhs => rw [hx_sum, hy_sum]
      rw [sum_lie_left]
      apply Finset.sum_congr rfl; intro i _
      have hsumR : ∀ (t : Finset (Fin n)) (F : Fin n → g) (a : g),
          ⁅a, ∑ j ∈ t, F j⁆ = ∑ j ∈ t, ⁅a, F j⁆ := by
        intro t F a; classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert u t hu ih => rw [Finset.sum_insert hu, lie_add, ih, Finset.sum_insert hu]
      rw [hsumR]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_lie, lie_smul, smul_smul]
    have hterm : ∀ i j : Fin n, ∃ z : ℤ,
        (D : ℚ) * (b.repr x i * b.repr y j * b.repr ⁅b i, b j⁆ k) = (z : ℚ) := by
      intro i j
      obtain ⟨zx, hzx⟩ := hx i
      obtain ⟨zy, hzy⟩ := hy j
      have hdvd : (b.repr ⁅b i, b j⁆ k).den ∣ D :=
        dvd_trans
          (Finset.dvd_prod_of_mem (fun k' : Fin n => (b.repr ⁅b i, b j⁆ k').den)
            (Finset.mem_univ k))
          (dvd_trans
            (Finset.dvd_prod_of_mem (fun j' : Fin n => ∏ k' : Fin n, (b.repr ⁅b i, b j'⁆ k').den)
              (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem
              (fun i' : Fin n => ∏ j' : Fin n, ∏ k' : Fin n, (b.repr ⁅b i', b j'⁆ k').den)
              (Finset.mem_univ i)))
      obtain ⟨zc, hzc⟩ := rat_mul_dvd_den_is_int (b.repr ⁅b i, b j⁆ k) D hdvd
      refine ⟨zx * zy * zc, ?_⟩
      rw [hzx, hzy]
      calc (D : ℚ) * ((zx : ℚ) * (zy : ℚ) * b.repr ⁅b i, b j⁆ k)
          = (zx : ℚ) * (zy : ℚ) * ((D : ℚ) * b.repr ⁅b i, b j⁆ k) := by ring
        _ = (zx : ℚ) * (zy : ℚ) * (zc : ℚ) := by rw [hzc]
        _ = ((zx * zy * zc : ℤ) : ℚ) := by push_cast; ring
    choose z hz using hterm
    refine ⟨∑ i : Fin n, ∑ j : Fin n, z i j, ?_⟩
    simp only [hbr_eq, map_smul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    exact hz i j
  let q : Fin n → ℚ := fun _ => (M : ℚ)
  let Γ₀ : Set g := diagSublattice b q
  let Γ_ℝ : Set (Fin n → ℝ) := realEmbed b '' Γ₀
  have hsub_coord : Γ₀ ⊆ coordLattice b := by
    intro x hx i
    obtain ⟨z, hz⟩ := (mem_diagSublattice_iff_repr b q x).mp hx i
    exact ⟨(M : ℤ) * z, by rw [hz]; simp [q]⟩
  have hcoord_zsmul : ∀ (z : ℤ) (v : g), v ∈ coordLattice b → (z : ℚ) • v ∈ coordLattice b := by
    intro z v hv i; obtain ⟨zv, hzv⟩ := hv i
    exact ⟨z * zv, by simp [map_smul, hzv]⟩
  have hIntLie : IsIntLieSubalgebra Γ₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_diagSublattice_iff_repr]; intro i; exact ⟨0, by simp⟩
    · intro x hx y hy
      rw [mem_diagSublattice_iff_repr] at hx hy ⊢
      intro i; obtain ⟨zx, hzx⟩ := hx i; obtain ⟨zy, hzy⟩ := hy i
      exact ⟨zx + zy, by rw [map_add, Finsupp.add_apply, hzx, hzy]; push_cast; ring⟩
    · intro x hx
      rw [mem_diagSublattice_iff_repr] at hx ⊢
      intro i; obtain ⟨zx, hzx⟩ := hx i
      exact ⟨-zx, by rw [map_neg, Finsupp.neg_apply, hzx]; push_cast; ring⟩
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := (mem_diagSublattice_const_iff b x).mp hx
      obtain ⟨v, hv, rfl⟩ := (mem_diagSublattice_const_iff b y).mp hy
      rw [mem_diagSublattice_const_iff]
      refine ⟨((N : ℤ) : ℚ) • ((D : ℚ) • ⁅u, v⁆), hcoord_zsmul N _ (hD_br u hu v hv), ?_⟩
      rw [smul_lie, lie_smul, smul_smul, smul_smul, smul_smul]
      congr 1; simp only [M, Nat.cast_mul, Int.cast_natCast]; ring
  have hBCH : IsBCHSubgroup s Γ₀ := by
    refine ⟨hIntLie.1, hIntLie.2.2.1, fun x hx y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (mem_diagSublattice_const_iff b x).mp hx
    obtain ⟨v, hv, rfl⟩ := (mem_diagSublattice_const_iff b y).mp hy
    have heval : ∀ w : List Bool, 1 ≤ w.length →
        ∃ c ∈ coordLattice b,
          evalWord ((M : ℚ) • u) ((M : ℚ) • v) w =
            ((M : ℚ) * (N : ℚ) ^ (w.length - 1)) • c := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro h; simp at h
      | append_singleton w' a ih =>
        intro _
        by_cases hw' : w' = []
        · subst hw'
          cases a
          · exact ⟨u, hu, by simp [evalWord]⟩
          · exact ⟨v, hv, by simp [evalWord]⟩
        · have hw'1 : 1 ≤ w'.length := List.length_pos_iff.mpr hw'
          obtain ⟨c, hc, hceq⟩ := ih hw'1
          have hstep : evalWord ((M : ℚ) • u) ((M : ℚ) • v) (w' ++ [a]) =
              ⁅evalWord ((M : ℚ) • u) ((M : ℚ) • v) w',
                if a then (M : ℚ) • v else (M : ℚ) • u⁆ := by
            cases w' with
            | nil => exact absurd rfl hw'
            | cons d ds => simp [evalWord, List.foldl_append]
          rw [hstep, hceq]
          have ht : (if a then (M : ℚ) • v else (M : ℚ) • u) =
              (M : ℚ) • (if a then v else u) := by cases a <;> rfl
          have ht_mem : (if a then v else u) ∈ coordLattice b := by cases a <;> assumption
          rw [ht, smul_lie, lie_smul, smul_smul]
          refine ⟨(D : ℚ) • ⁅c, if a then v else u⁆, hD_br c hc _ ht_mem, ?_⟩
          rw [smul_smul]
          congr 1
          have hlen : (w' ++ [a]).length - 1 = (w'.length - 1) + 1 := by simp; omega
          rw [hlen, pow_succ]
          simp only [M, Nat.cast_mul]; ring
    have hsum_mem : ∀ (S : Finset (List Bool)) (F : List Bool → g),
        (∀ w ∈ S, F w ∈ Γ₀) → ∑ w ∈ S, F w ∈ Γ₀ := by
      intro S F hF; classical
      induction S using Finset.induction_on with
      | empty => exact hIntLie.1
      | insert a S ha ihS =>
        rw [Finset.sum_insert ha]
        exact hIntLie.2.1 _ (hF a (Finset.mem_insert_self _ _)) _
          (ihS fun w hw => hF w (Finset.mem_insert_of_mem hw))
    refine hsum_mem (wordsUpTo s) _ fun w hw => ?_
    have hw1 : 1 ≤ w.length := (mem_wordsUpToAlpha.mp hw).1
    obtain ⟨c, hc, hceq⟩ := heval w hw1
    rw [hceq, smul_smul, mem_diagSublattice_const_iff]
    by_cases hlen1 : w.length = 1
    · have hlog1 : logExpProd w = 1 := by
        cases w with
        | nil => simp at hlen1
        | cons a as =>
          cases as with
          | nil => exact logExpProd_singleton a
          | cons _ _ => simp at hlen1
      refine ⟨c, hc, ?_⟩
      simp [hlen1, hlog1]
    · have hw2 : 2 ≤ w.length := by omega
      have hdvd : (logExpProd w / (w.length : ℚ)).den ∣ N :=
        Finset.dvd_prod_of_mem _ hw
      obtain ⟨z, hz⟩ := rat_mul_dvd_den_is_int (logExpProd w / (w.length : ℚ)) N hdvd
      refine ⟨((z * (N : ℤ) ^ (w.length - 2) : ℤ) : ℚ) • c, hcoord_zsmul _ c hc, ?_⟩
      rw [smul_smul]
      congr 1
      have hpow : (N : ℚ) ^ (w.length - 1) = (N : ℚ) * (N : ℚ) ^ (w.length - 2) := by
        have : w.length - 1 = (w.length - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      calc (logExpProd w / (w.length : ℚ)) * ((M : ℚ) * ((N : ℚ) * (N : ℚ) ^ (w.length - 2)))
          = (M : ℚ) * (((N : ℚ) * (logExpProd w / (w.length : ℚ))) * (N : ℚ) ^ (w.length - 2)) := by
              ring
        _ = (M : ℚ) * ((z : ℚ) * (N : ℚ) ^ (w.length - 2)) := by rw [hz]
        _ = (M : ℚ) * ((z * (N : ℤ) ^ (w.length - 2) : ℤ) : ℚ) := by push_cast; ring
  have hRealBCH : IsRealBCHSubgroup b s Γ_ℝ := by
    refine ⟨⟨0, hBCH.1, by ext i; simp [realEmbed]⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hBCH.2.1 x hx, by ext i; simp [realEmbed]⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨bch s x y, hBCH.2.2 x hx y hy, (realEmbed_bch b s x y).symm⟩
  have hDisc : DiscreteTopology Γ_ℝ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have hball : (Subtype.val : Γ_ℝ → Fin n → ℝ) ⁻¹' Metric.ball a.1 1 = {a} := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro hlt
        by_contra hne
        have hval : y.1 ≠ a.1 := fun h => hne (Subtype.ext h)
        have hex : ∃ i : Fin n, y.1 i ≠ a.1 i := by
          by_contra hall; push Not at hall; exact hval (funext hall)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨xy, hxy, hy_eq⟩ := y.2
        obtain ⟨xa, hxa, ha_eq⟩ := a.2
        obtain ⟨zy, hzy⟩ := hsub_coord hxy i
        obtain ⟨za, hza⟩ := hsub_coord hxa i
        have hyi : y.1 i = (zy : ℝ) := by rw [← hy_eq]; simp [realEmbed, hzy]
        have hai : a.1 i = (za : ℝ) := by rw [← ha_eq]; simp [realEmbed, hza]
        have hzne : zy ≠ za := fun h => hi (by rw [hyi, hai, h])
        have habs : (1 : ℝ) ≤ |((zy - za : ℤ) : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |zy - za| := Int.one_le_abs (sub_ne_zero.mpr hzne)
          exact_mod_cast h1
        have hdist_i : (1 : ℝ) ≤ dist (y.1 i) (a.1 i) := by
          rw [Real.dist_eq, hyi, hai]
          simpa using habs
        have hle : dist (y.1 i) (a.1 i) ≤ dist y.1 a.1 := dist_le_pi_dist y.1 a.1 i
        linarith
      · rintro rfl; simp
    rw [← hball]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hComp : CompactSpace (Quot (nilmanifoldRel b s Γ_ℝ)) :=
    compact_nilmanifold_of_full_bch_subgroup b s hs hM_pos hBCH
  refine ⟨M, hM_pos, hsub_coord, hIntLie, hBCH, hRealBCH, hDisc, hComp, fun A hA => ?_⟩
  obtain ⟨M_Z, hdet, hmat⟩ := hA
  obtain ⟨M_Z_inv, hmulR, hmulL⟩ := int_unimodular_inv hdet
  have hmat_inv : LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) = M_Z_inv.map (algebraMap ℤ ℚ) :=
    toMatrix_symm_eq b A hmat hmulR
  have hA_mem : ∀ x ∈ Γ₀, A x ∈ Γ₀ := by
    intro x hx
    rw [mem_diagSublattice_iff_repr] at hx ⊢
    choose z hz using hx
    intro i
    refine ⟨∑ j : Fin n, M_Z i j * z j, ?_⟩
    have hmulVec := congrFun (LinearMap.toMatrix_mulVec_repr b b (A : g →ₗ[ℚ] g) x) i
    simp only [hmat, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one] at hmulVec
    have hAx : (A : g →ₗ[ℚ] g) x = A x := rfl
    rw [hAx] at hmulVec
    rw [← hmulVec]
    simp only [hz, q, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp; ring
  have hAsymm_mem : ∀ x ∈ Γ₀, A.symm x ∈ Γ₀ := by
    intro x hx
    rw [mem_diagSublattice_iff_repr] at hx ⊢
    choose z hz using hx
    intro i
    refine ⟨∑ j : Fin n, M_Z_inv i j * z j, ?_⟩
    have hmulVec := congrFun (LinearMap.toMatrix_mulVec_repr b b (A.symm : g →ₗ[ℚ] g) x) i
    simp only [hmat_inv, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one] at hmulVec
    have hAx : (A.symm : g →ₗ[ℚ] g) x = A.symm x := rfl
    rw [hAx] at hmulVec
    rw [← hmulVec]
    simp only [hz, q, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp; ring
  have hA_img : A '' Γ₀ = Γ₀ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hA_mem y hy
    · intro hx; exact ⟨A.symm x, hAsymm_mem x hx, A.apply_symm_apply x⟩
  have hAsymm_img : A.symm '' Γ₀ = Γ₀ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hAsymm_mem y hy
    · intro hx; exact ⟨A x, hA_mem x hx, A.symm_apply_apply x⟩
  have hrealA_img : realAuto b A '' Γ_ℝ = Γ_ℝ := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [realAuto_realEmbed]
      exact ⟨A x, hA_mem x hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨realEmbed b (A.symm x), ⟨A.symm x, hAsymm_mem x hx, rfl⟩, ?_⟩
      rw [realAuto_realEmbed, A.apply_symm_apply]
  have hrealAsymm_img : realAuto b A.symm '' Γ_ℝ = Γ_ℝ := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [realAuto_realEmbed]
      exact ⟨A.symm x, hAsymm_mem x hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨realEmbed b (A x), ⟨A x, hA_mem x hx, rfl⟩, ?_⟩
      rw [realAuto_realEmbed, A.symm_apply_apply]
  have hcdA : ContDiff ℝ (⊤ : ℕ∞) (realAuto b A) := contDiff_realAuto b A
  have hcdAsymm : ContDiff ℝ (⊤ : ℕ∞) (realAuto b A.symm) := contDiff_realAuto b A.symm
  refine ⟨hA_img, hcdA, hcdAsymm, realAuto_comp_symm b A, realAuto_symm_comp b A,
    realAuto_realBCH b s A, hrealA_img, ?_⟩
  let toF : Quot (nilmanifoldRel b s Γ_ℝ) → Quot (nilmanifoldRel b s Γ_ℝ) :=
    Quot.lift (fun x => Quot.mk _ (realAuto b A x)) fun x y ⟨γ, hγ, hy⟩ => by
      apply Quot.sound
      refine ⟨realAuto b A γ, hrealA_img ▸ ⟨γ, hγ, rfl⟩, ?_⟩
      rw [hy, realAuto_realBCH]
  let invF : Quot (nilmanifoldRel b s Γ_ℝ) → Quot (nilmanifoldRel b s Γ_ℝ) :=
    Quot.lift (fun x => Quot.mk _ (realAuto b A.symm x)) fun x y ⟨γ, hγ, hy⟩ => by
      apply Quot.sound
      refine ⟨realAuto b A.symm γ, hrealAsymm_img ▸ ⟨γ, hγ, rfl⟩, ?_⟩
      rw [hy, realAuto_realBCH]
  refine ⟨⟨⟨toF, invF,
    fun z => Quot.induction_on z fun x => by simp [toF, invF, realAuto_symm_comp]; rfl,
    fun z => Quot.induction_on z fun x => by simp [toF, invF, realAuto_comp_symm]; rfl⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp hcdA.continuous),
    continuous_quot_lift _ (continuous_quot_mk.comp hcdAsymm.continuous)⟩,
    fun x => rfl⟩

lemma part3_arbitrary_diag_sublattice {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (q : Fin n → ℕ) (hq : ∀ i, 0 < q i)
    (A : g ≃ₗ⁅ℚ⁆ g) (hA : HasIntUnimodularMatrix b A) :
    ∃ m : ℕ, 0 < m ∧
      (A^[m]) '' diagSublattice b (fun i => (q i : ℚ)) =
        diagSublattice b (fun i => (q i : ℚ)) := by
  obtain ⟨M_Z, hdet, hmat⟩ := hA
  obtain ⟨M_Z_inv, hmulR, hmulL⟩ := int_unimodular_inv hdet
  have hmat_inv : LinearMap.toMatrix b b (A.symm : g →ₗ[ℚ] g) = M_Z_inv.map (algebraMap ℤ ℚ) :=
    toMatrix_symm_eq b A hmat hmulR
  let L : ℕ := ∏ i : Fin n, q i
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => hq i
  have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
  let φ : ℤ →+* ZMod L := Int.castRingHom (ZMod L)
  let U : Matrix (Fin n) (Fin n) (ZMod L) := M_Z.map φ
  let U_inv : Matrix (Fin n) (Fin n) (ZMod L) := M_Z_inv.map φ
  have hU_mul : U * U_inv = 1 := by
    change φ.mapMatrix M_Z * φ.mapMatrix M_Z_inv = 1
    rw [← map_mul, hmulR, map_one]
  have hU_inv_mul : U_inv * U = 1 := by
    change φ.mapMatrix M_Z_inv * φ.mapMatrix M_Z = 1
    rw [← map_mul, hmulL, map_one]
  let u : (Matrix (Fin n) (Fin n) (ZMod L))ˣ := ⟨U, U_inv, hU_mul, hU_inv_mul⟩
  have : Finite (Matrix (Fin n) (Fin n) (ZMod L))ˣ :=
    Finite.of_injective Units.val (fun _ _ h => Units.ext h)
  let m : ℕ := orderOf u
  have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hUm : U ^ m = 1 := by
    have h := congrArg Units.val (pow_orderOf_eq_one u)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    exact h
  have hUinvm : U_inv ^ m = 1 := by
    have h1 : (u⁻¹) ^ m = 1 := by rw [inv_pow, pow_orderOf_eq_one, inv_one]
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    exact h2
  have hpow_map : ∀ (P : Matrix (Fin n) (Fin n) ℤ),
      (P ^ m).map φ = (P.map φ) ^ m := fun P => by
    change φ.mapMatrix (P ^ m) = (φ.mapMatrix P) ^ m
    exact map_pow _ P m
  have hdvd_off : ∀ (P : Matrix (Fin n) (Fin n) ℤ), (P.map φ) ^ m = 1 →
      ∀ i j : Fin n, i ≠ j → (q i : ℤ) ∣ (P ^ m) i j := by
    intro P hPm i j hij
    have h0 : φ ((P ^ m) i j) = 0 := by
      have := congrFun (congrFun (hpow_map P ▸ hPm) i) j
      simpa [Matrix.one_apply, hij] using this
    have hL_dvd : (L : ℤ) ∣ (P ^ m) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp h0
    have hq_dvd : (q i : ℤ) ∣ (L : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    exact dvd_trans hq_dvd hL_dvd
  have hiter_lin : ∀ (B : g ≃ₗ⁅ℚ⁆ g) (k : ℕ) (x : g),
      (B^[k]) x = ((B : g →ₗ[ℚ] g) ^ k) x := by
    intro B k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ih]
      rfl
  have htoMat_pow : ∀ (B : g ≃ₗ⁅ℚ⁆ g) (P : Matrix (Fin n) (Fin n) ℤ),
      LinearMap.toMatrix b b (B : g →ₗ[ℚ] g) = P.map (algebraMap ℤ ℚ) →
      LinearMap.toMatrix b b ((B : g →ₗ[ℚ] g) ^ m) = (P ^ m).map (algebraMap ℤ ℚ) := by
    intro B P hBP
    rw [← LinearMap.toMatrix_pow, hBP]
    change ((algebraMap ℤ ℚ).mapMatrix P) ^ m = (algebraMap ℤ ℚ).mapMatrix (P ^ m)
    exact (map_pow _ P m).symm
  have hpres : ∀ (B : g ≃ₗ⁅ℚ⁆ g) (P : Matrix (Fin n) (Fin n) ℤ),
      LinearMap.toMatrix b b (B : g →ₗ[ℚ] g) = P.map (algebraMap ℤ ℚ) →
      (P.map φ) ^ m = 1 →
      ∀ x ∈ diagSublattice b (fun i => (q i : ℚ)),
        (B^[m]) x ∈ diagSublattice b (fun i => (q i : ℚ)) := by
    intro B P hBP hPm x hx
    rw [mem_diagSublattice_iff_repr] at hx ⊢
    choose z hz using hx
    intro i
    have hterm : ∀ j : Fin n, ∃ c : ℤ,
        ((P ^ m) i j : ℚ) * ((q j : ℚ) * (z j : ℚ)) = (q i : ℚ) * (c : ℚ) := by
      intro j
      by_cases hij : i = j
      · subst hij
        refine ⟨(P ^ m) i i * z i, ?_⟩
        push_cast; ring
      · obtain ⟨d, hd⟩ := hdvd_off P hPm i j hij
        refine ⟨d * (q j : ℤ) * z j, ?_⟩
        rw [hd]; push_cast; ring
    choose c hc using hterm
    refine ⟨∑ j : Fin n, c j, ?_⟩
    rw [hiter_lin B m x]
    have hmulVec := congrFun (LinearMap.toMatrix_mulVec_repr b b ((B : g →ₗ[ℚ] g) ^ m) x) i
    rw [htoMat_pow B P hBP] at hmulVec
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one] at hmulVec
    rw [← hmulVec]
    simp only [hz, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simpa using hc j
  refine ⟨m, hm_pos, ?_⟩
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    exact hpres A M_Z hmat hUm y hy
  · intro hx
    refine ⟨(A.symm^[m]) x, hpres A.symm M_Z_inv hmat_inv hUinvm x hx, ?_⟩
    have hcancel : ∀ k : ℕ, (A^[k]) ((A.symm^[k]) x) = x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', A.apply_symm_apply, ih]
    exact hcancel m

lemma part4_hyperbolic_no_fixed_nonzero {n : ℕ} {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (b : Module.Basis (Fin n) ℚ g) (A : g ≃ₗ⁅ℚ⁆ g) (hHyp : IsHyperbolic b A)
    (q : Fin n → ℚ) (hq : q ≠ 0) (m : ℕ) (hm : 0 < m) :
    ((LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)) ^ m) *ᵥ q ≠ q := by
  intro hfix
  let MC : Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)).map (algebraMap ℚ ℂ)
  let v₀ : Fin n → ℂ := fun i => (q i : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply hq; ext i
    have hi : (q i : ℂ) = 0 := congrFun h0 i
    exact Rat.cast_eq_zero.mp hi
  have hMCm : (MC ^ m - 1) *ᵥ v₀ = 0 := by
    have hpow : MC ^ m = ((LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)) ^ m).map (algebraMap ℚ ℂ) := by
      change ((algebraMap ℚ ℂ).mapMatrix _) ^ m = (algebraMap ℚ ℂ).mapMatrix _
      exact (map_pow _ _ m).symm
    have hmul : (MC ^ m) *ᵥ v₀ = v₀ := by
      rw [hpow]
      ext i
      have hi := congrFun hfix i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, v₀] at hi ⊢
      have hcast := congrArg (algebraMap ℚ ℂ) hi
      simpa [map_sum, map_mul] using hcast
    rw [Matrix.sub_mulVec, hmul, Matrix.one_mulVec, sub_self]
  let f : Polynomial ℂ := Polynomial.X ^ m - 1
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hm)
  have hsplits : Polynomial.Splits f := IsAlgClosed.splits f
  obtain ⟨rs, hrs⟩ := Polynomial.splits_iff_exists_multiset.mp hsplits
  rw [hmonic.leadingCoeff, map_one, one_mul] at hrs
  have hroot_norm : ∀ r ∈ rs, ‖r‖ = 1 := by
    intro r hr
    have hev : Polynomial.eval r f = 0 := by
      rw [hrs, Polynomial.eval_multiset_prod]
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      exact ⟨Polynomial.X - Polynomial.C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩
    have hrm : r ^ m = 1 := by
      have : r ^ m - 1 = 0 := by simpa [f] using hev
      exact sub_eq_zero.mp this
    have hnm : ‖r‖ ^ m = 1 := by rw [← norm_pow, hrm, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_one₀ (norm_nonneg r) hlt (Nat.ne_of_gt hm); linarith
    · have := one_lt_pow₀ hgt (Nat.ne_of_gt hm); linarith
  let l : List ℂ := rs.toList
  have hl_mem : ∀ r ∈ l, ‖r‖ = 1 := fun r hr => hroot_norm r (Multiset.mem_toList.mp hr)
  have hl_prod : (l.map fun r => Polynomial.X - Polynomial.C r).prod = f := by
    rw [hrs, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have haeval : (l.map fun r => MC - r • (1 : Matrix (Fin n) (Fin n) ℂ)).prod = MC ^ m - 1 := by
    have h1 : Polynomial.aeval MC f = MC ^ m - 1 := by simp [f]
    have h2 : Polynomial.aeval MC ((l.map fun r => Polynomial.X - Polynomial.C r).prod) =
        (l.map fun r => MC - r • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left; intro r _
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← h1, ← hl_prod, h2]
  have hprod_zero : (l.map fun r => MC - r • (1 : Matrix (Fin n) (Fin n) ℂ)).prod *ᵥ v₀ = 0 := by
    rw [haeval, hMCm]
  have hex_eig : ∀ (ms : List ℂ), (∀ r ∈ ms, ‖r‖ = 1) →
      ∀ v : Fin n → ℂ, v ≠ 0 →
        (ms.map fun r => MC - r • (1 : Matrix (Fin n) (Fin n) ℂ)).prod *ᵥ v = 0 →
      ∃ r : ℂ, ‖r‖ = 1 ∧ ∃ w : Fin n → ℂ, w ≠ 0 ∧ MC *ᵥ w = r • w := by
    intro ms
    induction ms with
    | nil =>
      intro _ v hv h0
      simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec] at h0
      exact absurd h0 hv
    | cons r ms ih =>
      intro hnorm v hv h0
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec] at h0
      let w := (ms.map fun a => MC - a • (1 : Matrix (Fin n) (Fin n) ℂ)).prod *ᵥ v
      by_cases hw : w = 0
      · exact ih (fun a ha => hnorm a (List.mem_cons_of_mem r ha)) v hv hw
      · refine ⟨r, hnorm r (List.mem_cons_self), w, hw, ?_⟩
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
        exact sub_eq_zero.mp h0
  obtain ⟨r, hr, w, hw, heig⟩ := hex_eig l hl_mem v₀ hv₀_ne hprod_zero
  exact hHyp r w hw heig hr

theorem main_proved :
    ∀ (n : ℕ) (g : Type) [LieRing g] [LieAlgebra ℚ g]
      (b : Module.Basis (Fin n) ℚ g) (s : ℕ),
      LieModule.lowerCentralSeries ℚ g g s = ⊥ →
      ((∀ x y z : g, bch s (bch s x y) z = bch s x (bch s y z)) ∧
       (∀ x : g, bch s x 0 = x ∧ bch s 0 x = x) ∧
       (∀ x : g, bch s x (-x) = 0 ∧ bch s (-x) x = 0) ∧
       (∀ x y z : Fin n → ℝ,
          realBCH b s (realBCH b s x y) z = realBCH b s x (realBCH b s y z)) ∧
       (∀ x : Fin n → ℝ, realBCH b s x 0 = x ∧ realBCH b s 0 x = x) ∧
       (∀ x : Fin n → ℝ, realBCH b s x (-x) = 0 ∧ realBCH b s (-x) x = 0) ∧
       ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => realBCH b s p.1 p.2) ∧
       ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => -x)) ∧
      (∃ M : ℕ, 0 < M ∧
        let q : Fin n → ℚ := fun _ => (M : ℚ)
        let Γ₀ : Set g := diagSublattice b q
        let Γ_ℝ : Set (Fin n → ℝ) := realEmbed b '' Γ₀
        Γ₀ ⊆ coordLattice b ∧
        IsIntLieSubalgebra Γ₀ ∧
        IsBCHSubgroup s Γ₀ ∧
        IsRealBCHSubgroup b s Γ_ℝ ∧
        DiscreteTopology Γ_ℝ ∧
        CompactSpace (Quot (nilmanifoldRel b s Γ_ℝ)) ∧
        ∀ A : g ≃ₗ⁅ℚ⁆ g, HasIntUnimodularMatrix b A →
          A '' Γ₀ = Γ₀ ∧
          ContDiff ℝ (⊤ : ℕ∞) (realAuto b A) ∧
          ContDiff ℝ (⊤ : ℕ∞) (realAuto b A.symm) ∧
          (∀ x : Fin n → ℝ, realAuto b A (realAuto b A.symm x) = x) ∧
          (∀ x : Fin n → ℝ, realAuto b A.symm (realAuto b A x) = x) ∧
          (∀ x y : Fin n → ℝ,
            realAuto b A (realBCH b s x y) = realBCH b s (realAuto b A x) (realAuto b A y)) ∧
          realAuto b A '' Γ_ℝ = Γ_ℝ ∧
          ∃ fA : Homeomorph (Quot (nilmanifoldRel b s Γ_ℝ)) (Quot (nilmanifoldRel b s Γ_ℝ)),
            ∀ x : Fin n → ℝ, fA (Quot.mk _ x) = Quot.mk _ (realAuto b A x)) ∧
      (∀ (q : Fin n → ℕ), (∀ i, 0 < q i) →
        ∀ A : g ≃ₗ⁅ℚ⁆ g, HasIntUnimodularMatrix b A →
          ∃ m : ℕ, 0 < m ∧
            (A^[m]) '' diagSublattice b (fun i => (q i : ℚ)) =
              diagSublattice b (fun i => (q i : ℚ))) ∧
      (∀ A : g ≃ₗ⁅ℚ⁆ g, IsHyperbolic b A →
        ∀ (q : Fin n → ℚ), q ≠ 0 → ∀ m : ℕ, 0 < m →
          ((LinearMap.toMatrix b b (A : g →ₗ[ℚ] g)) ^ m) *ᵥ q ≠ q) := by
  intro n g _ _ b s hs
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := realBCH_group_and_smooth b s hs
  refine ⟨⟨bch_assoc hs, fun x => ⟨bch_zero_right hs x, bch_zero_left hs x⟩,
      fun x => ⟨bch_neg_right hs x, bch_neg_left hs x⟩, hR1, hR2, hR3, hR4, hR5⟩,
    part2_uniform_lattice b s hs,
    part3_arbitrary_diag_sublattice b,
    part4_hyperbolic_no_fixed_nonzero b⟩

end MO164460Proof

theorem OMA.solution : type_of% @OMA.S_mo_164460.main :=
  MO164460Proof.main_proved
