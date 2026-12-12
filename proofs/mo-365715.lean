import OMAStatements.S_mo_365715
import Mathlib
-- Credit: @pankajarm

namespace X188w3A

lemma iter_contr {X : Type} (d : X → X → ℝ) (T : X → X) (lam : ℝ) (hl : 0 ≤ lam)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) :
    ∀ k : ℕ, ∀ x y, d (T^[k] x) (T^[k] y) ≤ lam ^ k * d x y := by
  intro k
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
    intro x y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    calc d (T^[k] (T x)) (T^[k] (T y)) ≤ lam ^ k * d (T x) (T y) := ih _ _
      _ ≤ lam ^ k * (lam * d x y) := mul_le_mul_of_nonneg_left (hT x y) (pow_nonneg hl k)
      _ = lam ^ (k+1) * d x y := by ring

lemma fix_bound {X : Type} (d : X → X → ℝ) (T : X → X) (lam : ℝ) (hl : 0 ≤ lam)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) (x₀ xstar : X) (hx : T xstar = xstar)
    (m : ℕ) : d (T^[m] x₀) xstar ≤ lam ^ m * d x₀ xstar := by
  have h := iter_contr d T lam hl hT m x₀ xstar
  rwa [Function.iterate_fixed hx] at h

lemma cauchy_sum {X : Type} (d : X → X → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (hd0 : ∀ x y, 0 ≤ d x y) (hdd : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (T : X → X) (lam : ℝ) (hl : 0 ≤ lam)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) (x₀ : X) :
    ∀ k m : ℕ, d (T^[m] x₀) (T^[m + k] x₀) ≤
      s * lam ^ m * (∑ j ∈ Finset.range k, (s * lam) ^ j) * d x₀ (T x₀) := by
  intro k
  induction k with
  | zero => intro m; simp [hdd]
  | succ k ih =>
    intro m
    have h1 : d (T^[m] x₀) (T^[m+1] x₀) ≤ lam ^ m * d x₀ (T x₀) := by
      have := iter_contr d T lam hl hT m x₀ (T x₀)
      rwa [← Function.iterate_succ_apply T m x₀] at this
    have h2 := ih (m+1)
    have e : m + 1 + k = m + (k+1) := by omega
    rw [e] at h2
    have hD := hd0 x₀ (T x₀)
    calc d (T^[m] x₀) (T^[m + (k+1)] x₀)
        ≤ s * (d (T^[m] x₀) (T^[m+1] x₀) + d (T^[m+1] x₀) (T^[m + (k+1)] x₀)) := htri _ _ _
      _ ≤ s * (lam ^ m * d x₀ (T x₀) +
            s * lam ^ (m+1) * (∑ j ∈ Finset.range k, (s * lam) ^ j) * d x₀ (T x₀)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
      _ = s * lam ^ m * (1 + (s * lam) * ∑ j ∈ Finset.range k, (s * lam) ^ j) * d x₀ (T x₀) := by
          ring
      _ = s * lam ^ m * (∑ j ∈ Finset.range (k+1), (s * lam) ^ j) * d x₀ (T x₀) := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          congr 2
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl; intro j _; ring

lemma cauchy_bound {X : Type} (d : X → X → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (hd0 : ∀ x y, 0 ≤ d x y) (hdd : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (T : X → X) (lam : ℝ) (hl : 0 ≤ lam) (hsl : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) (x₀ : X) (m n : ℕ) (hmn : m ≤ n) :
    d (T^[m] x₀) (T^[n] x₀) ≤ (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := cauchy_sum d s hs hd0 hdd htri T lam hl hT x₀ k m
  have hg : ∑ j ∈ Finset.range k, (s * lam) ^ j ≤ 1 / (1 - s * lam) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) (by positivity) hsl
    simpa using this
  have hpos : 0 < 1 - s * lam := by linarith
  have hA : 0 ≤ s * lam ^ m * d x₀ (T x₀) := by
    have := hd0 x₀ (T x₀); have := pow_nonneg hl m; positivity
  calc d (T^[m] x₀) (T^[m + k] x₀)
      ≤ s * lam ^ m * (∑ j ∈ Finset.range k, (s * lam) ^ j) * d x₀ (T x₀) := h
    _ = (s * lam ^ m * d x₀ (T x₀)) * (∑ j ∈ Finset.range k, (s * lam) ^ j) := by ring
    _ ≤ (s * lam ^ m * d x₀ (T x₀)) * (1 / (1 - s * lam)) :=
        mul_le_mul_of_nonneg_left hg hA
    _ = (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by field_simp

lemma pow_small (r C : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C * r ^ n < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity) hr1
  refine ⟨N, fun n hn => ?_⟩
  have h1 : r ^ n ≤ r ^ N := pow_le_pow_of_le_one hr0 hr1.le hn
  have h2 : C * r ^ n ≤ C * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans hN.le) hC
  have h3 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

lemma eq_of_small {a : ℝ} (h0 : 0 ≤ a) (h : ∀ ε > 0, a < ε) : a = 0 := by
  by_contra hne
  have := h a (lt_of_le_of_ne h0 (Ne.symm hne))
  linarith

theorem part1 : ∀ (X : Type) (d : X → X → ℝ) (s : ℝ),
      1 ≤ s →
      (∀ x y, 0 ≤ d x y) →
      (∀ x y, d x y = 0 ↔ x = y) →
      (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ s * (d x y + d y z)) →
      (∀ u : ℕ → X,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) →
        ∃ x : X, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε) →
      ∀ (T : X → X) (lam : ℝ),
        0 ≤ lam → lam < 1 →
        (∀ x y, d (T x) (T y) ≤ lam * d x y) →
        ∀ x₀ : X,
          ∃ xstar : X,
            T xstar = xstar ∧
            (∀ y : X, T y = y → y = xstar) ∧
            (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (T^[n] x₀) xstar < ε) := by
  intro X d s hs hd0 hdeq hsym htri hcomp T lam hl0 hl1 hT x₀
  have hdd : ∀ x, d x x = 0 := fun x => (hdeq x x).2 rfl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / s by positivity) hl1
  have hsk : s * lam ^ k < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hk; linarith
  have hlk0 : 0 ≤ lam ^ k := pow_nonneg hl0 k
  have hlk1 : lam ^ k < 1 := by
    have : lam ^ k ≤ s * lam ^ k := by nlinarith
    linarith
  set S := T^[k] with hS
  have hSc : ∀ x y, d (S x) (S y) ≤ lam ^ k * d x y := iter_contr d T lam hl0 hT k
  -- uniqueness of S-fixed points
  have huniq : ∀ a b, S a = a → S b = b → a = b := by
    intro a b ha hb
    have h := hSc a b
    rw [ha, hb] at h
    have h0 := hd0 a b
    have : d a b = 0 := by nlinarith
    exact (hdeq a b).1 this
  -- Cauchy sequence
  set u : ℕ → X := fun n => S^[n] x₀ with hu
  set C := s / (1 - s * lam ^ k) * d x₀ (S x₀) with hC
  have hC0 : 0 ≤ C := by
    have := hd0 x₀ (S x₀); have : 0 < 1 - s * lam ^ k := by linarith
    positivity
  have hcb : ∀ m n, m ≤ n → d (u m) (u n) ≤ C * (lam ^ k) ^ m := by
    intro m n hmn
    have := cauchy_bound d s hs hd0 hdd htri S (lam ^ k) hlk0 hsk hSc x₀ m n hmn
    calc d (u m) (u n) ≤ _ := this
      _ = C * (lam ^ k) ^ m := by rw [hC]; ring
  have hcau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := pow_small (lam ^ k) C hlk0 hlk1 hC0 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · exact lt_of_le_of_lt (hcb m n h) (hN m hm)
    · rw [hsym]; exact lt_of_le_of_lt (hcb n m h) (hN n hn)
  obtain ⟨y, hy⟩ := hcomp u hcau
  -- S y = y
  have hSy : S y = y := by
    have hz : d (S y) y = 0 := by
      apply eq_of_small (hd0 _ _)
      intro ε hε
      have hs0 : 0 < s := by linarith
      obtain ⟨N, hN⟩ := hy (ε / (2 * s)) (by positivity)
      have h1 := hN N le_rfl
      have h2 := hN (N+1) (by omega)
      have hu1 : u (N+1) = S (u N) := by
        simp only [hu]; rw [Function.iterate_succ_apply']
      have ht := htri (S y) (u (N+1)) y
      rw [hu1] at ht h2
      have hc := hSc y (u N)
      rw [hsym y (u N)] at hc
      have : lam ^ k * d (u N) y ≤ d (u N) y := by
        have := hd0 (u N) y; nlinarith
      have h3 : d (S y) (S (u N)) + d (S (u N)) y < ε / s := by
        have : ε / (2 * s) + ε / (2 * s) = ε / s := by field_simp; ring
        linarith
      calc d (S y) y ≤ s * (d (S y) (S (u N)) + d (S (u N)) y) := ht
        _ < s * (ε / s) := mul_lt_mul_of_pos_left h3 hs0
        _ = ε := by field_simp
    exact (hdeq _ _).1 hz
  have hTy : T y = y := by
    apply huniq
    · show T^[k] (T y) = T y
      rw [← Function.iterate_succ_apply T k y, Function.iterate_succ_apply']
      exact congrArg T hSy
    · exact hSy
  refine ⟨y, hTy, ?_, ?_⟩
  · intro z hz
    apply huniq z y _ hSy
    exact Function.iterate_fixed hz k
  · intro ε hε
    obtain ⟨N, hN⟩ := pow_small lam (d x₀ y) hl0 hl1 (hd0 _ _) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := fix_bound d T lam hl0 hT x₀ y hTy n
    have := hN n hn
    nlinarith

end X188w3A

open X188w3A in
theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro X d s hs hd0 hdd htri T lam hl hsl hT
    exact ⟨fun x₀ m n hmn => cauchy_bound d s hs hd0 hdd htri T lam hl hsl hT x₀ m n hmn,
      fun x₀ xstar hx m => fix_bound d T lam hl hT x₀ xstar hx m⟩
  · intro d₂
    refine ⟨fun x y => sq_nonneg _, fun x y => ?_, fun x y => by simp only [d₂]; ring,
      fun x y z => by simp only [d₂]; nlinarith [sq_nonneg (x - 2*y + z)], fun s hs => ?_⟩
    · simp only [d₂]; constructor
      · intro h; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linarith
      · intro h; subst h; ring
    · simp only [d₂]; norm_num; linarith
  · refine ⟨?_, fun x y => by ring, fun x => by linarith⟩
    intro X d s hs hd0 hdeq hsym htri u x y hx hy
    apply (hdeq x y).1
    apply eq_of_small (hd0 _ _)
    intro ε hε
    obtain ⟨N1, h1⟩ := hx (ε / (2 * s)) (by positivity)
    obtain ⟨N2, h2⟩ := hy (ε / (2 * s)) (by positivity)
    have a := h1 (max N1 N2) (le_max_left _ _)
    have b := h2 (max N1 N2) (le_max_right _ _)
    have t := htri x (u (max N1 N2)) y
    rw [hsym x (u (max N1 N2))] at t
    have h3 : d (u (max N1 N2)) x + d (u (max N1 N2)) y < ε / s := by
      have : ε / (2 * s) + ε / (2 * s) = ε / s := by field_simp; ring
      linarith
    calc d x y ≤ _ := t
      _ < s * (ε / s) := mul_lt_mul_of_pos_left h3 hs
      _ = ε := by field_simp
