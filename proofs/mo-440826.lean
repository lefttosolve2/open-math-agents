import OMAStatements.S_mo_440826
import Mathlib

namespace OMA.S_mo_440826.Proof

open OMA.S_mo_440826
open scoped BigOperators
open Filter Topology

/-! ### 1. Exactness of `strips` and `largest` -/

lemma height_sub_le_weightedDist {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (s : Signs k) (x y : Site k) :
    height a s x - height a s y ≤ weightedDist a x y := by
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hai : 0 ≤ a i := le_of_lt (ha i)
  cases s i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : (y i : ℝ) - (x i : ℝ) ≤ |(x i : ℝ) - (y i : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  · simp only [↓reduceIte]
    have hle : (x i : ℝ) - (y i : ℝ) ≤ |(x i : ℝ) - (y i : ℝ)| := le_abs_self _
    nlinarith

lemma weightedDist_eq_height_sub {k : ℕ} (a : Fin k → ℝ) (x y : Site k) :
    weightedDist a x y =
      height a (fun i => decide (y i ≤ x i)) x - height a (fun i => decide (y i ≤ x i)) y := by
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i ≤ x i
  · simp only [h, decide_true, ↓reduceIte]
    have hle : (0 : ℝ) ≤ (x i : ℝ) - (y i : ℝ) := by
      have : (y i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h
      linarith
    rw [abs_of_nonneg hle]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : (x i : ℝ) - (y i : ℝ) ≤ 0 := by
      have : (x i : ℝ) ≤ (y i : ℝ) := by exact_mod_cast le_of_not_ge h
      linarith
    rw [abs_of_nonpos hlt]; ring

lemma zero_mem_box {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 ≤ d) :
    (0 : Site k) ∈ box a d := by
  unfold box
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  exact ⟨le_rfl, Int.floor_nonneg.mpr (div_nonneg hd (le_of_lt (ha i)))⟩

lemma admissible_strips {k : ℕ} (a : Fin k → ℝ) (d : ℝ) (w : Signs k → Site k) :
    Admissible a d (strips a d w) := by
  intro x hx y hy
  classical
  unfold strips at hx hy
  rw [Finset.mem_filter] at hx hy
  rw [weightedDist_eq_height_sub]
  set s : Signs k := fun i => decide (y i ≤ x i)
  have h1 := (hx.2 s).2
  have h2 := (hy.2 s).1
  linarith

lemma exists_optimal_strips {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 ≤ d) :
    ∃ w ∈ candidates a d, Admissible a d (strips a d w) ∧ (strips a d w).card = largest a d := by
  have hne : (candidates a d).Nonempty := by
    refine ⟨fun _ => (0 : Site k), ?_⟩
    unfold candidates
    rw [Fintype.mem_piFinset]
    intro _; exact zero_mem_box a ha hd
  rcases Finset.exists_mem_eq_sup (candidates a d) hne (fun w => (strips a d w).card) with ⟨w, hw, hmax⟩
  exact ⟨w, hw, admissible_strips a d w, hmax.symm⟩

lemma card_le_largest {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {d : ℝ} (_hd : 0 ≤ d)
    (S : Finset (Site k)) (hS : Admissible a d S) : S.card ≤ largest a d := by
  classical
  by_cases hne : S.Nonempty
  · let m : Site k := fun i => (S.image (fun x => x i)).min' (hne.image _)
    let S' : Finset (Site k) := S.image (fun x => fun i => x i - m i)
    have hcard : S'.card = S.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      funext i
      have hi : x i - m i = y i - m i := congr_fun hxy i
      omega
    have hS'_ne : S'.Nonempty := hne.image _
    have hS'_adm : Admissible a d S' := by
      intro x' hx' y' hy'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      have hdist : weightedDist a (fun i => x i - m i) (fun i => y i - m i) = weightedDist a x y := by
        unfold weightedDist
        apply Finset.sum_congr rfl
        intro i _
        push_cast; ring_nf
      rw [hdist]
      exact hS x hx y hy
    have hS'_box : S' ⊆ box a d := by
      intro x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      unfold box
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hm_le : m i ≤ x i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
      have hm_mem : m i ∈ S.image (fun z => z i) := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hm_mem with ⟨y, hy, hyi⟩
      have hxy : weightedDist a x y ≤ d := hS x hx y hy
      have hterm : a i * |(x i : ℝ) - (y i : ℝ)| ≤ weightedDist a x y := by
        unfold weightedDist
        exact Finset.single_le_sum (f := fun j => a j * |(x j : ℝ) - (y j : ℝ)|)
          (fun j _ => mul_nonneg (le_of_lt (ha j)) (abs_nonneg _)) (Finset.mem_univ i)
      have hsub : ((x i - m i : ℤ) : ℝ) ≤ d / a i := by
        rw [le_div_iff₀ (ha i)]
        have h1 : (0 : ℝ) ≤ (x i : ℝ) - (y i : ℝ) := by
          have : y i ≤ x i := hyi.symm ▸ hm_le
          have : (y i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast this
          linarith
        have h2 : ((x i - m i : ℤ) : ℝ) = (x i : ℝ) - (y i : ℝ) := by
          rw [← hyi]; push_cast; ring
        rw [abs_of_nonneg h1] at hterm
        rw [h2]
        nlinarith
      exact ⟨by omega, Int.le_floor.mpr hsub⟩
    let w : Signs k → Site k := fun s =>
      Classical.choose (Finset.exists_min_image S' (fun x => height a s x) hS'_ne)
    have hw_spec : ∀ s, w s ∈ S' ∧ ∀ x ∈ S', height a s (w s) ≤ height a s x := fun s =>
      Classical.choose_spec (Finset.exists_min_image S' (fun x => height a s x) hS'_ne)
    have hw_cand : w ∈ candidates a d := by
      unfold candidates
      rw [Fintype.mem_piFinset]
      intro s
      exact hS'_box (hw_spec s).1
    have hsub : S' ⊆ strips a d w := by
      intro x hx
      unfold strips
      rw [Finset.mem_filter]
      refine ⟨hS'_box hx, fun s => ⟨(hw_spec s).2 x hx, ?_⟩⟩
      have h1 := height_sub_le_weightedDist a ha s x (w s)
      have h2 := hS'_adm x hx (w s) (hw_spec s).1
      linarith
    calc S.card = S'.card := hcard.symm
      _ ≤ (strips a d w).card := Finset.card_le_card hsub
      _ ≤ largest a d := Finset.le_sup (f := fun w => (strips a d w).card) hw_cand
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 2. Counting nonneg integer points in a weighted simplex (telescoping bounds) -/

lemma pow_succ_sub_lower (k : ℕ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    ((k + 1 : ℕ) : ℝ) * h * u ^ k ≤ (u + h) ^ (k + 1) - u ^ (k + 1) := by
  have hsum : (u + h) ^ (k + 1) - u ^ (k + 1) =
      h * ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j) := by
    have := geom_sum₂_mul (u + h) u (k + 1)
    have hsub : u + h - u = h := by ring
    rw [hsub, mul_comm] at this
    exact this.symm
  rw [hsum]
  have hle : ((k + 1 : ℕ) : ℝ) * u ^ k ≤ ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j) := by
    calc ((k + 1 : ℕ) : ℝ) * u ^ k
        = ∑ _j ∈ Finset.range (k + 1), u ^ k := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : u ^ j ≤ (u + h) ^ j := pow_le_pow_left₀ hu (by linarith) j
          calc u ^ k = u ^ j * u ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
            _ ≤ (u + h) ^ j * u ^ (k - j) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hu _)
  nlinarith

lemma pow_succ_sub_upper (k : ℕ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    (u + h) ^ (k + 1) - u ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * h * (u + h) ^ k := by
  have hsum : (u + h) ^ (k + 1) - u ^ (k + 1) =
      h * ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j) := by
    have := geom_sum₂_mul (u + h) u (k + 1)
    have hsub : u + h - u = h := by ring
    rw [hsub, mul_comm] at this
    exact this.symm
  rw [hsum]
  have hle : ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j) ≤ ((k + 1 : ℕ) : ℝ) * (u + h) ^ k := by
    calc ∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j)
        ≤ ∑ _j ∈ Finset.range (k + 1), (u + h) ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : u ^ (k - j) ≤ (u + h) ^ (k - j) := pow_le_pow_left₀ hu (by linarith) (k - j)
          calc (u + h) ^ j * u ^ (k - j)
              ≤ (u + h) ^ j * (u + h) ^ (k - j) := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
            _ = (u + h) ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      _ = ((k + 1 : ℕ) : ℝ) * (u + h) ^ k := by simp
  nlinarith

noncomputable def simplexNat {k : ℕ} (a : Fin k → ℝ) (R : ℝ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun i => Finset.range (Nat.floor (R / a i) + 1)).filter
    fun m => ∑ i, a i * (m i : ℝ) ≤ R

lemma mem_simplexNat {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {R : ℝ} (_hR : 0 ≤ R)
    (m : Fin k → ℕ) :
    m ∈ simplexNat a R ↔ ∑ i, a i * (m i : ℝ) ≤ R := by
  classical
  unfold simplexNat
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hterm : a i * (m i : ℝ) ≤ R :=
      le_trans (Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (ha j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)) hsum
    exact Nat.le_floor ((le_div_iff₀ (ha i)).mpr (by linarith))

lemma simplexNat_card_succ {k : ℕ} (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    (simplexNat a R).card =
      ∑ m ∈ Finset.range (Nat.floor (R / a 0) + 1),
        (simplexNat (fun i : Fin k => a i.succ) (R - a 0 * (m : ℝ))).card := by
  classical
  let N := Nat.floor (R / a 0)
  have hbi : simplexNat a R =
      (Finset.range (N + 1)).biUnion (fun m =>
        (simplexNat (fun i : Fin k => a i.succ) (R - a 0 * (m : ℝ))).image (Fin.cons m)) := by
    ext x
    rw [mem_simplexNat a ha hR, Finset.mem_biUnion]
    constructor
    · intro hx
      have h0le : a 0 * (x 0 : ℝ) ≤ R :=
        le_trans (Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (ha j)) (Nat.cast_nonneg _)) (Finset.mem_univ 0)) hx
      have hx0 : x 0 < N + 1 := Nat.lt_succ_iff.mpr (Nat.le_floor ((le_div_iff₀ (ha 0)).mpr (by linarith)))
      refine ⟨x 0, Finset.mem_range.mpr hx0, Finset.mem_image.mpr ⟨Fin.tail x, ?_, Fin.cons_self_tail x⟩⟩
      rw [mem_simplexNat _ (fun i => ha i.succ) (by linarith)]
      rw [Fin.sum_univ_succ] at hx
      simp only [Fin.tail]
      linarith
    · rintro ⟨m, hm, hx⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hm_le : (m : ℝ) ≤ R / a 0 :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          (Nat.floor_le (div_nonneg hR (le_of_lt (ha 0))))
      have hma : a 0 * (m : ℝ) ≤ R := by
        have := (le_div_iff₀ (ha 0)).mp hm_le; linarith
      rw [mem_simplexNat _ (fun i => ha i.succ) (by linarith)] at hy
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.card_image_of_injective
    intro y₁ y₂ hy
    funext i
    have := congr_fun hy i.succ
    simpa using this
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, h2⟩
    have := congr_fun h2 0
    simp at this
    exact hne this.symm

lemma simplexNat_card_bounds : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) →
    ∀ R : ℝ, 0 ≤ R →
      R ^ k / ((k.factorial : ℝ) * ∏ i, a i) ≤ ((simplexNat a R).card : ℝ) ∧
      ((simplexNat a R).card : ℝ) ≤ (R + ∑ i, a i) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by
  intro k
  induction k with
  | zero =>
    intro a _ R hR
    have hcard : (simplexNat a R).card = 1 := by
      have h1 : simplexNat a R = Finset.univ := by
        ext x
        rw [mem_simplexNat a (fun i => Fin.elim0 i) hR]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_univ, iff_true]
        exact hR
      rw [h1, Finset.card_univ, Fintype.card_unique]
    simp [hcard]
  | succ k ih =>
    intro a ha R hR
    set a' : Fin k → ℝ := fun i => a i.succ
    have ha' : ∀ i, 0 < a' i := fun i => ha i.succ
    have hprod_pos : 0 < ∏ i, a' i := Finset.prod_pos (fun i _ => ha' i)
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have ha0 : 0 < a 0 := ha 0
    set N := Nat.floor (R / a 0)
    have hN_le : a 0 * (N : ℝ) ≤ R := by
      have := (le_div_iff₀ ha0).mp (Nat.floor_le (div_nonneg hR (le_of_lt ha0))); linarith
    have hN_gt : R < a 0 * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ ha0).mp (Nat.lt_floor_add_one (R / a 0)); linarith
    have hsplit : ((simplexNat a R).card : ℝ) =
        ∑ m ∈ Finset.range (N + 1), ((simplexNat a' (R - a 0 * (m : ℝ))).card : ℝ) := by
      rw [simplexNat_card_succ a ha hR]; push_cast; rfl
    have hfac_succ : (((k + 1).factorial : ℕ) : ℝ) * ∏ i, a i =
        ((k + 1 : ℕ) : ℝ) * a 0 * ((k.factorial : ℝ) * ∏ i, a' i) := by
      rw [Nat.factorial_succ, Fin.prod_univ_succ]
      push_cast; ring
    have hsum_succ : R + ∑ i, a i = (R + ∑ i, a' i) + a 0 := by
      rw [Fin.sum_univ_succ]; ring
    constructor
    · -- Lower bound
      have h1 : ∑ m ∈ Finset.range (N + 1), (R - a 0 * (m : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a' i) ≤
          ((simplexNat a R).card : ℝ) := by
        rw [hsplit]
        apply Finset.sum_le_sum
        intro m hm
        have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact (ih a' ha' (R - a 0 * (m : ℝ)) (by nlinarith)).1
      rw [← Finset.sum_div] at h1
      have htel : R ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * a 0 * ∑ m ∈ Finset.range (N + 1), (R - a 0 * (m : ℝ)) ^ k := by
        have hstep : ∀ m ∈ Finset.range N,
            (R - a 0 * (m : ℝ)) ^ (k + 1) - (R - a 0 * ((m + 1 : ℕ) : ℝ)) ^ (k + 1) ≤
              ((k + 1 : ℕ) : ℝ) * a 0 * (R - a 0 * (m : ℝ)) ^ k := by
          intro m hm
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Finset.mem_range.mp hm
          have hu : 0 ≤ R - a 0 * ((m + 1 : ℕ) : ℝ) := by nlinarith
          have heq : (R - a 0 * ((m + 1 : ℕ) : ℝ)) + a 0 = R - a 0 * (m : ℝ) := by push_cast; ring
          have hup := pow_succ_sub_upper k hu (le_of_lt ha0)
          rwa [heq] at hup
        have hsum_tel : R ^ (k + 1) - (R - a 0 * (N : ℝ)) ^ (k + 1) ≤
            ((k + 1 : ℕ) : ℝ) * a 0 * ∑ m ∈ Finset.range N, (R - a 0 * (m : ℝ)) ^ k := by
          rw [Finset.mul_sum]
          have hts := Finset.sum_range_sub' (fun m => (R - a 0 * (m : ℝ)) ^ (k + 1)) N
          simp only [Nat.cast_zero, mul_zero, sub_zero] at hts
          rw [← hts]
          exact Finset.sum_le_sum hstep
        have hlast : (R - a 0 * (N : ℝ)) ^ (k + 1) ≤
            ((k + 1 : ℕ) : ℝ) * a 0 * (R - a 0 * (N : ℝ)) ^ k := by
          have hrem0 : 0 ≤ R - a 0 * (N : ℝ) := by linarith
          have hrem1 : R - a 0 * (N : ℝ) ≤ a 0 := by linarith
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          rw [pow_succ']
          have hpow0 : 0 ≤ (R - a 0 * (N : ℝ)) ^ k := pow_nonneg hrem0 k
          have hrem2 : R - a 0 * (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * a 0 := by nlinarith
          exact mul_le_mul_of_nonneg_right hrem2 hpow0
        rw [Finset.sum_range_succ, mul_add]
        linarith
      rw [hfac_succ, div_le_iff₀ (by positivity)]
      have h1' := (div_le_iff₀ (by positivity)).mp h1
      have hmul := mul_le_mul_of_nonneg_left h1' (show 0 ≤ ((k + 1 : ℕ) : ℝ) * a 0 by positivity)
      linarith
    · -- Upper bound
      set C := R + ∑ i, a' i
      have h1 : ((simplexNat a R).card : ℝ) ≤
          ∑ m ∈ Finset.range (N + 1), (C - a 0 * (m : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a' i) := by
        rw [hsplit]
        apply Finset.sum_le_sum
        intro m hm
        have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub := (ih a' ha' (R - a 0 * (m : ℝ)) (by nlinarith)).2
        have heq : R - a 0 * (m : ℝ) + ∑ i, a' i = C - a 0 * (m : ℝ) := by ring
        rwa [heq] at hsub
      rw [← Finset.sum_div] at h1
      have htel : ((k + 1 : ℕ) : ℝ) * a 0 * ∑ m ∈ Finset.range (N + 1), (C - a 0 * (m : ℝ)) ^ k ≤
          (C + a 0) ^ (k + 1) := by
        have hstep : ∀ m ∈ Finset.range (N + 1),
            ((k + 1 : ℕ) : ℝ) * a 0 * (C - a 0 * (m : ℝ)) ^ k ≤
              (C + a 0 - a 0 * (m : ℝ)) ^ (k + 1) - (C + a 0 - a 0 * ((m + 1 : ℕ) : ℝ)) ^ (k + 1) := by
          intro m hm
          have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hsum_nonneg : 0 ≤ ∑ i, a' i := Finset.sum_nonneg (fun i _ => le_of_lt (ha' i))
          have hu : 0 ≤ C - a 0 * (m : ℝ) := by dsimp only [C]; nlinarith
          have heq1 : (C - a 0 * (m : ℝ)) + a 0 = C + a 0 - a 0 * (m : ℝ) := by ring
          have heq2 : C + a 0 - a 0 * ((m + 1 : ℕ) : ℝ) = C - a 0 * (m : ℝ) := by push_cast; ring
          have hlo := pow_succ_sub_lower k hu (le_of_lt ha0)
          rw [heq2]
          rwa [heq1] at hlo
        rw [Finset.mul_sum]
        have hsum_le := Finset.sum_le_sum hstep
        have hts := Finset.sum_range_sub' (fun m => (C + a 0 - a 0 * (m : ℝ)) ^ (k + 1)) (N + 1)
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hts
        rw [hts] at hsum_le
        have hlast_nonneg : 0 ≤ (C + a 0 - a 0 * ((N + 1 : ℕ) : ℝ)) ^ (k + 1) := by
          apply pow_nonneg
          have hsum_nonneg : 0 ≤ ∑ i, a' i := Finset.sum_nonneg (fun i _ => le_of_lt (ha' i))
          dsimp only [C]; push_cast; linarith
        linarith
      rw [hfac_succ, hsum_succ, le_div_iff₀ (by positivity)]
      have h1' := (le_div_iff₀ (by positivity)).mp h1
      have hmul := mul_le_mul_of_nonneg_left h1' (show 0 ≤ ((k + 1 : ℕ) : ℝ) * a 0 by positivity)
      linarith

/-! ### 3. Lower bound on `largest a d` by averaging over `[0, M)^k` -/

lemma lower_bound_largest {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 ≤ d) :
    d ^ k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) := by
  classical
  have hprod_pos : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => ha i)
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  by_cases hd0 : d = 0
  · subst hd0
    cases k with
    | zero =>
      have h1 : (1 : ℕ) ≤ largest a 0 := by
        have hcard := card_le_largest a ha le_rfl {(0 : Site 0)} (by
          intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; simp [weightedDist])
        simpa using hcard
      simpa using h1
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), zero_div]
      exact Nat.cast_nonneg _
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    set S_a := ∑ i, a i
    have hM_bound : ∀ M : ℕ, 1 ≤ M → 2 * S_a ≤ (M : ℝ) * d →
        ((M : ℝ) * d - 2 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i) ≤
          (M : ℝ) ^ k * (largest a d : ℝ) := by
      intro M hM hMd
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      set R := ((M : ℝ) * d) / 2 - S_a
      have hR : 0 ≤ R := by dsimp only [R]; linarith
      let ball : Finset (Site k) :=
        (Finset.univ ×ˢ simplexNat a R).image fun p : Signs k × (Fin k → ℕ) =>
          fun i => if p.1 i then ((p.2 i + 1 : ℕ) : ℤ) else -((p.2 i + 1 : ℕ) : ℤ)
      have hball_card : ball.card = 2 ^ k * (simplexNat a R).card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        · rintro ⟨s₁, m₁⟩ ⟨s₂, m₂⟩ h
          have hs : s₁ = s₂ := by
            funext i
            have hi := congr_fun h i
            cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢ <;> omega
          subst hs
          congr 1
          funext i
          have hi := congr_fun h i
          cases h1 : s₁ i <;> simp [h1] at hi <;> omega
      have hball_norm : ∀ y ∈ ball, ∑ i, a i * |(y i : ℝ)| ≤ (M : ℝ) * d / 2 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨s, m⟩, hsm, rfl⟩
        have hm := (mem_simplexNat a ha hR m).mp (Finset.mem_product.mp hsm).2
        have hsum_eq : ∑ i, a i * |(((if s i then ((m i + 1 : ℕ) : ℤ) else -((m i + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| =
            (∑ i, a i * (m i : ℝ)) + S_a := by
          dsimp only [S_a]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          cases s i
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, abs_neg]
            push_cast
            rw [abs_of_nonneg (by positivity)]
            ring
          · simp only [↓reduceIte]
            push_cast
            rw [abs_of_nonneg (by positivity)]
            ring
        dsimp only
        rw [hsum_eq]
        dsimp only [R] at hm
        linarith
      -- Partition `ball` by residues mod M
      let rem (y : Site k) : Fin k → Fin M := fun i => ⟨(y i % (M : ℤ)).toNat, by
        have h1 : 0 ≤ y i % (M : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : y i % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega⟩
      let quo (y : Site k) : Site k := fun i => y i / (M : ℤ)
      have hpart : ball.card =
          ∑ u : Fin k → Fin M, (ball.filter (fun y => rem y = u)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfiber_le : ∀ u : Fin k → Fin M, (ball.filter (fun y => rem y = u)).card ≤ largest a d := by
        intro u
        let Su : Finset (Site k) := (ball.filter (fun y => rem y = u)).image quo
        have hinj : Set.InjOn quo (ball.filter (fun y => rem y = u) : Set (Site k)) := by
          intro y₁ hy₁ y₂ hy₂ hq
          have hr₁ := (Finset.mem_filter.mp hy₁).2
          have hr₂ := (Finset.mem_filter.mp hy₂).2
          funext i
          have hqi : y₁ i / (M : ℤ) = y₂ i / (M : ℤ) := congr_fun hq i
          have hri : (y₁ i % (M : ℤ)).toNat = (y₂ i % (M : ℤ)).toNat :=
            congr_arg Fin.val (congr_fun (hr₁.trans hr₂.symm) i)
          have h1 : 0 ≤ y₁ i % (M : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : 0 ≤ y₂ i % (M : ℤ) := Int.emod_nonneg _ (by omega)
          have hrm : y₁ i % (M : ℤ) = y₂ i % (M : ℤ) := by omega
          have hd1 := Int.mul_ediv_add_emod (y₁ i) (M : ℤ)
          have hd2 := Int.mul_ediv_add_emod (y₂ i) (M : ℤ)
          rw [← hd1, ← hd2, hqi, hrm]
        have hcard_eq : Su.card = (ball.filter (fun y => rem y = u)).card :=
          Finset.card_image_of_injOn hinj
        rw [← hcard_eq]
        apply card_le_largest a ha hd
        intro x₁ hx₁ x₂ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
        have hb₁ := (Finset.mem_filter.mp hy₁).1
        have hb₂ := (Finset.mem_filter.mp hy₂).1
        have hr₁ := (Finset.mem_filter.mp hy₁).2
        have hr₂ := (Finset.mem_filter.mp hy₂).2
        have hscaled : (M : ℝ) * weightedDist a (quo y₁) (quo y₂) = weightedDist a y₁ y₂ := by
          unfold weightedDist
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hri : (y₁ i % (M : ℤ)).toNat = (y₂ i % (M : ℤ)).toNat :=
            congr_arg Fin.val (congr_fun (hr₁.trans hr₂.symm) i)
          have h1 : 0 ≤ y₁ i % (M : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : 0 ≤ y₂ i % (M : ℤ) := Int.emod_nonneg _ (by omega)
          have hrm : y₁ i % (M : ℤ) = y₂ i % (M : ℤ) := by omega
          have hd1 := Int.mul_ediv_add_emod (y₁ i) (M : ℤ)
          have hd2 := Int.mul_ediv_add_emod (y₂ i) (M : ℤ)
          have hdiff : (y₁ i : ℝ) - (y₂ i : ℝ) = (M : ℝ) * ((quo y₁ i : ℝ) - (quo y₂ i : ℝ)) := by
            have : y₁ i - y₂ i = (M : ℤ) * (quo y₁ i - quo y₂ i) := by
              dsimp only [quo]; linarith [hd1, hd2, hrm]
            exact_mod_cast this
          rw [hdiff, abs_mul, abs_of_pos hM_pos]
          ring
        have htri : weightedDist a y₁ y₂ ≤ (∑ i, a i * |(y₁ i : ℝ)|) + (∑ i, a i * |(y₂ i : ℝ)|) := by
          unfold weightedDist
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          have habs : |(y₁ i : ℝ) - (y₂ i : ℝ)| ≤ |(y₁ i : ℝ)| + |(y₂ i : ℝ)| := abs_sub _ _
          have := ha i
          nlinarith
        have hbd1 := hball_norm y₁ hb₁
        have hbd2 := hball_norm y₂ hb₂
        nlinarith
      have hcard_le : (ball.card : ℝ) ≤ (M : ℝ) ^ k * (largest a d : ℝ) := by
        have h1 : ball.card ≤ M ^ k * largest a d := by
          calc ball.card = ∑ u : Fin k → Fin M, (ball.filter (fun y => rem y = u)).card := hpart
            _ ≤ ∑ _u : Fin k → Fin M, largest a d := Finset.sum_le_sum (fun u _ => hfiber_le u)
            _ = M ^ k * largest a d := by simp [Fintype.card_fin]
        exact_mod_cast h1
      have hsimp := (simplexNat_card_bounds k a ha R hR).1
      have h2R : 2 * R = (M : ℝ) * d - 2 * S_a := by dsimp only [R]; ring
      have hball_lower : ((M : ℝ) * d - 2 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (ball.card : ℝ) := by
        rw [hball_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← h2R, mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsimp (by positivity)
      exact le_trans hball_lower hcard_le
    -- Divide by M^k and take M → ∞
    have htend : Tendsto (fun M : ℕ => (d - 2 * S_a / (M : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a i))
        atTop (𝓝 (d ^ k / ((k.factorial : ℝ) * ∏ i, a i))) := by
      have h0 : Tendsto (fun M : ℕ => 2 * S_a / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun M : ℕ => d - 2 * S_a / (M : ℝ)) atTop (𝓝 (d - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      exact (h1.pow k).div_const _
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (Nat.ceil (2 * S_a / d)), fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hMd : 2 * S_a ≤ (M : ℝ) * d := by
      have h1 : 2 * S_a / d ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hM)
      exact (div_le_iff₀ hd_pos).mp h1
    have hbd := hM_bound M hM1 hMd
    have heq : (d - 2 * S_a / (M : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a i) =
        (((M : ℝ) * d - 2 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i)) / (M : ℝ) ^ k := by
      have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hsub : d - 2 * S_a / (M : ℝ) = ((M : ℝ) * d - 2 * S_a) / (M : ℝ) := by field_simp
      rw [hsub, div_pow, div_div, mul_comm ((M : ℝ) ^ k), ← div_div]
    rw [heq, div_le_iff₀ (pow_pos hM_pos k), mul_comm (largest a d : ℝ)]
    exact hbd

/-! ### 4. Upper bound on `largest a d` via discrete coordinate symmetrization -/

def flipCoord {k : ℕ} (i : Fin k) (x : Site k) : Site k := Function.update x i (-x i)

def SymIn {k : ℕ} (i : Fin k) (A : Finset (Site k)) : Prop :=
  ∀ x ∈ A, flipCoord i x ∈ A

noncomputable def symStep {k : ℕ} (j : Fin k) (A : Finset (Site k)) : Finset (Site k) := by
  classical
  let proj : Site k → Site k := fun x => Function.update x j 0
  let fiber : Site k → Finset ℤ := fun u => (A.filter (fun x => proj x = u)).image (fun x => x j)
  exact (A.image proj).biUnion fun u =>
    let r : ℤ := ((fiber u).card / 2 : ℕ)
    (Finset.Icc (-r) r).image fun t => Function.update u j t

lemma symStep_props {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {D : ℝ} (j : Fin k)
    (A : Finset (Site k)) (hA : Admissible a D A) :
    A.card ≤ (symStep j A).card ∧
    Admissible a (D + a j) (symStep j A) ∧
    SymIn j (symStep j A) ∧
    (∀ i : Fin k, i ≠ j → SymIn i A → SymIn i (symStep j A)) := by
  classical
  let proj : Site k → Site k := fun x => Function.update x j 0
  let fiber : Site k → Finset ℤ := fun u => (A.filter (fun x => proj x = u)).image (fun x => x j)
  let r : Site k → ℤ := fun u => ((fiber u).card / 2 : ℕ)
  have hproj_upd : ∀ (u : Site k) (t : ℤ), proj (Function.update u j t) = proj u := by
    intro u t; funext i; by_cases hij : i = j <;> simp [proj, hij]
  have hproj_idem : ∀ x : Site k, proj (proj x) = proj x := fun x => hproj_upd x 0
  have hupd_eq : ∀ x : Site k, Function.update (proj x) j (x j) = x := by
    intro x; funext i; by_cases hij : i = j <;> simp [proj, hij]
  have hfiber_card : ∀ u, (fiber u).card = (A.filter (fun x => proj x = u)).card := by
    intro u
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hpx := (Finset.mem_filter.mp hx).2
    have hpy := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    rw [← hupd_eq x, ← hupd_eq y, hpx, hpy, hxy]
  have hmem_sym : ∀ x : Site k, x ∈ symStep j A ↔ proj x ∈ A.image proj ∧ |x j| ≤ r (proj x) := by
    intro x
    unfold symStep
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hx⟩
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
      have hpu : proj (Function.update (proj y) j t) = proj y := by
        rw [hproj_upd, hproj_idem]
      rw [hpu]
      refine ⟨Finset.mem_image_of_mem _ hy, ?_⟩
      simp only [Function.update_self]
      rw [Finset.mem_Icc] at ht
      exact abs_le.mpr ht
    · rintro ⟨hu, hle⟩
      refine ⟨proj x, hu, Finset.mem_image.mpr ⟨x j, Finset.mem_Icc.mpr (abs_le.mp hle), hupd_eq x⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Card non-decreasing
    have hA_sum : A.card = ∑ u ∈ A.image proj, (fiber u).card := by
      have hpart : A = (A.image proj).biUnion (fun u => A.filter (fun x => proj x = u)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hx; exact ⟨proj x, ⟨x, hx, rfl⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun u _ => (hfiber_card u).symm)
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hS_sum : (symStep j A).card = ∑ u ∈ A.image proj, (Finset.Icc (-r u) (r u)).card := by
      unfold symStep
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro u _
        apply Finset.card_image_of_injective
        intro t₁ t₂ ht
        have := congr_fun ht j
        simpa using this
      · intro u₁ hu₁ u₂ hu₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨t₂, _, h2⟩
        rcases Finset.mem_image.mp hu₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨y₂, _, rfl⟩
        have h2' := congr_arg proj h2
        simp only [hproj_upd] at h2'
        exact hne h2'.symm
    rw [hA_sum, hS_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [Int.card_Icc]
    dsimp only [r]
    omega
  · -- Diameter bound
    intro x hx y hy
    rcases (hmem_sym x).mp hx with ⟨hux, hrx⟩
    rcases (hmem_sym y).mp hy with ⟨huy, hry⟩
    set u := proj x
    set v := proj y
    have hfu_ne : (fiber u).Nonempty := by
      rcases Finset.mem_image.mp hux with ⟨z, hz, hzu⟩
      exact ⟨z j, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzu⟩, rfl⟩⟩
    have hfv_ne : (fiber v).Nonempty := by
      rcases Finset.mem_image.mp huy with ⟨z, hz, hzv⟩
      exact ⟨z j, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzv⟩, rfl⟩⟩
    set au := (fiber u).min' hfu_ne
    set bu := (fiber u).max' hfu_ne
    set av := (fiber v).min' hfv_ne
    set bv := (fiber v).max' hfv_ne
    have hcu : ((fiber u).card : ℤ) ≤ bu - au + 1 := by
      have hsub : fiber u ⊆ Finset.Icc au bu := fun t ht =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
      have hle := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle
      have : au ≤ bu := Finset.min'_le _ _ (Finset.max'_mem _ hfu_ne)
      omega
    have hcv : ((fiber v).card : ℤ) ≤ bv - av + 1 := by
      have hsub : fiber v ⊆ Finset.Icc av bv := fun t ht =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
      have hle := Finset.card_le_card hsub
      rw [Int.card_Icc] at hle
      have : av ≤ bv := Finset.min'_le _ _ (Finset.max'_mem _ hfv_ne)
      omega
    have hmem_of_fiber : ∀ (w : Site k) (t : ℤ), t ∈ fiber w → Function.update w j t ∈ A := by
      intro w t ht
      rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
      rcases Finset.mem_filter.mp hz with ⟨hzA, hzw⟩
      rw [← hzw, hupd_eq]
      exact hzA
    have h1 := hA _ (hmem_of_fiber u bu (Finset.max'_mem _ hfu_ne)) _ (hmem_of_fiber v av (Finset.min'_mem _ hfv_ne))
    have h2 := hA _ (hmem_of_fiber u au (Finset.min'_mem _ hfu_ne)) _ (hmem_of_fiber v bv (Finset.max'_mem _ hfv_ne))
    have hsplit : ∀ (p q : Site k), weightedDist a p q =
        (∑ i ∈ Finset.univ.erase j, a i * |(p i : ℝ) - (q i : ℝ)|) + a j * |(p j : ℝ) - (q j : ℝ)| := by
      intro p q; unfold weightedDist; rw [add_comm]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hrest_eq : ∀ (t₁ t₂ : ℤ),
        ∑ i ∈ Finset.univ.erase j, a i * |((Function.update u j t₁ i : ℤ) : ℝ) - ((Function.update v j t₂ i : ℤ) : ℝ)| =
        ∑ i ∈ Finset.univ.erase j, a i * |(x i : ℝ) - (y i : ℝ)| := by
      intro t₁ t₂
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp only [Function.update_of_ne hij, u, v, proj]
    rw [hsplit] at h1 h2 ⊢
    rw [hrest_eq bu av] at h1
    rw [hrest_eq au bv] at h2
    simp only [Function.update_self] at h1 h2
    have hba1 : (bu : ℝ) - (av : ℝ) ≤ |(bu : ℝ) - (av : ℝ)| := le_abs_self _
    have hba2 : (bv : ℝ) - (au : ℝ) ≤ |(au : ℝ) - (bv : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hxy_j : |(x j : ℝ) - (y j : ℝ)| ≤ ((bu : ℝ) - (au : ℝ) + ((bv : ℝ) - (av : ℝ))) / 2 + 1 := by
      have h1' : |(x j : ℝ)| ≤ (r u : ℝ) := by exact_mod_cast hrx
      have h2' : |(y j : ℝ)| ≤ (r v : ℝ) := by exact_mod_cast hry
      have hr1 : 2 * (r u : ℝ) ≤ ((fiber u).card : ℝ) := by
        dsimp only [r]; exact_mod_cast Nat.mul_div_le (fiber u).card 2
      have hr2 : 2 * (r v : ℝ) ≤ ((fiber v).card : ℝ) := by
        dsimp only [r]; exact_mod_cast Nat.mul_div_le (fiber v).card 2
      have hcu' : ((fiber u).card : ℝ) ≤ (bu : ℝ) - (au : ℝ) + 1 := by exact_mod_cast hcu
      have hcv' : ((fiber v).card : ℝ) ≤ (bv : ℝ) - (av : ℝ) + 1 := by exact_mod_cast hcv
      have htri : |(x j : ℝ) - (y j : ℝ)| ≤ |(x j : ℝ)| + |(y j : ℝ)| := abs_sub _ _
      linarith
    have haj : 0 < a j := ha j
    nlinarith
  · -- SymIn j
    intro x hx
    rw [hmem_sym] at hx ⊢
    have hpf : proj (flipCoord j x) = proj x := by
      unfold flipCoord; exact hproj_upd x (-x j)
    rw [hpf]
    simp only [flipCoord, Function.update_self, abs_neg]
    exact hx
  · -- Preserves SymIn i for i ≠ j
    intro i hij hsym x hx
    rw [hmem_sym] at hx ⊢
    have hcomm : proj (flipCoord i x) = flipCoord i (proj x) := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp [proj, flipCoord, hij.symm]
      · by_cases hli : l = i
        · subst hli; simp [proj, flipCoord, hlj]
        · simp [proj, flipCoord, hlj, hli]
    have hflip_invol : ∀ z : Site k, flipCoord i (flipCoord i z) = z := by
      intro z; funext l; by_cases hli : l = i <;> simp [flipCoord, hli]
    have hflip_proj : ∀ z : Site k, proj (flipCoord i z) = flipCoord i (proj z) := by
      intro z; funext l
      by_cases hlj : l = j
      · subst hlj; simp [proj, flipCoord, hij.symm]
      · by_cases hli : l = i
        · subst hli; simp [proj, flipCoord, hlj]
        · simp [proj, flipCoord, hlj, hli]
    have himg : flipCoord i (proj x) ∈ A.image proj := by
      rcases Finset.mem_image.mp hx.1 with ⟨z, hzA, hzp⟩
      refine Finset.mem_image.mpr ⟨flipCoord i z, hsym z hzA, ?_⟩
      rw [hflip_proj, hzp]
    have hfib_eq : fiber (flipCoord i (proj x)) = fiber (proj x) := by
      ext t
      simp only [fiber, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨hzA, hzp⟩, rfl⟩
        refine ⟨flipCoord i z, ⟨hsym z hzA, ?_⟩, ?_⟩
        · rw [hflip_proj, hzp, hflip_invol]
        · simp [flipCoord, hij.symm]
      · rintro ⟨z, ⟨hzA, hzp⟩, rfl⟩
        refine ⟨flipCoord i z, ⟨hsym z hzA, ?_⟩, ?_⟩
        · rw [hflip_proj, hzp]
        · simp [flipCoord, hij.symm]
    rw [hcomm]
    refine ⟨himg, ?_⟩
    dsimp only [r]
    rw [hfib_eq]
    simp only [flipCoord, Function.update_of_ne hij.symm]
    exact hx.2

lemma exists_symmetrized {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {D : ℝ}
    (A : Finset (Site k)) (hA : Admissible a D A) :
    ∃ B : Finset (Site k), A.card ≤ B.card ∧
      Admissible a (D + ∑ i, a i) B ∧ ∀ x ∈ B, (-x) ∈ B := by
  have hind : ∀ m : ℕ, m ≤ k →
      ∃ B : Finset (Site k), A.card ≤ B.card ∧
        Admissible a (D + ∑ i : Fin k, if i.val < m then a i else 0) B ∧
        ∀ i : Fin k, i.val < m → SymIn i B := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨A, le_rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      simpa using hA
    | succ m ih =>
      intro hmk
      rcases ih (by omega) with ⟨B, hcard, hBadm, hBsym⟩
      let j : Fin k := ⟨m, hmk⟩
      rcases symStep_props a ha j B hBadm with ⟨hc2, hadm2, hsymj, hsym_old⟩
      refine ⟨symStep j B, le_trans hcard hc2, ?_, ?_⟩
      · have hsum : (D + ∑ i : Fin k, if i.val < m then a i else 0) + a j =
            D + ∑ i : Fin k, if i.val < m + 1 then a i else 0 := by
          rw [add_assoc]
          congr 1
          have : ∑ i : Fin k, (if i.val < m + 1 then a i else 0) =
              (∑ i : Fin k, if i.val < m then a i else 0) + a j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            conv_rhs => rw [add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [j, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i.val ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            by_cases hlt : i.val < m
            · simp [hlt, show i.val < m + 1 by omega]
            · simp [hlt, show ¬ (i.val < m + 1) by omega]
          linarith
        rwa [← hsum]
      · intro i hi
        by_cases hij : i = j
        · subst hij; exact hsymj
        · exact hsym_old i hij (hBsym i (by have : i.val ≠ m := fun h => hij (Fin.ext h); omega))
  rcases hind k le_rfl with ⟨B, hcard, hBadm, hBsym⟩
  have hsum_all : (∑ i : Fin k, if i.val < k then a i else 0) = ∑ i : Fin k, a i :=
    Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  rw [hsum_all] at hBadm
  refine ⟨B, hcard, hBadm, fun x hx => ?_⟩
  -- Flip all k coordinates one by one
  have hneg : ∀ m : ℕ, m ≤ k → (fun i : Fin k => if i.val < m then -x i else x i) ∈ B := by
    intro m
    induction m with
    | zero => intro _; simpa using hx
    | succ m ih =>
      intro hmk
      have hprev := ih (by omega)
      let j : Fin k := ⟨m, hmk⟩
      have hfl := hBsym j j.isLt _ hprev
      have heq : flipCoord j (fun i : Fin k => if i.val < m then -x i else x i) =
          (fun i : Fin k => if i.val < m + 1 then -x i else x i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [flipCoord, j]
        · have hne : i.val ≠ m := fun h => hij (Fin.ext h)
          by_cases hlt : i.val < m
          · simp [flipCoord, hij, hlt, show i.val < m + 1 by omega]
          · simp [flipCoord, hij, hlt, show ¬ (i.val < m + 1) by omega]
      rwa [heq] at hfl
  have hfull := hneg k le_rfl
  have heq : (fun i : Fin k => if i.val < k then -x i else x i) = -x := by
    funext i; simp [i.isLt]
  rwa [heq] at hfull

lemma upper_bound_largest {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 ≤ d) :
    (largest a d : ℝ) ≤ (d + ∑ i, a i) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by
  classical
  have hprod_pos : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => ha i)
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rcases exists_optimal_strips a ha hd with ⟨w, _, hSadm, hScard⟩
  set S := strips a d w
  set S_a := ∑ i, a i
  have hS_a_nonneg : 0 ≤ S_a := Finset.sum_nonneg (fun i _ => le_of_lt (ha i))
  have hM_bound : ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) ^ k * (S.card : ℝ) ≤
        ((M : ℝ) * (d + S_a) + 3 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by
    intro M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    let T : Finset (Site k) :=
      (S ×ˢ (Finset.univ : Finset (Fin k → Fin M))).image fun p =>
        fun i => (M : ℤ) * p.1 i + (p.2 i : ℤ)
    have hT_card : T.card = M ^ k * S.card := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
      · rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
        have hx : x₁ = x₂ := by
          funext i
          have hi : (M : ℤ) * x₁ i + (u₁ i : ℤ) = (M : ℤ) * x₂ i + (u₂ i : ℤ) := congr_fun h i
          have h1 : (0 : ℤ) ≤ u₁ i ∧ (u₁ i : ℤ) < M := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (u₁ i).isLt⟩
          have h2 : (0 : ℤ) ≤ u₂ i ∧ (u₂ i : ℤ) < M := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (u₂ i).isLt⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        subst hx
        congr 1
        funext i
        have hi : (M : ℤ) * x₁ i + (u₁ i : ℤ) = (M : ℤ) * x₁ i + (u₂ i : ℤ) := congr_fun h i
        ext; omega
    have hT_adm : Admissible a ((M : ℝ) * (d + S_a)) T := by
      intro y₁ hy₁ y₂ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨⟨x₁, u₁⟩, h₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨⟨x₂, u₂⟩, h₂, rfl⟩
      have hx₁ := (Finset.mem_product.mp h₁).1
      have hx₂ := (Finset.mem_product.mp h₂).1
      have hdist := hSadm x₁ hx₁ x₂ hx₂
      have hle : weightedDist a (fun i => (M : ℤ) * x₁ i + (u₁ i : ℤ)) (fun i => (M : ℤ) * x₂ i + (u₂ i : ℤ)) ≤
          (M : ℝ) * weightedDist a x₁ x₂ + (M : ℝ) * S_a := by
        unfold weightedDist
        dsimp only [S_a]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have h1 : (((M : ℤ) * x₁ i + (u₁ i : ℤ) : ℤ) : ℝ) - (((M : ℤ) * x₂ i + (u₂ i : ℤ) : ℤ) : ℝ) =
            (M : ℝ) * ((x₁ i : ℝ) - (x₂ i : ℝ)) + ((u₁ i : ℝ) - (u₂ i : ℝ)) := by push_cast; ring
        rw [h1]
        have htri := abs_add_le ((M : ℝ) * ((x₁ i : ℝ) - (x₂ i : ℝ))) ((u₁ i : ℝ) - (u₂ i : ℝ))
        rw [abs_mul, abs_of_pos hM_pos] at htri
        have hu : |(u₁ i : ℝ) - (u₂ i : ℝ)| ≤ (M : ℝ) := by
          have h1' : (u₁ i : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (u₁ i).isLt
          have h2' : (u₂ i : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (u₂ i).isLt
          have h10 : (0 : ℝ) ≤ u₁ i := Nat.cast_nonneg _
          have h20 : (0 : ℝ) ≤ u₂ i := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith
        have hai := ha i
        nlinarith
      nlinarith
    rcases exists_symmetrized a ha T hT_adm with ⟨B, hTB, hBadm, hBneg⟩
    set R := ((M : ℝ) * (d + S_a) + S_a) / 2
    have hR : 0 ≤ R := by dsimp only [R]; nlinarith
    let f : Site k → Signs k × (Fin k → ℕ) := fun x =>
      (fun i => decide (0 ≤ x i), fun i => (x i).natAbs)
    have hB_sub : B.image f ⊆ Finset.univ ×ˢ simplexNat a R := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hxB, rfl⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, (mem_simplexNat a ha hR _).mpr ?_⟩
      have hsym := hBadm x hxB (-x) (hBneg x hxB)
      have h2x : weightedDist a x (-x) = 2 * ∑ i, a i * ((x i).natAbs : ℝ) := by
        unfold weightedDist
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have h1 : (x i : ℝ) - ((-x i : ℤ) : ℝ) = 2 * (x i : ℝ) := by push_cast; ring
        have h2 : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        simp only [Pi.neg_apply, h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h2]
        ring
      rw [h2x] at hsym
      dsimp only [R, f]
      linarith
    have hf_inj : Function.Injective f := by
      intro x y hxy
      funext i
      have hs : decide (0 ≤ x i) = decide (0 ≤ y i) := congr_fun (congr_arg Prod.fst hxy) i
      have ha' : (x i).natAbs = (y i).natAbs := congr_fun (congr_arg Prod.snd hxy) i
      by_cases hx0 : 0 ≤ x i
      · have hy0 : 0 ≤ y i := by simpa [hx0] using hs.symm
        omega
      · have hy0 : ¬ 0 ≤ y i := by simpa [hx0] using hs.symm
        omega
    have hB_card : B.card ≤ 2 ^ k * (simplexNat a R).card := by
      rw [← Finset.card_image_of_injective B hf_inj]
      calc (B.image f).card ≤ (Finset.univ ×ˢ simplexNat a R).card := Finset.card_le_card hB_sub
        _ = 2 ^ k * (simplexNat a R).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsimp := (simplexNat_card_bounds k a ha R hR).2
    have h2R : 2 * (R + S_a) = (M : ℝ) * (d + S_a) + 3 * S_a := by dsimp only [R]; ring
    have hT_le : (M : ℝ) ^ k * (S.card : ℝ) ≤ (B.card : ℝ) := by
      have : M ^ k * S.card ≤ B.card := hT_card ▸ hTB
      exact_mod_cast this
    have hB_le : (B.card : ℝ) ≤ ((M : ℝ) * (d + S_a) + 3 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by
      have h1 : (B.card : ℝ) ≤ (2 : ℝ) ^ k * ((simplexNat a R).card : ℝ) := by exact_mod_cast hB_card
      calc (B.card : ℝ) ≤ (2 : ℝ) ^ k * ((R + S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hsimp (by positivity))
        _ = (2 * (R + S_a)) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by rw [mul_pow, mul_div_assoc]
        _ = ((M : ℝ) * (d + S_a) + 3 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i) := by rw [h2R]
    exact le_trans hT_le hB_le
  -- Divide by M^k and take M → ∞
  rw [← hScard]
  have htend : Tendsto (fun M : ℕ => ((d + S_a) + 3 * S_a / (M : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a i))
      atTop (𝓝 ((d + S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i))) := by
    have h0 : Tendsto (fun M : ℕ => 3 * S_a / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun M : ℕ => (d + S_a) + 3 * S_a / (M : ℝ)) atTop (𝓝 ((d + S_a) + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact (h1.pow k).div_const _
  refine ge_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hbd := hM_bound M hM
  have heq : ((d + S_a) + 3 * S_a / (M : ℝ)) ^ k / ((k.factorial : ℝ) * ∏ i, a i) =
      (((M : ℝ) * (d + S_a) + 3 * S_a) ^ k / ((k.factorial : ℝ) * ∏ i, a i)) / (M : ℝ) ^ k := by
    have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hadd : (d + S_a) + 3 * S_a / (M : ℝ) = ((M : ℝ) * (d + S_a) + 3 * S_a) / (M : ℝ) := by field_simp
    rw [hadd, div_pow, div_div, mul_comm ((M : ℝ) ^ k), ← div_div]
  rw [heq, le_div_iff₀ (pow_pos hM_pos k), mul_comm (S.card : ℝ)]
  exact hbd

/-! ### 5. Main theorem -/

theorem main_proof : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) →
    (∀ d : ℝ, 0 ≤ d →
      (∃ w ∈ candidates a d, Admissible a d (strips a d w) ∧
        (strips a d w).card = largest a d) ∧
      (∀ S : Finset (Site k), Admissible a d S → S.card ≤ largest a d) ∧
      d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) ∧
      (largest a d : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i)) ∧
    Tendsto (fun d : ℝ => (largest a d : ℝ) / d^k) atTop
      (𝓝 (1 / ((k.factorial : ℝ) * ∏ i, a i))) := by
  intro k a ha
  refine ⟨fun d hd => ⟨exists_optimal_strips a ha hd, card_le_largest a ha hd,
    lower_bound_largest a ha hd, upper_bound_largest a ha hd⟩, ?_⟩
  set C := (k.factorial : ℝ) * ∏ i, a i
  have hC_pos : 0 < C := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Finset.prod_pos (fun i _ => ha i))
  set S_a := ∑ i, a i
  have hupper : Tendsto (fun d : ℝ => (1 + S_a / d) ^ k / C) atTop (𝓝 (1 / C)) := by
    have h0 : Tendsto (fun d : ℝ => S_a / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun d : ℝ => 1 + S_a / d) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    simpa [one_pow] using (h1.pow k).div_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun d hd => ?_⟩
    have hd_pos : 0 < d := by linarith
    have hlo := lower_bound_largest a ha (le_of_lt hd_pos)
    have heq : (1 : ℝ) / C = (d ^ k / C) / d ^ k := by
      have hne : d ^ k ≠ 0 := ne_of_gt (pow_pos hd_pos k)
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hlo (le_of_lt (pow_pos hd_pos k))
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun d hd => ?_⟩
    have hd_pos : 0 < d := by linarith
    have hup := upper_bound_largest a ha (le_of_lt hd_pos)
    have heq : (1 + S_a / d) ^ k / C = ((d + S_a) ^ k / C) / d ^ k := by
      have hne : d ≠ 0 := ne_of_gt hd_pos
      have h1 : 1 + S_a / d = (d + S_a) / d := by field_simp
      rw [h1, div_pow, div_div, mul_comm (d ^ k), ← div_div]
    rw [heq]
    exact div_le_div_of_nonneg_right hup (le_of_lt (pow_pos hd_pos k))

end OMA.S_mo_440826.Proof

theorem OMA.solution : type_of% @OMA.S_mo_440826.main :=
  OMA.S_mo_440826.Proof.main_proof
