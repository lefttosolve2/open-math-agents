import OMAReductions.R_Erdos661_erdos_661_R2
import Mathlib

/-!
Reduce the dyadic distance problem to finite searches on rational meshes.
At fixed size, separation and precision, point coordinates and palette entries
range over explicitly bounded finite types. The witnesses can change with the
precision. Uniform separation prevents points from merging in the limit. Conversely,
rounding an exact configuration gives these certificates at every precision.
-/

namespace OMA.R_Erdos661_erdos_661_R2_H2_R1

open Filter EuclideanGeometry

/-- Compactness turns separately chosen approximate configurations into an exact
one. The labels of the approximate squared distances can change at every scale. -/
def H1 : Prop :=
  ∀ n m : ℕ,
    (∃ σ : ℝ, 0 < σ ∧ ∀ j : ℕ,
      ∃ (p : Fin n ⊕ Fin n → ℝ²) (s : Fin m → ℝ),
        (∀ i, ‖p i‖ ≤ 2) ∧ (∀ i v, i ≠ v → σ ≤ dist (p i) (p v)) ∧
        (∀ l, 0 ≤ s l ∧ s l ≤ 16) ∧
        ∀ i v : Fin n, ∃ l : Fin m,
          |dist (p (.inl i)) (p (.inr v)) ^ 2 - s l| ≤ 1 / ((j : ℝ) + 1)) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ m

/-- Construct approximate configurations using only finite point and palette
arrays at each precision. All geometric tests are rational inequalities. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let n := 2 ^ k
    ∃ m L : ℕ, (m : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      ∀ j : ℕ,
        let q := 16 * (j+1) * (L+1)
        ∃ (z : Fin n ⊕ Fin n → Fin 2 → Fin (q+1)) (s : Fin m → Fin (2*q^2+1)),
          let coord (i : Fin n ⊕ Fin n) (c : Fin 2) := ((z i c).val : ℚ) / q
          let sq (i v : Fin n ⊕ Fin n) :=
            (coord i 0 - coord v 0)^2 + (coord i 1 - coord v 1)^2
          (∀ i v, i ≠ v → (1 / ((L : ℚ)+1))^2 ≤ sq i v) ∧
          ∀ i v : Fin n, ∃ l : Fin m,
            |sq (.inl i) (.inr v) - ((s l).val : ℚ) / (q : ℚ)^2| ≤ 1 / ((j : ℚ)+1)

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := by
  intro compact grids ε hε
  filter_upwards [grids ε hε] with k hk
  obtain ⟨m,L,hm,grid⟩ := hk
  let n := 2^k
  have exactConfig := compact n m
  suffices happrox : ∃ σ : ℝ, 0 < σ ∧ ∀ j : ℕ,
      ∃ (p : Fin n ⊕ Fin n → ℝ²) (s : Fin m → ℝ),
        (∀ i, ‖p i‖ ≤ 2) ∧ (∀ i v, i ≠ v → σ ≤ dist (p i) (p v)) ∧
        (∀ l, 0 ≤ s l ∧ s l ≤ 16) ∧ ∀ i v : Fin n, ∃ l : Fin m,
          |dist (p (.inl i)) (p (.inr v)) ^ 2 - s l| ≤ 1 / ((j : ℝ) + 1) by
    obtain ⟨A,B,hA,hB,hAB,hD⟩ := exactConfig happrox
    exact ⟨A,B,hA,hB,hAB,(by exact_mod_cast hD : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ m).trans hm⟩
  refine ⟨1/((L : ℝ)+1), by positivity, ?_⟩
  intro j
  let q := 16 * (j+1) * (L+1)
  obtain ⟨z,s,hsep,hclose⟩ := grid j
  let coord (i : Fin n ⊕ Fin n) (c : Fin 2) := ((z i c).val : ℚ) / q
  let p (i : Fin n ⊕ Fin n) : ℝ² := !₂[(coord i 0 : ℝ), (coord i 1 : ℝ)]
  let label (l : Fin m) : ℚ := ((s l).val : ℚ) / (q : ℚ)^2
  have hq : (0 : ℚ) < q := by dsimp [q]; positivity
  have coordinate_bounds (i : Fin n ⊕ Fin n) (c : Fin 2) : 0 ≤ coord i c ∧ coord i c ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hq.le, (div_le_one hq).mpr ?_⟩
    exact_mod_cast (Nat.le_of_lt_succ (z i c).isLt)
  let sq (i v : Fin n ⊕ Fin n) : ℚ := (coord i 0 - coord v 0)^2 + (coord i 1 - coord v 1)^2
  have distance (i v : Fin n ⊕ Fin n) : dist (p i) (p v)^2 =
      (sq i v : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [p, sq, Real.dist_eq, sq_abs]
  refine ⟨p, fun l => (label l : ℝ), ?_, ?_, ?_, ?_⟩
  · intro i
    have hx : (0 : ℝ) ≤ coord i 0 ∧ (coord i 0 : ℝ) ≤ 1 := by exact_mod_cast coordinate_bounds i 0
    have hy : (0 : ℝ) ≤ coord i 1 ∧ (coord i 1 : ℝ) ≤ 1 := by exact_mod_cast coordinate_bounds i 1
    have hn := EuclideanSpace.real_norm_sq_eq (p i)
    simp [p, Fin.sum_univ_two] at hn
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  · intro i v hiv
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [distance]
    have h := hsep i v hiv
    change (1 / ((L : ℚ)+1))^2 ≤ sq i v at h
    have hcast := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hcast
    exact hcast
  · intro l
    have hle : (s l).val ≤ 2*q^2 := Nat.le_of_lt_succ (s l).isLt
    have hlabel : 0 ≤ label l ∧ label l ≤ 16 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), (div_le_iff₀ (by positivity)).mpr ?_⟩
      have hb : ((s l).val : ℚ) ≤ 2*(q:ℚ)^2 := by exact_mod_cast hle
      nlinarith [sq_nonneg (q : ℚ)]
    change (0 : ℝ) ≤ (label l : ℝ) ∧ (label l : ℝ) ≤ 16
    exact_mod_cast hlabel
  · intro i v
    obtain ⟨l,hl⟩ := hclose i v
    refine ⟨l, ?_⟩
    rw [distance]
    change |(sq (.inl i) (.inr v) : ℝ) - (label l : ℝ)| ≤ 1 / ((j : ℝ) + 1)
    change |sq (.inl i) (.inr v) - label l| ≤ 1 / ((j : ℚ) + 1) at hl
    have hcast := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hcast
    exact hcast

open Topology

/-- Uniform separation preserves all sites in a convergent subsequence. For each pair,
finite pigeonholing gives a palette entry attained to arbitrarily high precision. -/
theorem compact_palette : H1 := by
  intro n m h
  classical
  obtain ⟨σ, hσ, h⟩ := h
  choose p s hp hsep hs herr using h
  let E := ((Fin n ⊕ Fin n) → ℝ²) × (Fin m → ℝ)
  let z : ℕ → E := fun j => (p j, s j)
  have hb (j : ℕ) : z j ∈ Metric.closedBall (0 : E) 16 := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    apply max_le
    · apply (dist_pi_le_iff (by norm_num)).mpr
      intro i
      change dist (p j i) 0 ≤ 16
      rw [dist_zero_right]
      exact (hp j i).trans (by norm_num)
    · apply (dist_pi_le_iff (by norm_num)).mpr
      intro l
      change dist (s j l) 0 ≤ 16
      simpa [Real.dist_eq, abs_of_nonneg (hs j l).1] using (hs j l).2
  obtain ⟨q, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) 16).tendsto_subseq hb
  have hfst : Tendsto (fun j => p (φ j)) atTop (𝓝 q.1) := hlim.fst_nhds
  have hsnd : Tendsto (fun j => s (φ j)) atTop (𝓝 q.2) := hlim.snd_nhds
  have hpLim (i) : Tendsto (fun j => p (φ j) i) atTop (𝓝 (q.1 i)) :=
    tendsto_pi_nhds.mp hfst i
  have hsLim (l) : Tendsto (fun j => s (φ j) l) atTop (𝓝 (q.2 l)) :=
    tendsto_pi_nhds.mp hsnd l
  have hinj : Function.Injective q.1 := by
    intro i k he
    by_contra hne
    have hgap : σ ≤ dist (q.1 i) (q.1 k) :=
      ge_of_tendsto' ((hpLim i).dist (hpLim k)) (fun j => hsep (φ j) i k hne)
    rw [he, dist_self] at hgap
    exact (not_lt_of_ge hgap) hσ
  have hzero : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hexact (i k : Fin n) : ∃ l : Fin m, dist (q.1 (.inl i)) (q.1 (.inr k)) ^ 2 = q.2 l := by
    have hfreq : ∃ᶠ j : ℕ in atTop, ∃ l : Fin m,
        |dist (p (φ j) (.inl i)) (p (φ j) (.inr k)) ^ 2 - s (φ j) l| ≤
          1 / ((φ j : ℝ) + 1) := Filter.Frequently.of_forall (fun j => herr (φ j) i k)
    obtain ⟨l, hl⟩ := Filter.frequently_exists.mp hfreq
    have he : |dist (q.1 (.inl i)) (q.1 (.inr k)) ^ 2 - q.2 l| ≤ 0 :=
      le_of_tendsto_of_tendsto_of_frequently
        (((((hpLim (.inl i)).dist (hpLim (.inr k))).pow 2).sub (hsLim l)).abs) hzero hl
    exact ⟨l, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))⟩
  let A := Finset.univ.image (fun i : Fin n => q.1 (.inl i))
  let B := Finset.univ.image (fun i : Fin n => q.1 (.inr i))
  let D := Finset.univ.image (fun l : Fin m => Real.sqrt (q.2 l))
  refine ⟨A,B,?_,?_,?_,?_⟩
  · simpa [A, Function.comp_def] using Finset.card_image_of_injective (Finset.univ : Finset (Fin n))
      (hinj.comp Sum.inl_injective)
  · simpa [B, Function.comp_def] using Finset.card_image_of_injective (Finset.univ : Finset (Fin n))
      (hinj.comp Sum.inr_injective)
  · apply Finset.disjoint_left.mpr
    intro w hwA hwB
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hwA
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hwB
    exact Sum.inl_ne_inr (hinj (hi.trans hk.symm))
  · have hsub : Erdos661.crossDistanceSet A B ⊆ D := by
      intro d hd
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨l,hl⟩ := hexact i k
      exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _, by rw [← hl, Real.sqrt_sq dist_nonneg]⟩
    calc
      _ ≤ D.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp

/-- The finite grid certificates alone imply the dyadic distance bound. -/
theorem of_finite_grids (grids : H2) : OMA.R_Erdos661_erdos_661_R2.H2 :=
  main compact_palette grids

/-- Every exact dyadic configuration gives finite grid certificates, with the same
palette cardinality and a separation parameter independent of the precision. -/
theorem finite_grids_of_dyadic : OMA.R_Erdos661_erdos_661_R2.H2 → H2 := by
  classical

  let digit (q : ℕ) (x : ℝ) : ℕ := ⌊(q : ℝ)*x⌋₊

  have digit_le (q b : ℕ) (x : ℝ) (hx : x ≤ b) : digit q x ≤ q*b := by
    calc
      _ ≤ ⌊(q : ℝ)*(b : ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
      _ = q*b := by rw [← Nat.cast_mul, Nat.floor_natCast]

  have digit_bounds (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ x - (digit q x : ℝ)/q ∧ x - (digit q x : ℝ)/q ≤ 1/(q : ℝ) := by
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have ha := Nat.floor_le (mul_nonneg hq'.le hx)
    have hb := Nat.lt_floor_add_one ((q : ℝ)*x)
    dsimp [digit]
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ hq').mpr (by linarith)
    · apply (le_div_iff₀ hq').mpr
      rw [sub_mul, div_mul_cancel₀ _ hq'.ne']
      linarith

  have coords_error (q : ℕ) (hq : 0 < q) (u v : ℝ)
      (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      |(((digit q u : ℝ)/q)-((digit q v : ℝ)/q)) - (u-v)| ≤ 1/(q : ℝ) ∧
      |((((digit q u : ℝ)/q)-((digit q v : ℝ)/q))^2 - (u-v)^2)| ≤ 2/(q : ℝ) := by
    have hru := digit_bounds q hq u hu.1
    have hrv := digit_bounds q hq v hv.1
    have hz : |(((digit q u : ℝ)/q)-((digit q v : ℝ)/q))-(u-v)| ≤ 1/(q:ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨hz, ?_⟩
    have hu' : 0 ≤ (digit q u : ℝ)/(q : ℝ) := by positivity
    have hv' : 0 ≤ (digit q v : ℝ)/(q : ℝ) := by positivity
    have hs : |(((digit q u : ℝ)/q)-((digit q v : ℝ)/q))+(u-v)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    rw [sq_sub_sq, abs_mul]
    calc
      _ ≤ 2*(1/(q : ℝ)) := mul_le_mul hs hz (abs_nonneg _) (by norm_num)
      _ = 2/(q : ℝ) := by ring

  let gridSq (a b : Fin 2 → ℕ) : ℤ :=
    ((a 0 : ℤ) - b 0)^2 + ((a 1 : ℤ) - b 1)^2

  have normalized_gridSq (q : ℕ) (a b : Fin 2 → ℕ) :
      (gridSq a b : ℝ)/(q : ℝ)^2 =
        ((a 0 : ℝ)/q - (b 0 : ℝ)/q)^2 + ((a 1 : ℝ)/q - (b 1 : ℝ)/q)^2 := by
    dsimp only [gridSq]
    push_cast
    ring

  -- Choose one separation scale before rounding at the requested precision.
  have round_unit_box (n m : ℕ) (p : Fin n ⊕ Fin n → Fin 2 → ℝ)
      (hp : Function.Injective p) (hbox : ∀ i t, p i t ∈ Set.Icc (0:ℝ) 1)
      (s : Fin m → ℝ) (hs : ∀ l, s l ∈ Set.Icc (0:ℝ) 2)
      (hpal : ∀ i k : Fin n, ∃ l : Fin m,
        (p (.inl i) 0 - p (.inr k) 0)^2 + (p (.inl i) 1 - p (.inr k) 1)^2 = s l) :
      ∃ L : ℕ, ∀ j : ℕ, let q := 16*(j+1)*(L+1)
        ∃ (v : Fin n ⊕ Fin n → Fin 2 → ℕ) (d : Fin m → ℕ),
          (∀ i t, v i t ≤ q) ∧ (∀ l, d l ≤ 2*q^2) ∧
          (∀ i k, i ≠ k → (1:ℝ)/((L:ℝ)+1)^2 ≤ (gridSq (v i) (v k) : ℝ)/(q:ℝ)^2) ∧
          ∀ i k : Fin n, ∃ l : Fin m,
            |((gridSq (v (.inl i)) (v (.inr k)) : ℝ) - d l)/(q:ℝ)^2| ≤ 1/((j:ℝ)+1) := by
    classical
    have hlarge : ∀ᶠ L : ℕ in atTop, ∀ i k, i ≠ k →
        ∃ t, 2/((L:ℝ)+1) ≤ |p i t - p k t| := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro k
      by_cases he : i=k
      · exact Filter.Eventually.of_forall (fun _ hne => (hne he).elim)
      obtain ⟨t, ht⟩ : ∃ t, p i t ≠ p k t := by
        by_contra! H
        exact he (hp (funext H))
      have hd : 0 < |p i t - p k t| := abs_pos.mpr (sub_ne_zero.mpr ht)
      obtain ⟨K,hK⟩ := exists_nat_gt (2/|p i t-p k t|)
      filter_upwards [eventually_ge_atTop K] with L hL
      intro _
      refine ⟨t,(div_le_iff₀ (by positivity)).mpr ?_⟩
      have hKL : (K:ℝ) ≤ L := by exact_mod_cast hL
      have hb := (div_lt_iff₀ hd).mp hK
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hKL)]
    obtain ⟨L,hL⟩ := hlarge.exists
    refine ⟨L, ?_⟩
    intro j
    let q := 16*(j+1)*(L+1)
    have hq : 0 < q := by dsimp [q]; positivity
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hqL : (1:ℝ)/q ≤ 1/((L:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      dsimp [q]
      push_cast
      nlinarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ)), (Nat.cast_nonneg L : 0 ≤ (L:ℝ)), mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))]
    let v (i : Fin n ⊕ Fin n) (t : Fin 2) := digit q (p i t)
    let d (l : Fin m) := digit (q^2) (s l)
    refine ⟨v,d,?_,?_,?_,?_⟩
    · intro i t
      change digit q (p i t) ≤ q
      simpa using digit_le q 1 (p i t) (by simpa using (hbox i t).2)
    · intro l
      change digit (q^2) (s l) ≤ 2*q^2
      simpa only [Nat.mul_comm] using digit_le (q^2) 2 (s l) (by simpa using (hs l).2)
    · intro i k hik
      obtain ⟨t,ht⟩ := hL i k hik
      have herr := (coords_error q hq _ _ (hbox i t) (hbox k t)).1
      let z (e : Fin 2) := (v i e : ℝ)/q-(v k e : ℝ)/q
      have htri : |p i t-p k t| ≤ |z t|+1/(q:ℝ) := by
        calc
          _ = |z t + ((p i t-p k t)-z t)| := by ring_nf
          _ ≤ |z t|+|(p i t-p k t)-z t| := abs_add_le _ _
          _ ≤ _ := by
            apply add_le_add_right
            rw [abs_sub_comm (p i t - p k t) (z t)]
            exact herr
      have ht2 : 2/((L:ℝ)+1) = 2*(1/((L:ℝ)+1)) := by ring
      rw [ht2] at ht
      have hzt : (1:ℝ)/((L:ℝ)+1) ≤ |z t| := by linarith
      have hzsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/((L:ℝ)+1)) hzt 2
      rw [sq_abs, div_pow, one_pow] at hzsq
      rw [normalized_gridSq]
      change _ ≤ z 0 ^ 2 + z 1 ^ 2
      fin_cases t
      · simpa using hzsq.trans (le_add_of_nonneg_right (sq_nonneg (z 1)))
      · simpa using hzsq.trans (le_add_of_nonneg_left (sq_nonneg (z 0)))
    · intro i k
      obtain ⟨l,hl⟩ := hpal i k
      refine ⟨l, ?_⟩
      have h0 := (coords_error q hq _ _ (hbox (.inl i) 0) (hbox (.inr k) 0)).2
      have h1 := (coords_error q hq _ _ (hbox (.inl i) 1) (hbox (.inr k) 1)).2
      have hd := digit_bounds (q^2) (by positivity) (s l) (hs l).1
      push_cast at hd
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hinv : (1:ℝ)/(q:ℝ)^2 ≤ 1/q := one_div_le_one_div_of_le hq' (by nlinarith [mul_nonneg hq'.le (sub_nonneg.mpr hq1)])
      have hscale : (5:ℝ)/q ≤ 1/((j:ℝ)+1) := by
        apply (div_le_div_iff₀ hq' (by positivity)).mpr
        dsimp [q]
        push_cast
        nlinarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ)), (Nat.cast_nonneg L : 0 ≤ (L:ℝ)), mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))]
      change |((gridSq (v (.inl i)) (v (.inr k)):ℝ)-d l)/(q:ℝ)^2| ≤ _
      apply le_trans _ hscale
      rw [sub_div, normalized_gridSq, abs_le]
      change -_ ≤ _ + _ - (digit (q^2) (s l):ℝ)/(q:ℝ)^2 ∧ _ + _ - (digit (q^2) (s l):ℝ)/(q:ℝ)^2 ≤ _
      rw [abs_le] at h0 h1
      dsimp only [v]
      have hconst : (2:ℝ)/q = 2*(1/q) := by ring
      have hconst5 : (5:ℝ)/q = 5*(1/q) := by ring
      rw [hconst] at h0 h1
      rw [hconst5]
      constructor <;> linarith

  let Certificates (n m : ℕ) : Prop :=
    ∃ L : ℕ, ∀ j : ℕ, let q := 16*(j+1)*(L+1)
      ∃ (z : Fin n ⊕ Fin n → Fin 2 → Fin (q+1)) (s : Fin m → Fin (2*q^2+1)),
        let coord (i : Fin n ⊕ Fin n) (c : Fin 2) := ((z i c).val : ℚ) / q
        let sq (i v : Fin n ⊕ Fin n) :=
          (coord i 0 - coord v 0)^2 + (coord i 1 - coord v 1)^2
        (∀ i v, i ≠ v → (1/((L:ℚ)+1))^2 ≤ sq i v) ∧
        ∀ i v : Fin n, ∃ l : Fin m,
          |sq (.inl i) (.inr v) - ((s l).val : ℚ)/(q:ℚ)^2| ≤ 1/((j:ℚ)+1)

  -- Package the bounded integers and transfer their inequalities to the rationals.
  have certificates_of_unit_box (n m : ℕ) (p : Fin n ⊕ Fin n → Fin 2 → ℝ)
      (hp : Function.Injective p) (hbox : ∀ i t, p i t ∈ Set.Icc (0:ℝ) 1)
      (s : Fin m → ℝ) (hs : ∀ l, s l ∈ Set.Icc (0:ℝ) 2)
      (hpal : ∀ i k : Fin n, ∃ l : Fin m,
        (p (.inl i) 0 - p (.inr k) 0)^2 + (p (.inl i) 1 - p (.inr k) 1)^2 = s l) :
      Certificates n m := by
    obtain ⟨L,hL⟩ := round_unit_box n m p hp hbox s hs hpal
    refine ⟨L, ?_⟩
    intro j
    let q := 16*(j+1)*(L+1)
    obtain ⟨v,d,hv,hd,hsep,hcross⟩ := hL j
    let z (i : Fin n ⊕ Fin n) (c : Fin 2) : Fin (q+1) := ⟨v i c, Nat.lt_succ_of_le (hv i c)⟩
    let z' (l : Fin m) : Fin (2*q^2+1) := ⟨d l, Nat.lt_succ_of_le (hd l)⟩
    refine ⟨z,z', ?_, ?_⟩
    · intro i k hik
      have hh : (1:ℝ) / ((L:ℝ)+1)^2 ≤ (gridSq (v i) (v k):ℝ) / (q:ℝ)^2 := hsep i k hik
      rw [normalized_gridSq] at hh
      change (1/((L:ℚ)+1))^2 ≤ ((v i 0:ℚ)/q-(v k 0:ℚ)/q)^2 + ((v i 1:ℚ)/q-(v k 1:ℚ)/q)^2
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      simpa only [div_pow, one_pow] using hh
    · intro i k
      obtain ⟨l,hh'⟩ := hcross i k
      refine ⟨l,?_⟩
      have hh : |((gridSq (v (.inl i)) (v (.inr k)):ℝ)-d l)/(q:ℝ)^2| ≤ 1/((j:ℝ)+1) := hh'
      rw [sub_div, normalized_gridSq] at hh
      change |((v (.inl i) 0:ℚ)/q-(v (.inr k) 0:ℚ)/q)^2 +
        ((v (.inl i) 1:ℚ)/q-(v (.inr k) 1:ℚ)/q)^2 - (d l:ℚ)/(q:ℚ)^2| ≤ 1/((j:ℚ)+1)
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact hh

  -- One similarity places the configuration in the unit square and scales every distance.
  have certificates_of_exact (n m : ℕ) (A B : Finset ℝ²)
      (hA : A.card=n) (hB : B.card=n) (hdisj : Disjoint A B)
      (hD : (Erdos661.crossDistanceSet A B).card ≤ m) : Certificates n m := by
    classical
    let eA := (Finset.equivFinOfCardEq hA).symm
    let eB := (Finset.equivFinOfCardEq hB).symm
    let f : Fin n ⊕ Fin n → ℝ² := Sum.elim (fun i => (eA i).val) (fun k => (eB k).val)
    have hf : Function.Injective f := by
      apply Sum.elim_injective.mpr
      refine ⟨Subtype.val_injective.comp eA.injective,Subtype.val_injective.comp eB.injective,?_⟩
      intro i k he
      exact hdisj.notMem_of_mem_left_finset (eA i).property (he ▸ (eB k).property)
    have hbound : ∀ᶠ R : ℕ in atTop, ∀ i t, |f i t| ≤ (R:ℝ) := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro t
      obtain ⟨M,hM⟩ := exists_nat_gt |f i t|
      filter_upwards [eventually_ge_atTop M] with R hR
      exact hM.le.trans (by exact_mod_cast hR)
    obtain ⟨R,hR⟩ := hbound.exists
    let den : ℝ := 2*((R:ℝ)+1)
    have hden : 0 < den := by dsimp [den]; positivity
    let p (i : Fin n ⊕ Fin n) (t : Fin 2) : ℝ := (f i t + R + 1)/den
    have hp : Function.Injective p := by
      intro i k he
      apply hf
      ext t
      have ht := congrFun he t
      change (f i t + R + 1)/den = (f k t + R + 1)/den at ht
      have ht' := (div_left_inj' hden.ne').mp ht
      linarith
    have hbox (i t) : p i t ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨hlo,hhi⟩ := abs_le.mp (hR i t)
      constructor
      · apply (le_div_iff₀ hden).mpr
        linarith
      · apply (div_le_iff₀ hden).mpr
        dsimp [den]
        linarith
    let D := Erdos661.crossDistanceSet A B
    let emb : D ↪ Fin m := D.equivFin.toEmbedding.trans (Fin.castLEEmb hD)
    let rad (u : D) : ℝ := ((u.val:ℝ) / den)^2
    let e := Function.extend emb rad (fun _ => (0:ℝ))
    let s (l : Fin m) := min 2 (max 0 (e l))
    have hs (l) : s l ∈ Set.Icc (0:ℝ) 2 :=
      ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩
    apply certificates_of_unit_box n m p hp hbox s hs
    intro i k
    let a := f (.inl i)
    let b := f (.inr k)
    have hmem : dist a b ∈ D :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨(eA i).property,(eB k).property⟩, rfl⟩
    let u : D := ⟨dist a b, hmem⟩
    refine ⟨emb u, ?_⟩
    have hgeometry : dist a b ^ 2 = (a 0-b 0)^2 + (a 1-b 1)^2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs]
    have heq : (p (.inl i) 0 - p (.inr k) 0)^2 + (p (.inl i) 1 - p (.inr k) 1)^2 = rad u := by
      change ((a 0+R+1)/den - (b 0+R+1)/den)^2 + ((a 1+R+1)/den - (b 1+R+1)/den)^2 = (dist a b / den)^2
      rw [div_pow, hgeometry]
      ring_nf
    rw [heq]
    have norm1 (t : Fin 2) : (p (.inl i) t - p (.inr k) t)^2 ≤ 1 := by
      have ha := hbox (.inl i) t
      have hb := hbox (.inr k) t
      have h1 : |p (.inl i) t-p (.inr k) t| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
      simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hr0 : 0 ≤ rad u := sq_nonneg _
    have hr2 : rad u ≤ 2 := by linarith [heq, norm1 0, norm1 1]
    dsimp only [s,e]
    rw [emb.injective.extend_apply, max_eq_right hr0,min_eq_right hr2]

  intro h ε hε
  filter_upwards [h ε hε] with k hk
  obtain ⟨A,B,hA,hB,hAB,hbound⟩ := hk
  let m := (Erdos661.crossDistanceSet A B).card
  obtain ⟨L,hL⟩ := certificates_of_exact (2^k) m A B hA hB hAB (le_refl _)
  exact ⟨m,L,hbound,hL⟩

/-- The dyadic Euclidean assertion is equivalent to having finite rational grid
certificates at every requested precision. -/
theorem dyadic_iff_finite_grids : OMA.R_Erdos661_erdos_661_R2.H2 ↔ H2 :=
  ⟨finite_grids_of_dyadic, of_finite_grids⟩

end OMA.R_Erdos661_erdos_661_R2_H2_R1
