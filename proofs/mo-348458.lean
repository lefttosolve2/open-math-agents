import OMAStatements.S_mo_348458
import Mathlib

/-!
# Weighted objectives after successive coordinate minimization

We prove both parts of `OMA.S_mo_348458.main`:
1. The upper bound splits the weight vector `c` at `i₀ = σ 0` into `d i = min (c i) K`
   and the excess `(c i₀ - K)` at `i₀`, applying `OrderedMin` at `0` for `x i₀ ≤ z i₀`.
2. For the sharp lower bound on the triangle `P t u = convexHull ℝ {A t, B t, D u}`,
   every `LexMin` order uniquely selects either `A t` or `B t`, both of cost at least `t * K`,
   while choosing `u` sufficiently small pushes `C * cost (weights b K M) (D u)` below `t * K`.
-/

namespace OMA.P_mo_348458

open OMA.S_mo_348458
open LexTriangle LexSharp

lemma part1 :
    ∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)) (c : Fin (n + 1) → ℝ) (b K t : ℝ),
      0 < b → b ≤ K → 1 ≤ t → (∀ z ∈ S, ∀ i, 0 ≤ z i) →
      (∀ i, b ≤ c i) →
      (∀ (π : Equiv.Perm (Fin (n + 1))) x, OrderedMin S π x →
        ∀ z ∈ S, ∑ i, x i ≤ t * ∑ i, z i) →
      ∀ (σ : Equiv.Perm (Fin (n + 1))), K ≤ c (σ 0) → (∀ i, i ≠ σ 0 → c i ≤ K) →
        ∀ x, OrderedMin S σ x → ∀ z ∈ S,
          b * (∑ i, c i * x i) ≤ (t * K) * ∑ i, c i * z i := by
  intro n S c b K t hb hbK ht hnonneg hbc hsum σ hci0 hcle x hx z hz
  have hxS : x ∈ S := hx.1
  have hsum_xz : ∑ i, x i ≤ t * ∑ i, z i := hsum σ x hx z hz
  set i₀ : Fin (n + 1) := σ 0
  have hxi0_le : x i₀ ≤ z i₀ := by
    apply hx.2 0 z hz
    intro j hj
    exact False.elim (Fin.not_lt_zero j hj)
  have hx_nn : ∀ i, 0 ≤ x i := fun i => hnonneg x hxS i
  have hz_nn : ∀ i, 0 ≤ z i := fun i => hnonneg z hz i
  let d : Fin (n + 1) → ℝ := fun i => if i = i₀ then K else c i
  have hd_le : ∀ i, d i ≤ K := fun i => by
    by_cases hi : i = i₀
    · simp [d, hi]
    · simp [d, hi, hcle i hi]
  have hb_le_d : ∀ i, b ≤ d i := fun i => by
    by_cases hi : i = i₀
    · simp [d, hi, hbK]
    · simp [d, hi, hbc i]
  have hc_split_x : ∑ i, c i * x i = (∑ i, d i * x i) + (c i₀ - K) * x i₀ := by
    have hpt : ∀ i, c i * x i = d i * x i + (if i = i₀ then (c i₀ - K) * x i₀ else 0) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [d]; ring
      · simp [d, hi]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hc_split_z : ∑ i, c i * z i = (∑ i, d i * z i) + (c i₀ - K) * z i₀ := by
    have hpt : ∀ i, c i * z i = d i * z i + (if i = i₀ then (c i₀ - K) * z i₀ else 0) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [d]; ring
      · simp [d, hi]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hK_pos : 0 < K := lt_of_lt_of_le hb hbK
  have hterm1 : b * ∑ i, d i * x i ≤ (t * K) * ∑ i, d i * z i := by
    have h1 : ∑ i, d i * x i ≤ ∑ i, K * x i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_le i) (hx_nn i)
    have h2 : ∑ i, b * z i ≤ ∑ i, d i * z i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb_le_d i) (hz_nn i)
    have h1' : b * ∑ i, d i * x i ≤ b * (K * ∑ i, x i) := by
      rw [← Finset.mul_sum] at h1
      exact mul_le_mul_of_nonneg_left h1 hb.le
    have hsum' : b * (K * ∑ i, x i) ≤ b * (K * (t * ∑ i, z i)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_xz hK_pos.le) hb.le
    have h2' : (t * K) * ∑ i, b * z i ≤ (t * K) * ∑ i, d i * z i := by
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hK_pos.le)
    have heq : b * (K * (t * ∑ i, z i)) = (t * K) * ∑ i, b * z i := by
      rw [← Finset.mul_sum]
      ring
    linarith
  have hterm2 : b * ((c i₀ - K) * x i₀) ≤ (t * K) * ((c i₀ - K) * z i₀) := by
    have hex_nn : 0 ≤ c i₀ - K := sub_nonneg.mpr hci0
    have hbtK : b ≤ t * K := le_trans hbK (le_mul_of_one_le_left hK_pos.le ht)
    have hxz : (c i₀ - K) * x i₀ ≤ (c i₀ - K) * z i₀ :=
      mul_le_mul_of_nonneg_left hxi0_le hex_nn
    have hxz_nn : 0 ≤ (c i₀ - K) * z i₀ := mul_nonneg hex_nn (hz_nn i₀)
    have ha : b * ((c i₀ - K) * x i₀) ≤ b * ((c i₀ - K) * z i₀) :=
      mul_le_mul_of_nonneg_left hxz hb.le
    have hb' : b * ((c i₀ - K) * z i₀) ≤ (t * K) * ((c i₀ - K) * z i₀) :=
      mul_le_mul_of_nonneg_right hbtK hxz_nn
    exact le_trans ha hb'
  rw [hc_split_x, hc_split_z, mul_add, mul_add]
  exact add_le_add hterm1 hterm2

def Triangle (t u : ℝ) : Set Point :=
  {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    x = α • A t + β • B t + γ • D u}

lemma convex_triangle (t u : ℝ) : Convex ℝ (Triangle t u) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
  rcases hy with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
  refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · linear_combination a * hsum₁ + b * hsum₂ + hab
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma triangle_subset (t u : ℝ) : P t u ⊆ Triangle t u := by
  apply convexHull_min _ (convex_triangle t u)
  intro x hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp
  · refine ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp
  · refine ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp

lemma A_mem_P (t u : ℝ) : A t ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

lemma B_mem_P (t u : ℝ) : B t ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

lemma D_mem_P (t u : ℝ) : D u ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

lemma triangle_coords {t u : ℝ} {x : Point} (hx : x ∈ P t u) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x 0 = α * t + γ * u ∧ x 1 = β * t + γ * u ∧ x 2 = γ * (1 - 2 * u) := by
  rcases triangle_subset t u hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_, ?_, ?_⟩
  · simp [A, B, D]
  · simp [A, B, D]
  · simp [A, B, D]

lemma eq_B_of_x0_eq_zero {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {x : Point}
    (hx : x ∈ P t u) (hx0 : x 0 = 0) : x = B t := by
  rcases triangle_subset t u hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hcoord0 : α * t + γ * u = 0 := by
    simpa [A, B, D] using hx0
  have hα0 : α = 0 := by nlinarith
  have hγ0 : γ = 0 := by nlinarith
  have hβ1 : β = 1 := by linarith
  subst hα0; subst hγ0; subst hβ1
  simp

lemma eq_A_of_x1_eq_zero {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {x : Point}
    (hx : x ∈ P t u) (hx1 : x 1 = 0) : x = A t := by
  rcases triangle_subset t u hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hcoord1 : β * t + γ * u = 0 := by
    simpa [A, B, D] using hx1
  have hβ0 : β = 0 := by nlinarith
  have hγ0 : γ = 0 := by nlinarith
  have hα1 : α = 1 := by linarith
  subst hβ0; subst hγ0; subst hα1
  simp

lemma lexMin_classify {t u : ℝ} (ht : 1 ≤ t) (hu0 : 0 < u) (hu2 : u < 1 / 2)
    (σ : Equiv.Perm (Fin 3)) :
    (∃! x, LexMin (P t u) σ x) ∧
    (∀ x, LexMin (P t u) σ x → x = A t ∨ x = B t) := by
  have ht_pos : 0 < t := by linarith
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hnonneg : ∀ z ∈ P t u, ∀ i, 0 ≤ z i := by
    intro z hz i
    rcases triangle_coords hz with ⟨α, β, γ, hα, hβ, hγ, _, h0, h1, h2⟩
    rcases hfin3 i with rfl | rfl | rfl
    · rw [h0]; positivity
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
  have hcase0 : σ 0 = 0 → LexMin (P t u) σ (B t) ∧ ∀ x, LexMin (P t u) σ x → x = B t := by
    intro hσ0
    refine ⟨⟨B_mem_P t u, ?_⟩, ?_⟩
    · intro i z hz hagree
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [hσ0]
        simpa [B] using hnonneg z hz 0
      · have h0lt : (0 : Fin 3) < i'.succ := Fin.succ_pos i'
        have hz0 : z 0 = (B t) 0 := by
          simpa [hσ0] using hagree 0 h0lt
        have hzB : z = B t := eq_B_of_x0_eq_zero ht_pos hu0 hz (by simpa [B] using hz0)
        rw [hzB]
    · intro x hx
      have hxle : x 0 ≤ (B t) 0 := by
        have h0 := hx.2 0 (B t) (B_mem_P t u) (fun j hj => False.elim (Fin.not_lt_zero j hj))
        simpa [hσ0] using h0
      have hx0 : x 0 = 0 := le_antisymm (by simpa [B] using hxle) (hnonneg x hx.1 0)
      exact eq_B_of_x0_eq_zero ht_pos hu0 hx.1 hx0
  have hcase1 : σ 0 = 1 → LexMin (P t u) σ (A t) ∧ ∀ x, LexMin (P t u) σ x → x = A t := by
    intro hσ0
    refine ⟨⟨A_mem_P t u, ?_⟩, ?_⟩
    · intro i z hz hagree
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [hσ0]
        simpa [A] using hnonneg z hz 1
      · have h0lt : (0 : Fin 3) < i'.succ := Fin.succ_pos i'
        have hz1 : z 1 = (A t) 1 := by
          simpa [hσ0] using hagree 0 h0lt
        have hzA : z = A t := eq_A_of_x1_eq_zero ht_pos hu0 hz (by simpa [A] using hz1)
        rw [hzA]
    · intro x hx
      have hxle : x 1 ≤ (A t) 1 := by
        have h0 := hx.2 0 (A t) (A_mem_P t u) (fun j hj => False.elim (Fin.not_lt_zero j hj))
        simpa [hσ0] using h0
      have hx1 : x 1 = 0 := le_antisymm (by simpa [A] using hxle) (hnonneg x hx.1 1)
      exact eq_A_of_x1_eq_zero ht_pos hu0 hx.1 hx1
  have hcase20 : σ 0 = 2 → σ 1 = 0 →
      LexMin (P t u) σ (B t) ∧ ∀ x, LexMin (P t u) σ x → x = B t := by
    intro hσ0 hσ1
    refine ⟨⟨B_mem_P t u, ?_⟩, ?_⟩
    · intro i z hz hagree
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hσ0]; simpa [B] using hnonneg z hz 2
      · rw [hσ1]; simpa [B] using hnonneg z hz 0
      · have hz0 : z 0 = 0 := by
          simpa [hσ1, B] using hagree 1 (by decide)
        have hzB : z = B t := eq_B_of_x0_eq_zero ht_pos hu0 hz hz0
        rw [hzB]
    · intro x hx
      have hx2_le : x 2 ≤ (B t) 2 := by
        have h0 := hx.2 0 (B t) (B_mem_P t u) (fun j hj => False.elim (Fin.not_lt_zero j hj))
        simpa [hσ0] using h0
      have hx2 : x 2 = 0 := le_antisymm (by simpa [B] using hx2_le) (hnonneg x hx.1 2)
      have hx0_le : x 0 ≤ (B t) 0 := by
        have h1 := hx.2 1 (B t) (B_mem_P t u) (fun j hj => by
          have hj0 : j = 0 := Fin.ext (by have : j.val < 1 := hj; omega)
          subst hj0
          simpa [hσ0, B] using hx2.symm)
        simpa [hσ1] using h1
      have hx0 : x 0 = 0 := le_antisymm (by simpa [B] using hx0_le) (hnonneg x hx.1 0)
      exact eq_B_of_x0_eq_zero ht_pos hu0 hx.1 hx0
  have hcase21 : σ 0 = 2 → σ 1 = 1 →
      LexMin (P t u) σ (A t) ∧ ∀ x, LexMin (P t u) σ x → x = A t := by
    intro hσ0 hσ1
    refine ⟨⟨A_mem_P t u, ?_⟩, ?_⟩
    · intro i z hz hagree
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hσ0]; simpa [A] using hnonneg z hz 2
      · rw [hσ1]; simpa [A] using hnonneg z hz 1
      · have hz1 : z 1 = 0 := by
          simpa [hσ1, A] using hagree 1 (by decide)
        have hzA : z = A t := eq_A_of_x1_eq_zero ht_pos hu0 hz hz1
        rw [hzA]
    · intro x hx
      have hx2_le : x 2 ≤ (A t) 2 := by
        have h0 := hx.2 0 (A t) (A_mem_P t u) (fun j hj => False.elim (Fin.not_lt_zero j hj))
        simpa [hσ0] using h0
      have hx2 : x 2 = 0 := le_antisymm (by simpa [A] using hx2_le) (hnonneg x hx.1 2)
      have hx1_le : x 1 ≤ (A t) 1 := by
        have h1 := hx.2 1 (A t) (A_mem_P t u) (fun j hj => by
          have hj0 : j = 0 := Fin.ext (by have : j.val < 1 := hj; omega)
          subst hj0
          simpa [hσ0, A] using hx2.symm)
        simpa [hσ1] using h1
      have hx1 : x 1 = 0 := le_antisymm (by simpa [A] using hx1_le) (hnonneg x hx.1 1)
      exact eq_A_of_x1_eq_zero ht_pos hu0 hx.1 hx1
  rcases hfin3 (σ 0) with h0 | h1 | h2
  · obtain ⟨hlex, huniq⟩ := hcase0 h0
    exact ⟨⟨B t, hlex, huniq⟩, fun x hx => Or.inr (huniq x hx)⟩
  · obtain ⟨hlex, huniq⟩ := hcase1 h1
    exact ⟨⟨A t, hlex, huniq⟩, fun x hx => Or.inl (huniq x hx)⟩
  · have hσ1_ne : σ 1 ≠ 2 := by
      intro h21
      have h01 : (1 : Fin 3) = 0 := σ.injective (h21.trans h2.symm)
      exact absurd h01 (by decide)
    rcases hfin3 (σ 1) with h10 | h11 | h12
    · obtain ⟨hlex, huniq⟩ := hcase20 h2 h10
      exact ⟨⟨B t, hlex, huniq⟩, fun x hx => Or.inr (huniq x hx)⟩
    · obtain ⟨hlex, huniq⟩ := hcase21 h2 h11
      exact ⟨⟨A t, hlex, huniq⟩, fun x hx => Or.inl (huniq x hx)⟩
    · exact False.elim (hσ1_ne h12)

lemma part2 :
    ∀ b K M t C : ℝ, 0 < b → b ≤ K → K ≤ M → 1 ≤ t → 0 ≤ C → C * b < t * K →
      ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧
        (∀ x ∈ P t u, ∀ i, 0 ≤ x i) ∧
        D u ∈ P t u ∧ (∑ i, D u i) = 1 ∧ (∀ z ∈ P t u, 1 ≤ ∑ i, z i) ∧
        0 < cost (weights b K M) (D u) ∧
        (∀ σ, ∃! x, LexMin (P t u) σ x) ∧
        (∀ σ x, LexMin (P t u) σ x →
          (∑ i, x i) = t ∧ C * cost (weights b K M) (D u) < cost (weights b K M) x) := by
  intro b K M t C hb hbK hKM ht hC hCb
  have hK : 0 < K := by linarith
  have hM : 0 < M := by linarith
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  set δ : ℝ := t * K - C * b
  have hδ : 0 < δ := sub_pos.mpr hCb
  have hCMK : 0 < C * (M + K) + 1 := by nlinarith
  have hden_pos : 0 < 2 * (C * (M + K) + 1) := by positivity
  set u : ℝ := min (1 / 4) (δ / (2 * (C * (M + K) + 1)))
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos hδ hden_pos)
  have hu2 : u < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu_le : u ≤ δ / (2 * (C * (M + K) + 1)) := min_le_right _ _
  have hnonneg : ∀ x ∈ P t u, ∀ i, 0 ≤ x i := by
    intro x hx i
    rcases triangle_coords hx with ⟨α, β, γ, hα, hβ, hγ, _, h0, h1, h2⟩
    rcases hfin3 i with rfl | rfl | rfl
    · rw [h0]; nlinarith
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
  have hD_mem : D u ∈ P t u := D_mem_P t u
  have hD_sum : (∑ i, D u i) = 1 := by
    rw [Fin.sum_univ_three]
    change u + u + (1 - 2 * u) = 1
    ring
  have hz_sum : ∀ z ∈ P t u, 1 ≤ ∑ i, z i := by
    intro z hz
    rcases triangle_coords hz with ⟨α, β, γ, hα, hβ, hγ, hsum, h0, h1, h2⟩
    rw [Fin.sum_univ_three, h0, h1, h2]
    nlinarith
  have hcost_D_eq : cost (weights b K M) (D u) = b + u * ((M - b) + (K - b)) := by
    rw [cost, Fin.sum_univ_three]
    change M * u + K * u + b * (1 - 2 * u) = b + u * ((M - b) + (K - b))
    ring
  have hcost_D_pos : 0 < cost (weights b K M) (D u) := by
    rw [hcost_D_eq]
    nlinarith
  have hC_bound : C * cost (weights b K M) (D u) < t * K := by
    rw [hcost_D_eq]
    have hdiff_le : (M - b) + (K - b) ≤ M + K := by linarith
    have hCu1 : C * (u * ((M - b) + (K - b))) ≤ C * (u * (M + K)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le hu0.le) hC
    have hCu2 : C * (u * (M + K)) ≤ u * (C * (M + K) + 1) := by
      have : C * (u * (M + K)) = u * (C * (M + K)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have hCu3 : u * (C * (M + K) + 1) ≤ δ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hu_le hCMK.le
      have heq : δ / (2 * (C * (M + K) + 1)) * (C * (M + K) + 1) = δ / 2 := by
        field_simp [hCMK.ne']
      linarith
    linarith
  refine ⟨u, hu0, hu2, hnonneg, hD_mem, hD_sum, hz_sum, hcost_D_pos, ?_, ?_⟩
  · intro σ
    exact (lexMin_classify ht hu0 hu2 σ).1
  · intro σ x hx
    rcases (lexMin_classify ht hu0 hu2 σ).2 x hx with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp [Fin.sum_univ_three, A]
      · have hcostA : cost (weights b K M) (A t) = M * t := by
          simp [cost, Fin.sum_univ_three, weights, A]
        rw [hcostA]
        have hKt : t * K ≤ M * t := by nlinarith
        exact lt_of_lt_of_le hC_bound hKt
    · refine ⟨?_, ?_⟩
      · simp [Fin.sum_univ_three, B]
      · have hcostB : cost (weights b K M) (B t) = K * t := by
          simp [cost, Fin.sum_univ_three, weights, B]
        rw [hcostB]
        linarith

end OMA.P_mo_348458

theorem OMA.solution : type_of% @OMA.S_mo_348458.main :=
  ⟨OMA.P_mo_348458.part1, OMA.P_mo_348458.part2⟩
