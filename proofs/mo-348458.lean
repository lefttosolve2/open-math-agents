import OMAStatements.S_mo_348458
import Mathlib

namespace P14J6M348458

open OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp

theorem part1 : ∀ (n : ℕ) (S : Set (Fin (n+1) → ℝ)) (c : Fin (n+1) → ℝ) (b K t : ℝ),
      0 < b → b ≤ K → 1 ≤ t → (∀ z ∈ S, ∀ i, 0 ≤ z i) →
      (∀ i, b ≤ c i) →
      (∀ (π : Equiv.Perm (Fin (n+1))) x, OrderedMin S π x →
        ∀ z ∈ S, ∑ i, x i ≤ t * ∑ i, z i) →
      ∀ (σ : Equiv.Perm (Fin (n+1))), K ≤ c (σ 0) → (∀ i, i ≠ σ 0 → c i ≤ K) →
        ∀ x, OrderedMin S σ x → ∀ z ∈ S,
          b * (∑ i, c i*x i) ≤ (t*K) * ∑ i, c i*z i := by
  intro n S c b K t hb hbK ht hnn hbc hall σ hc0 hci x hx z hz
  set i0 := σ 0 with hi0
  have hxS := hx.1
  have hx0 : x i0 ≤ z i0 := hx.2 0 z hz (fun j hj => absurd hj (Fin.not_lt_zero j))
  have hsum := hall σ x hx z hz
  have hxn := hnn x hxS
  have hzn := hnn z hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum ⊢
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum ⊢
  have hX : ∑ i ∈ Finset.univ.erase i0, c i * x i ≤ K * ∑ i ∈ Finset.univ.erase i0, x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hci i (Finset.ne_of_mem_erase hi)) (hxn i)
  have hZ : b * ∑ i ∈ Finset.univ.erase i0, z i ≤ ∑ i ∈ Finset.univ.erase i0, c i * z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hbc i) (hzn i)
  have hXs : 0 ≤ ∑ i ∈ Finset.univ.erase i0, x i := Finset.sum_nonneg (fun i _ => hxn i)
  have hZs : 0 ≤ ∑ i ∈ Finset.univ.erase i0, z i := Finset.sum_nonneg (fun i _ => hzn i)
  have hK0 : 0 < K := lt_of_lt_of_le hb hbK
  have hc0' : 0 < c i0 := lt_of_lt_of_le hK0 hc0
  have h1 : b * (c i0 - K) * x i0 ≤ t * K * (c i0 - b) * z i0 := by
    have e1 : b * (c i0 - K) ≤ t * K * (c i0 - b) := by
      have hbt : b ≤ t * K := by nlinarith
      exact mul_le_mul hbt (by linarith) (by linarith) (by nlinarith)
    have e2 : 0 ≤ b * (c i0 - K) := by nlinarith
    calc b * (c i0 - K) * x i0 ≤ b * (c i0 - K) * z i0 := mul_le_mul_of_nonneg_left hx0 e2
      _ ≤ t * K * (c i0 - b) * z i0 := mul_le_mul_of_nonneg_right e1 (hzn i0)
  have h2 : b * K * (x i0 + ∑ i ∈ Finset.univ.erase i0, x i) ≤
      t * K * b * (z i0 + ∑ i ∈ Finset.univ.erase i0, z i) := by
    have : 0 ≤ b * K := by positivity
    nlinarith
  have htK : 0 ≤ t * K := by nlinarith
  have p1 := mul_le_mul_of_nonneg_left hX hb.le
  have p2 := mul_le_mul_of_nonneg_left hZ htK
  nlinarith [p1, p2, h1, h2]

def Good (t u : ℝ) (z : Fin 3 → ℝ) : Prop :=
  0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ u * z 2 ≤ (1 - 2 * u) * z 0 ∧ u * z 2 ≤ (1 - 2 * u) * z 1 ∧
    (1 - 2 * u) * (z 0 + z 1) + (t - 2 * u) * z 2 = (1 - 2 * u) * t ∧ 1 ≤ z 0 + z 1 + z 2

theorem good_convex (t u : ℝ) (hu : 0 < u) (hu2 : u < 1 / 2) : Convex ℝ {z | Good t u z} := by
  intro x hx y hy a c ha hc hac
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := hy
  simp only [Set.mem_ofPred_eq, Good, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hc]
  · nlinarith [mul_le_mul_of_nonneg_left x4 ha, mul_le_mul_of_nonneg_left y4 hc]
  · linear_combination a * x5 + c * y5 + (1 - 2 * u) * t * hac
  · nlinarith [mul_le_mul_of_nonneg_left x6 ha, mul_le_mul_of_nonneg_left y6 hc]

theorem P_good (t u : ℝ) (ht : 1 ≤ t) (hu : 0 < u) (hu2 : u < 1 / 2) :
    ∀ z ∈ P t u, Good t u z := by
  intro z hz
  have hsub : P t u ⊆ {z | Good t u z} := by
    apply convexHull_min _ (good_convex t u hu hu2)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [A, B, D] <;> nlinarith
  exact hsub hz

theorem A_mem (t u : ℝ) : A t ∈ P t u := subset_convexHull ℝ _ (by simp)
theorem B_mem (t u : ℝ) : B t ∈ P t u := subset_convexHull ℝ _ (by simp)
theorem D_mem (t u : ℝ) : D u ∈ P t u := subset_convexHull ℝ _ (by simp)

theorem eqB (t u : ℝ) (ht : 1 ≤ t) (hu : 0 < u) (hu2 : u < 1 / 2) (z : Fin 3 → ℝ)
    (hz : z ∈ P t u) (h0 : z 0 = 0) : z = B t := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := P_good t u ht hu hu2 z hz
  have hz2 : z 2 = 0 := by
    rw [h0] at g3
    nlinarith
  have hz1 : z 1 = t := by
    rw [h0, hz2] at g5
    have : (1 - 2 * u) ≠ 0 := by linarith
    have := mul_left_cancel₀ this (show (1 - 2 * u) * z 1 = (1 - 2 * u) * t by linarith)
    exact this
  funext i
  fin_cases i <;> simp [B, h0, hz1, hz2]

theorem eqA (t u : ℝ) (ht : 1 ≤ t) (hu : 0 < u) (hu2 : u < 1 / 2) (z : Fin 3 → ℝ)
    (hz : z ∈ P t u) (h1 : z 1 = 0) : z = A t := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := P_good t u ht hu hu2 z hz
  have hz2 : z 2 = 0 := by
    rw [h1] at g4
    nlinarith
  have hz0 : z 0 = t := by
    rw [h1, hz2] at g5
    have : (1 - 2 * u) ≠ 0 := by linarith
    exact mul_left_cancel₀ this (show (1 - 2 * u) * z 0 = (1 - 2 * u) * t by linarith)
  funext i
  fin_cases i <;> simp [A, h1, hz0, hz2]

theorem lexVertex (t u : ℝ) (ht : 1 ≤ t) (hu : 0 < u) (hu2 : u < 1 / 2)
    (s : Fin 3) (v : Fin 3 → ℝ) (hv : v ∈ P t u) (hs : v s = 0) (h2 : v 2 = 0)
    (hn : ∀ z ∈ P t u, 0 ≤ z s) (he : ∀ z ∈ P t u, z s = 0 → z = v)
    (σ : Equiv.Perm (Fin 3)) (hσ : σ 0 = s ∨ (σ 0 = 2 ∧ σ 1 = s)) :
    LexMin (P t u) σ v ∧ ∀ x, LexMin (P t u) σ x → x = v := by
  have hn2 z (hz : z ∈ P t u) := (P_good t u ht hu hu2 z hz).2.2.1
  have hfirst (x : Fin 3 → ℝ) (hx : LexMin (P t u) σ x) :=
    hx.2 0 v hv (fun j hj => (Fin.not_lt_zero j hj).elim)
  constructor
  · refine ⟨hv, ?_⟩
    intro i z hz hj
    rcases hσ with h | ⟨h0, h1⟩
    · by_cases hi : i = 0
      · simpa [hi, h, hs] using hn z hz
      · rw [he z hz (by simpa [h, hs] using hj 0 (Fin.pos_iff_ne_zero.2 hi))]
    · fin_cases i
      · simpa [h0, h2] using hn2 z hz
      · simpa [h1, hs] using hn z hz
      · rw [he z hz (by simpa [h1, hs] using hj 1 (by decide))]
  · intro x hx
    apply he x hx.1 (le_antisymm ?_ (hn x hx.1))
    rcases hσ with h | ⟨h0, h1⟩
    · simpa [h, hs] using hfirst x hx
    · have hx2 : x 2 = 0 := le_antisymm (by simpa [h0, h2] using hfirst x hx) (hn2 x hx.1)
      have h := hx.2 1 v hv (fun j hj => by
        have : j = 0 := by omega
        subst j
        rw [h0, h2, hx2])
      simpa [h1, hs] using h

theorem cases_sigma (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) ∨ (σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) := by
  have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
  generalize σ 0 = a at hne ⊢
  generalize σ 1 = c at hne ⊢
  fin_cases a <;> fin_cases c <;> simp_all <;> decide

end P14J6M348458

open P14J6M348458 OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp in
theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  refine ⟨part1, ?_⟩
  intro b K M t C hb hbK hKM ht hC hCb
  have hK0 : 0 < K := lt_of_lt_of_le hb hbK
  set u : ℝ := min (1 / 4) ((t * K - C * b) / (2 * (C * (M + K) + 1))) with hudef
  have hgap : 0 < t * K - C * b := by linarith
  have hden : 0 < 2 * (C * (M + K) + 1) := by nlinarith [mul_nonneg hC (show 0 ≤ M + K by linarith)]
  have hu : 0 < u := lt_min (by norm_num) (div_pos hgap hden)
  have hu2 : u < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu3 : u ≤ (t * K - C * b) / (2 * (C * (M + K) + 1)) := min_le_right _ _
  have hcostD : cost (weights b K M) (D u) = M * u + K * u + b * (1 - 2 * u) := by
    simp [cost, weights, D, Fin.sum_univ_three]
  have hcostA : cost (weights b K M) (A t) = M * t := by
    simp [cost, weights, A, Fin.sum_univ_three]
  have hcostB : cost (weights b K M) (B t) = K * t := by
    simp [cost, weights, B, Fin.sum_univ_three]
  have hCD : C * cost (weights b K M) (D u) < K * t := by
    rw [hcostD]
    have h1 : u * (2 * (C * (M + K) + 1)) ≤ t * K - C * b := by
      rw [le_div_iff₀ hden] at hu3
      exact hu3
    nlinarith [mul_nonneg hC hb.le, mul_nonneg hC hu.le]
  have lexA σ h := lexVertex t u ht hu hu2 1 (A t) (A_mem t u) (by simp [A])
    (by simp [A]) (fun z hz => (P_good t u ht hu hu2 z hz).2.1) (eqA t u ht hu hu2) σ h
  have lexB σ h := lexVertex t u ht hu hu2 0 (B t) (B_mem t u) (by simp [B])
    (by simp [B]) (fun z hz => (P_good t u ht hu hu2 z hz).1) (eqB t u ht hu hu2) σ h
  refine ⟨u, hu, hu2, ?_, D_mem t u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    obtain ⟨g0, g1, g2, -, -, -, -⟩ := P_good t u ht hu hu2 x hx
    fin_cases i <;> assumption
  · simp [D, Fin.sum_univ_three]
    ring
  · intro z hz
    have := (P_good t u ht hu hu2 z hz).2.2.2.2.2.2
    simpa [Fin.sum_univ_three] using this
  · rw [hcostD]
    nlinarith
  · intro σ
    rcases cases_sigma σ with h | h
    · exact ⟨B t, lexB σ h⟩
    · exact ⟨A t, lexA σ h⟩
  · intro σ x hx
    rcases cases_sigma σ with h | h
    · rw [(lexB σ h).2 x hx]
      refine ⟨by simp [B, Fin.sum_univ_three], ?_⟩
      rw [hcostB]
      exact hCD
    · rw [(lexA σ h).2 x hx]
      refine ⟨by simp [A, Fin.sum_univ_three], ?_⟩
      rw [hcostA]
      nlinarith
