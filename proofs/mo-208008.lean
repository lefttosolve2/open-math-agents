import OMAStatements.S_mo_208008
import Mathlib

namespace OMAX
open OMA.S_mo_208008

def X (x : Plane) : ℝ := x 0
def Y (x : Plane) : ℝ := x 1
noncomputable def mk (a b : ℝ) : Plane := !₂[a, b]
def d2 (x y : Plane) : ℝ := (X x - X y) ^ 2 + (Y x - Y y) ^ 2
def nn (x : Plane) : ℝ := X x ^ 2 + Y x ^ 2

lemma X_mk (a b : ℝ) : X (mk a b) = a := by simp [X, mk]
lemma Y_mk (a b : ℝ) : Y (mk a b) = b := by simp [Y, mk]
lemma X_zero : X 0 = 0 := by simp [X]
lemma Y_zero : Y 0 = 0 := by simp [Y]

lemma dist_sq (x y : Plane) : dist x y ^ 2 = d2 x y := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  rfl

lemma ext' (x y : Plane) (h0 : X x = X y) (h1 : Y x = Y y) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_eq_of (x y : Plane) (s : ℝ) (hs : 0 ≤ s) (h : d2 x y = s ^ 2) : dist x y = s := by
  rw [← Real.sqrt_sq hs, ← h, ← dist_sq, Real.sqrt_sq dist_nonneg]

lemma dist_le_iff' (x y : Plane) (r : ℝ) (hr : 0 ≤ r) : dist x y ≤ r ↔ d2 x y ≤ r ^ 2 := by
  rw [← dist_sq]
  have h0 := dist_nonneg (x := x) (y := y)
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push_neg at h'; nlinarith

noncomputable def cnt (S : Finset Plane) (c : Plane) (r : ℝ) : ℕ :=
  (S.filter (fun p => d2 p c ≤ r ^ 2)).card

lemma cnt_eq (S : Finset Plane) (c : Plane) (r : ℝ) (hr : 0 ≤ r) :
    countInDisk S c r = cnt S c r := by
  unfold countInDisk cnt
  congr 1
  ext p
  simp only [Finset.mem_filter, Metric.mem_closedBall]
  rw [dist_le_iff' p c r hr]

def Good (S : Finset Plane) (r : ℝ) : Prop :=
  ∀ (c₁ c₂ : Plane), IsTangentPair 0 (2 * r) c₁ c₂ →
        Odd (countInDisk S c₁ (2 * r)) ∧
        Odd (countInDisk S c₂ (2 * r)) ∧
        (∀ (c₁₁ c₁₂ : Plane), IsTangentPair c₁ r c₁₁ c₁₂ →
          Even (countInDisk S c₁₁ r) ∧ Even (countInDisk S c₁₂ r)) ∧
        (∀ (c₂₁ c₂₂ : Plane), IsTangentPair c₂ r c₂₁ c₂₂ →
          Even (countInDisk S c₂₁ r) ∧ Even (countInDisk S c₂₂ r))

lemma tangent0 (r : ℝ) (hr : 0 < r) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 4 * r ^ 2) :
    IsTangentPair 0 (2 * r) (mk a b) (mk (-a) (-b)) := by
  have h1 : dist (mk a b) 0 = 2 * r := by
    apply dist_eq_of _ _ _ (by linarith)
    simp only [d2, X_mk, Y_mk, X_zero, Y_zero]; linear_combination h
  have h2 : dist (mk (-a) (-b)) 0 = 2 * r := by
    apply dist_eq_of _ _ _ (by linarith)
    simp only [d2, X_mk, Y_mk, X_zero, Y_zero]; linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x (mk a b) 0
    linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x (mk (-a) (-b)) 0
    linarith
  · apply dist_eq_of _ _ _ (by linarith)
    simp only [d2, X_mk, Y_mk]; linear_combination 4 * h

lemma tangent1 (r : ℝ) (hr : 0 < r) (c : Plane) (a b : ℝ) (h : d2 c (mk a b) = r ^ 2) :
    IsTangentPair (mk a b) r c (mk (2 * a - X c) (2 * b - Y c)) := by
  have h' : (X c - a) ^ 2 + (Y c - b) ^ 2 = r ^ 2 := by
    have := h; simp only [d2, X_mk, Y_mk] at this; exact this
  have h1 : dist c (mk a b) = r := dist_eq_of _ _ _ hr.le h
  have h2 : dist (mk (2 * a - X c) (2 * b - Y c)) (mk a b) = r := by
    apply dist_eq_of _ _ _ hr.le
    simp only [d2, X_mk, Y_mk]; linear_combination h'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x c (mk a b)
    linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x (mk (2 * a - X c) (2 * b - Y c)) (mk a b)
    linarith
  · apply dist_eq_of _ _ _ (by linarith)
    simp only [d2, X_mk, Y_mk]; linear_combination 4 * h'

lemma circ (N r : ℝ) (hr : 0 < r) (h1 : r ^ 2 ≤ N) (h2 : N ≤ 9 * r ^ 2) :
    ∃ α β : ℝ, (α ^ 2 + β ^ 2) * N = 4 * r ^ 2 ∧ α * N = (N + 3 * r ^ 2) / 2 := by
  have hN : 0 < N := by nlinarith
  have hK := Real.sq_sqrt (show (0:ℝ) ≤ -(N - r ^ 2) * (N - 9 * r ^ 2) by nlinarith)
  refine ⟨(N + 3 * r ^ 2) / (2 * N), Real.sqrt (-(N - r ^ 2) * (N - 9 * r ^ 2)) / (2 * N), ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hK]
    field_simp
    ring
  · field_simp

lemma even_lemma (S : Finset Plane) (r : ℝ) (hr : 0 < r) (H : Good S r) (c : Plane)
    (h1 : r ^ 2 ≤ nn c) (h2 : nn c ≤ 9 * r ^ 2) : Even (cnt S c r) := by
  obtain ⟨α, β, hab, hα⟩ := circ (nn c) r hr h1 h2
  simp only [nn] at hab hα
  have hn1 : (α * X c - β * Y c) ^ 2 + (α * Y c + β * X c) ^ 2 = 4 * r ^ 2 := by
    linear_combination hab
  have hd : d2 c (mk (α * X c - β * Y c) (α * Y c + β * X c)) = r ^ 2 := by
    simp only [d2, X_mk, Y_mk]
    linear_combination (-2) * hα + hab
  have T1 := tangent0 r hr _ _ hn1
  have T2 := tangent1 r hr c _ _ hd
  have := ((H _ _ T1).2.2.1 _ _ T2).1
  rwa [cnt_eq S c r hr.le] at this

lemma ite_or {P A B : Prop} [Decidable P] [Decidable A] [Decidable B] (h : P ↔ A ∨ B)
    (hd : ¬ (A ∧ B)) :
    (if P then 1 else 0 : ℕ) = (if A then 1 else 0) + (if B then 1 else 0) := by
  by_cases hP : P <;> by_cases hA : A <;> by_cases hB : B <;> simp [hP, hA, hB] <;> tauto

lemma ite3 {P A B C : Prop} [Decidable P] [Decidable A] [Decidable B] [Decidable C]
    (h : P ↔ A ∨ B ∨ C) (hab : ¬ (A ∧ B)) (hac : ¬ (A ∧ C)) (hbc : ¬ (B ∧ C)) :
    (if P then 1 else 0 : ℕ) = (if A then 1 else 0) + (if B then 1 else 0) +
      (if C then 1 else 0) := by
  by_cases hP : P <;> by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;>
    simp [hP, hA, hB, hC] <;> tauto

lemma small (A J V : ℝ) (hV : 0 ≤ V) (hA : 0 < A) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ ≤ ε → |2 * δ * J + δ ^ 2 * V| < A := by
  have hM : 0 < 2 * |J| + V + 1 := by positivity
  refine ⟨min 1 (A / (2 * |J| + V + 1)), lt_min one_pos (div_pos hA hM), fun δ hδ hδε => ?_⟩
  have hd1 : δ ≤ 1 := le_trans hδε (min_le_left _ _)
  have hd2 : δ ≤ A / (2 * |J| + V + 1) := le_trans hδε (min_le_right _ _)
  have e : A / (2 * |J| + V + 1) * (2 * |J| + V + 1) = A := by field_simp
  have hdm : δ * (2 * |J| + V + 1) ≤ A := by
    have := mul_le_mul_of_nonneg_right hd2 hM.le
    linarith
  have hdm' : 2 * (δ * |J|) + δ * V + δ ≤ A := by
    have : δ * (2 * |J| + V + 1) = 2 * (δ * |J|) + δ * V + δ := by ring
    linarith
  have e1 := mul_le_mul_of_nonneg_left (neg_abs_le J) hδ.le
  have e2 := mul_le_mul_of_nonneg_left (le_abs_self J) hδ.le
  have e3 : δ ^ 2 * V ≤ δ * V := by
    have := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hδ.le hV)
    nlinarith
  have e4 : 0 ≤ δ ^ 2 * V := by positivity
  rw [abs_lt]
  constructor <;> nlinarith

lemma fin_delta {α : Type*} (Q : α → ℝ → Prop) (T : Finset α) :
    (∀ p ∈ T, ∃ ε > 0, ∀ δ, 0 < δ → δ ≤ ε → Q p δ) →
      ∃ ε > 0, ∀ p ∈ T, ∀ δ, 0 < δ → δ ≤ ε → Q p δ := by
  classical
  refine Finset.induction_on T ?_ ?_
  · intro _
    exact ⟨1, one_pos, fun p hp => by simp at hp⟩
  · intro a s _ ih h
    obtain ⟨ε1, h1, hq1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ε2, h2, hq2⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    refine ⟨min ε1 ε2, lt_min h1 h2, fun p hp δ hδ hδε => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hq1 δ hδ (le_trans hδε (min_le_left _ _))
    · exact hq2 p hp δ hδ (le_trans hδε (min_le_right _ _))

lemma point_ok (r : ℝ) (c p : Plane) (v0 v1 : ℝ) (hv : 0 < v0 ^ 2 + v1 ^ 2) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ ≤ ε →
      (d2 p (mk (X c + δ * v0) (Y c + δ * v1)) ≤ r ^ 2 ↔
        (d2 p c < r ^ 2 ∨ (d2 p c = r ^ 2 ∧ 0 < (X p - X c) * v0 + (Y p - Y c) * v1))) := by
  have key : ∀ δ : ℝ, d2 p (mk (X c + δ * v0) (Y c + δ * v1)) = d2 p c +
      (2 * δ * (-((X p - X c) * v0 + (Y p - Y c) * v1)) + δ ^ 2 * (v0 ^ 2 + v1 ^ 2)) := by
    intro δ; simp only [d2, X_mk, Y_mk]; ring
  rcases lt_trichotomy (d2 p c) (r ^ 2) with h | h | h
  · obtain ⟨ε, hε, hs⟩ := small (r ^ 2 - d2 p c) (-((X p - X c) * v0 + (Y p - Y c) * v1))
      (v0 ^ 2 + v1 ^ 2) hv.le (by linarith)
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    have := (abs_lt.1 (hs δ hδ hδε)).2
    rw [key]
    exact ⟨fun _ => Or.inl h, fun _ => by linarith⟩
  · by_cases hI : 0 < (X p - X c) * v0 + (Y p - Y c) * v1
    · refine ⟨((X p - X c) * v0 + (Y p - Y c) * v1) / (v0 ^ 2 + v1 ^ 2), div_pos hI hv,
        fun δ hδ hδε => ?_⟩
      have e : ((X p - X c) * v0 + (Y p - Y c) * v1) / (v0 ^ 2 + v1 ^ 2) * (v0 ^ 2 + v1 ^ 2)
          = (X p - X c) * v0 + (Y p - Y c) * v1 := by field_simp
      have h3 : δ * (v0 ^ 2 + v1 ^ 2) ≤ (X p - X c) * v0 + (Y p - Y c) * v1 := by
        have := mul_le_mul_of_nonneg_right hδε hv.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
      rw [key]
      constructor
      · intro _; exact Or.inr ⟨h, hI⟩
      · intro _; nlinarith
    · refine ⟨1, one_pos, fun δ hδ _ => ?_⟩
      push_neg at hI
      have h5 := mul_pos (pow_pos hδ 2) hv
      have h6 := mul_nonneg hδ.le (neg_nonneg.2 hI)
      rw [key]
      constructor
      · intro h'; exfalso; nlinarith
      · rintro (h' | ⟨_, h'⟩)
        · linarith
        · linarith
  · obtain ⟨ε, hε, hs⟩ := small (d2 p c - r ^ 2) (-((X p - X c) * v0 + (Y p - Y c) * v1))
      (v0 ^ 2 + v1 ^ 2) hv.le (by linarith)
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    have := (abs_lt.1 (hs δ hδ hδε)).1
    rw [key]
    constructor
    · intro h'; linarith
    · rintro (h' | ⟨h', _⟩) <;> linarith

set_option maxHeartbeats 1000000 in
lemma pert (S : Finset Plane) (r : ℝ) (hr : 0 < r)
    (hE : ∀ c : Plane, r ^ 2 ≤ nn c → nn c ≤ 9 * r ^ 2 → Even (cnt S c r))
    (c : Plane) (h1 : r ^ 2 < nn c) (h2 : nn c < 9 * r ^ 2) (v0 v1 : ℝ)
    (hv : 0 < v0 ^ 2 + v1 ^ 2) :
    Even ((S.filter (fun p => d2 p c < r ^ 2)).card +
      (S.filter (fun p => d2 p c = r ^ 2 ∧ 0 < (X p - X c) * v0 + (Y p - Y c) * v1)).card) := by
  obtain ⟨ε0, hε0, hann⟩ := small (min (nn c - r ^ 2) (9 * r ^ 2 - nn c))
    (X c * v0 + Y c * v1) (v0 ^ 2 + v1 ^ 2) hv.le (lt_min (by linarith) (by linarith))
  obtain ⟨ε1, hε1, hpt⟩ := fin_delta (fun p δ =>
      (d2 p (mk (X c + δ * v0) (Y c + δ * v1)) ≤ r ^ 2 ↔
        (d2 p c < r ^ 2 ∨ (d2 p c = r ^ 2 ∧ 0 < (X p - X c) * v0 + (Y p - Y c) * v1)))) S
    (fun p _ => point_ok r c p v0 v1 hv)
  have hδ : 0 < min ε0 ε1 := lt_min hε0 hε1
  have hb := abs_lt.1 (hann (min ε0 ε1) hδ (min_le_left _ _))
  have hm1 := min_le_left (nn c - r ^ 2) (9 * r ^ 2 - nn c)
  have hm2 := min_le_right (nn c - r ^ 2) (9 * r ^ 2 - nn c)
  have hnc : nn (mk (X c + min ε0 ε1 * v0) (Y c + min ε0 ε1 * v1)) = nn c +
      (2 * min ε0 ε1 * (X c * v0 + Y c * v1) + min ε0 ε1 ^ 2 * (v0 ^ 2 + v1 ^ 2)) := by
    simp only [nn, X_mk, Y_mk]; ring
  have hev := hE (mk (X c + min ε0 ε1 * v0) (Y c + min ε0 ε1 * v1))
    (by rw [hnc]; linarith) (by rw [hnc]; linarith)
  unfold cnt at hev
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.card_filter] at hev
  convert hev using 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  symm
  apply ite_or (hpt p hp _ hδ (min_le_right _ _))
  rintro ⟨h', h'', _⟩
  linarith

set_option maxHeartbeats 1000000 in
lemma refl (S : Finset Plane) (r : ℝ) (hr : 0 < r)
    (hE : ∀ c : Plane, r ^ 2 ≤ nn c → nn c ≤ 9 * r ^ 2 → Even (cnt S c r))
    (c : Plane) (h1 : r ^ 2 < nn c) (h2 : nn c < 9 * r ^ 2) (q : Plane) (hq : q ∈ S)
    (hqc : d2 q c = r ^ 2) : mk (2 * X c - X q) (2 * Y c - Y q) ∈ S := by
  by_contra hnot
  have hsplit : ∀ v0 v1 : ℝ, (S.filter (fun p => d2 p c = r ^ 2)).card =
      (S.filter (fun p => d2 p c = r ^ 2 ∧ 0 < (X p - X c) * v0 + (Y p - Y c) * v1)).card +
      (S.filter (fun p => d2 p c = r ^ 2 ∧ 0 < (X p - X c) * -v0 + (Y p - Y c) * -v1)).card +
      (S.filter (fun p => d2 p c = r ^ 2 ∧ (X p - X c) * v0 + (Y p - Y c) * v1 = 0)).card := by
    intro v0 v1
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hI' : (X p - X c) * -v0 + (Y p - Y c) * -v1 = -((X p - X c) * v0 + (Y p - Y c) * v1) := by
      ring
    apply ite3
    · constructor
      · intro h
        rcases lt_trichotomy 0 ((X p - X c) * v0 + (Y p - Y c) * v1) with h' | h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h, h'.symm⟩)
        · exact Or.inr (Or.inl ⟨h, by linarith⟩)
      · rintro (h | h | h)
        · exact h.1
        · exact h.1
        · exact h.1
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; linarith
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; linarith
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; linarith
  have hfull : Even ((S.filter (fun p => d2 p c < r ^ 2)).card +
      (S.filter (fun p => d2 p c = r ^ 2)).card) := by
    have hev := hE c h1.le h2.le
    unfold cnt at hev
    rw [Finset.card_filter] at hev
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    convert hev using 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    symm
    apply ite_or
    · constructor
      · intro h; rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact h.le
        · exact h.le
    · rintro ⟨a, b⟩; linarith
  -- generic direction
  have hr2 : 0 < r ^ 2 := by positivity
  let g : Plane → ℝ := fun p => -(X p - X c) / (Y p - Y c)
  have hz0 : (S.filter (fun p => d2 p c = r ^ 2 ∧
      (X p - X c) * 1 + (Y p - Y c) * (1 + ∑ p ∈ S, |g p|) = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp ⟨hd, hI⟩
    by_cases hy : Y p - Y c = 0
    · have hx : X p - X c = 0 := by
        rw [hy, zero_mul, add_zero, mul_one] at hI; exact hI
      have : d2 p c = 0 := by
        show (X p - X c) ^ 2 + (Y p - Y c) ^ 2 = 0
        rw [hx, hy]; ring
      linarith
    · have ht : (1 + ∑ p ∈ S, |g p|) = g p := by
        show _ = -(X p - X c) / (Y p - Y c)
        rw [eq_div_iff hy]; linarith
      have hsum : |g p| ≤ ∑ p ∈ S, |g p| :=
        Finset.single_le_sum (f := fun p => |g p|) (fun i _ => abs_nonneg _) hp
      have hga := le_abs_self (g p)
      linarith
  have hz1 : (S.filter (fun p => d2 p c = r ^ 2 ∧
      (X p - X c) * (-(Y q - Y c)) + (Y p - Y c) * (X q - X c) = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨q, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hq, hqc, by ring⟩, ?_⟩⟩
    intro p hp
    obtain ⟨hpS, hd, hI⟩ := Finset.mem_filter.1 hp
    have hd' : (X p - X c) ^ 2 + (Y p - Y c) ^ 2 = r ^ 2 := hd
    have hq' : (X q - X c) ^ 2 + (Y q - Y c) ^ 2 = r ^ 2 := hqc
    have hu : ((X p - X c) * (X q - X c) + (Y p - Y c) * (Y q - Y c) - r ^ 2) *
        ((X p - X c) * (X q - X c) + (Y p - Y c) * (Y q - Y c) + r ^ 2) = 0 := by
      linear_combination ((X q - X c) ^ 2 + (Y q - Y c) ^ 2) * hd' + r ^ 2 * hq' +
        (-((X p - X c) * (-(Y q - Y c)) + (Y p - Y c) * (X q - X c))) * hI
    rcases mul_eq_zero.1 hu with h | h
    · have e : (X p - X q) ^ 2 + (Y p - Y q) ^ 2 = 0 := by
        linear_combination hd' + hq' - 2 * h
      have e0 : X p - X q = 0 := by nlinarith [sq_nonneg (X p - X q), sq_nonneg (Y p - Y q)]
      have e1 : Y p - Y q = 0 := by nlinarith [sq_nonneg (X p - X q), sq_nonneg (Y p - Y q)]
      exact ext' p q (by linarith) (by linarith)
    · have e : (X p + X q - 2 * X c) ^ 2 + (Y p + Y q - 2 * Y c) ^ 2 = 0 := by
        linear_combination hd' + hq' + 2 * h
      have e0 : X p + X q - 2 * X c = 0 := by
        nlinarith [sq_nonneg (X p + X q - 2 * X c), sq_nonneg (Y p + Y q - 2 * Y c)]
      have e1 : Y p + Y q - 2 * Y c = 0 := by
        nlinarith [sq_nonneg (X p + X q - 2 * X c), sq_nonneg (Y p + Y q - 2 * Y c)]
      have : p = mk (2 * X c - X q) (2 * Y c - Y q) :=
        ext' _ _ (by rw [X_mk]; linarith) (by rw [Y_mk]; linarith)
      rw [this] at hpS
      exact absurd hpS hnot
  have hvq : 0 < (-(Y q - Y c)) ^ 2 + (X q - X c) ^ 2 := by
    have hq' : (X q - X c) ^ 2 + (Y q - Y c) ^ 2 = r ^ 2 := hqc
    nlinarith
  have hvt : 0 < (1:ℝ) ^ 2 + (1 + ∑ p ∈ S, |g p|) ^ 2 := by positivity
  have P1 := pert S r hr hE c h1 h2 1 (1 + ∑ p ∈ S, |g p|) hvt
  have P2 := pert S r hr hE c h1 h2 (-1) (-(1 + ∑ p ∈ S, |g p|)) (by rw [neg_sq, neg_sq]; exact hvt)
  have P3 := pert S r hr hE c h1 h2 (-(Y q - Y c)) (X q - X c) hvq
  have P4 := pert S r hr hE c h1 h2 (-(-(Y q - Y c))) (-(X q - X c))
    (by linarith [hvq, show (-(-(Y q - Y c))) ^ 2 + (-(X q - X c)) ^ 2 =
      (-(Y q - Y c)) ^ 2 + (X q - X c) ^ 2 by ring])
  have s1 := hsplit 1 (1 + ∑ p ∈ S, |g p|)
  have s2 := hsplit (-(Y q - Y c)) (X q - X c)
  rw [Nat.even_iff] at P1 P2 P3 P4 hfull
  omega

lemma arcpt (Q s X0 Y0 : ℝ) (hQ : Q = X0 ^ 2 + Y0 ^ 2) (hQ0 : 0 < Q) (hs : s ^ 2 ≤ Q) :
    ∃ w0 w1 : ℝ, w0 * X0 + w1 * Y0 = s ∧ w0 ^ 2 + w1 ^ 2 = 1 := by
  have hK := Real.sq_sqrt (show 0 ≤ Q - s ^ 2 by linarith)
  have hQne : Q ≠ 0 := hQ0.ne'
  refine ⟨(s * X0 - Real.sqrt (Q - s ^ 2) * Y0) / Q, (s * Y0 + Real.sqrt (Q - s ^ 2) * X0) / Q,
    ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hQne]
    linear_combination (-s) * hQ
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hQne)]
    linear_combination (X0 ^ 2 + Y0 ^ 2) * hK + (-Q) * hQ

end OMAX

set_option maxHeartbeats 1000000 in
open OMAX OMA.S_mo_208008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208008.main) := by
  rintro ⟨n, k, hn, S, -, hS, H⟩
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  have HG : Good S (n:ℝ) := H
  set r : ℝ := (n:ℝ) with hrdef
  have hE : ∀ c : OMA.S_mo_208008.Plane, r ^ 2 ≤ nn c → nn c ≤ 9 * r ^ 2 → Even (cnt S c r) :=
    fun c h1 h2 => even_lemma S r hr HG c h1 h2
  have hne : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with h0 | h0
    · exfalso
      have T := tangent0 r hr (2 * r) 0 (by ring)
      obtain ⟨m, hm⟩ := (HG _ _ T).1
      rw [h0] at hm
      simp only [countInDisk, Finset.filter_empty, Finset.card_empty] at hm
      omega
    · exact h0
  have hb : ∀ q ∈ S, nn q ≤ 16 * r ^ 2 := by
    intro q hq
    have h := hS q hq
    rw [Metric.mem_closedBall] at h
    have h2 := dist_sq q 0
    have h3 := dist_nonneg (x := q) (y := 0)
    simp only [d2, X_zero, Y_zero, sub_zero] at h2
    show X q ^ 2 + Y q ^ 2 ≤ 16 * r ^ 2
    nlinarith
  by_cases hmain : ∃ q ∈ S, 0 < nn q ∧ nn q < 16 * r ^ 2
  · obtain ⟨q, hq, hQ0, hQ1⟩ := hmain
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = X q ^ 2 + Y q ^ 2 := ⟨_, rfl⟩
    have hQ0' : 0 < Q := by rw [hQdef]; exact hQ0
    have hQ1' : Q < 16 * r ^ 2 := by rw [hQdef]; exact hQ1
    have hR := Real.sq_sqrt hQ0'.le
    have hR0 := Real.sqrt_pos.2 hQ0'
    have hR4 : Real.sqrt Q < 4 * r := by nlinarith
    have hlohi : max 0 (Q - 2 * r * Real.sqrt Q) < min (8 * r ^ 2) (Q + 2 * r * Real.sqrt Q) := by
      apply max_lt
      · exact lt_min (by positivity) (by positivity)
      · refine lt_min ?_ (by nlinarith)
        nlinarith [mul_pos (sub_pos.2 hR4) (show 0 < Real.sqrt Q + 2 * r by positivity)]
    have hsub : Set.Ioo (max 0 (Q - 2 * r * Real.sqrt Q)) (min (8 * r ^ 2) (Q + 2 * r * Real.sqrt Q))
        ⊆ ↑(S.image (fun z => X z * X q + Y z * Y q)) := by
      intro T hT
      obtain ⟨hT1, hT2⟩ := hT
      obtain ⟨hT1a, hT1b⟩ := max_lt_iff.1 hT1
      obtain ⟨hT2a, hT2b⟩ := lt_min_iff.1 hT2
      obtain ⟨s, hs⟩ : ∃ s, 2 * r * s = T - Q := ⟨(T - Q) / (2 * r), by field_simp⟩
      have hs2 : s ^ 2 ≤ Q := by
        have ha : 0 ≤ 2 * r * Real.sqrt Q - (T - Q) := by linarith
        have hb' : 0 ≤ 2 * r * Real.sqrt Q + (T - Q) := by linarith
        have hm := mul_nonneg ha hb'
        have : (2 * r) ^ 2 * s ^ 2 ≤ (2 * r) ^ 2 * Q := by nlinarith
        nlinarith [mul_pos hr hr]
      obtain ⟨w0, w1, hw1, hw2⟩ := arcpt Q s (X q) (Y q) hQdef hQ0' hs2
      have hnc : nn (mk (X q + r * w0) (Y q + r * w1)) = T + r ^ 2 := by
        simp only [nn, X_mk, Y_mk]
        linear_combination (-1) * hQdef + 2 * r * hw1 + r ^ 2 * hw2 + hs
      have hdq : d2 q (mk (X q + r * w0) (Y q + r * w1)) = r ^ 2 := by
        simp only [d2, X_mk, Y_mk]
        linear_combination r ^ 2 * hw2
      have hin := refl S r hr hE _ (by rw [hnc]; linarith) (by rw [hnc]; linarith) q hq hdq
      rw [Finset.coe_image]
      refine ⟨_, hin, ?_⟩
      simp only [X_mk, Y_mk]
      linear_combination (-1) * hQdef + 2 * r * hw1 + hs
    exact Set.Ioo_infinite hlohi ((S.image (fun z => X z * X q + Y z * Y q)).finite_toSet.subset hsub)
  · push_neg at hmain
    have hcase : ∀ p ∈ S, (X p = 0 ∧ Y p = 0) ∨ X p ^ 2 + Y p ^ 2 = 16 * r ^ 2 := by
      intro p hp
      have h1 := hb p hp
      have h2 := hmain p hp
      simp only [nn] at h1 h2
      by_cases h0 : 0 < X p ^ 2 + Y p ^ 2
      · right; have := h2 h0; linarith
      · left
        constructor <;> nlinarith [sq_nonneg (X p), sq_nonneg (Y p)]
    obtain ⟨q, hq⟩ := hne
    rcases hcase q hq with ⟨hx, hy⟩ | h16
    · have hc := hE (mk r 0) (by simp only [nn, X_mk, Y_mk]; nlinarith)
        (by simp only [nn, X_mk, Y_mk]; nlinarith)
      have : cnt S (mk r 0) r = 1 := by
        unfold cnt
        rw [Finset.card_eq_one]
        refine ⟨q, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hq, ?_⟩, ?_⟩⟩
        · simp only [d2, X_mk, Y_mk, hx, hy]; nlinarith
        · intro p hp
          obtain ⟨hpS, hd⟩ := Finset.mem_filter.1 hp
          simp only [d2, X_mk, Y_mk] at hd
          rcases hcase p hpS with ⟨hx', hy'⟩ | h16'
          · exact ext' _ _ (by rw [hx, hx']) (by rw [hy, hy'])
          · exfalso
            nlinarith [sq_nonneg (Y p), sq_nonneg (X p - 4 * r)]
      rw [this, Nat.even_iff] at hc
      omega
    · have hc := hE (mk (3 / 4 * X q) (3 / 4 * Y q)) (by simp only [nn, X_mk, Y_mk]; nlinarith)
        (by simp only [nn, X_mk, Y_mk]; nlinarith)
      have : cnt S (mk (3 / 4 * X q) (3 / 4 * Y q)) r = 1 := by
        unfold cnt
        rw [Finset.card_eq_one]
        refine ⟨q, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hq, ?_⟩, ?_⟩⟩
        · simp only [d2, X_mk, Y_mk]; nlinarith
        · intro p hp
          obtain ⟨hpS, hd⟩ := Finset.mem_filter.1 hp
          simp only [d2, X_mk, Y_mk] at hd
          rcases hcase p hpS with ⟨hx', hy'⟩ | h16'
          · exfalso
            rw [hx', hy'] at hd
            nlinarith
          · have e : (X p - X q) ^ 2 + (Y p - Y q) ^ 2 ≤ 0 := by nlinarith
            have e0 : X p - X q = 0 := by nlinarith [sq_nonneg (X p - X q), sq_nonneg (Y p - Y q)]
            have e1 : Y p - Y q = 0 := by nlinarith [sq_nonneg (X p - X q), sq_nonneg (Y p - Y q)]
            exact ext' _ _ (by linarith) (by linarith)
      rw [this, Nat.even_iff] at hc
      omega
