import OMAStatements.S_arxiv_2604_04026

namespace OMA.P2604_04026

/-- A monic quadratic on an interval is bounded by its larger endpoint value. -/
lemma quad_end {lo hi x p q M : ℝ} (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (h1 : lo ^ 2 + p * lo + q ≤ M) (h2 : hi ^ 2 + p * hi + q ≤ M) :
    x ^ 2 + p * x + q ≤ M := by
  rcases le_or_gt (x + lo + p) 0 with h | h
  · have : (x - lo) * (x + lo + p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    have e : x ^ 2 + p * x + q = lo ^ 2 + p * lo + q + (x - lo) * (x + lo + p) := by ring
    linarith
  · have : (x - hi) * (x + hi + p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have e : x ^ 2 + p * x + q = hi ^ 2 + p * hi + q + (x - hi) * (x + hi + p) := by ring
    linarith

/-- `4A²` as a function of the edge products. -/
def F (k₁ k₂ k₃ : ℝ) : ℝ := (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂

lemma F_le_of_k3 {k₁ k₂ k₃ l h M : ℝ} (hk : l ≤ k₃ ∧ k₃ ≤ h)
    (hl : F k₁ k₂ l ≤ M) (hh : F k₁ k₂ h ≤ M) : F k₁ k₂ k₃ ≤ M := by
  have e : ∀ t, F k₁ k₂ t = t ^ 2 + (-2 * (k₁ + k₂)) * t + ((k₁ + k₂) ^ 2 - 4 * k₁ * k₂) := by
    intro t; unfold F; ring
  rw [e] at hl hh ⊢
  exact quad_end hk.1 hk.2 hl hh

lemma F_le_of_k2 {k₁ k₂ k₃ l h M : ℝ} (hk : l ≤ k₂ ∧ k₂ ≤ h)
    (hl : F k₁ l k₃ ≤ M) (hh : F k₁ h k₃ ≤ M) : F k₁ k₂ k₃ ≤ M := by
  have e : ∀ t, F k₁ t k₃ = t ^ 2 + (2 * (k₁ - k₃) - 4 * k₁) * t + (k₁ - k₃) ^ 2 := by
    intro t; unfold F; ring
  rw [e] at hl hh ⊢
  exact quad_end hk.1 hk.2 hl hh

lemma F_le_of_k1 {k₁ k₂ k₃ l h M : ℝ} (hk : l ≤ k₁ ∧ k₁ ≤ h)
    (hl : F l k₂ k₃ ≤ M) (hh : F h k₂ k₃ ≤ M) : F k₁ k₂ k₃ ≤ M := by
  have e : ∀ t, F t k₂ k₃ = t ^ 2 + (2 * (k₂ - k₃) - 4 * k₂) * t + (k₂ - k₃) ^ 2 := by
    intro t; unfold F; ring
  rw [e] at hl hh ⊢
  exact quad_end hk.1 hk.2 hl hh

lemma sq4 {x y s : ℝ} (hx : 0 ≤ x ∧ x ≤ s) (hy : 0 ≤ y ∧ y ≤ s) :
    0 ≤ (x + y) ^ 2 ∧ (x + y) ^ 2 ≤ 4 * s ^ 2 := by
  refine ⟨sq_nonneg _, ?_⟩
  have := pow_le_pow_left₀ (by linarith : 0 ≤ x + y) (by linarith : x + y ≤ 2 * s) 2
  linarith [show (2 * s) ^ 2 = 4 * s ^ 2 by ring]

lemma vertexA (s a₁ a₂ a₃ b₂ b₃ : ℝ) (hs : 0 < s)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ s) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ s) (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ s)
    (eb₂ : b₂ ^ 2 = s ^ 2 - a₂ ^ 2) (eb₃ : b₃ ^ 2 = s ^ 2 - a₃ ^ 2) :
    F ((a₁ + a₂) ^ 2) ((a₁ + a₃) ^ 2) (-((b₂ + b₃) ^ 2)) ≤ 1024 * (s ^ 2) ^ 2 / 27 := by
  set P := (a₁ + a₂) ^ 2 with hP
  set R := (a₁ + a₃) ^ 2 with hR
  set Q := (b₂ + b₃) ^ 2 with hQ
  set T := 2 * (2 * s ^ 2 - a₂ ^ 2 - a₃ ^ 2) with hT
  have QT : Q ≤ T := by
    have : 0 ≤ (b₂ - b₃) ^ 2 := sq_nonneg _
    have e : T - Q = (b₂ - b₃) ^ 2 := by rw [hT, hQ]; linear_combination (-2) * eb₂ - 2 * eb₃
    linarith
  have Q0 : 0 ≤ Q := sq_nonneg _
  have P0 : 0 ≤ P := sq_nonneg _
  have R0 : 0 ≤ R := sq_nonneg _
  have eF : F P R (-Q) = (P - R) ^ 2 + Q * (Q + 2 * P + 2 * R) := by unfold F; ring
  have step : Q * (Q + 2 * P + 2 * R) ≤ T * (T + 2 * P + 2 * R) :=
    mul_le_mul QT (by linarith) (by positivity) (by linarith)
  have cert : 1024 * (s ^ 2) ^ 2 / 27 - ((P - R) ^ 2 + T * (T + 2 * P + 2 * R)) =
      16 * (s ^ 2 - ((a₂ + a₃) / 2) ^ 2) * ((a₂ - a₃) / 2) ^ 2 +
      32 / 27 * s * (3 * ((a₂ + a₃) / 2) - s) ^ 2 * (3 * ((a₂ + a₃) / 2) + 5 * s) +
      16 * (s ^ 2 - ((a₂ + a₃) / 2) ^ 2) * (s - a₁) * (s + a₁ + 2 * ((a₂ + a₃) / 2)) := by
    rw [hT, hP, hR]; ring
  have S0 : 0 ≤ s ^ 2 - ((a₂ + a₃) / 2) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ (a₂ + a₃) / 2) (by linarith : (a₂ + a₃) / 2 ≤ s) 2
    linarith
  have t1 : 0 ≤ 16 * (s ^ 2 - ((a₂ + a₃) / 2) ^ 2) * ((a₂ - a₃) / 2) ^ 2 := by positivity
  have t2 : 0 ≤ 32 / 27 * s * (3 * ((a₂ + a₃) / 2) - s) ^ 2 * (3 * ((a₂ + a₃) / 2) + 5 * s) := by
    have : 0 ≤ 3 * ((a₂ + a₃) / 2) + 5 * s := by linarith
    positivity
  have t3 : 0 ≤ 16 * (s ^ 2 - ((a₂ + a₃) / 2) ^ 2) * (s - a₁) * (s + a₁ + 2 * ((a₂ + a₃) / 2)) := by
    have : 0 ≤ s - a₁ := by linarith
    have : 0 ≤ s + a₁ + 2 * ((a₂ + a₃) / 2) := by linarith
    positivity
  rw [eF]
  linarith

lemma vertexB (a₁ a₂ a₃ M : ℝ) (hM : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) :
    F ((a₁ + a₂) ^ 2) ((a₁ + a₃) ^ 2) ((a₂ + a₃) ^ 2) ≤ M := by
  have e : F ((a₁ + a₂) ^ 2) ((a₁ + a₃) ^ 2) ((a₂ + a₃) ^ 2) =
      -(16 * (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) := by unfold F; ring
  have : 0 ≤ a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
    have : 0 ≤ a₁ + a₂ + a₃ := by linarith
    positivity
  linarith

lemma sum_bound (s x a b c : ℝ) (hs : 0 < s) (hx : 0 ≤ x ∧ x ≤ s) (ha : 0 ≤ a ∧ a ≤ s)
    (hb : 0 ≤ b) (hc : 0 ≤ c ∧ c ≤ s) (eb : b ^ 2 = s ^ 2 - a ^ 2) :
    (x + a) ^ 2 + (b + c) ^ 2 ≤ 6 * s ^ 2 := by
  have e1 : (x + a) ^ 2 ≤ (s + a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e2 : (b + c) ^ 2 ≤ (b + s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e3 : (a + b) ^ 2 ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have e4 : a + b ≤ 3 / 2 * s := by
    by_contra hcon
    push Not at hcon
    have : (3 / 2 * s) ^ 2 < (a + b) ^ 2 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    nlinarith
  have e5 : (s + a) ^ 2 + (b + s) ^ 2 = 2 * s ^ 2 + 2 * s * (a + b) + (a ^ 2 + b ^ 2) := by ring
  have e6 : 2 * s * (a + b) ≤ 2 * s * (3 / 2 * s) := by
    apply mul_le_mul_of_nonneg_left e4; positivity
  nlinarith

lemma core (s a₁ a₂ a₃ b₂ b₃ k₁ k₂ k₃ : ℝ) (hs : 0 < s)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ s) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ s) (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ s)
    (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (eb₂ : b₂ ^ 2 = s ^ 2 - a₂ ^ 2) (eb₃ : b₃ ^ 2 = s ^ 2 - a₃ ^ 2)
    (hk₁ : 0 ≤ k₁ ∧ k₁ ≤ (a₁ + a₂) ^ 2) (hk₂ : 0 ≤ k₂ ∧ k₂ ≤ (a₁ + a₃) ^ 2)
    (hk₃ : -((b₂ + b₃) ^ 2) ≤ k₃ ∧ k₃ ≤ (a₂ + a₃) ^ 2) :
    F k₁ k₂ k₃ ≤ 1024 * (s ^ 2) ^ 2 / 27 := by
  set M := 1024 * (s ^ 2) ^ 2 / 27 with hM
  have b₂le : b₂ ≤ s := by nlinarith
  have b₃le : b₃ ≤ s := by nlinarith
  obtain ⟨P0, Ple⟩ := sq4 ha₁ ha₂
  obtain ⟨R0, Rle⟩ := sq4 ha₁ ha₃
  obtain ⟨U0, Ule⟩ := sq4 ha₂ ha₃
  obtain ⟨Q0, Qle⟩ := sq4 ⟨hb₂, b₂le⟩ ⟨hb₃, b₃le⟩
  have s16 : (4 * s ^ 2) ^ 2 ≤ M := by
    rw [hM]; have := sq_nonneg (s ^ 2); nlinarith
  have s36 : (6 * s ^ 2) ^ 2 ≤ M := by
    rw [hM]; have := sq_nonneg (s ^ 2); nlinarith
  have vA := vertexA s a₁ a₂ a₃ b₂ b₃ hs ha₁ ha₂ ha₃ eb₂ eb₃
  have vB := vertexB a₁ a₂ a₃ M (by positivity) ha₁.1 ha₂.1 ha₃.1
  have vC1 : F 0 ((a₁ + a₃) ^ 2) (-((b₂ + b₃) ^ 2)) ≤ M := by
    have h := sum_bound s a₁ a₃ b₃ b₂ hs ha₁ ha₃ hb₃ ⟨hb₂, b₂le⟩ eb₃
    have e : F 0 ((a₁ + a₃) ^ 2) (-((b₂ + b₃) ^ 2)) = ((a₁ + a₃) ^ 2 + (b₃ + b₂) ^ 2) ^ 2 := by
      unfold F; ring
    rw [e]
    have := pow_le_pow_left₀ (by positivity) h 2
    linarith
  have vC2 : F ((a₁ + a₂) ^ 2) 0 (-((b₂ + b₃) ^ 2)) ≤ M := by
    have h := sum_bound s a₁ a₂ b₂ b₃ hs ha₁ ha₂ hb₂ ⟨hb₃, b₃le⟩ eb₂
    have e : F ((a₁ + a₂) ^ 2) 0 (-((b₂ + b₃) ^ 2)) = ((a₁ + a₂) ^ 2 + (b₂ + b₃) ^ 2) ^ 2 := by
      unfold F; ring
    rw [e]
    have := pow_le_pow_left₀ (by positivity) h 2
    linarith
  have vD1 : F 0 0 (-((b₂ + b₃) ^ 2)) ≤ M := by
    have e : F 0 0 (-((b₂ + b₃) ^ 2)) = ((b₂ + b₃) ^ 2) ^ 2 := by unfold F; ring
    rw [e]
    have := pow_le_pow_left₀ Q0 Qle 2
    linarith
  have vD2 : F 0 0 ((a₂ + a₃) ^ 2) ≤ M := by
    have e : F 0 0 ((a₂ + a₃) ^ 2) = ((a₂ + a₃) ^ 2) ^ 2 := by unfold F; ring
    rw [e]
    have := pow_le_pow_left₀ U0 Ule 2
    linarith
  have vE1 : F 0 ((a₁ + a₃) ^ 2) ((a₂ + a₃) ^ 2) ≤ M := by
    have e : F 0 ((a₁ + a₃) ^ 2) ((a₂ + a₃) ^ 2) = ((a₁ + a₃) ^ 2 - (a₂ + a₃) ^ 2) ^ 2 := by
      unfold F; ring
    rw [e]
    have := sq_le_sq' (by linarith : -(4 * s ^ 2) ≤ (a₁ + a₃) ^ 2 - (a₂ + a₃) ^ 2)
      (by linarith : (a₁ + a₃) ^ 2 - (a₂ + a₃) ^ 2 ≤ 4 * s ^ 2)
    linarith
  have vE2 : F ((a₁ + a₂) ^ 2) 0 ((a₂ + a₃) ^ 2) ≤ M := by
    have e : F ((a₁ + a₂) ^ 2) 0 ((a₂ + a₃) ^ 2) = ((a₁ + a₂) ^ 2 - (a₂ + a₃) ^ 2) ^ 2 := by
      unfold F; ring
    rw [e]
    have := sq_le_sq' (by linarith : -(4 * s ^ 2) ≤ (a₁ + a₂) ^ 2 - (a₂ + a₃) ^ 2)
      (by linarith : (a₁ + a₂) ^ 2 - (a₂ + a₃) ^ 2 ≤ 4 * s ^ 2)
    linarith
  have k3a0 : F 0 0 k₃ ≤ M := F_le_of_k3 hk₃ vD1 vD2
  have k3a1 : F 0 ((a₁ + a₃) ^ 2) k₃ ≤ M := F_le_of_k3 hk₃ vC1 vE1
  have k3a2 : F ((a₁ + a₂) ^ 2) 0 k₃ ≤ M := F_le_of_k3 hk₃ vC2 vE2
  have k3a3 : F ((a₁ + a₂) ^ 2) ((a₁ + a₃) ^ 2) k₃ ≤ M := F_le_of_k3 hk₃ vA vB
  have k2a0 : F 0 k₂ k₃ ≤ M := F_le_of_k2 hk₂ k3a0 k3a1
  have k2a1 : F ((a₁ + a₂) ^ 2) k₂ k₃ ≤ M := F_le_of_k2 hk₂ k3a2 k3a3
  exact F_le_of_k1 hk₁ k2a0 k2a1

end OMA.P2604_04026

open OMA.P2604_04026 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := by
  intro σ hσ a₁ a₂ a₃ k₁ k₂ k₃ ha₁ ha₂ ha₃ hk₁ hk₂ hk₃
  have hs0 : 0 < √σ := Real.sqrt_pos.2 hσ
  have hss : √σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have eb : ∀ a : ℝ, a ∈ Set.Icc 0 √σ → (√(σ - a ^ 2)) ^ 2 = √σ ^ 2 - a ^ 2 := by
    intro a ha
    have : a ^ 2 ≤ σ := by
      have := pow_le_pow_left₀ ha.1 ha.2 2
      linarith
    rw [Real.sq_sqrt (by linarith), hss]
  have key := core √σ a₁ a₂ a₃ (√(σ - a₂ ^ 2)) (√(σ - a₃ ^ 2)) k₁ k₂ k₃ hs0 ha₁ ha₂ ha₃
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (eb a₂ ha₂) (eb a₃ ha₃) hk₁ hk₂ hk₃
  rw [hss] at key
  unfold F at key
  linarith
