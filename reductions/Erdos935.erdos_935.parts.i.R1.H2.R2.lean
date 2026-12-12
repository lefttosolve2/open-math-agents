import OMAReductions.R_Erdos935_erdos_935_parts_i_R1

-- Credit: @billylubanski
-- Pair c-j with c+j, where c is the right endpoint of the given interval.
-- The center contributes rad(c^2) = rad(c) only once.
namespace OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R2
open Filter Finset UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ c k : ℕ, k < c →
    (∏ m ∈ Icc (c-k) c, Erdos367.B 2 m) *
      (∏ j ∈ range (k+1), radical (c^2 - j^2))^2 ≤ (c * (c^2)^k)^2

-- Square-offset instance of the polynomial radical lower bound,
-- written with a movable loss X^δ. The variable X need not be a square.
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^k ≤ (X:ℝ)^δ * ((∏ j ∈ range (k+1), radical (X - j^2) : ℕ) : ℝ)

lemma cancel_radical {A R c : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (k : ℕ) (δ : ℝ)
    (h1 : A * R^2 ≤ (c * (c^2)^k)^2)
    (h2 : (c^2)^k ≤ (c^2)^δ * R) : A ≤ c^(2 + 4*δ) := by
  let P := (c^2)^k
  let D := (c^2)^δ
  have hP : 0 < P := by dsimp [P]; positivity
  have hpow : c^2 * D^2 = c^(2 + 4*δ) := by
    dsimp only [D]
    rw [← Real.rpow_natCast_mul hc.le 2 δ, ← Real.rpow_mul_natCast hc.le,
      Real.rpow_add hc]
    rw [Real.rpow_two]
    congr 2
    push_cast
    ring
  rw [← hpow]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hP)
  calc
    A * P^2 ≤ A * (D * R)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hP.le h2 2) hA
    _ = A * R^2 * D^2 := by ring
    _ ≤ (c * P)^2 * D^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = c^2 * D^2 * P^2 := by ring

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R1.H2 := by
  intro fold lower ε hε k hk
  let α := 2 + ε/2
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hg := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower k hk (ε/8) (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k,
    hg.eventually (eventually_gt_atTop ((2:ℝ)^α))] with n hn hnk hbig
  let c := n+k
  have hc : k < c := by dsimp [c]; omega
  have hp : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hp' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : N ≤ c^2 := by
    have : n ≤ c := by dsimp [c]; omega
    exact (hn.trans this).trans (Nat.le_self_pow (by decide : 2 ≠ 0) c)
  have h := fold c k hc
  rw [show c-k = n by dsimp [c]; omega] at h
  have hl := hN (c^2) hn'
  rw [Nat.cast_pow] at hl
  let A := ∏ m ∈ Icc n c, Erdos367.B 2 m
  let R := ∏ j ∈ range (k+1), radical (c^2 - j^2)
  have h' : (A:ℝ) * (R:ℝ)^2 ≤ ((c:ℝ)*((c:ℝ)^2)^k)^2 := by
    exact_mod_cast h
  have he := cancel_radical hp (by positivity) k (ε/8) h' hl
  rw [show 2 + 4*(ε/8) = α by dsimp [α]; ring] at he
  change (2:ℝ)^α < (n:ℝ)^(ε/2) at hbig
  calc
    (A:ℝ) ≤ (c:ℝ)^α := he
    _ ≤ (2*(n:ℝ))^α := Real.rpow_le_rpow hp.le
      (by exact_mod_cast (show c ≤ 2*n by dsimp [c]; omega)) hα
    _ = (2:ℝ)^α * (n:ℝ)^α := Real.mul_rpow (by norm_num) hp'.le
    _ < (n:ℝ)^(ε/2) * (n:ℝ)^α := mul_lt_mul_of_pos_right hbig (by positivity)
    _ = (n:ℝ)^(2+ε) := by
      rw [← Real.rpow_add hp',show ε/2 + α = 2 + ε by dsimp [α]; ring]

end OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R2
