import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1

-- Step itp-gaussian-interference-channel.R1.H2.R1.H2: hypothesis H2 of reduction itp-gaussian-interference-channel.R1.H2.R1
-- Credit: @xiehaifeng717-ui
-- H2 := ∀ (a b P₁ P₂ : ℝ) (r : ℝ × ℝ),     InGaussianHKRegion a b P₁ P₂ r.1 r.2 ↔       0 ≤ r.1 ∧ 0 ≤ r.2 ∧       ∃ (k : ℕ) (_ : k ≤ 10) (w c p C P : Fin k → ℝ),         (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧         (∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i) ∧         (∑ i, w i * (c i + p i) ≤ P₁) ∧ (∑ i, w i * (C i + P i) ≤ P₂) ∧         let cap := fun (x : ℝ) => (1 / 2 : ℝ) * log2 (1 + x)         let A := fun i x => cap (x / (1 + a^2 * P i))         let B := fun i x => cap (x / (1 + b^2 * p i))         let E := fun (f : Fin k → ℝ) => ∑ i, w i * f i         r.1 ≤ E (fun i => A i (c i + p i)) ∧         r.2 ≤ E (fun i => B i (C i + P i)) ∧         r.1 + r.2 ≤ E (fun i => A i (c i + p i + a^2 * C i) + B i (P i)) ∧         r.1 + r.2 ≤ E (fun i => A i (p i) + B i (C i + P i + b^2 * c i)) ∧         r.1 + r.2 ≤ E (fun i => A i (p i + a^2 * C i) + B i (P i + b^2 * c i)) ∧         2*r.1 + r.2 ≤ E (fun i => A i (c i + p i + a^2 * C i) + A i (p i) + B i (P i + b^2 * c i)) ∧         r.1 + 2*r.2 ≤ E (fun i => B i (C i + P i + b^2 * c i) + B i (P i) + A i (p i + a^2 * C i))

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R1.H2 :=
  OMA.R_itp_gaussian_interference_channel_R1_H2_R1.bridge

