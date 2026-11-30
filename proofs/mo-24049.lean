import OMAStatements.S_mo_24049

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y s n β hs hn hswap hneg hβ
  let u : ℝ → ℝ := fun z => if 0 < z then z ^ 2 else -β * z ^ 2
  let F : ℝ → Ω → ℝ := fun a w => u (a * X w + (1 - a) * Y w)
  change (∀ a, Integrable (F a) μ) → ∀ a, (∫ w, F a w ∂μ) ≤ ∫ w, F (1 / 2) w ∂μ
  intro hF a
  have hu (z : ℝ) : u z + u (-z) = (1 - β) * z ^ 2 := by
    rcases lt_trichotomy z 0 with hz | hz | hz
    · simp [u, hz.not_gt, neg_pos.mpr hz]
      ring
    · simp [u, hz]
    · simp [u, hz, (neg_neg_of_pos hz).not_gt]
      ring
  let G : ℝ → Ω → ℝ := fun b w =>
    (F b w + F b (n w)) + (F b (s w) + F b (n (s w)))
  have hG (b : ℝ) : Integrable (G b) μ := by
    have hN : Integrable (fun w => F b (n w)) μ :=
      hn.integrable_comp_of_integrable (hF b)
    exact ((hF b).add hN).add (hs.integrable_comp_of_integrable ((hF b).add hN))
  have hIG (b : ℝ) : (∫ w, G b w ∂μ) = 4 * (∫ w, F b w ∂μ) := by
    have hN : Integrable (fun w => F b (n w)) μ := hn.integrable_comp_of_integrable (hF b)
    have hS : Integrable (fun w => F b (s w) + F b (n (s w))) μ :=
      hs.integrable_comp_of_integrable ((hF b).add hN)
    have hsum : Integrable (fun w => F b w + F b (n w)) μ := (hF b).add hN
    dsimp only [G]
    rw [integral_add hsum hS, hs.integral_comp' (fun w => F b w + F b (n w)),
      integral_add (hF b) hN, hn.integral_comp' (F b)]
    ring
  have hpoint (b : ℝ) (w : Ω) : G b w =
      (1 - β) * (2 * ((X w + Y w) / 2) ^ 2 +
        2 * (b - 1 / 2) ^ 2 * (X w - Y w) ^ 2) := by
    obtain ⟨hsx, hsy⟩ := hswap w
    obtain ⟨hnx, hny⟩ := hneg w
    obtain ⟨hnsx, hnsy⟩ := hneg (s w)
    change (u (b * X w + (1 - b) * Y w) + u (b * X (n w) + (1 - b) * Y (n w))) +
      (u (b * X (s w) + (1 - b) * Y (s w)) +
       u (b * X (n (s w)) + (1 - b) * Y (n (s w)))) = _
    rw [hnx, hny, hnsx, hnsy, hsx, hsy]
    rw [show b * -X w + (1 - b) * -Y w = -(b * X w + (1 - b) * Y w) by ring,
      show b * -Y w + (1 - b) * -X w = -(b * Y w + (1 - b) * X w) by ring, hu, hu]
    ring
  have hmono : (∫ w, G a w ∂μ) ≤ ∫ w, G (1 / 2) w ∂μ := by
    apply integral_mono (hG a) (hG (1 / 2))
    intro w
    rw [hpoint, hpoint]
    apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hβ)
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero]
    have hp : 0 ≤ 2 * (a - 1 / 2) ^ 2 * (X w - Y w) ^ 2 := by positivity
    linarith
  rw [hIG, hIG] at hmono
  linarith
