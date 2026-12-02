import FormalConjectures.Arxiv.«0805.3777».TensorRank

-- SPDX-License-Identifier: Apache-2.0
-- First Lean proof on Left to Solve: @Genbox (#560).
-- Prior shortening by @VestigeClub (#11056); comparison at 5ebb0186b930.

/-! Pull back the dense rank stratum along the affine reflection X ↦ T - X. -/

open scoped Arxiv.«0805.3777»

theorem OMA.solution : type_of% @Arxiv.«0805.3777».isMaxRank_le_two_mul_isGenericRank := by
  classical
  rintro ds r R ⟨U, ho, hd, hr⟩ ⟨⟨T, rfl⟩, _⟩
  obtain ⟨X, hx, hy⟩ := (hd.preimage (f := (T - ·)) (isOpenMap_sub_left (G := _ → ℂ) T)).inter_open_nonempty U ho hd.nonempty
  have b (Y) (hY : Y ∈ U) : Holor.CPRankMax r Y :=
    hr Y hY ▸ @Nat.find_spec (Holor.CPRankMax · Y) _ ⟨_, Holor.cprankMax_upper_bound Y⟩
  rw [two_mul]
  apply Nat.find_min'
  simpa using Holor.cprankMax_add (b (T-X) hy) (b X hx)
