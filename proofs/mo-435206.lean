import OMAStatements.S_mo_435206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  rintro ⟨F, hF⟩
  have ha : ∀ n, OMA.S_mo_435206.a 1 0 (fun _ => false) n = n+1 := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_435206.a]
    | succ n ih =>
      rw [OMA.S_mo_435206.a, ih]
      split_ifs <;> push_cast <;> ring
  have h := hF 0 1 0 ⟨le_refl _, zero_le_one, zero_le_one, le_refl _, le_refl _⟩ (fun _ => false) ⟨fun _ _ => rfl, fun h => by norm_num at h⟩
  have hsum : ∀ N:ℕ, ∑ i ∈ Finset.range N, ((i:ℝ)+1) = N*(N+1)/2 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hge : ∀ N:ℕ, (N:ℝ)/2 ≤ OMA.S_mo_435206.average 1 0 (fun _ => false) N := by
    intro N
    unfold OMA.S_mo_435206.average
    simp only [ha, hsum]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (0:ℝ) < N := by exact_mod_cast hN
      rw [le_div_iff₀ this]
      nlinarith
  have ht : Filter.Tendsto (OMA.S_mo_435206.average 1 0 (fun _ => false)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  exact not_tendsto_atTop_of_tendsto_nhds h ht
