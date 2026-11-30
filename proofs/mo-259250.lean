import OMAStatements.S_mo_259250
import Mathlib

open OMA.S_mo_259250 Filter Topology

theorem Y_two : (2 : K) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ZMod 2)) 2, h, map_zero]

theorem Y_sq (x y : K) (h : x ^ 2 = y ^ 2) : x = y := by
  have : (x - y) ^ 2 = 0 := by
    have e : (x - y) ^ 2 = x ^ 2 - y ^ 2 - 2 * y * (x - y) := by ring
    rw [e, h, Y_two]; ring
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  refine ⟨fun x => ?_, ?_⟩
  · have e : ∀ h : K, h ≠ 0 → ((x + h) ^ 2 - x ^ 2) / h = h := by
      intro h hh
      have : (x + h) ^ 2 - x ^ 2 = h * h + 2 * x * h := by ring
      rw [this, Y_two, zero_mul, zero_mul, add_zero, mul_div_assoc, div_self hh, mul_one]
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (e h hh).symm
  · rintro ⟨U, hU, ⟨x, hx⟩, hsq⟩
    have hmem : ({x} : Set K) ∈ 𝓝 x :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => Y_sq y x (hsq y hy x hx)
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hmem
    have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      apply γ.ne_zero
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [h, map_zero]
    set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hg
    let s : ℤ := -(WithZero.log g) + 1
    have hy : x + HahnSeries.single s (1 : ZMod 2) ∈ {y | Valued.v.restrict (y - x) < γ.1} := by
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
      rw [Valuation.restrict_lt_iff_lt_embedding, LaurentSeries.valuation_single_zpow, ← hg,
        ← WithZero.exp_log hne, WithZero.exp_lt_exp]
      omega
    have := hγ hy
    simp at this
