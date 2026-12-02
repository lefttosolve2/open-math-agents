import OMAStatements.S_mo_510372
import Mathlib

namespace W266_510

open OMA.S_mo_510372 Filter Topology

lemma centered_cast (n : ℕ) (c : ℤ) (h : 2 * |c| < ((2 ^ n : ℕ) : ℤ)) :
    centered n (c : Cyclic n) = c := by
  unfold centered
  have hv : ((c : ZMod (2 ^ n)).val : ℤ) = c % ((2 ^ n : ℕ) : ℤ) := ZMod.val_intCast c
  set m : ℤ := ((2 ^ n : ℕ) : ℤ) with hm
  have hm0 : 0 < m := by
    have : 0 ≤ |c| := abs_nonneg c
    linarith
  rcases le_or_gt 0 c with hc | hc
  · have h1 : c % m = c := Int.emod_eq_of_lt hc (by rw [abs_of_nonneg hc] at h; linarith)
    rw [abs_of_nonneg hc] at h
    have : (2 : ℤ) * ((c : ZMod (2 ^ n)).val : ℤ) < m := by rw [hv, h1]; linarith
    rw [if_pos this, hv, h1]
  · rw [abs_of_neg hc] at h
    have h2 : (c + m) % m = c + m := Int.emod_eq_of_lt (by linarith) (by linarith)
    have h1 : c % m = c + m := by rw [← h2]; simp
    have : ¬ (2 : ℤ) * ((c : ZMod (2 ^ n)).val : ℤ) < m := by rw [hv, h1]; linarith
    rw [if_neg this, hv, h1]; ring

lemma eventually_centered (c : ℤ) : ∀ᶠ n : ℕ in atTop, centered n (c : Cyclic n) = c := by
  filter_upwards [eventually_ge_atTop (2 * c.natAbs + 1)] with n hn
  apply centered_cast
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (2 * c.natAbs : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 * c.natAbs < 2 ^ n)
  rw [Int.abs_eq_natAbs]; exact h2

lemma approx (r : ℝ) : Tendsto (fun n : ℕ => ((⌊r * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 r) := by
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlow : Tendsto (fun n : ℕ => r - ((1 : ℝ) / 2) ^ n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have := Int.lt_floor_add_one (r * 2 ^ n)
    simp only
    rw [le_div_iff₀ hp, sub_mul, div_pow, one_pow, div_mul_cancel₀ _ hp.ne']
    linarith
  · intro n
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have := Int.floor_le (r * 2 ^ n)
    simp only
    rw [div_le_iff₀ hp]; exact this

lemma dyadic (x : UnitAddCircle) : ∃ u : (n : ℕ) → Cyclic n,
    Tendsto (fun n => ZMod.toAddCircle (u n)) atTop (𝓝 x) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun n => ((⌊r * 2 ^ n⌋ : ℤ) : ZMod (2 ^ n)), ?_⟩
  have h : ∀ n : ℕ, ZMod.toAddCircle (((⌊r * 2 ^ n⌋ : ℤ) : ZMod (2 ^ n))) =
      ((((⌊r * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n : ℝ) : UnitAddCircle) := by
    intro n
    rw [ZMod.toAddCircle_intCast]; push_cast; rfl
  simp only [h]
  exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto r).comp (approx r)

end W266_510

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_510372.main := by
  refine ⟨?_, ?_⟩
  · intro a b
    filter_upwards [W266_510.eventually_centered a, W266_510.eventually_centered b,
      W266_510.eventually_centered (a + b)] with n ha hb hab
    refine ⟨ha, hb, ?_⟩
    have : ((a : OMA.S_mo_510372.Cyclic n) + (b : OMA.S_mo_510372.Cyclic n)) =
        ((a + b : ℤ) : OMA.S_mo_510372.Cyclic n) := by push_cast; rfl
    rw [this, hab]
  · intro x y
    obtain ⟨u, hu⟩ := W266_510.dyadic x
    obtain ⟨v, hv⟩ := W266_510.dyadic y
    refine ⟨u, v, hu, hv, ?_, ?_⟩
    · simp only [map_add]
      exact hu.add hv
    · intro a
      have h : ∀ n, OMA.S_mo_510372.pairing n (a : OMA.S_mo_510372.Cyclic n) (u n) =
          a • ZMod.toAddCircle (u n) := by
        intro n
        unfold OMA.S_mo_510372.pairing
        rw [← map_zsmul, zsmul_eq_mul]
      simp only [h]
      exact ((continuous_zsmul a).tendsto x).comp hu
