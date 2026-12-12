import OMAStatements.S_oeis_a182458

-- Credit: @Hamster2022
/-!
A zero at m resets the next two entries to 1. For m ≥ 284 the next
five after those are 2, 3, 7, 22, 155. The next numerator is 3411.
H1 asks for one finite crossing of this threshold. H2 concerns only
the translated orbit starting at (155,3411), at reachable offsets.
A 1 with a unit predecessor forces the other factor to vanish.
Conversely a zero produces exactly such a pair two positions later.
-/
namespace OMA.R_oeis_a182458_R1
open OMA.S_oeis_a182458

def H1 : Prop := ∃ j ∈ Set.Icc 3404 36382, a j = 0

def H2 : Prop := ∀ m : ℕ, 3404 ≤ m → a m = 0 →
  ∀ b : ℕ → ℕ, b 0 = 155 → b 1 = 3411 →
    (∀ t, b (t+2) = (b t * b (t+1) + 1) % (m+9+t)) →
    ∃ t, b (t+2) = 1 ∧ Nat.Coprime (b (t+1)) (m+9+t)

private lemma reset (m : ℕ) (hm : 3404 ≤ m) (hz : a m = 0) :
    a (m+7) = 155 ∧ a (m+8) = 3411 := by
  have step (n x y : ℕ) (hx : a n = x) (hy : a (n+1) = y)
      (hlt : x*y+1 < n+2) : a (n+2) = x*y+1 := by
    rw [a, hx, hy, Nat.mod_eq_of_lt hlt]
  have h1 : a (m+1) = 1 := by
    rw [show m+1 = m-1+2 by omega, a.eq_3 (m-1),
        show m-1+1 = m by omega, hz, Nat.mul_zero, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
  have h2 : a (m+2) = 1 := step m 0 1 hz h1 (by omega)
  have h3 : a (m+3) = 2 := step (m+1) 1 1 h1 h2 (by omega)
  have h4 : a (m+4) = 3 := step (m+2) 1 2 h2 h3 (by omega)
  have h5 : a (m+5) = 7 := step (m+3) 2 3 h3 h4 (by omega)
  have h6 : a (m+6) = 22 := step (m+4) 3 7 h4 h5 (by omega)
  have h7 : a (m+7) = 155 := step (m+5) 7 22 h5 h6 (by omega)
  exact ⟨h7, step (m+6) 22 155 h6 h7 (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182458.main := by
  intro h1 h2 hfin
  obtain ⟨j, hj, hz⟩ := h1
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin ⟨j, hz⟩
  have hlarge : 3404 ≤ m := le_trans hj.1 (hmax j hz)
  obtain ⟨hu,hv⟩ := reset m hlarge hm
  obtain ⟨t,ht,hcop⟩ := h2 m hlarge hm (fun t => a (m+7+t)) hu hv (by
    intro t
    rw [show m+7+(t+2) = m+7+t+2 by omega, a.eq_3 (m+7+t),
        show m+7+t+2 = m+9+t by omega]
    rfl)
  change a (m+7+(t+2)) = 1 at ht
  rw [show m+7+(t+2) = m+7+t+2 by omega, a.eq_3 (m+7+t),
      show m+7+t+2 = m+9+t by omega] at ht
  have hp : m+9+t ∣ a (m+7+t) * a (m+7+t+1) := by
    have h := Nat.mod_add_div (a (m+7+t) * a (m+7+t+1) + 1) (m+9+t)
    rw [ht] at h
    exact ⟨_, Nat.add_left_cancel (h.trans (Nat.add_comm _ _)) |>.symm⟩
  have hd : m+9+t ∣ a (m+7+t) := hcop.symm.dvd_of_dvd_mul_right hp
  have hlt : a (m+7+t) < m+9+t := by
    rw [show m+7+t = m+5+t+2 by omega, a.eq_3 (m+5+t)]
    exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  have hz' := Nat.eq_zero_of_dvd_of_lt hd hlt
  have hle : m+7+t ≤ m := hmax _ hz'
  omega

end OMA.R_oeis_a182458_R1
