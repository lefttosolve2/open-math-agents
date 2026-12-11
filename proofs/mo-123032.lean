import OMAStatements.S_mo_123032
import Mathlib

-- Problem: mo-123032
-- Upstream: https://mathoverflow.net/questions/123032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_123032

open OMA.S_mo_123032

def coeff (n : Nat) (k d : Int) : Int :=
  if 0 ≤ k ∧ k ≤ (n : Int) ∧ 0 ≤ d then qBinom n k.toNat d.toNat else 0

theorem coeff_neg (n : Nat) (k d : Int) (hd : d < 0) : coeff n k d = 0 := by
  simp [coeff, not_le.mpr hd]

theorem zero_out (n j d : Nat) (hj : n < j) : qBinom n j d = 0 := by
  induction n generalizing j d with
  | zero => cases j <;> simp_all [qBinom]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [qBinom, ih (j + 1) d (by omega), ih j _ (by omega)]
      simp

theorem pascal_right (n : Nat) (k d : Int) :
    coeff (n + 1) k d =
      coeff n k d + coeff n (k - 1) (d - ((n : Int) + 1 - k)) := by
  by_cases hk : 0 ≤ k
  · by_cases hkn : k ≤ (n : Int) + 1
    · by_cases hd : 0 ≤ d
      · by_cases hz : k = 0
        · subst k
          simp [coeff, qBinom, hd, hkn]
        · have hk' : (0 : Int) ≤ k - 1 := by omega
          have hkn' : k - 1 ≤ (n : Int) := by omega
          have he : ((n - (k - 1).toNat : Nat) : Int) = (n : Int) + 1 - k := by omega
          have hs : k.toNat = (k - 1).toNat + 1 := by omega
          rw [coeff, if_pos (by omega), hs, qBinom]
          simp only [coeff]
          have first_term :
              qBinom n ((k - 1).toNat + 1) d.toNat =
                (if 0 ≤ k ∧ k ≤ (n : Int) ∧ 0 ≤ d then qBinom n k.toNat d.toNat else 0) := by
            by_cases h₁ : k ≤ (n : Int)
            · rw [if_pos ⟨hk, h₁, hd⟩, hs]
            · rw [if_neg (by omega), zero_out n _ _ (by omega)]
          rw [first_term]
          congr 1
          by_cases h₂ : (n : Int) + 1 - k ≤ d
          · rw [if_pos (by omega), if_pos ⟨hk', hkn', by omega⟩]
            congr 1
            omega
          · rw [if_neg (by omega), if_neg (by omega)]
      · rw [coeff_neg _ _ _ (by omega), coeff_neg _ _ _ (by omega),
          coeff_neg _ _ _ (by omega), zero_add]
    · simp only [coeff]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_add]
  · simp only [coeff]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_add]

theorem coeff_zero (k d : Int) :
    coeff 0 k d = if k = 0 ∧ d = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    by_cases hd : 0 ≤ d
    · by_cases hz : d = 0
      · simp [coeff, qBinom, hz]
      · simp [coeff, qBinom, hd, hz, show ¬ d ≤ 0 by omega]
    · rw [coeff_neg _ _ _ (by omega), if_neg (by omega)]
  · unfold coeff
    rw [if_neg (by omega), if_neg (by omega)]

theorem pascal_left (n : Nat) (k d : Int) :
    coeff (n + 1) k d = coeff n (k - 1) d + coeff n k (d - k) := by
  induction n generalizing k d with
  | zero =>
    rw [pascal_right]
    simp only [coeff_zero, Nat.cast_zero, zero_add]
    split_ifs <;> omega
  | succ n ih =>
    conv_lhs => rw [pascal_right, ih, ih]
    conv_rhs => rw [pascal_right, pascal_right]
    have h₁ : d - k - ((n : Int) + 1 - k) = d - ((n : Int) + 1) := by omega
    have h₂ : d - ((n : Int) + 1 - (k - 1)) - (k - 1) =
        d - ((n : Int) + 1) := by omega
    push_cast
    have h₃ : d - ((n : Int) + 1 + 1 - k) = d - ((n : Int) + 1 - (k - 1)) := by omega
    rw [h₃, h₁, h₂]
    ring

def energy (m : Int) : Int := m * (m - 1) / 2

theorem energy_nonneg (m : Int) : 0 ≤ energy m := by
  unfold energy
  apply Int.ediv_nonneg _ (by decide)
  by_cases hm : 1 ≤ m
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem double_energy (m : Int) : 2 * energy m = m * (m - 1) := by
  unfold energy
  suffices ∃ t : Int, m * (m - 1) = 2 * t by
    obtain ⟨t, ht⟩ := this
    rw [ht]
    omega
  by_cases hm : m % 2 = 0
  · refine ⟨(m / 2) * (m - 1), ?_⟩
    nth_rw 1 [show m = 2 * (m / 2) by omega]
    ring
  · refine ⟨m * ((m - 1) / 2), ?_⟩
    nth_rw 1 [show m - 1 = 2 * ((m - 1) / 2) by omega]
    ring

theorem energy_succ (m : Int) : energy (m + 1) = energy m + m := by
  have h := double_energy (m + 1)
  have h' := double_energy m
  have he : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by ring
  omega

theorem energy_s1 (m : Int) : energy (1 - m) = energy m := by
  have h := double_energy (1 - m)
  have h' := double_energy m
  have he : (1 - m) * (1 - m - 1) = m * (m - 1) := by ring
  omega

theorem energy_s0 (m : Int) : energy (-1 - m) = energy m + 2 * m + 1 := by
  have h := double_energy (-1 - m)
  have h' := double_energy m
  have he : (-1 - m) * (-1 - m - 1) = m * (m - 1) + 4 * m + 2 := by ring
  omega

theorem vacuum (m : Int) : (diracVacuumEnergy m : Int) = energy m := by
  have hp (k : Nat) : (particleEnergySum k : Int) = energy k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [particleEnergySum, Nat.cast_add, ih, Nat.cast_succ, energy_succ]
  have hh (k : Nat) : (holeEnergySum k : Int) = energy (-(k : Int)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [holeEnergySum, Nat.cast_add, ih, Nat.cast_succ]
      have h := energy_succ (-(k : Int) - 1)
      rw [show -(k : Int) - 1 + 1 = -(k : Int) by omega] at h
      rw [show -((k : Int) + 1) = -(k : Int) - 1 by omega]
      omega
  unfold diracVacuumEnergy
  split_ifs with hm
  · rw [hp, Int.toNat_of_nonneg hm]
  · rw [hh, Int.toNat_of_nonneg (by omega), neg_neg]

theorem tri_cast (m : Int) : (triEnergy m : Int) = energy m :=
  Int.toNat_of_nonneg (energy_nonneg m)

theorem sign_flip (m k : Int) (h : (m - k) % 2 = 1) :
    paritySign k = -paritySign m := by
  unfold paritySign
  split_ifs <;> omega

def model (p h : Nat) (m d : Int) : Int :=
  paritySign m * coeff (p + h) ((h : Int) + m) (d - energy m)

theorem model_neg (p h : Nat) (m d : Int) (hd : d < 0) : model p h m d = 0 := by
  have hm := energy_nonneg m
  simp [model, coeff_neg _ _ _ (by omega : d - energy m < 0)]

theorem model_pos_step (p h : Nat) (m d : Int) :
    model (p + 1) h m d = model p h m d - model p h (m - 1) (d - p) := by
  unfold model
  rw [show p + 1 + h = p + h + 1 by omega, pascal_right,
    sign_flip m (m - 1) (by omega)]
  have he := energy_succ (m - 1)
  rw [show m - 1 + 1 = m by omega] at he
  rw [show (h : Int) + m - 1 = (h : Int) + (m - 1) by omega]
  rw [show d - energy m - ((↑(p + h) : Int) + 1 - ((h : Int) + m)) =
    d - p - energy (m - 1) by push_cast; omega]
  ring

theorem model_neg_step (p h : Nat) (m d : Int) :
    model p (h + 1) m d = model p h m d - model p h (m + 1) (d - (h + 1 : Nat)) := by
  unfold model
  rw [show p + (h + 1) = p + h + 1 by omega, pascal_left,
    sign_flip m (m + 1) (by omega)]
  push_cast
  rw [show (h : Int) + 1 + m - 1 = (h : Int) + m by omega,
    show (h : Int) + 1 + m = (h : Int) + (m + 1) by omega, energy_succ]
  rw [show d - energy m - ((h : Int) + (m + 1)) =
    d - ((h : Int) + 1) - (energy m + m) by omega]
  ring

theorem fermion_model (N : Nat) (m : Int) (d : Nat) :
    fermionProd N m d = model N N m d := by
  induction N generalizing m d with
  | zero =>
    simp only [fermionProd, model, Nat.cast_zero, zero_add, coeff_zero]
    by_cases hm : m = 0
    · subst m
      simp [paritySign, energy]
    · simp [hm]
  | succ N ih =>
    have step (k : Int) (j : Nat) :
        mulOneMinusUQ N (fermionProd N) k j = model (N + 1) N k j := by
      rw [mulOneMinusUQ, ih, model_pos_step]
      congr 1
      by_cases hj : N ≤ j
      · rw [if_pos hj, ih, Nat.cast_sub hj]
      · rw [if_neg hj, model_neg _ _ _ _ (by omega)]
    rw [fermionProd, mulOneMinusUInvQ, step, model_neg_step]
    congr 1
    by_cases hd : N + 1 ≤ d
    · rw [if_pos hd, step, Nat.cast_sub hd]
    · rw [if_neg hd, model_neg _ _ _ _ (by omega)]

theorem finite_eq (N : Nat) (m : Int) (d : Nat) :
    fermionProd N m d =
      if -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
        paritySign m * qBinom (2 * N) ((N : Int) + m).toNat (d - triEnergy m)
      else 0 := by
  rw [fermion_model, model, coeff, ← tri_cast, show N + N = 2 * N by omega]
  by_cases h : -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d
  · rw [if_pos h, if_pos (by push_cast; omega)]
    congr 2
    omega
  · rw [if_neg h, if_neg (by push_cast; omega), mul_zero]

theorem gen_invol (g : AffineGen) (p : Int × Int) :
    applyGen g (applyGen g p) = p := by
  rcases p with ⟨m, e⟩
  cases g <;> apply Prod.ext
  · change -1 - (-1 - m) = m
    omega
  · change e + 2 * m + 1 + 2 * (-1 - m) + 1 = e
    omega
  · change 1 - (1 - m) = m
    omega
  · rfl

theorem word_orbit (w : List AffineGen) :
    (applyWord w (0, 0)).2 = energy (applyWord w (0, 0)).1 ∧
    coxeterSign w = paritySign (applyWord w (0, 0)).1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons g w ih =>
    rcases hw : applyWord w (0, 0) with ⟨m, e⟩
    rw [hw] at ih
    obtain ⟨he, hs⟩ := ih
    change e = energy m at he
    change coxeterSign w = paritySign m at hs
    have hc : coxeterSign (g :: w) = -coxeterSign w := by
      simp only [coxeterSign, List.length_cons]
      split_ifs <;> omega
    rw [applyWord, hw, hc, hs]
    cases g
    · simp only [applyGen, energy_s0, he]
      exact ⟨True.intro, (sign_flip m (-1 - m) (by omega)).symm⟩
    · simp only [applyGen, energy_s1, he]
      exact ⟨True.intro, (sign_flip m (1 - m) (by omega)).symm⟩

theorem reach (m : Int) : ∃ w : List AffineGen,
    w.length = m.natAbs ∧ (applyWord w (0, 0)).1 = m := by
  induction hn : m.natAbs using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨[], hn, rfl⟩
    · by_cases hp : 0 < m
      · obtain ⟨w, hw, hwm⟩ := ih (1 - m).natAbs (by omega) (1 - m) rfl
        refine ⟨AffineGen.s1 :: w, by simp only [List.length_cons, hw]; omega, ?_⟩
        change 1 - (applyWord w (0, 0)).1 = m
        omega
      · obtain ⟨w, hw, hwm⟩ := ih (-1 - m).natAbs (by omega) (-1 - m) rfl
        refine ⟨AffineGen.s0 :: w, by simp only [List.length_cons, hw]; omega, ?_⟩
        change -1 - (applyWord w (0, 0)).1 = m
        omega

theorem coeff_stable (n : Nat) (k d : Int) (h₁ : d ≤ k) (h₂ : d ≤ (n : Int) - k) :
    coeff (n + 1 + 1) (k + 1) d = coeff n k d := by
  rw [pascal_left, show k + 1 - 1 = k by omega,
    coeff_neg (n + 1) (k + 1) (d - (k + 1)) (by omega), add_zero, pascal_right,
    coeff_neg n (k - 1) (d - ((n : Int) + 1 - k)) (by omega), add_zero]

theorem gaussian_stable (N : Nat) (m : Int) (d : Nat)
    (h : d + m.natAbs ≤ N) :
    qBinom (2 * (N + 1)) ((N : Int) + 1 + m).toNat d =
      qBinom (2 * N) ((N : Int) + m).toNat d := by
  have he := coeff_stable (2 * N) ((N : Int) + m) d (by omega) (by omega)
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
    show (N : Int) + m + 1 = (N : Int) + 1 + m by omega] at he
  simp only [coeff, Int.toNat_natCast] at he
  rw [if_pos (by omega), if_pos (by omega)] at he
  exact he

end OMA.Aux_mo_123032

open OMA.S_mo_123032 OMA.Aux_mo_123032 in
theorem OMA.solution : type_of% @OMA.S_mo_123032.main := by
  refine ⟨finite_eq, ?_, ⟨gen_invol, ?_, ?_⟩, ?_⟩
  · intro m
    exact ⟨Int.ofNat_inj.mp ((vacuum m).trans (tri_cast m).symm),
      (congrArg (2 * ·) (vacuum m)).trans (double_energy m)⟩
  · intro w
    rw [vacuum]
    exact word_orbit w
  · intro m
    obtain ⟨w, hw, hm⟩ := reach m
    obtain ⟨he, hs⟩ := word_orbit w
    rw [hm] at he hs
    exact ⟨w, hw, Prod.ext hm (he.trans (vacuum m).symm), hs⟩
  · intro N m d hlo hhi
    refine ⟨gaussian_stable N m d, ?_⟩
    intro ht h
    rw [finite_eq (N + 1), finite_eq N]
    rw [if_pos (by push_cast; omega), if_pos ⟨hlo, hhi, ht⟩]
    simpa only [Nat.cast_succ] using
      congrArg (paritySign m * ·) (gaussian_stable N m (d - triEnergy m) h)
