import OMAStatements.S_mo_123032

namespace OMA.P_mo_123032

open OMA.S_mo_123032

private theorem mul_pred_nonneg (m : Int) : 0 ≤ m * (m - 1) := by
  by_cases h : 0 ≤ m
  · by_cases h0 : m = 0
    · subst h0; simp
    · exact Int.mul_nonneg h (by omega)
  · have h1 : 0 ≤ -m := by omega
    have h2 : 0 ≤ 1 - m := by omega
    have heq : m * (m - 1) = (-m) * (1 - m) := by grind
    rw [heq]
    exact Int.mul_nonneg h1 h2

private theorem mul_pred_emod_two (m : Int) : m * (m - 1) % 2 = 0 := by
  rw [Int.mul_emod]
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h0 | h1
  · have : (m - 1) % 2 = 1 := by omega
    rw [h0, this]; rfl
  · have : (m - 1) % 2 = 0 := by omega
    rw [h1, this]; rfl

private theorem two_mul_triEnergy (m : Int) :
    2 * (triEnergy m : Int) = m * (m - 1) := by
  unfold triEnergy
  have hnn : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (mul_pred_nonneg m) (by omega)
  have hmod : m * (m - 1) % 2 = 0 := mul_pred_emod_two m
  omega

private theorem paritySign_sub_one (m : Int) : paritySign (m - 1) = -paritySign m := by
  unfold paritySign
  by_cases h : m % 2 = 0
  · have h1 : (m - 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (m - 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem paritySign_add_one (m : Int) : paritySign (m + 1) = -paritySign m := by
  unfold paritySign
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem qBinom_gt : ∀ (n k d : Nat), n < k → qBinom n k d = 0
  | 0, 0, _, h => by omega
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | n + 1, k + 1, d, h => by
      simp only [qBinom]
      have h1 : qBinom n (k + 1) d = 0 := qBinom_gt n (k + 1) d (by omega)
      have h2 : ∀ e, qBinom n k e = 0 := fun e => qBinom_gt n k e (by omega)
      rw [h1]
      split
      · rw [h2]; rfl
      · rfl

private theorem qBinom_pascal2 :
    ∀ (n k d : Nat),
      qBinom (n + 1) (k + 1) d =
        qBinom n k d + (if k + 1 ≤ d then qBinom n (k + 1) (d - (k + 1)) else 0)
  | 0, 0, d => by
      simp [qBinom]
  | 0, k + 1, d => by
      simp [qBinom]
  | n + 1, 0, d => by
      have hL : qBinom (n + 2) 1 d =
          qBinom (n + 1) 1 d + (if n + 1 ≤ d then qBinom (n + 1) 0 (d - (n + 1)) else 0) := by
        simp only [qBinom, Nat.sub_zero]
      rw [hL, qBinom_pascal2 n 0 d]
      have h0 : ∀ e, qBinom (n + 1) 0 e = qBinom n 0 e := fun _ => by simp [qBinom]
      by_cases hd : 1 ≤ d
      · simp only [hd, ↓reduceIte]
        have hsub : qBinom (n + 1) 1 (d - 1) =
            qBinom n 1 (d - 1) + (if n ≤ d - 1 then qBinom n 0 (d - 1 - n) else 0) := by
          simp only [qBinom, Nat.sub_zero]
        rw [hsub, h0 d]
        by_cases hnd : n + 1 ≤ d
        · have hnd' : n ≤ d - 1 := by omega
          have heq : d - (n + 1) = d - 1 - n := by omega
          simp only [hnd, hnd', ↓reduceIte, heq, h0]
          grind
        · have hnd' : ¬ (n ≤ d - 1) := by omega
          simp only [hnd, hnd', ↓reduceIte]
          grind
      · have hnd : ¬ (n + 1 ≤ d) := by omega
        simp only [hd, hnd, ↓reduceIte, h0]
        omega
  | n + 1, k + 1, d => by
      by_cases hgt : n + 1 < k + 1
      · have hL : qBinom (n + 2) (k + 2) d = 0 := qBinom_gt (n + 2) (k + 2) d (by omega)
        have hR1 : qBinom (n + 1) (k + 1) d = 0 := qBinom_gt (n + 1) (k + 1) d hgt
        have hR2 : ∀ e, qBinom (n + 1) (k + 2) e = 0 :=
          fun e => qBinom_gt (n + 1) (k + 2) e (by omega)
        rw [hL, hR1]
        split
        · rw [hR2]; rfl
        · rfl
      · have hle : k ≤ n := by omega
        have hL_unfold : qBinom (n + 2) (k + 2) d =
            qBinom (n + 1) (k + 2) d +
              (if n - k ≤ d then qBinom (n + 1) (k + 1) (d - (n - k)) else 0) := by
          simp only [qBinom, Nat.succ_sub_succ_eq_sub]
        have hR1_unfold : qBinom (n + 1) (k + 1) d =
            qBinom n (k + 1) d + (if n - k ≤ d then qBinom n k (d - (n - k)) else 0) := rfl
        have hR2_unfold : ∀ e, qBinom (n + 1) (k + 2) e =
            qBinom n (k + 2) e +
              (if n - (k + 1) ≤ e then qBinom n (k + 1) (e - (n - (k + 1))) else 0) :=
          fun _ => rfl
        rw [hL_unfold, qBinom_pascal2 n (k + 1) d, hR1_unfold]
        by_cases hkn : k = n
        · subst hkn
          have hz1 : ∀ e, qBinom k (k + 1) e = 0 := fun e => qBinom_gt k (k + 1) e (by omega)
          have hz2 : ∀ e, qBinom k (k + 2) e = 0 := fun e => qBinom_gt k (k + 2) e (by omega)
          have hsub : k - k = 0 := Nat.sub_self k
          rw [hsub]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, qBinom_pascal2 k k d, hz1, hz2]
          split
          · rw [hR2_unfold]; simp [hz1, hz2]
          · simp
        · have hlt : k + 1 ≤ n := by omega
          by_cases h1 : n - k ≤ d
          · rw [if_pos h1, qBinom_pascal2 n k (d - (n - k))]
            by_cases h2 : k + 2 ≤ d
            · rw [if_pos h2, if_pos h2, hR2_unfold]
              by_cases h3 : n + 1 ≤ d
              · have ha : k + 1 ≤ d - (n - k) := by omega
                have hb : n - (k + 1) ≤ d - (k + 2) := by omega
                have heq : d - (n - k) - (k + 1) = d - (k + 2) - (n - (k + 1)) := by omega
                rw [if_pos ha, if_pos hb, heq]
                grind
              · have ha : ¬ (k + 1 ≤ d - (n - k)) := by omega
                have hb : ¬ (n - (k + 1) ≤ d - (k + 2)) := by omega
                rw [if_neg ha, if_neg hb]
                grind
            · rw [if_neg h2, if_neg h2]
              have ha : ¬ (k + 1 ≤ d - (n - k)) := by omega
              rw [if_neg ha]
              grind
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : k + 2 ≤ d
            · rw [if_pos h2, if_pos h2, hR2_unfold]
              have hb : ¬ (n - (k + 1) ≤ d - (k + 2)) := by omega
              rw [if_neg hb]
              grind
            · rw [if_neg h2, if_neg h2]

private theorem mulOneMinusUQ_step (N : Nat)
    (ih : ∀ (m : Int) (d : Nat),
      fermionProd N m d =
        if -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N) (N + m).toNat (d - triEnergy m)
        else 0) :
    ∀ (m : Int) (d : Nat),
      mulOneMinusUQ N (fermionProd N) m d =
        if -(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N + 1) (N + m).toNat (d - triEnergy m)
        else 0 := by
  intro m d
  unfold mulOneMinusUQ
  rw [ih m d]
  have htri_m := two_mul_triEnergy m
  have htri_m1 := two_mul_triEnergy (m - 1)
  have htri_rel : (triEnergy m : Int) = (triEnergy (m - 1) : Int) + (m - 1) := by grind
  have hsign : paritySign (m - 1) = -paritySign m := paritySign_sub_one m
  by_cases hmain : -(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d
  · rw [if_pos hmain]
    rcases hmain with ⟨hm_lo, hm_hi, hd_ge⟩
    by_cases hm_eq_lo : m = -(N : Int)
    · have hk0 : (N + m).toNat = 0 := by omega
      have hcond1 : -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d := by omega
      rw [if_pos hcond1, hk0]
      have h2_false : ¬ (-(N : Int) ≤ m - 1 ∧ m - 1 ≤ (N : Int) ∧ triEnergy (m - 1) ≤ d - N) := by
        omega
      by_cases hNd : N ≤ d
      · rw [if_pos hNd, ih (m - 1) (d - N), if_neg h2_false]
        simp [qBinom]
      · rw [if_neg hNd]
        simp [qBinom]
    · have hk_eq : (N + m).toNat = (N + (m - 1)).toNat + 1 := by omega
      rw [hk_eq]
      simp only [qBinom]
      by_cases hm_eq_hi : m = (N : Int) + 1
      · have hcond1 : ¬ (-(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d) := by omega
        rw [if_neg hcond1]
        have hNd : N ≤ d := by omega
        have hcond2 : -(N : Int) ≤ m - 1 ∧ m - 1 ≤ (N : Int) ∧ triEnergy (m - 1) ≤ d - N := by
          omega
        rw [if_pos hNd, ih (m - 1) (d - N), if_pos hcond2, hsign]
        have hgt : qBinom (2 * N) ((N + (m - 1)).toNat + 1) (d - triEnergy m) = 0 :=
          qBinom_gt (2 * N) ((N + (m - 1)).toNat + 1) (d - triEnergy m) (by omega)
        have hle_shift : 2 * N - (N + (m - 1)).toNat ≤ d - triEnergy m := by omega
        have harg : d - N - triEnergy (m - 1) =
            d - triEnergy m - (2 * N - (N + (m - 1)).toNat) := by omega
        rw [hgt, if_pos hle_shift, harg]
        grind
      · have hcond1 : -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d := by omega
        rw [if_pos hcond1]
        by_cases hshift_le : 2 * N - (N + (m - 1)).toNat ≤ d - triEnergy m
        · have hNd : N ≤ d := by omega
          have hcond2 : -(N : Int) ≤ m - 1 ∧ m - 1 ≤ (N : Int) ∧ triEnergy (m - 1) ≤ d - N := by
            omega
          have harg : d - N - triEnergy (m - 1) =
              d - triEnergy m - (2 * N - (N + (m - 1)).toNat) := by omega
          rw [if_pos hNd, ih (m - 1) (d - N), if_pos hcond2, hsign, if_pos hshift_le, harg]
          grind
        · rw [if_neg hshift_le]
          by_cases hNd : N ≤ d
          · have hcond2 : ¬ (-(N : Int) ≤ m - 1 ∧ m - 1 ≤ (N : Int) ∧ triEnergy (m - 1) ≤ d - N) := by
              omega
            rw [if_pos hNd, ih (m - 1) (d - N), if_neg hcond2]
            grind
          · rw [if_neg hNd]
            grind
  · rw [if_neg hmain]
    have hcond1 : ¬ (-(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d) := by omega
    rw [if_neg hcond1]
    by_cases hNd : N ≤ d
    · have hcond2 : ¬ (-(N : Int) ≤ m - 1 ∧ m - 1 ≤ (N : Int) ∧ triEnergy (m - 1) ≤ d - N) := by
        omega
      rw [if_pos hNd, ih (m - 1) (d - N), if_neg hcond2]
      rfl
    · rw [if_neg hNd]
      rfl

private theorem mulOneMinusUInvQ_step (N : Nat) (g : Int → Nat → Int)
    (hg : ∀ (m : Int) (d : Nat),
      g m d =
        if -(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N + 1) (N + m).toNat (d - triEnergy m)
        else 0) :
    ∀ (m : Int) (d : Nat),
      mulOneMinusUInvQ (N + 1) g m d =
        if -((N + 1 : Nat) : Int) ≤ m ∧ m ≤ ((N + 1 : Nat) : Int) ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * (N + 1)) ((N + 1 : Nat) + m).toNat (d - triEnergy m)
        else 0 := by
  intro m d
  unfold mulOneMinusUInvQ
  rw [hg m d]
  have htri_m := two_mul_triEnergy m
  have htri_m1 := two_mul_triEnergy (m + 1)
  have htri_rel : (triEnergy (m + 1) : Int) = (triEnergy m : Int) + m := by grind
  have hsign : paritySign (m + 1) = -paritySign m := paritySign_add_one m
  by_cases hmain : -((N + 1 : Nat) : Int) ≤ m ∧ m ≤ ((N + 1 : Nat) : Int) ∧ triEnergy m ≤ d
  · rw [if_pos hmain]
    rcases hmain with ⟨hm_lo, hm_hi, hd_ge⟩
    by_cases hm_eq_lo : m = -((N + 1 : Nat) : Int)
    · have hcond1 : ¬ (-(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d) := by omega
      rw [if_neg hcond1]
      have hk0 : ((N + 1 : Nat) + m).toNat = 0 := by omega
      have hk0' : (N + (m + 1)).toNat = 0 := by omega
      rw [hk0]
      have hNd : N + 1 ≤ d := by omega
      have hcond2 : -(N : Int) ≤ m + 1 ∧ m + 1 ≤ (N : Int) + 1 ∧ triEnergy (m + 1) ≤ d - (N + 1) := by
        omega
      have harg : d - (N + 1) - triEnergy (m + 1) = d - triEnergy m := by omega
      rw [if_pos hNd, hg (m + 1) (d - (N + 1)), if_pos hcond2, hsign, hk0', harg]
      simp only [qBinom]
      grind
    · have hcond1 : -(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d := by omega
      rw [if_pos hcond1]
      have hk_eq : ((N + 1 : Nat) + m).toNat = (N + m).toNat + 1 := by omega
      have hk_eq' : (N + (m + 1)).toNat = (N + m).toNat + 1 := by omega
      have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [hk_eq, h2N, qBinom_pascal2 (2 * N + 1) (N + m).toNat (d - triEnergy m)]
      by_cases hm_eq_hi : m = ((N + 1 : Nat) : Int)
      · have hcond2 : ¬ (-(N : Int) ≤ m + 1 ∧ m + 1 ≤ (N : Int) + 1 ∧
            triEnergy (m + 1) ≤ d - (N + 1)) := by omega
        have hgt : ∀ e, qBinom (2 * N + 1) ((N + m).toNat + 1) e = 0 :=
          fun e => qBinom_gt (2 * N + 1) ((N + m).toNat + 1) e (by omega)
        by_cases hNd : N + 1 ≤ d
        · rw [if_pos hNd, hg (m + 1) (d - (N + 1)), if_neg hcond2]
          split
          · rw [hgt]; grind
          · grind
        · rw [if_neg hNd]
          split
          · rw [hgt]; grind
          · grind
      · by_cases hshift_le : (N + m).toNat + 1 ≤ d - triEnergy m
        · have hNd : N + 1 ≤ d := by omega
          have hcond2 : -(N : Int) ≤ m + 1 ∧ m + 1 ≤ (N : Int) + 1 ∧
              triEnergy (m + 1) ≤ d - (N + 1) := by omega
          have harg : d - (N + 1) - triEnergy (m + 1) =
              d - triEnergy m - ((N + m).toNat + 1) := by omega
          rw [if_pos hNd, hg (m + 1) (d - (N + 1)), if_pos hcond2, hsign, hk_eq',
              if_pos hshift_le, harg]
          grind
        · rw [if_neg hshift_le]
          by_cases hNd : N + 1 ≤ d
          · have hcond2 : ¬ (-(N : Int) ≤ m + 1 ∧ m + 1 ≤ (N : Int) + 1 ∧
                triEnergy (m + 1) ≤ d - (N + 1)) := by omega
            rw [if_pos hNd, hg (m + 1) (d - (N + 1)), if_neg hcond2]
            grind
          · rw [if_neg hNd]
            grind
  · rw [if_neg hmain]
    have hcond1 : ¬ (-(N : Int) ≤ m ∧ m ≤ (N : Int) + 1 ∧ triEnergy m ≤ d) := by omega
    rw [if_neg hcond1]
    by_cases hNd : N + 1 ≤ d
    · have hcond2 : ¬ (-(N : Int) ≤ m + 1 ∧ m + 1 ≤ (N : Int) + 1 ∧
          triEnergy (m + 1) ≤ d - (N + 1)) := by omega
      rw [if_pos hNd, hg (m + 1) (d - (N + 1)), if_neg hcond2]
      rfl
    · rw [if_neg hNd]
      rfl

private theorem finite_jtp :
    ∀ (N : Nat) (m : Int) (d : Nat),
      fermionProd N m d =
        if -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N) (N + m).toNat (d - triEnergy m)
        else 0
  | 0, m, d => by
      unfold fermionProd
      by_cases h : m = 0 ∧ d = 0
      · rcases h with ⟨rfl, rfl⟩
        simp [triEnergy, paritySign, qBinom]
      · rw [if_neg h]
        have h2 : ¬ (-((0 : Nat) : Int) ≤ m ∧ m ≤ ((0 : Nat) : Int) ∧ triEnergy m ≤ d) ∨
            (m = 0 ∧ 0 < d) := by omega
        rcases h2 with h2 | ⟨rfl, hd⟩
        · rw [if_neg h2]
        · have hd0 : d ≠ 0 := by omega
          simp [triEnergy, paritySign, qBinom, hd0]
  | N + 1, m, d => by
      change mulOneMinusUInvQ (N + 1) (mulOneMinusUQ N (fermionProd N)) m d = _
      exact mulOneMinusUInvQ_step N (mulOneMinusUQ N (fermionProd N))
        (mulOneMinusUQ_step N (finite_jtp N)) m d

private theorem two_mul_particleEnergySum :
    ∀ (k : Nat), 2 * (particleEnergySum k : Int) = (k : Int) * ((k : Int) - 1)
  | 0 => by simp [particleEnergySum]
  | k + 1 => by
      have ih := two_mul_particleEnergySum k
      simp only [particleEnergySum]
      grind

private theorem two_mul_holeEnergySum :
    ∀ (k : Nat), 2 * (holeEnergySum k : Int) = (k : Int) * ((k : Int) + 1)
  | 0 => by simp [holeEnergySum]
  | k + 1 => by
      have ih := two_mul_holeEnergySum k
      simp only [holeEnergySum]
      grind

private theorem dirac_vacuum_law (m : Int) :
    diracVacuumEnergy m = triEnergy m ∧
    2 * (diracVacuumEnergy m : Int) = m * (m - 1) := by
  have htri := two_mul_triEnergy m
  have h2 : 2 * (diracVacuumEnergy m : Int) = m * (m - 1) := by
    unfold diracVacuumEnergy
    by_cases h : 0 ≤ m
    · rw [if_pos h]
      have hp := two_mul_particleEnergySum m.toNat
      have hm : (m.toNat : Int) = m := by omega
      rw [hm] at hp
      exact hp
    · rw [if_neg h]
      have hh := two_mul_holeEnergySum (-m).toNat
      have hm : ((-m).toNat : Int) = -m := by omega
      rw [hm] at hh
      grind
  exact ⟨by omega, h2⟩

private theorem applyGen_invol (g : AffineGen) (p : Int × Int) :
    applyGen g (applyGen g p) = p := by
  cases g <;> cases p <;> simp [applyGen] <;> grind

private theorem applyWord_invariant :
    ∀ (w : List AffineGen),
      (applyWord w (0, 0)).2 = (diracVacuumEnergy (applyWord w (0, 0)).1 : Int) ∧
      coxeterSign w = paritySign (applyWord w (0, 0)).1
  | [] => by
      simp [applyWord, diracVacuumEnergy, particleEnergySum, coxeterSign, paritySign]
  | g :: gs => by
      have ⟨ih_e, ih_s⟩ := applyWord_invariant gs
      have hcur := (dirac_vacuum_law (applyWord gs (0, 0)).1).2
      have hlen : coxeterSign (g :: gs) = -coxeterSign gs := by
        unfold coxeterSign
        simp only [List.length_cons]
        by_cases h : gs.length % 2 = 0
        · have h1 : (gs.length + 1) % 2 ≠ 0 := by omega
          simp [h, h1]
        · have h1 : (gs.length + 1) % 2 = 0 := by omega
          simp [h, h1]
      cases g
      · have hnext := (dirac_vacuum_law (-1 - (applyWord gs (0, 0)).1)).2
        have hpar : paritySign (-1 - (applyWord gs (0, 0)).1) =
            -paritySign (applyWord gs (0, 0)).1 := by
          unfold paritySign
          by_cases h : (applyWord gs (0, 0)).1 % 2 = 0
          · have h1 : (-1 - (applyWord gs (0, 0)).1) % 2 ≠ 0 := by omega
            simp [h, h1]
          · have h1 : (-1 - (applyWord gs (0, 0)).1) % 2 = 0 := by omega
            simp [h, h1]
        simp only [applyWord, applyGen]
        constructor
        · grind
        · rw [hlen, ih_s, hpar]
      · have hnext := (dirac_vacuum_law (1 - (applyWord gs (0, 0)).1)).2
        have hpar : paritySign (1 - (applyWord gs (0, 0)).1) =
            -paritySign (applyWord gs (0, 0)).1 := by
          unfold paritySign
          by_cases h : (applyWord gs (0, 0)).1 % 2 = 0
          · have h1 : (1 - (applyWord gs (0, 0)).1) % 2 ≠ 0 := by omega
            simp [h, h1]
          · have h1 : (1 - (applyWord gs (0, 0)).1) % 2 = 0 := by omega
            simp [h, h1]
        simp only [applyWord, applyGen]
        constructor
        · grind
        · rw [hlen, ih_s, hpar]

private def altWord : Bool → Nat → List AffineGen
  | _, 0 => []
  | true, k + 1 => .s1 :: altWord false k
  | false, k + 1 => .s0 :: altWord true k

private theorem altWord_length : ∀ (b : Bool) (k : Nat), (altWord b k).length = k
  | _, 0 => rfl
  | true, k + 1 => by simp [altWord, altWord_length false k]
  | false, k + 1 => by simp [altWord, altWord_length true k]

private theorem altWord_fst :
    ∀ (k : Nat),
      (applyWord (altWord true k) (0, 0)).1 = (k : Int) ∧
      (applyWord (altWord false k) (0, 0)).1 = -(k : Int)
  | 0 => by simp [altWord, applyWord]
  | k + 1 => by
      have ⟨ihT, ihF⟩ := altWord_fst k
      constructor
      · simp only [altWord, applyWord, applyGen, ihF]
        omega
      · simp only [altWord, applyWord, applyGen, ihT]
        omega

private theorem weyl_surj (m : Int) :
    ∃ (w : List AffineGen),
      w.length = m.natAbs ∧
      applyWord w (0, 0) = (m, (diracVacuumEnergy m : Int)) ∧
      coxeterSign w = paritySign m := by
  by_cases h : 0 ≤ m
  · refine ⟨altWord true m.natAbs, altWord_length true m.natAbs, ?_, ?_⟩
    · have hfst : (applyWord (altWord true m.natAbs) (0, 0)).1 = m := by
        rw [(altWord_fst m.natAbs).1]
        omega
      have hsnd := (applyWord_invariant (altWord true m.natAbs)).1
      rw [hfst] at hsnd
      exact Prod.ext hfst hsnd
    · have hfst : (applyWord (altWord true m.natAbs) (0, 0)).1 = m := by
        rw [(altWord_fst m.natAbs).1]
        omega
      have hs := (applyWord_invariant (altWord true m.natAbs)).2
      rw [hfst] at hs
      exact hs
  · refine ⟨altWord false m.natAbs, altWord_length false m.natAbs, ?_, ?_⟩
    · have hfst : (applyWord (altWord false m.natAbs) (0, 0)).1 = m := by
        rw [(altWord_fst m.natAbs).2]
        omega
      have hsnd := (applyWord_invariant (altWord false m.natAbs)).1
      rw [hfst] at hsnd
      exact Prod.ext hfst hsnd
    · have hfst : (applyWord (altWord false m.natAbs) (0, 0)).1 = m := by
        rw [(altWord_fst m.natAbs).2]
        omega
      have hs := (applyWord_invariant (altWord false m.natAbs)).2
      rw [hfst] at hs
      exact hs

private theorem qBinom_stab (N : Nat) (m : Int) (d : Nat)
    (hlo : -(N : Int) ≤ m) (hhi : m ≤ (N : Int)) (hd : d + m.natAbs ≤ N) :
    qBinom (2 * (N + 1)) ((N + 1 : Nat) + m).toNat d =
      qBinom (2 * N) (N + m).toNat d := by
  have hk_eq : ((N + 1 : Nat) + m).toNat = (N + m).toNat + 1 := by omega
  have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
  rw [hk_eq, h2N, qBinom_pascal2 (2 * N + 1) (N + m).toNat d]
  have hlt1 : ¬ ((N + m).toNat + 1 ≤ d) := by omega
  rw [if_neg hlt1, Int.add_zero]
  cases hk : (N + m).toNat with
  | zero =>
      simp [qBinom]
  | succ k' =>
      simp only [qBinom]
      have hlt2 : ¬ (2 * N - k' ≤ d) := by omega
      rw [if_neg hlt2, Int.add_zero]

private theorem stabilization (N : Nat) (m : Int) (d : Nat)
    (hlo : -(N : Int) ≤ m) (hhi : m ≤ (N : Int)) :
    (d + m.natAbs ≤ N →
      qBinom (2 * (N + 1)) (N + 1 + m).toNat d = qBinom (2 * N) (N + m).toNat d) ∧
    (triEnergy m ≤ d → (d - triEnergy m) + m.natAbs ≤ N →
      fermionProd (N + 1) m d = fermionProd N m d) := by
  constructor
  · intro hd
    have harg : (N + 1 + m : Int).toNat = ((N + 1 : Nat) + m).toNat := by omega
    rw [harg]
    exact qBinom_stab N m d hlo hhi hd
  · intro htri hd
    rw [finite_jtp (N + 1) m d, finite_jtp N m d]
    have hc1 : -((N + 1 : Nat) : Int) ≤ m ∧ m ≤ ((N + 1 : Nat) : Int) ∧ triEnergy m ≤ d := by
      omega
    have hc0 : -(N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d := by omega
    rw [if_pos hc1, if_pos hc0]
    rw [qBinom_stab N m (d - triEnergy m) hlo hhi hd]

end OMA.P_mo_123032

theorem OMA.solution : type_of% @OMA.S_mo_123032.main :=
  ⟨OMA.P_mo_123032.finite_jtp,
   OMA.P_mo_123032.dirac_vacuum_law,
   ⟨OMA.P_mo_123032.applyGen_invol,
    OMA.P_mo_123032.applyWord_invariant,
    OMA.P_mo_123032.weyl_surj⟩,
   OMA.P_mo_123032.stabilization⟩
