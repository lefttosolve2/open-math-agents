import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1.H1 := by
  intro S q p r u d k hq hp hr hpq hrq hpr hp_pos hr_pos hk hbal
  let T := ((S.erase q).erase p).erase r
  have hp' := Finset.mem_erase.mpr ⟨hpq.ne, hp⟩
  have hr' := Finset.mem_erase.mpr ⟨hpr.symm, Finset.mem_erase.mpr ⟨hrq.ne, hr⟩⟩
  have split (f : ℕ → ℕ) :
      (∏ s ∈ S, f s) = f q * (f p * (f r * ∏ s ∈ T, f s)) := by
    rw [← Finset.mul_prod_erase S f hq, ← Finset.mul_prod_erase (S.erase q) f hp',
      ← Finset.mul_prod_erase ((S.erase q).erase p) f hr']
  rw [split (fun s => 1 + s), split (fun s => s)] at hbal
  rw [hk] at hbal
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp_pos hr_pos)
  calc
    _ = u * (k * (p * r) * ((1 + p) * ((1 + r) * ∏ s ∈ T, (1 + s)))) := by ac_rfl
    _ = d * (q * (p * (r * ∏ s ∈ T, s))) := hbal
    _ = _ := by ac_rfl
