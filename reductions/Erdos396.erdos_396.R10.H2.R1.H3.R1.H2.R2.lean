import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1

/-! A block criterion using divisibility at each central binomial coefficient. -/

namespace OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2

-- Seek long blocks with divisibility tested separately at each integer.
def H1 : Prop :=
  ∀ w B : ℕ, ∃ b ≥ B, ∀ m ∈ Finset.Icc b (b + w), m ∣ m.centralBinom

-- Kummer carries at a multiple of p persist under a shift smaller than p.
def H2 : Prop :=
  ∀ m i p : ℕ, p.Prime → p ∣ m → i < p →
    m.centralBinom.factorization p ≤
      ((Finset.Icc 2 (2 * (m + i))).filter
        (fun j => p ^ j ≤ 2 * ((m + i) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1.H2 := by
  intro blocks carries k t
  let d := (2 * k + 2).factorial ^ t
  have hd : 0 < d := pow_pos (Nat.factorial_pos _) _
  obtain ⟨b, hb, block⟩ := blocks (k + d) ((2 * k + 2) ^ 2)
  let r := (b + k) % d
  have hr : r < d := Nat.mod_lt _ hd
  let n := b + k + (d - 1 - r)
  have hn : n + 1 = d * ((b + k) / d + 1) := by
    have h := Nat.mod_add_div (b + k) d
    change r + d * ((b + k) / d) = b + k at h
    dsimp only [n]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨n, by dsimp only [n]; omega, ⟨_, hn⟩, ?_⟩
  intro i hi p hp hlarge hdiv
  have hm : n - i ∈ Finset.Icc b (b + (k + d)) := by
    apply Finset.mem_Icc.mpr
    dsimp only [n]
    omega
  have hm0 : n - i ≠ 0 := by
    have hlow := (Finset.mem_Icc.mp hm).1
    have hb0 : 0 < (2 * k + 2) ^ 2 := by positivity
    omega
  have hfac := (Nat.factorization_le_iff_dvd hm0 (Nat.centralBinom_pos _).ne').2 (block _ hm) p
  have hcarry := carries (n - i) i p hp hdiv (by omega)
  have he : n - i + i = n := by dsimp only [n]; omega
  rw [he] at hcarry
  exact hfac.trans hcarry

end OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2
