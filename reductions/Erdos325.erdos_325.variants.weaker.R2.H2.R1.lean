import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R2_H2_R1

open Finset

/-- Finite Cauchy-Schwarz applied to fiber sizes. -/
def H1 : Prop :=
  ∀ (s : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℕ),
    s.card ^ 2 ≤ (s.image f).card *
      ∑ b ∈ s.image f, (s.filter fun a => f a = b).card ^ 2

/-- Paucity of solutions to the equal sums equation in a box of side n.
The diagonal alone contributes n³ ordered pairs. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ j : ℕ, 0 < j → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    let s := range n ×ˢ range n ×ˢ range n
    let f := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    (∑ b ∈ s.image f, (s.filter fun a => f a = b).card ^ 2) ^ j ≤ (n ^ 3) ^ j * n

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R2.H2 := by
  intro cs bound k hk j hj
  obtain ⟨M, hM⟩ := bound k hk j hj
  refine ⟨6 ^ 3, 3 * (M + 1) ^ k, ?_⟩
  intro x hx
  have kp : 0 < k := by omega
  have ex : ∃ m : ℕ, x < 3 * (m + 1) ^ k := by
    refine ⟨x, ?_⟩
    have := Nat.le_self_pow kp.ne' (x + 1)
    omega
  let n := Nat.find ex
  have hi : x < 3 * (n + 1) ^ k := Nat.find_spec ex
  have hn : M + 1 ≤ n := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show n + 1 ≤ M + 1 by omega) k
    omega
  have np : 0 < n := by omega
  have lo : 3 * n ^ k ≤ x := by
    have h := Nat.find_min ex (show n - 1 < Nat.find ex from Nat.sub_lt np Nat.one_pos)
    rw [Nat.sub_add_cancel np] at h
    exact le_of_not_gt h
  have upper : x ≤ (6 * n) ^ k := by
    calc
      x ≤ 3 * (n + 1) ^ k := hi.le
      _ ≤ 3 ^ k * (n + 1) ^ k := Nat.mul_le_mul_right _ (Nat.le_self_pow kp.ne' 3)
      _ ≤ (6 * n) ^ k := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
  let box := fun m : ℕ => range m ×ˢ range m ×ˢ range m
  let value := fun (r : ℕ) (t : ℕ × ℕ × ℕ) => t.1 ^ r + t.2.1 ^ r + t.2.2 ^ r
  let energy := fun (s : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℕ) =>
    ∑ b ∈ s.image f, (s.filter fun a => f a = b).card ^ 2
  have images : ((box n).image (value k)).card ≤ Erdos325.cardIsSumThreePowerBelow k x := by
    unfold Erdos325.cardIsSumThreePowerBelow
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Set.finite_Iic x |>.subset fun _ h => h.1)
    intro b hb
    obtain ⟨⟨a,d,c⟩, ht, rfl⟩ := mem_image.mp hb
    simp only [box, mem_product, mem_range] at ht
    refine ⟨?_, a, d, c, rfl⟩
    change a ^ k + d ^ k + c ^ k ≤ x
    have ha := Nat.pow_le_pow_left ht.1.le k
    have hd := Nat.pow_le_pow_left ht.2.1.le k
    have hc := Nat.pow_le_pow_left ht.2.2.le k
    omega
  let F := Erdos325.cardIsSumThreePowerBelow k x
  have mass : (box n).card = n ^ 3 := by
    simp [box, pow_succ, mul_assoc]
  have lower : (n ^ 3) ^ j ≤ F ^ j * n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n ^ 3) ^ j by positivity)
    calc
      (n ^ 3) ^ j * (n ^ 3) ^ j = ((box n).card ^ 2) ^ j := by
        rw [mass, sq, mul_pow]
      _ ≤ (F * energy (box n) (value k)) ^ j :=
        Nat.pow_le_pow_left ((cs _ (value k)).trans (Nat.mul_le_mul_right _ images)) _
      _ ≤ F ^ j * ((n ^ 3) ^ j * n) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (hM n (by omega))
      _ = (n ^ 3) ^ j * (F ^ j * n) := by ring
  calc
    x ^ (3 * j) ≤ ((6 * n) ^ k) ^ (3 * j) := Nat.pow_le_pow_left upper _
    _ = (6 ^ 3) ^ (j * k) * ((n ^ 3) ^ j) ^ k := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ (6 ^ 3) ^ (j * k) * (F ^ j * n) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
    _ = (6 ^ 3) ^ (j * k) * F ^ (j * k) * n ^ k := by
      rw [mul_pow, ← pow_mul F, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show n ≤ x by have := Nat.le_self_pow kp.ne' n; omega) _)

end OMA.R_Erdos325_erdos_325_variants_weaker_R2_H2_R1
