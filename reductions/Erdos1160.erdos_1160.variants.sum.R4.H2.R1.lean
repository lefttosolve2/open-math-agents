import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R4

open Filter Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H2_R1

/-- Absolute upper bound in the unique dyadic shell containing each odd-cofactor
sequence. The quadratic coefficient allows one unit of slack from 9 at scale 27. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → ∀ᶠ j : ℕ in atTop,
    let a := j + Nat.log 2 u
    g (2^j * u)^27 * 2^(8*a^2) ≤ 2^(2*a^3)

/-- The Higman estimate in the form of R3.H2.R2.H3. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2^(2*m^3) ≤ g (2^m)^27 * 2^(13*m^2)

lemma budget (a m : ℕ) (ha : 60 ≤ a) (hm : a < m) :
    2*a^3 + (27*m + 13*m^2) ≤ 2*m^3 + 8*a^2 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ m by omega)
  rw [ht]
  have h : 47*a + 38 ≤ a^2 := by nlinarith
  have h1 : 14*t ≤ 6*a*t := by nlinarith
  have h2 : 7*t^2 ≤ 6*a*t^2 := by nlinarith
  nlinarith [Nat.zero_le (a^2*t), Nat.zero_le (t^3)]

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R4.H2 := by
  intro upper lower r q _ hq hqr
  obtain ⟨s,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro he; simp [he] at hq)
  have hs : s + Nat.log 2 u < r := by
    apply Nat.lt_of_not_ge
    intro hr
    apply Nat.not_le_of_gt hqr
    calc
      2^r ≤ 2^(s + Nat.log 2 u) := Nat.pow_le_pow_right (by decide) hr
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (upper u hu)
  obtain ⟨M,hM⟩ := eventually_atTop.mp lower
  refine eventually_atTop.mpr ⟨J+M+60, fun k hk => ?_⟩
  let a := k+s+Nat.log 2 u
  let m := k+r
  have he := budget a m (by unfold a; omega) (by unfold a m; omega)
  rw [← mul_assoc, ← pow_add]
  let N := g (2^(k+s)*u)
  have hN : N^27 * 2^(8*a^2) ≤ 2^(2*a^3) := hJ (k+s) (by omega)
  change 2^m * N ≤ g (2^m)
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right (c := 2^(8*a^2+13*m^2)) _ (Nat.two_pow_pos _)
  calc
    (2^m*N)^27 * 2^(8*a^2+13*m^2) =
        N^27 * 2^(8*a^2) * 2^(27*m+13*m^2) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm m 27]
      simp only [pow_add]
      ring
    _ ≤ 2^(2*a^3) * 2^(27*m+13*m^2) := Nat.mul_le_mul_right _ hN
    _ ≤ 2^(2*m^3) * 2^(8*a^2) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) he
    _ ≤ g (2^m)^27 * 2^(13*m^2) * 2^(8*a^2) :=
      Nat.mul_le_mul_right _ (hM m (by unfold m; omega))
    _ = _ := by rw [pow_add]; ring

end OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H2_R1
