import OMAReductions.R_Erdos417_erdos_417_parts_i_R2

namespace E417

open Nat Filter
open scoped Topology

lemma key_inj (a b c d : ℕ) (h : 2 ^ (a+1) * 3 ^ b = 2 ^ (c+1) * 3 ^ d) : a = c ∧ b = d := by
  have fac : ∀ u v : ℕ, (2 ^ u * 3 ^ v).factorization 2 = u ∧ (2 ^ u * 3 ^ v).factorization 3 = v := by
    intro u v
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  simp only [(fac _ _).1] at h2
  simp only [(fac _ _).2] at h3
  omega

lemma tot (a b : ℕ) : (2 ^ (a+1) * 3 ^ (b+1)).totient = 2 ^ (a+1) * 3 ^ b := by
  have hc : Nat.Coprime (2 ^ (a+1)) (3 ^ (b+1)) :=
    Nat.Coprime.pow _ _ (by norm_num [Nat.coprime_iff_gcd_eq_one])
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 2 a]
  ring

lemma count (x : ℝ) (hx : 1 ≤ x) :
    (Nat.log 6 ⌊x⌋₊) ^ 2 ≤ (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := by
  set L := Nat.log 6 ⌊x⌋₊ with hL
  have hn : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    omega
  have h6 : 6 ^ L ≤ ⌊x⌋₊ := Nat.pow_log_le_self 6 hn
  have hfin : (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).Finite := by
    apply Set.Finite.image
    exact (Set.finite_Iic ⌊x⌋₊).subset fun m hm => Nat.le_floor hm.2
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ (p.1+1) * 3 ^ p.2
  have hsub : (((Finset.range L ×ˢ Finset.range L).image f : Finset ℕ) : Set ℕ)
      ⊆ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x} := by
    intro v hv
    rw [Finset.coe_image] at hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hv
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    refine ⟨2 ^ (a+1) * 3 ^ (b+1), ⟨?_, ?_⟩, tot a b⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    · have h1 : 2 ^ (a+1) * 3 ^ (b+1) ≤ ⌊x⌋₊ := by
        calc 2 ^ (a+1) * 3 ^ (b+1) ≤ 2 ^ L * 3 ^ L :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hab.1)
                (Nat.pow_le_pow_right (by norm_num) hab.2)
          _ = 6 ^ L := by rw [← mul_pow]; norm_num
          _ ≤ ⌊x⌋₊ := h6
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by linarith))
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_product,
    Finset.card_range] at h
  · rw [sq]; exact h
  · intro p q hpq
    obtain ⟨h1, h2⟩ := key_inj _ _ _ _ hpq
    exact Prod.ext h1 h2

lemma logb (n : ℕ) : Nat.log 2 n + 1 ≤ 3 * Nat.log 6 n + 3 := by
  have h1 : n < 6 ^ (Nat.log 6 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n < 2 ^ (3 * Nat.log 6 n + 3) := by
    refine lt_of_lt_of_le h1 ?_
    have : 2 ^ (3 * Nat.log 6 n + 3) = 8 ^ (Nat.log 6 n + 1) := by
      rw [show 3 * Nat.log 6 n + 3 = 3 * (Nat.log 6 n + 1) by ring, pow_mul]
      norm_num
    rw [this]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : Nat.log 2 n < 3 * Nat.log 6 n + 3 := Nat.log_lt_of_lt_pow' (by omega) h2
  omega

lemma Ltop : Tendsto (fun x : ℝ => Nat.log 6 ⌊x⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨((6 ^ k : ℕ) : ℝ), fun x hx => ?_⟩
  have h : 6 ^ k ≤ ⌊x⌋₊ := Nat.le_floor hx
  exact Nat.le_log_of_pow_le (by norm_num) h

end E417

open Nat Filter in
open scoped Topology in
theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_i_R2.H1 := by
  unfold OMA.R_Erdos417_erdos_417_parts_i_R2.H1
  intro D
  have h0 : Tendsto (fun x : ℝ => (6 : ℝ) / (Nat.log 6 ⌊x⌋₊ : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 6).comp E417.Ltop
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with x hx
  have hL : 1 ≤ Nat.log 6 ⌊x⌋₊ := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    exact Nat.le_floor (by simpa using hx)
  have hc := E417.count x (by linarith)
  have hb := E417.logb ⌊x⌋₊
  set L := Nat.log 6 ⌊x⌋₊
  have hcR : (L : ℝ) ^ 2 ≤ ((D x).ncard : ℝ) := by exact_mod_cast hc
  have hbR : (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 ≤ 3 * (L : ℝ) + 3 := by exact_mod_cast hb
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < (D x).ncard := lt_of_lt_of_le (by positivity) hcR
  rw [div_le_div_iff₀ hpos (by linarith)]
  nlinarith
