import OMAStatements.S_oeis_a182398

/-!
# Disproof of OEIS A182398 conjecture

We disprove `OMA.S_oeis_a182398.main` at `n = 5`.
Since `s 5 = 3263442 = 13 * 251034`, we have `2 * (s 5 / 2) = 3263442` and `13 ∣ 3263442`.
Reducing `∑ k ∈ Finset.Icc 1 3263442, k ^ 3263442` modulo 13 splits the sum into 251034 complete
residue blocks of length 13. In `ZMod 13`, `r ^ (12 * e + 6) = r ^ 6` for every `r`, and the sum
of `r ^ 6` over a complete residue system mod 13 is `0`.
Hence `13 ∣ a (s 5 / 2)`, contradicting `a (s 5 / 2) = 1`.
-/

open OMA.S_oeis_a182398

private lemma zmod13_pow_12_mul_add_6 (e : ℕ) (x : ZMod 13) :
    x ^ (12 * e + 6) = x ^ 6 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), zero_pow (by omega)]
  · rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

private lemma zmod13_sum_pow_6 :
    ∑ r ∈ Finset.Icc (1 : ℕ) 13, (r : ZMod 13) ^ 6 = 0 := by
  have h : Finset.Icc (1 : ℕ) 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
  rw [h]
  norm_num
  decide

private lemma sum_pow_zmod13 (m e : ℕ) :
    ((∑ k ∈ Finset.Icc 1 (13 * m), k ^ (12 * e + 6) : ℕ) : ZMod 13) = 0 := by
  rw [Nat.cast_sum]
  have hbij : ∑ k ∈ Finset.Icc (1 : ℕ) (13 * m), ((k ^ (12 * e + 6) : ℕ) : ZMod 13) =
      ∑ p ∈ Finset.range m ×ˢ Finset.Icc (1 : ℕ) 13,
        (((13 * p.1 + p.2) ^ (12 * e + 6) : ℕ) : ZMod 13) := by
    symm
    refine Finset.sum_nbij' (fun p => 13 * p.1 + p.2) (fun k => ((k - 1) / 13, (k - 1) % 13 + 1))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨q, r⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro k hk
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro ⟨q, r⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      ext <;> dsimp <;> omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq : ∀ r ∈ Finset.Icc (1 : ℕ) 13,
      (((13 * q + r) ^ (12 * e + 6) : ℕ) : ZMod 13) = (r : ZMod 13) ^ 6 := by
    intro r _
    rw [Nat.cast_pow]
    have hcast : ((13 * q + r : ℕ) : ZMod 13) = (r : ZMod 13) := by
      have h13 : (13 : ZMod 13) = 0 := rfl
      push_cast
      simp [h13]
    rw [hcast, zmod13_pow_12_mul_add_6]
  rw [Finset.sum_congr rfl hq, zmod13_sum_pow_6]

private lemma s_five_div_two : s 5 / 2 = 1631721 := by
  have hs0 : s 0 = 1 := rfl
  have hs1 : s 1 = 2 := by rw [s, hs0]; norm_num
  have hs2 : s 2 = 6 := by rw [s, hs1]; norm_num
  have hs3 : s 3 = 42 := by rw [s, hs2]; norm_num
  have hs4 : s 4 = 1806 := by rw [s, hs3]; norm_num
  have hs5 : s 5 = 3263442 := by rw [s, hs4]; norm_num
  rw [hs5]

private lemma a_eq_one_contradiction (m e n : ℕ) (h1 : 2 * n = 13 * m) (h2 : 2 * n = 12 * e + 6)
    (ha : a n = 1) : False := by
  unfold a at ha
  have hsum : ((∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n) : ℕ) : ZMod 13) = 0 := by
    have h0 := sum_pow_zmod13 m e
    rw [← h1, ← h2] at h0
    exact h0
  have hdvd : 13 ∣ ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n) :=
    (ZMod.natCast_eq_zero_iff _ 13).mp hsum
  have hmod : (∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % 13 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  have h13dvd : 13 ∣ 2 * n := ⟨m, h1⟩
  have hmod1 : (∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % 13 = 1 := by
    have hmod_eq := congr_arg (· % 13) ha
    rw [Nat.mod_mod_of_dvd _ h13dvd] at hmod_eq
    exact hmod_eq
  rw [hmod] at hmod1
  exact Nat.zero_ne_one hmod1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182398.main) := by
  intro h
  have h5 : a (s 5 / 2) = 1 := h 5 (by omega)
  rw [s_five_div_two] at h5
  exact a_eq_one_contradiction 251034 271953 1631721 (by norm_num) (by norm_num) h5
