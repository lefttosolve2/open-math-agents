import OMAStatements.S_mo_251956
import Mathlib.Tactic

-- Problem: fixed-point-free finite abelian matrix groups (MathOverflow 251956)
-- Credit: @yhay81
-- For T = {a ∈ G | a^N = 1}: ∑_{a ∈ T} ∑_{i < N} a^i = N·I, since ∑_{i<N} a^i = 0 for a ≠ 1
-- ((a - I) is invertible). For each i, ∑_{a ∈ T} a^i is 0 (multiply by b^i ≠ 1) or |T|·I,
-- and it is |T|·I for i = 0. So |T| ≤ N, and isCyclic_of_card_pow_eq_one_le applies.

open OMA.S_mo_251956

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  classical
  have : Fintype G := Fintype.ofFinite G
  let Mt : G →* Matrix (Fin n) (Fin n) ℂ := (Units.coeHom _).comp G.subtype
  have hunit : ∀ a : G, a ≠ 1 → IsUnit (Mt a - 1) := by
    intro a ha
    exact hfree a a.2 (fun h => ha (Subtype.ext h))
  have hc : ∀ a b : G, Commute a b := fun a b => Subtype.ext (hcomm a a.2 b b.2)
  have hcM : ∀ a b : G, Commute (Mt a) (Mt b) := fun a b => (hc a b).map Mt
  apply isCyclic_of_card_pow_eq_one_le
  intro N hN
  set T : Finset G := Finset.univ.filter (fun a : G => a ^ N = 1) with hT
  have h1 : ∀ a ∈ T, a ≠ 1 → ∑ i ∈ Finset.range N, Mt a ^ i = 0 := by
    intro a haT ha
    have haN : a ^ N = 1 := (Finset.mem_filter.1 haT).2
    have e : (∑ i ∈ Finset.range N, Mt a ^ i) * (Mt a - 1) = 0 := by
      rw [geom_sum_mul, ← map_pow, haN, map_one, sub_self]
    exact (hunit a ha).mul_left_eq_zero.1 e
  have h1T : (1 : G) ∈ T := by simp [hT]
  have h2 : ∑ a ∈ T, ∑ i ∈ Finset.range N, Mt a ^ i = (N : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Finset.sum_eq_single_of_mem 1 h1T (fun a haT ha => h1 a haT ha)]
    simp
  have h3 : ∀ i, ∃ c : ℕ, ∑ a ∈ T, Mt a ^ i = (c : Matrix (Fin n) (Fin n) ℂ) ∧
      (i = 0 → c = T.card) := by
    intro i
    by_cases hall : ∀ a ∈ T, a ^ i = 1
    · refine ⟨T.card, ?_, fun _ => rfl⟩
      rw [Finset.sum_congr rfl (fun a ha => by rw [← map_pow, hall a ha, map_one])]
      simp
    · push Not at hall
      obtain ⟨b, hbT, hbi⟩ := hall
      refine ⟨0, ?_, fun hi => absurd (by rw [hi, pow_zero]) hbi⟩
      have hbN : b ^ N = 1 := (Finset.mem_filter.1 hbT).2
      have hre : ∑ a ∈ T, Mt a ^ i = ∑ a ∈ T, Mt (b * a) ^ i := by
        symm
        refine Finset.sum_nbij' (fun a => b * a) (fun a => b⁻¹ * a) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [(hc b a).mul_pow, hbN, ha, one_mul]
        · intro a ha
          simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [(hc b⁻¹ a).mul_pow, inv_pow, hbN, ha, inv_one, one_mul]
        · intro a _; simp
        · intro a _; simp
        · intro a _; rfl
      have hmul : ∑ a ∈ T, Mt (b * a) ^ i = Mt b ^ i * ∑ a ∈ T, Mt a ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, (hcM b a).mul_pow]
      have e : (Mt (b ^ i) - 1) * ∑ a ∈ T, Mt a ^ i = 0 := by
        rw [sub_mul, one_mul, map_pow, ← hmul, ← hre, sub_self]
      have hu := hunit (b ^ i) hbi
      rw [hu.mul_right_eq_zero] at e
      simpa using e
  choose c hc1 hc2 using h3
  have h4 : ((∑ i ∈ Finset.range N, c i : ℕ) : Matrix (Fin n) (Fin n) ℂ) =
      (N : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← h2, Finset.sum_comm, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hc1 i).symm
  have h5 : ∑ i ∈ Finset.range N, c i = N := by
    have := congrFun (congrFun h4 ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Matrix.natCast_apply, Matrix.diagonal_apply_eq] at this
    exact_mod_cast this
  have h6 : c 0 ≤ ∑ i ∈ Finset.range N, c i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hN)
  rw [hc2 0 rfl, h5] at h6
  exact h6
