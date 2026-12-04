import OMAStatements.S_mo_470969

-- Problem: Nilpotent polynomial matrices over $F_q$ - polynomial count variety ? ( Nilpotent cone for Hitchin-Gaudin like integrable system)
-- Upstream: formal-conjectures statements/mo-470969.lean:0 (declaration OMA.S_mo_470969.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_470969

lemma count_three (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) : @count p ⟨hp⟩ = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3'⟩
    have hy : y = 0 := by
      by_contra hy
      apply hns
      have hyy : y * y ≠ 0 := mul_ne_zero hy hy
      have hsq : (x / y) * (x / y) = -1 := by
        rw [div_mul_div_comm, div_eq_iff hyy]
        linear_combination h1
      exact ⟨x / y, hsq.symm⟩
    subst hy
    have hx : x = 0 := by simpa using h1
    have hz : z = 0 := by simpa using h3'
    exact ⟨hx, rfl, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

lemma count_two : @count 2 ⟨Nat.prime_two⟩ = 2 := by decide

theorem main_proof : ∀ P : Polynomial ℚ, ∃ (p : ℕ) (hp : p.Prime),
    P.eval (p : ℚ) ≠ (@count p ⟨hp⟩ : ℚ) := by
  intro P
  by_contra hcon
  push Not at hcon
  have hP : P = Polynomial.C 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    obtain ⟨p, hpn, hpp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (⌈b⌉₊) (q := 4) (a := 3) (by norm_num) (by norm_num)
    have h3 : p % 4 = 3 := hmod
    have hmem : (p : ℚ) ∈ {x : ℚ | P.eval x = (Polynomial.C 1).eval x} := by
      simp only [Set.mem_setOf_eq, Polynomial.eval_C]
      rw [hcon p hpp, count_three p hpp h3]
      simp
    have hle := hb hmem
    have hlt : ((⌈b⌉₊ : ℕ) : ℚ) < p := by exact_mod_cast hpn
    have hc := Nat.le_ceil b
    linarith
  have h2 := hcon 2 Nat.prime_two
  rw [hP, Polynomial.eval_C, count_two] at h2
  norm_num at h2


end OMA.S_mo_470969

theorem OMA.solution : type_of% @OMA.S_mo_470969.main :=
  OMA.S_mo_470969.main_proof
