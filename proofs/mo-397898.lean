import OMAStatements.S_mo_397898

-- Problem: Projective planes over algebraically closed fields
-- Upstream: formal-conjectures statements/mo-397898.lean:0 (declaration OMA.S_mo_397898.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_397898

private lemma triple_mul_iff {K : Type*} [Field K] (t x w : K) :
    triple (on (K := K)) (.aff 0 0) (.aff 1 t) (.aff x w) ↔ w = t * x := by
  constructor
  · rintro ⟨l, h0, h1, hx⟩
    cases l with
    | graph m b =>
      simp only [on, mul_zero, zero_add, mul_one] at h0 h1 hx
      subst h0
      rw [add_zero] at h1 hx
      rw [hx, h1]
    | vert c =>
      simp only [on] at h0 h1
      exact False.elim (zero_ne_one (h0.trans h1.symm))
    | infinity =>
      exact False.elim h0
  · intro hw
    refine ⟨.graph t 0, ?_, ?_, ?_⟩ <;> simp [on, hw]

private lemma triple_add_iff {K : Type*} [Field K] (b w v : K) :
    triple (on (K := K)) (.dir 1) (.aff 0 b) (.aff w v) ↔ v = w + b := by
  constructor
  · rintro ⟨l, hd, hb, hv⟩
    cases l with
    | graph m c =>
      simp only [on, mul_zero, zero_add] at hd hb hv
      rw [hv, ← hd, one_mul, hb]
    | vert _ => exact False.elim hd
    | infinity => exact False.elim hb
  · intro hv
    refine ⟨.graph 1 b, ?_, ?_, ?_⟩ <;> simp [on, hv]

private noncomputable def polyOfList {K : Type*} [Field K] : List K → Polynomial K
  | [] => 1
  | b :: bs => Polynomial.C b + Polynomial.X * polyOfList bs

private lemma steps_iff_eval {K : Type*} [Field K] (x : K) (L : List K) (v : K) :
    steps (on (K := K)) Pt.aff (.dir 1) 0 1 x L v ↔ v = (polyOfList L).eval x := by
  induction L generalizing v with
  | nil =>
    simp [steps, polyOfList]
  | cons b bs ih =>
    simp only [steps, polyOfList, ih, triple_mul_iff, triple_add_iff,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    constructor
    · rintro ⟨t, w, rfl, rfl, rfl⟩
      ring
    · intro hv
      refine ⟨(polyOfList bs).eval x, (polyOfList bs).eval x * x, rfl, rfl, ?_⟩
      rw [hv]
      ring

private lemma polyOfList_monic_and_deg {K : Type*} [Field K] (L : List K) :
    (polyOfList L).Monic ∧ (polyOfList L).natDegree = L.length := by
  induction L with
  | nil =>
    exact ⟨Polynomial.monic_one, by simp [polyOfList]⟩
  | cons b bs ih =>
    obtain ⟨hm, hd⟩ := ih
    have hX : (Polynomial.X * polyOfList bs).Monic := Polynomial.monic_X.mul hm
    have hXdeg : (Polynomial.X * polyOfList bs).natDegree = bs.length + 1 := by
      rw [Polynomial.natDegree_X_mul hm.ne_zero, hd]
    have hlt : (Polynomial.C b).degree < (Polynomial.X * polyOfList bs).degree := by
      rw [Polynomial.degree_eq_natDegree hX.ne_zero, hXdeg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos bs.length)
    have hmonic : (Polynomial.C b + Polynomial.X * polyOfList bs).Monic := by
      rw [add_comm]
      exact hX.add_of_left hlt
    have hdeg : (Polynomial.C b + Polynomial.X * polyOfList bs).natDegree = bs.length + 1 := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hXdeg]
    exact ⟨hmonic, hdeg⟩

private lemma exists_list_of_monic {K : Type*} [Field K] (n : ℕ) :
    ∀ p : Polynomial K, p.Monic → p.natDegree = n →
      ∃ L : List K, L.length = n ∧ p = polyOfList L := by
  induction n with
  | zero =>
    intro p hm hd
    refine ⟨[], rfl, ?_⟩
    rw [polyOfList]
    exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  | succ m ih =>
    intro p hm hd
    let q : Polynomial K := p.divX
    have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.X * q := by
      ext k
      cases k with
      | zero => simp [q]
      | succ k => simp [q, Polynomial.coeff_divX]
    have hq_deg : q.natDegree = m := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        simp only [q, Polynomial.coeff_divX]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · apply Polynomial.le_natDegree_of_ne_zero
        simp only [q, Polynomial.coeff_divX]
        rw [← hd]
        change p.leadingCoeff ≠ 0
        rw [hm.leadingCoeff]
        exact one_ne_zero
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
      simp only [q, Polynomial.coeff_divX, ← hd]
      exact hm.leadingCoeff
    obtain ⟨bs, hlen, hq_eq⟩ := ih q hq_monic hq_deg
    refine ⟨p.coeff 0 :: bs, by simp [hlen], ?_⟩
    rw [polyOfList, ← hq_eq]
    exact hp_eq

theorem OMA.solution : type_of% @OMA.S_mo_397898.main := by
  intro K _
  constructor
  · intro hAC b bs
    have ⟨hm, hd⟩ := polyOfList_monic_and_deg (b :: bs)
    have hdeg_ne : (polyOfList (b :: bs)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd, List.length_cons]
      intro h
      exact Nat.succ_ne_zero bs.length (WithBot.coe_injective h)
    obtain ⟨x, hx⟩ := @IsAlgClosed.exists_root K _ hAC (polyOfList (b :: bs)) hdeg_ne
    exact ⟨x, (steps_iff_eval x (b :: bs) 0).mpr hx.symm⟩
  · intro htest
    apply IsAlgClosed.of_exists_root
    intro p hm hirr
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm hd0
      rw [hp1] at hirr
      exact not_irreducible_one hirr
    obtain ⟨L, hlen, hp_eq⟩ := exists_list_of_monic p.natDegree p hm rfl
    cases L with
    | nil =>
      simp at hlen
      omega
    | cons b bs =>
      obtain ⟨x, hx⟩ := htest b bs
      refine ⟨x, ?_⟩
      rw [hp_eq]
      exact ((steps_iff_eval x (b :: bs) 0).mp hx).symm
