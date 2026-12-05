import OMAStatements.S_arxiv_2408_06530
import Mathlib

theorem OMA.aux_monomial {R : Type} [CommRing R] (h : ℕ) (g : Fin h → R) (N : ℕ) :
    (Ideal.span (Set.range g)) ^ N ≤
      Ideal.span {m : R | ∃ a : Fin h → ℕ, ∑ i, a i = N ∧ m = ∏ i, g i ^ a i} := by
  induction N with
  | zero =>
    have h1 : (1 : R) ∈
        Ideal.span {m : R | ∃ a : Fin h → ℕ, ∑ i, a i = 0 ∧ m = ∏ i, g i ^ a i} := by
      apply Ideal.subset_span
      exact ⟨fun _ => 0, by simp, by simp⟩
    rw [(Ideal.eq_top_iff_one _).mpr h1]
    exact le_top
  | succ N ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih le_rfl).trans ?_
    rw [Ideal.span_mul_span']
    apply Ideal.span_mono
    intro x hx
    rw [Set.mem_mul] at hx
    obtain ⟨m, ⟨a, ha, rfl⟩, y, ⟨j, rfl⟩, rfl⟩ := hx
    refine ⟨fun i => a i + if j = i then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ha]
      simp
    · simp only [pow_add]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_boole]
      simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < q := pow_pos hp.pos e
  have hgI : ∀ i, g i ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  refine ⟨?_, ?_⟩
  · refine (OMA.aux_monomial h g _).trans ?_
    rw [Ideal.span_le]
    rintro m ⟨a, ha, rfl⟩
    have hprod : ∏ i, g i ^ a i = (∏ i, g i ^ (a i / q)) ^ q * ∏ i, g i ^ (a i % q) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    have hsum : ∑ i, a i = (∑ i, a i / q) * q + ∑ i, a i % q := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Nat.div_add_mod' _ _).symm)
    have hc : ∑ i, a i % q ≤ h * (q - 1) := by
      calc ∑ i, a i % q ≤ ∑ _i : Fin h, (q - 1) :=
            Finset.sum_le_sum (fun i _ => by have := Nat.mod_lt (a i) hq; omega)
        _ = h * (q - 1) := by simp
    have hb : ℓ + 1 ≤ ∑ i, a i / q := by
      by_contra hcon
      have h2 : (∑ i, a i / q) * q ≤ ℓ * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hy : ∏ i, g i ^ (a i / q) ∈ I ^ (ℓ + 1) := by
      have h1 : ∏ i, g i ^ (a i / q) ∈ ∏ i : Fin h, I ^ (a i / q) :=
        Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hgI i) _)
      rw [Finset.prod_pow_eq_pow_sum] at h1
      exact Ideal.pow_le_pow_right hb h1
    show ∏ i, g i ^ a i ∈ OMA.S_arxiv_2408_06530.frobeniusPower (I ^ (ℓ + 1)) q
    rw [hprod]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, hy, rfl⟩)
  · unfold OMA.S_arxiv_2408_06530.frobeniusPower
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := Ideal.pow_mem_pow hx q
    rw [← pow_mul] at h1
    exact h1
