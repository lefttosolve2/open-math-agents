import OMAStatements.S_mo_263226

open OMA.S_mo_263226
open Polynomial

lemma V_succ_succ (n : ℕ) : V (n + 2) = X * V (n + 1) - V n := rfl

lemma V_monic_deg (n : ℕ) : (V n).Monic ∧ (V n).natDegree = n ∧
    (V (n + 1)).Monic ∧ (V (n + 1)).natDegree = n + 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (1 : ℤ[X]).Monic
      exact monic_one
    · show (1 : ℤ[X]).natDegree = 0
      exact natDegree_one
    · show (X : ℤ[X]).Monic
      exact monic_X
    · show (X : ℤ[X]).natDegree = 1
      exact natDegree_X
  | succ n ih =>
    obtain ⟨h0, h0d, h1, h1d⟩ := ih
    refine ⟨h1, h1d, ?_, ?_⟩
    · have hm : (X * V (n + 1)).Monic := monic_X.mul h1
      have hd : (X * V (n + 1)).natDegree = n + 2 := by
        rw [monic_X.natDegree_mul h1, natDegree_X, h1d]; ring
      rw [V_succ_succ]
      exact hm.sub_of_left (degree_lt_degree (by rw [hd, h0d]; omega))
    · have hm : (X * V (n + 1)).Monic := monic_X.mul h1
      have hd : (X * V (n + 1)).natDegree = n + 2 := by
        rw [monic_X.natDegree_mul h1, natDegree_X, h1d]; ring
      rw [V_succ_succ, natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, h0d]; omega), hd]

lemma V_monic (n : ℕ) : (V n).Monic := (V_monic_deg n).1

lemma V_natDegree (n : ℕ) : (V n).natDegree = n := (V_monic_deg n).2.1

lemma V_reflect (m : ℕ) : ∀ n : ℕ, (n ≤ m → ∃ Q : ℤ[X], V (m + n) + V (m - n) = Q * V m) ∧
    (n + 1 ≤ m → ∃ Q : ℤ[X], V (m + (n + 1)) + V (m - (n + 1)) = Q * V m) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨2, ?_⟩, fun h => ?_⟩
    · simp only [Nat.add_zero, Nat.sub_zero]; ring
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      refine ⟨X, ?_⟩
      have h1 : t + 1 + (0 + 1) = t + 2 := by omega
      have h2 : t + 1 - (0 + 1) = t := by omega
      rw [h1, h2, V_succ_succ]; ring
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih2, fun h => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = n + 2 + t := ⟨m - (n + 2), by omega⟩
    obtain ⟨Q1, hQ1⟩ := ih1 (by omega)
    obtain ⟨Q2, hQ2⟩ := ih2 (by omega)
    refine ⟨X * Q2 - Q1, ?_⟩
    have e1 : n + 2 + t + (n + 1 + 1) = (n + 2 + t + n) + 2 := by omega
    have e2 : n + 2 + t - (n + 1 + 1) = t := by omega
    have e3 : n + 2 + t + (n + 1) = (n + 2 + t + n) + 1 := by omega
    have e4 : n + 2 + t - (n + 1) = t + 1 := by omega
    have e5 : n + 2 + t - n = t + 2 := by omega
    rw [e3, e4] at hQ2
    rw [e5] at hQ1
    rw [e1, e2]
    have e6 : V t = X * V (t + 1) - V (t + 2) := by
      rw [V_succ_succ]; ring
    have : V (n + 2 + t + n + 2) + V t = X * (V (n + 2 + t + n + 1) + V (t + 1)) -
        (V (n + 2 + t + n) + V (t + 2)) := by
      rw [V_succ_succ (n + 2 + t + n), e6]; ring
    rw [this, hQ2, hQ1]; ring

lemma refl_mem (k N : ℕ) (h : N ≤ k + 1) :
    V (k + 1 + N) + V (k + 1 - N) ∈ Ideal.span {V (k + 1)} := by
  obtain ⟨Q, hQ⟩ := (V_reflect (k + 1) N).1 h
  rw [hQ, Ideal.mem_span_singleton]
  exact Dvd.intro_left _ rfl

noncomputable abbrev vq (k n : ℕ) : ℤ[X] ⧸ Ideal.span {V (k + 1)} :=
  Ideal.Quotient.mk (Ideal.span {V (k + 1)}) (V n)

lemma vq_zero_iff (k n : ℕ) : vq k n = 0 ↔ V n ∈ Ideal.span {V (k + 1)} :=
  Ideal.Quotient.eq_zero_iff_mem

lemma vq_sub_iff (k a b : ℕ) : vq k a = vq k b ↔ V a - V b ∈ Ideal.span {V (k + 1)} :=
  Ideal.Quotient.eq

lemma vq_add_iff (k a b : ℕ) : vq k a = - vq k b ↔ V a + V b ∈ Ideal.span {V (k + 1)} := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, Ideal.Quotient.eq_zero_iff_mem]

lemma vq_rec (k n : ℕ) :
    vq k (n + 2) = Ideal.Quotient.mk (Ideal.span {V (k + 1)}) X * vq k (n + 1) - vq k n := by
  show Ideal.Quotient.mk _ (V (n + 2)) = _
  rw [V_succ_succ, map_sub, map_mul]

lemma vq_refl (k N : ℕ) (h : N ≤ k + 1) : vq k (k + 1 + N) = - vq k (k + 1 - N) := by
  rw [vq_add_iff]
  exact refl_mem k N h

lemma vq_k1 (k : ℕ) : vq k (k + 1) = 0 := by
  rw [vq_zero_iff, Ideal.mem_span_singleton]

lemma vq_zero_val (k : ℕ) : vq k 0 = 1 := by
  show Ideal.Quotient.mk _ (1 : ℤ[X]) = 1
  exact map_one _

lemma vq_one_val (k : ℕ) : vq k 1 = Ideal.Quotient.mk (Ideal.span {V (k + 1)}) X := rfl

lemma vq_2k3 (k : ℕ) : vq k (2 * k + 3) = 0 := by
  have h1 := vq_refl k (k + 1) le_rfl
  have h2 := vq_refl k k (by omega)
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, Nat.sub_self, vq_zero_val] at h1
  rw [show k + 1 + k = 2 * k + 1 by omega, show k + 1 - k = 1 by omega, vq_one_val] at h2
  rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, vq_rec, h2, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    h1]
  ring

lemma vq_2k4 (k : ℕ) : vq k (2 * k + 4) = vq k 0 := by
  have h1 := vq_refl k (k + 1) le_rfl
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, Nat.sub_self] at h1
  rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, vq_rec, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
    vq_2k3, h1, vq_zero_val]
  ring

lemma vq_2k5 (k : ℕ) : vq k (2 * k + 5) = vq k 1 := by
  rw [show 2 * k + 5 = (2 * k + 3) + 2 by omega, vq_rec, show 2 * k + 3 + 1 = 2 * k + 4 by omega,
    vq_2k4, vq_2k3, vq_zero_val, vq_one_val]
  ring

lemma vq_period (k : ℕ) : ∀ n : ℕ, vq k (n + 2 * (k + 2)) = vq k n ∧
    vq k (n + 1 + 2 * (k + 2)) = vq k (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_add, show 2 * (k + 2) = 2 * k + 4 by omega]; exact vq_2k4 k
    · rw [show 0 + 1 + 2 * (k + 2) = 2 * k + 5 by omega]; exact vq_2k5 k
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 + 2 * (k + 2) = (n + 2 * (k + 2)) + 2 by omega, vq_rec,
      show n + 2 * (k + 2) + 1 = n + 1 + 2 * (k + 2) by omega, ih.2, ih.1, ← vq_rec]

lemma vq_classify (k : ℕ) : ∀ n : ℕ, vq k n = 0 ∨ ∃ r : ℕ, r ≤ k ∧ (vq k n = vq k r ∨
    vq k n = - vq k r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hbig : 2 * (k + 2) ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * (k + 2) := ⟨n - 2 * (k + 2), by omega⟩
      rw [(vq_period k m).1]
      exact ih m (by omega)
    · by_cases h1 : n ≤ k
      · exact Or.inr ⟨n, h1, Or.inl rfl⟩
      · by_cases h2 : n = k + 1
        · subst h2; exact Or.inl (vq_k1 k)
        · by_cases h3 : n = 2 * k + 3
          · subst h3; exact Or.inl (vq_2k3 k)
          · right
            refine ⟨2 * k + 2 - n, by omega, Or.inr ?_⟩
            have := vq_refl k (n - (k + 1)) (by omega)
            rw [show k + 1 + (n - (k + 1)) = n by omega,
              show k + 1 - (n - (k + 1)) = 2 * k + 2 - n by omega] at this
            exact this

lemma V_ne_zero_of_le (k a : ℕ) (ha : a ≤ k) : V a ∉ Ideal.span {V (k + 1)} := by
  rw [Ideal.mem_span_singleton]
  intro hd
  have := natDegree_le_of_dvd hd (V_monic a).ne_zero
  rw [V_natDegree, V_natDegree] at this
  omega

lemma poly_not_mem (k : ℕ) (p : ℤ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ k) :
    p ∉ Ideal.span {V (k + 1)} := by
  rw [Ideal.mem_span_singleton]
  intro hdv
  have := natDegree_le_of_dvd hdv hp
  rw [V_natDegree] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_263226.main := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have := refl_mem k (n + 1) (by omega)
    rwa [show k + 1 + (n + 1) = n + k + 2 by omega, show k + 1 - (n + 1) = k - n by omega] at this
  · intro n
    rw [← vq_sub_iff]
    exact (vq_period k n).1
  · intro n
    rcases vq_classify k n with h | ⟨r, hr, h | h⟩
    · left; exact (vq_zero_iff k n).1 h
    · right; exact ⟨r, hr, Or.inl ((vq_sub_iff k n r).1 h)⟩
    · right; exact ⟨r, hr, Or.inr ((vq_add_iff k n r).1 h)⟩
  · intro a ha
    exact V_ne_zero_of_le k a ha
  · intro a b ha hb h
    by_contra hab
    have hne : V a - V b ≠ 0 := by
      intro h0
      have h1 : V a = V b := sub_eq_zero.1 h0
      apply hab
      have := congrArg natDegree h1
      rwa [V_natDegree, V_natDegree] at this
    refine poly_not_mem k _ hne ?_ h
    refine (natDegree_sub_le _ _).trans ?_
    rw [V_natDegree, V_natDegree]
    omega
  · intro a b ha hb h
    have hne : V a + V b ≠ 0 := by
      intro h0
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have h1 := congrArg (fun p => p.coeff b) h0
        simp only [coeff_add, coeff_zero] at h1
        rw [coeff_eq_zero_of_natDegree_lt (by rw [V_natDegree]; exact hlt)] at h1
        have h2 : (V b).coeff b = 1 := by
          have := (V_monic b).coeff_natDegree
          rwa [V_natDegree] at this
        omega
      · subst heq
        have h1 := congrArg (fun p => p.coeff a) h0
        simp only [coeff_add, coeff_zero] at h1
        have h2 : (V a).coeff a = 1 := by
          have := (V_monic a).coeff_natDegree
          rwa [V_natDegree] at this
        omega
      · have h1 := congrArg (fun p => p.coeff a) h0
        simp only [coeff_add, coeff_zero] at h1
        rw [coeff_eq_zero_of_natDegree_lt (p := V b) (by rw [V_natDegree]; exact hgt)] at h1
        have h2 : (V a).coeff a = 1 := by
          have := (V_monic a).coeff_natDegree
          rwa [V_natDegree] at this
        omega
    refine poly_not_mem k _ hne ?_ h
    refine (natDegree_add_le _ _).trans ?_
    rw [V_natDegree, V_natDegree]
    omega
