import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1

import Mathlib

theorem L1 : ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (b : ι →₀ ℕ),
    b.weight w = Finset.sum Finset.univ (fun i => b i * w i) := by
  intro ι _ w b
  classical
  have hb : b = Finset.sum Finset.univ (fun i => Finsupp.single i (b i)) := by
    apply Finsupp.ext
    intro j
    rw [Finsupp.finset_sum_apply]
    symm
    calc
      _ = Finsupp.single j (b j) j := by
        apply Finset.sum_eq_single j
        · intro i _ hi
          simp [Finsupp.single_apply, hi, Ne.symm hi]
        · simp
      _ = b j := by simp
  calc
    b.weight w =
        (Finsupp.weight w) (Finset.sum Finset.univ (fun i => Finsupp.single i (b i))) :=
      congrArg (Finsupp.weight w) hb
    _ = Finset.sum Finset.univ (fun i => b i * w i) := by
      simp only [map_sum, Finsupp.weight_single, nsmul_eq_mul] <;> simp

theorem L2 : ∀ (m r h : ℕ) (b : (Fin m ⊕ Fin r) →₀ ℕ),
    0 < h → b.weight (Sum.elim 1 (fun _ => h)) ≤ h →
    (∀ j : Fin r, b (Sum.inr j) = 0) ∨
      ∃ j : Fin r, b = Finsupp.single (Sum.inr j) 1 := by
  classical
  intro m r h b hh hb
  by_cases hall : ∀ j : Fin r, b (Sum.inr j) = 0
  · exact Or.inl hall
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    let w : (Fin m ⊕ Fin r) → ℕ :=
      Sum.elim (1 : Fin m → ℕ) (fun _ : Fin r => h)
    let f : (Fin m ⊕ Fin r) → ℕ := fun i => b i * w i
    rw [L1] at hb
    change Finset.sum Finset.univ f ≤ h at hb
    have hs :
        Finset.sum (Finset.univ.erase (Sum.inr j)) f + f (Sum.inr j) =
          Finset.sum Finset.univ f := by
      apply Finset.sum_erase_add
      exact Finset.mem_univ _
    rw [← hs] at hb
    change
      Finset.sum (Finset.univ.erase (Sum.inr j)) f + b (Sum.inr j) * h ≤ h at hb
    have he : b (Sum.inr j) = 1 := by
      by_contra hn
      have ht : 2 ≤ b (Sum.inr j) := by omega
      have hm : 2 * h ≤ b (Sum.inr j) * h := Nat.mul_le_mul_right h ht
      rw [two_mul] at hm
      omega
    rw [he, one_mul] at hb
    have hz : Finset.sum (Finset.univ.erase (Sum.inr j)) f = 0 := by omega
    right
    refine ⟨j, ?_⟩
    apply Finsupp.ext
    intro i
    by_cases hi : i = Sum.inr j
    · subst i
      simpa [Finsupp.single_apply] using he
    · have hm : i ∈ (Finset.univ : Finset (Fin m ⊕ Fin r)).erase (Sum.inr j) :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hf : f i ≤ Finset.sum (Finset.univ.erase (Sum.inr j)) f := by
        apply Finset.single_le_sum
        · intro k hk
          exact Nat.zero_le _
        · exact hm
      have hp : 0 < w i := by
        cases i with
        | inl k => exact Nat.zero_lt_one
        | inr k => exact hh
      have hfi : f i = 0 := by omega
      change b i * w i = 0 at hfi
      have hi0 : b i = 0 :=
        (mul_eq_zero.mp hfi).resolve_right (Nat.ne_of_gt hp)
      simpa [Finsupp.single_apply, hi, Ne.symm hi] using hi0

theorem L3 : ∀ (ι : Type) [Fintype ι] (v : ι → ℝ) (b : ι →₀ ℕ) (c : ℝ), MvPolynomial.aeval v (MvPolynomial.monomial b c) = c * Finset.prod Finset.univ (fun i => v i ^ b i) := by
  classical
  intro ι _ v b c
  have hprod : Finset.prod b.support (fun i => v i ^ b i) =
      Finset.prod Finset.univ (fun i => v i ^ b i) := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hz : b i = 0 :=
      not_not.mp (fun hn => hi (Finsupp.mem_support_iff.mpr hn))
    rw [hz, pow_zero]
  simpa only [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, Finsupp.prod] using
    congrArg (fun x : ℝ => c * x) hprod

theorem L4 : ∀ (m r h : ℕ) (b : (Fin m ⊕ Fin r) →₀ ℕ) (c : ℝ), b.weight (Sum.elim 1 (fun _ => h)) ≤ h → (∀ j : Fin r, b (Sum.inr j) = 0) → ∃ Q : MvPolynomial (Fin m) ℝ, Q ∈ MvPolynomial.restrictSupport ℝ {d | d.weight 1 ≤ h} ∧ ∀ (x : Fin m → ℝ) (y : Fin r → ℝ), MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial b c) = MvPolynomial.aeval x Q := by
  classical
  intro m r h b c hweight hb
  let d : Fin m →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i => b (Sum.inl i)) (by simp)
  have hd (i : Fin m) : d i = b (Sum.inl i) := by
    rfl
  have hw : d.weight 1 = b.weight (Sum.elim 1 (fun _ => h)) := by
    rw [L1 (Fin m) 1 d, L1 (Fin m ⊕ Fin r) (Sum.elim 1 (fun _ => h)) b,
      Fintype.sum_sum_type]
    simp [hd, hb]
  refine ⟨MvPolynomial.monomial d c, ?_, ?_⟩
  · change ∀ e ∈ (MvPolynomial.monomial d c).support, e.weight 1 ≤ h
    intro e he
    have hed : e = d := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp he)
        (by simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne])
    rw [hed, hw]
    exact hweight
  · intro x y
    rw [L3 (Fin m ⊕ Fin r) (Sum.elim x y) b c, L3 (Fin m) x d c,
      Fintype.prod_sum_type]
    simp [hd, hb]

theorem L5 : ∀ (m r : ℕ) (j : Fin r) (c : ℝ) (x : Fin m → ℝ) (y : Fin r → ℝ), MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial (Finsupp.single (Sum.inr j) 1) c) = Finset.sum Finset.univ (fun k : Fin r => (if k = j then c else 0) * y k) := by
  intro m r j c x y
  classical
  let a : Fin m ⊕ Fin r := Sum.inr j
  have hp :
      Finset.prod Finset.univ (fun i : Fin m ⊕ Fin r =>
        (Sum.elim x y) i ^ (Finsupp.single a (1 : ℕ)) i) = y j := by
    calc
      _ = (Sum.elim x y) a ^ (Finsupp.single a (1 : ℕ)) a := by
        apply Finset.prod_eq_single a
        · intro i _ hi
          simp [Finsupp.single_apply, hi, Ne.symm hi]
        · simp
      _ = y j := by simp [a, Finsupp.single_apply]
  change MvPolynomial.aeval (Sum.elim x y)
    (MvPolynomial.monomial (Finsupp.single a 1) c) = _
  rw [L3 (Fin m ⊕ Fin r) (Sum.elim x y) (Finsupp.single a 1) c, hp]
  symm
  calc
    _ = (if j = j then c else 0) * y j := by
      apply Finset.sum_eq_single j
      · intro k _ hk
        simp [hk]
      · simp
    _ = c * y j := by simp

theorem L6 : ∀ (m r h : ℕ) (ι : Type) (p : ι → MvPolynomial (Fin m ⊕ Fin r) ℝ) (s : Finset ι), (∀ i ∈ s, ∃ (Q : MvPolynomial (Fin m) ℝ) (a : Fin r → ℝ), Q ∈ MvPolynomial.restrictSupport ℝ {b | b.weight 1 ≤ h} ∧ ∀ (x : Fin m → ℝ) (y : Fin r → ℝ), MvPolynomial.aeval (Sum.elim x y) (p i) = MvPolynomial.aeval x Q + Finset.sum Finset.univ (fun j => a j * y j)) → ∃ (Q : MvPolynomial (Fin m) ℝ) (a : Fin r → ℝ), Q ∈ MvPolynomial.restrictSupport ℝ {b | b.weight 1 ≤ h} ∧ ∀ (x : Fin m → ℝ) (y : Fin r → ℝ), MvPolynomial.aeval (Sum.elim x y) (Finset.sum s p) = MvPolynomial.aeval x Q + Finset.sum Finset.univ (fun j => a j * y j) := by
  classical
  intro m r h ι p s
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨0, fun _ => 0, Submodule.zero_mem _, ?_⟩
      intro x y
      simp
  | insert i s hi ih =>
      intro H
      obtain ⟨Qi, ai, hQi, hei⟩ := H i (Finset.mem_insert_self i s)
      obtain ⟨Qs, aS, hQs, hes⟩ :=
        ih (fun j hj => H j (Finset.mem_insert_of_mem hj))
      refine ⟨Qi + Qs, fun j => ai j + aS j, Submodule.add_mem _ hQi hQs, ?_⟩
      intro x y
      simp only [Finset.sum_insert hi, map_add, hei x y, hes x y, add_mul,
        Finset.sum_add_distrib] <;> ring

theorem L7 : ∀ (m r h : ℕ), 0 < h → ∀ P : MvPolynomial (Fin m ⊕ Fin r) ℝ, P ∈ MvPolynomial.restrictSupport ℝ {b | b.weight (Sum.elim 1 (fun _ => h)) ≤ h} → ∃ (Q : MvPolynomial (Fin m) ℝ) (a : Fin r → ℝ), Q ∈ MvPolynomial.restrictSupport ℝ {b | b.weight 1 ≤ h} ∧ ∀ (x : Fin m → ℝ) (y : Fin r → ℝ), MvPolynomial.aeval (Sum.elim x y) P = MvPolynomial.aeval x Q + Finset.sum Finset.univ (fun j => a j * y j) := by
  classical
  intro m r h hh P hP
  have hsupport : (↑P.support : Set ((Fin m ⊕ Fin r) →₀ ℕ)) ⊆
      {b | b.weight (Sum.elim 1 (fun _ => h)) ≤ h} := by
    first
    | exact hP
    | exact MvPolynomial.mem_restrictSupport_iff.mp hP
    | exact MvPolynomial.mem_restrictSupport.mp hP
  let p : ((Fin m ⊕ Fin r) →₀ ℕ) → MvPolynomial (Fin m ⊕ Fin r) ℝ :=
    fun b => MvPolynomial.monomial b (MvPolynomial.coeff b P)
  have hs := L6 m r h _ p P.support (by
    intro b hb
    have hw : b.weight (Sum.elim 1 (fun _ => h)) ≤ h :=
      hsupport (show b ∈ (↑P.support : Set ((Fin m ⊕ Fin r) →₀ ℕ)) from hb)
    dsimp only [p]
    rcases L2 m r h b hh hw with hleft | ⟨j, hj⟩
    · obtain ⟨Q, hQ, heval⟩ := L4 m r h b (MvPolynomial.coeff b P) hw hleft
      refine ⟨Q, fun _ => 0, hQ, ?_⟩
      intro x y
      simpa only [zero_mul, Finset.sum_const_zero, add_zero] using heval x y
    · subst b
      let c : ℝ := MvPolynomial.coeff (Finsupp.single (Sum.inr j) 1) P
      refine ⟨0, fun k => if k = j then c else 0, Submodule.zero_mem _, ?_⟩
      intro x y
      simpa only [map_zero, zero_add] using L5 m r j c x y)
  have hsum : Finset.sum P.support p = P := by
    exact (MvPolynomial.as_sum P).symm
  rw [hsum] at hs
  exact hs

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1.H1 := by
  exact L7
