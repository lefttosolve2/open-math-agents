import OMAStatements.S_mo_299860
import Mathlib
open Polynomial
open scoped Classical

theorem step_lemma0 {A : Type*} [CommRing A] [Nontrivial A] {k : Type*} [Field k] [Algebra k A]
    (R : Subalgebra k A) (S : Set A) (c : A) (p : (Algebra.adjoin R S)[X]) (hp : p.Monic)
    (hm : 0 < p.natDegree) (hc : aeval c p = 0) (T : Finset A)
    (hT : ∀ x ∈ Algebra.adjoin R S, x ∈ Submodule.span R (T : Set A)) :
    ∀ y ∈ Algebra.adjoin R (S ∪ {c}), y ∈ Submodule.span R
      (((T ×ˢ Finset.range p.natDegree).image (fun z : A × ℕ => z.1 * c ^ z.2) : Finset A) : Set A) := by
  intro y hy
  rw [Algebra.adjoin_union_eq_adjoin_adjoin] at hy
  have hy' : y ∈ Algebra.adjoin (Algebra.adjoin R S) {c} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, rfl⟩ := hy'
  have hp1 : p ≠ 1 := by
    intro h; rw [h] at hm; simp at hm
  have hq : aeval c q = aeval c (q %ₘ p) := by
    conv_lhs => rw [← modByMonic_add_div q p]
    simp [hc]
  change aeval c q ∈ _
  rw [hq]
  have hlt : (q %ₘ p).natDegree < p.natDegree := natDegree_modByMonic_lt q hp hp1
  rw [aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.mp hi
  have key : ∀ b ∈ Submodule.span R (T : Set A), b * c ^ i ∈ Submodule.span R
      (((T ×ˢ Finset.range p.natDegree).image (fun z : A × ℕ => z.1 * c ^ z.2) : Finset A) : Set A) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨(x, i), ⟨hx, hi'⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  have hb := hT _ (SetLike.coe_mem ((q %ₘ p).coeff i))
  have := key _ hb
  simpa [Algebra.smul_def] using this

theorem step_lemma {A : Type*} [CommRing A] [Nontrivial A] {k : Type*} [Field k] [Algebra k A]
    (R : Subalgebra k A) (S : Set A) (c : A) (p0 : A[X]) (hp : p0.Monic)
    (hm : 0 < p0.natDegree) (hc : aeval c p0 = 0)
    (hco : ∀ i, p0.coeff i ∈ Algebra.adjoin R S) (T : Finset A)
    (hT : ∀ x ∈ Algebra.adjoin R S, x ∈ Submodule.span R (T : Set A)) :
    ∀ y ∈ Algebra.adjoin R (S ∪ {c}), y ∈ Submodule.span R
      (((T ×ˢ Finset.range p0.natDegree).image (fun z : A × ℕ => z.1 * c ^ z.2) : Finset A) : Set A) := by
  have hl : p0 ∈ Polynomial.lifts (algebraMap (Algebra.adjoin R S) A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hco n⟩, rfl⟩
  obtain ⟨p, hpm, hnd, hpmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  have hc' : aeval c p = 0 := by
    rw [← aeval_map_algebraMap A c p, hpm]; exact hc
  have := step_lemma0 R S c p hpmonic (by rw [hnd]; exact hm) hc' T hT
  rw [hnd] at this
  exact this

theorem chain_lemma {A : Type*} [CommRing A] [Nontrivial A] {k : Type*} [Field k] [Algebra k A]
    (R : Subalgebra k A) (e : ℕ → A × ℕ) (N : ℕ)
    (h : ∀ t < N, ∃ p : A[X], p.Monic ∧ 0 < p.natDegree ∧ p.natDegree = (e t).2 ∧
      aeval (e t).1 p = 0 ∧
      ∀ i, p.coeff i ∈ Algebra.adjoin R {a | ∃ s < t, (e s).1 = a}) :
    ∃ T : Finset A, T.card ≤ ∏ t ∈ Finset.range N, (e t).2 ∧
      ∀ x ∈ Algebra.adjoin R {a | ∃ s < N, (e s).1 = a}, x ∈ Submodule.span R (T : Set A) := by
  induction N with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    intro x hx
    have : {a | ∃ s < 0, (e s).1 = a} = (∅ : Set A) := by ext a; simp
    rw [this, Algebra.adjoin_empty, Algebra.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    have : algebraMap R A r = r • (1 : A) := by simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | succ N ih =>
    obtain ⟨T, hTc, hT⟩ := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    obtain ⟨p, hpm, hpd, hpe, hpa, hpc⟩ := h N (Nat.lt_succ_self N)
    have hset : {a | ∃ s < N + 1, (e s).1 = a} = {a | ∃ s < N, (e s).1 = a} ∪ {(e N).1} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h1 | h1
        · exact Or.inl ⟨s, h1, rfl⟩
        · exact Or.inr (by rw [h1])
      · rintro (⟨s, hs, rfl⟩ | rfl)
        · exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
        · exact ⟨N, Nat.lt_succ_self N, rfl⟩
    refine ⟨(T ×ˢ Finset.range p.natDegree).image (fun z : A × ℕ => z.1 * (e N).1 ^ z.2), ?_, ?_⟩
    · calc _ ≤ (T ×ˢ Finset.range p.natDegree).card := Finset.card_image_le
        _ = T.card * (e N).2 := by simp [hpe]
        _ ≤ (∏ t ∈ Finset.range N, (e t).2) * (e N).2 := Nat.mul_le_mul_right _ hTc
        _ = _ := (Finset.prod_range_succ _ _).symm
    · rw [hset]
      exact step_lemma R _ _ p hpm hpd hpa hpc T hT


theorem coef_lemma {A : Type*} [CommRing A] {k : Type*} [CommRing k] [Algebra k A]
    (B : Subalgebra k A) (P q : A[X]) (hP : P.Monic) (hPc : ∀ i, P.coeff i ∈ B)
    (hF : ∀ i, (P * q).coeff i ∈ B) : ∀ i, q.coeff i ∈ B := by
  have hl : ∀ r : A[X], (∀ i, r.coeff i ∈ B) → r ∈ Polynomial.lifts (algebraMap B A) := by
    intro r hr; rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hr n⟩, rfl⟩
  obtain ⟨P0, hP0, -, hP0m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (hl P hPc) hP
  obtain ⟨F0, hF0⟩ := hl (P * q) hF
  have hF0' : F0.map (algebraMap B A) = P * q := hF0
  have : q = (F0 /ₘ P0).map (algebraMap B A) := by
    rw [Polynomial.map_divByMonic _ hP0m, hF0', hP0, mul_divByMonic_cancel_left _ hP]
  intro i
  rw [this, coeff_map]; exact SetLike.coe_mem _

theorem prod_coef {A : Type*} [CommRing A] {k : Type*} [CommRing k] [Algebra k A]
    (B : Subalgebra k A) {ι : Type*} (s : Finset ι) (a : ι → A) (ha : ∀ i ∈ s, a i ∈ B) :
    ∀ i, (∏ x ∈ s, (X - C (a x))).coeff i ∈ B := by
  have : ∏ x ∈ s, (X - C (a x)) ∈ Polynomial.liftsRing (algebraMap B A) := by
    apply Subring.prod_mem
    intro x hx
    apply sub_mem
    · exact ⟨X, by simp⟩
    · exact ⟨C ⟨a x, ha x hx⟩, by simp⟩
  rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at this
  intro i
  obtain ⟨b, hb⟩ := this i
  rw [← hb]; exact b.2

theorem card_filter_ge (d lo : ℕ) : (Finset.univ.filter (fun s : Fin d => lo ≤ s.1)).card = d - lo := by
  have : (Finset.univ.filter (fun s : Fin d => lo ≤ s.1)).map Fin.valEmbedding = Finset.Ico lo d := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  have := congrArg Finset.card this
  simpa using this


open OMA.S_mo_299860 in
theorem inv_coeff (k : Type) [Field k] (n d : ℕ) (j : Fin n) (i : ℕ) :
    (∏ s : Fin d, (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))).coeff i
      ∈ Invariants k n d := by
  intro σ
  have h1 : (∏ s : Fin d, (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))).map
      (permAction (n := n) (d := d) (k := k) σ : MvPolynomial (Fin d × Fin n) k →ₐ[k] _).toRingHom
      = ∏ s : Fin d, (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) := by
    rw [Polynomial.map_prod]
    have : ∀ s : Fin d, Polynomial.map
        (permAction (n := n) (d := d) (k := k) σ : MvPolynomial (Fin d × Fin n) k →ₐ[k] _).toRingHom
        (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))
        = X - C (MvPolynomial.X (σ s, j) : MvPolynomial (Fin d × Fin n) k) := by
      intro s
      simp [permAction]
    simp_rw [this]
    exact Equiv.prod_comp σ (fun s => (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)))
  have h2 := congrArg (fun p => Polynomial.coeff p i) h1
  simp only [Polynomial.coeff_map] at h2
  exact h2

open OMA.S_mo_299860 in
theorem col_step (k : Type) [Field k] (n d : ℕ) (i : Fin d) (j : Fin n)
    (B : Subalgebra (Invariants k n d) (MvPolynomial (Fin d × Fin n) k))
    (hR : ∀ r ∈ Invariants k n d, r ∈ B)
    (hB : ∀ s : Fin d, s.1 < i.1 → (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k) ∈ B) :
    ∀ m, (∏ s ∈ Finset.univ.filter (fun s : Fin d => i.1 ≤ s.1),
      (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))).coeff m ∈ B := by
  have hsplit : (∏ s ∈ Finset.univ.filter (fun s : Fin d => s.1 < i.1),
        (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))) *
      (∏ s ∈ Finset.univ.filter (fun s : Fin d => i.1 ≤ s.1),
        (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))) =
      ∏ s : Fin d, (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)) := by
    have := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
      (fun s : Fin d => s.1 < i.1)
      (fun s => (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)))
    simpa only [not_lt] using this
  refine coef_lemma B (∏ s ∈ Finset.univ.filter (fun s : Fin d => s.1 < i.1),
        (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))) _ ?_ ?_ ?_
  · exact Polynomial.monic_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)
  · apply prod_coef
    intro s hs
    exact hB s (Finset.mem_filter.mp hs).2
  · intro m
    rw [hsplit]
    exact hR _ (inv_coeff k n d j m)


noncomputable def eV (k : Type) [Field k] (n d : ℕ) (t : ℕ) :
    MvPolynomial (Fin d × Fin n) k × ℕ :=
  if h : t % d < d ∧ t / d < n then
    (MvPolynomial.X (⟨t % d, h.1⟩, ⟨t / d, h.2⟩), d - t % d) else (0, 1)

theorem eV_eq (k : Type) [Field k] (n d : ℕ) (i : Fin d) (j : Fin n) :
    eV k n d (d * j.1 + i.1) = (MvPolynomial.X (i, j), d - i.1) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.2
  have h1 : (d * j.1 + i.1) % d = i.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have h2 : (d * j.1 + i.1) / d = j.1 := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt i.2, Nat.add_zero]
  have h : (d * j.1 + i.1) % d < d ∧ (d * j.1 + i.1) / d < n :=
    ⟨by rw [h1]; exact i.2, by rw [h2]; exact j.2⟩
  have e1 : (⟨(d * j.1 + i.1) % d, h.1⟩ : Fin d) = i := Fin.ext h1
  have e2 : (⟨(d * j.1 + i.1) / d, h.2⟩ : Fin n) = j := Fin.ext h2
  simp only [eV, dif_pos h]
  rw [e1, e2, h1]

theorem prod_fact (n d : ℕ) : ∏ t ∈ Finset.range (n * d), (d - t % d) = (d.factorial) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    have : ∀ x ∈ Finset.range d, d - (n * d + x) % d = d - x := by
      intro x hx
      rw [Nat.mul_comm n d, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    rw [Finset.prod_congr rfl this]
    rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl
    intro x hx
    have := Finset.mem_range.mp hx
    omega

theorem hyp_t (k : Type) [Field k] (n d t : ℕ) (ht : t < n * d) :
    ∃ p : (MvPolynomial (Fin d × Fin n) k)[X], p.Monic ∧ 0 < p.natDegree ∧
      p.natDegree = (eV k n d t).2 ∧ aeval (eV k n d t).1 p = 0 ∧
      ∀ m, p.coeff m ∈ Algebra.adjoin (OMA.S_mo_299860.Invariants k n d)
        {a | ∃ s < t, (eV k n d s).1 = a} := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at ht
    · exact h
  have hi : t % d < d := Nat.mod_lt _ hd
  have hj : t / d < n := by
    rw [Nat.div_lt_iff_lt_mul hd]; exact ht
  set i : Fin d := ⟨t % d, hi⟩ with hi_def
  set j : Fin n := ⟨t / d, hj⟩ with hj_def
  have htt : d * j.1 + i.1 = t := Nat.div_add_mod t d
  have hE : eV k n d t = (MvPolynomial.X (i, j), d - i.1) := by
    rw [← eV_eq k n d i j, htt]
  have hmem : i ∈ Finset.univ.filter (fun s : Fin d => i.1 ≤ s.1) := by simp
  have hnd : (∏ s ∈ Finset.univ.filter (fun s : Fin d => i.1 ≤ s.1),
      (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k))).natDegree = d - i.1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, card_filter_ge]
  refine ⟨∏ s ∈ Finset.univ.filter (fun s : Fin d => i.1 ≤ s.1),
      (X - C (MvPolynomial.X (s, j) : MvPolynomial (Fin d × Fin n) k)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)
  · rw [hnd]; exact Nat.sub_pos_of_lt i.2
  · rw [hnd, hE]
  · rw [hE]
    simp only
    rw [map_prod]
    apply Finset.prod_eq_zero hmem
    simp
  · apply col_step k n d i j
    · intro r hr
      exact (Algebra.adjoin (OMA.S_mo_299860.Invariants k n d)
        {a | ∃ s < t, (eV k n d s).1 = a}).algebraMap_mem ⟨r, hr⟩
    · intro s hs
      apply Algebra.subset_adjoin
      refine ⟨d * j.1 + s.1, ?_, eq_comm.mp ?_⟩
      · rw [← htt]; omega
      · rw [eV_eq]


theorem eV_snd (k : Type) [Field k] (n d t : ℕ) (ht : t < n * d) :
    (eV k n d t).2 = d - t % d := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at ht
    · exact h
  have hi : t % d < d := Nat.mod_lt _ hd
  have hj : t / d < n := by
    rw [Nat.div_lt_iff_lt_mul hd]; exact ht
  simp [eV, hi, hj]

theorem span_all (k : Type) [Field k] (n d : ℕ) :
    ∃ T : Finset (MvPolynomial (Fin d × Fin n) k), T.card ≤ (d.factorial) ^ n ∧
      Submodule.span (OMA.S_mo_299860.Invariants k n d) (T : Set (MvPolynomial (Fin d × Fin n) k))
        = ⊤ := by
  obtain ⟨T, hTc, hT⟩ := chain_lemma (OMA.S_mo_299860.Invariants k n d) (eV k n d) (n * d)
    (fun t ht => hyp_t k n d t ht)
  refine ⟨T, ?_, ?_⟩
  · rw [← prod_fact n d]
    refine hTc.trans (le_of_eq ?_)
    apply Finset.prod_congr rfl
    intro t ht
    exact eV_snd k n d t (Finset.mem_range.mp ht)
  · rw [eq_top_iff]
    intro x hx0
    clear hx0
    apply hT
    induction x using MvPolynomial.induction_on with
    | C a =>
      have h1 : (MvPolynomial.C a : MvPolynomial (Fin d × Fin n) k) ∈
          OMA.S_mo_299860.Invariants k n d := by
        simpa [MvPolynomial.algebraMap_eq] using (OMA.S_mo_299860.Invariants k n d).algebraMap_mem a
      exact (Algebra.adjoin (OMA.S_mo_299860.Invariants k n d)
        {a | ∃ s < n * d, (eV k n d s).1 = a}).algebraMap_mem ⟨_, h1⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p v hp =>
      obtain ⟨i, j⟩ := v
      refine mul_mem hp (Algebra.subset_adjoin ⟨d * j.1 + i.1, ?_, ?_⟩)
      · have h1 : d * (j.1 + 1) ≤ d * n := Nat.mul_le_mul_left _ j.2
        have h2 := i.2
        nlinarith
      · rw [eV_eq]


theorem OMA.solution : type_of% @OMA.S_mo_299860.main := by
  intro k _ n d p
  obtain ⟨T, hTc, hTtop⟩ := span_all k n d
  have hspan : Submodule.span p.asIdeal.ResidueField
      ((TensorProduct.mk (OMA.S_mo_299860.Invariants k n d) p.asIdeal.ResidueField
        (MvPolynomial (Fin d × Fin n) k) 1) '' (T : Set (MvPolynomial (Fin d × Fin n) k))) = ⊤ := by
    rw [← Submodule.baseChange_span, hTtop, Submodule.baseChange_top]
  let S : Finset (OMA.S_mo_299860.Fiber k n d p) :=
    T.image (TensorProduct.mk (OMA.S_mo_299860.Invariants k n d) p.asIdeal.ResidueField
        (MvPolynomial (Fin d × Fin n) k) 1)
  have hS : Submodule.span p.asIdeal.ResidueField (S : Set (OMA.S_mo_299860.Fiber k n d p)) = ⊤ := by
    simp only [S, Finset.coe_image]; exact hspan
  have hfin : Module.Finite p.asIdeal.ResidueField (OMA.S_mo_299860.Fiber k n d p) :=
    ⟨⟨S, hS⟩⟩
  have hrank : Module.finrank p.asIdeal.ResidueField (OMA.S_mo_299860.Fiber k n d p)
      ≤ (Nat.factorial d) ^ n := by
    have := finrank_span_finset_le_card (R := p.asIdeal.ResidueField) S
    rw [Set.finrank, hS, finrank_top] at this
    exact this.trans ((Finset.card_image_le).trans hTc)
  refine ⟨hfin, hrank, ?_⟩
  have h1 := Submodule.length_le_length_restrictScalars (R := OMA.S_mo_299860.Fiber k n d p)
    (M := OMA.S_mo_299860.Fiber k n d p) p.asIdeal.ResidueField ⊤
  rw [Submodule.restrictScalars_top, Module.length_top, Module.length_top,
    Module.length_eq_finrank] at h1
  refine h1.trans ?_
  exact_mod_cast hrank
