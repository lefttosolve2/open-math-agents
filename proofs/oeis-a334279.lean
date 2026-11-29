import OMAStatements.S_oeis_a334279

/-! A chromatic-polynomial calculation for the coefficient claims
recorded by Peter Kagey in OEIS A334279. -/

namespace CrossPolytope

open OMA.S_oeis_a334279 Polynomial

private noncomputable def sharedParts {n q : ℕ} (C : (crossGraph n).Coloring (Fin q)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => C (i,false) = C (i,true)

private theorem mem_sharedParts {n q : ℕ} (C : (crossGraph n).Coloring (Fin q)) (i : Fin n) :
    i ∈ sharedParts C ↔ C (i,false) = C (i,true) := by
  classical
  simp [sharedParts]

private abbrev Tokens {n : ℕ} (s : Finset (Fin n)) := Fin n ⊕ {i : Fin n // i ∉ s}

private def representative {n : ℕ} {s : Finset (Fin n)} : Tokens s → Fin n × Bool
  | .inl i => (i, false)
  | .inr i => (i.val, true)

private def token {n : ℕ} (s : Finset (Fin n)) (v : Fin n × Bool) : Tokens s :=
  if v.2 = false then .inl v.1 else
    if h : v.1 ∈ s then .inl v.1 else .inr ⟨v.1,h⟩

private theorem token_repr {n : ℕ} (s : Finset (Fin n)) (t : Tokens s) :
    token s (representative t) = t := by
  rcases t with i | ⟨i,hi⟩
  · rfl
  · simp [token, representative, hi]

private theorem token_part {n : ℕ} (s : Finset (Fin n)) (v : Fin n × Bool) :
    (representative (token s v)).1 = v.1 := by
  unfold token
  split
  · rfl
  split <;> rfl

private def toTokens {n q : ℕ} (s : Finset (Fin n))
    (c : {C : (crossGraph n).Coloring (Fin q) // sharedParts C = s}) : Tokens s ↪ Fin q where
  toFun t := c.val (representative t)
  inj' := by
    intro x y he
    have hp : (representative x).1 = (representative y).1 := by
      by_contra hne
      exact c.val.valid hne he
    rcases x with i | ⟨i,hi⟩ <;> rcases y with j | ⟨j,hj⟩
    · change i = j at hp
      exact congrArg Sum.inl hp
    · change i = j at hp
      subst j
      have hs := (mem_sharedParts c.val i).mpr he
      rw [c.property] at hs
      exact False.elim (hj hs)
    · change i = j at hp
      subst j
      have hs := (mem_sharedParts c.val i).mpr he.symm
      rw [c.property] at hs
      exact False.elim (hi hs)
    · change i = j at hp
      exact congrArg Sum.inr (Subtype.ext hp)

private def fromTokens {n q : ℕ} (s : Finset (Fin n)) (e : Tokens s ↪ Fin q) :
    (crossGraph n).Coloring (Fin q) :=
  SimpleGraph.Coloring.mk (fun v => e (token s v)) (by
    intro u v h he
    have ht := congrArg (fun t : Tokens s => (representative t).1) (e.injective he)
    have h' : u.1 = v.1 := by simpa only [token_part] using ht
    exact h h')

private theorem fromTokens_sharedParts {n q : ℕ} (s : Finset (Fin n)) (e : Tokens s ↪ Fin q) :
    sharedParts (fromTokens s e) = s := by
  ext i
  rw [mem_sharedParts]
  change (e (token s (i,false)) = e (token s (i,true))) ↔ i ∈ s
  rw [e.injective.eq_iff]
  by_cases hi : i ∈ s
  · simp [token, hi]
  · simp [token, hi]

private def tokenFiberEquiv {n q : ℕ} (s : Finset (Fin n)) :
    {C : (crossGraph n).Coloring (Fin q) // sharedParts C = s} ≃ (Tokens s ↪ Fin q) where
  toFun := toTokens s
  invFun e := ⟨fromTokens s e, fromTokens_sharedParts s e⟩
  left_inv := by
    intro c
    apply Subtype.ext
    apply RelHom.ext
    rintro ⟨i,t⟩
    cases t
    · rfl
    · change c.val (representative (token s (i,true))) = c.val (i,true)
      by_cases hi : i ∈ s
      · have hs : i ∈ sharedParts c.val := by rwa [c.property]
        simpa [token, hi, representative] using (mem_sharedParts c.val i).mp hs
      · simp [token, hi, representative]
  right_inv := by
    intro e
    apply Function.Embedding.ext
    intro t
    change e (token s (representative t)) = e t
    rw [token_repr]

private theorem tokenCard {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card (Tokens s) = 2*n-s.card := by
  classical
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun i => i ∈ s), Fintype.card_coe,
    Fintype.card_fin]
  have h : s.card ≤ n := by simpa using s.card_le_univ
  omega

noncomputable def crossPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ s : Finset (Fin n), descPochhammer ℤ (2*n-s.card)

theorem isChromatic_crossPolynomial (n : ℕ) : IsChromatic n (crossPolynomial n) := by
  intro q
  classical
  let e : (crossGraph n).Coloring (Fin q) ≃
      (Σ s : Finset (Fin n), Tokens s ↪ Fin q) :=
    (Equiv.sigmaFiberEquiv sharedParts).symm.trans (Equiv.sigmaCongrRight tokenFiberEquiv)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  unfold crossPolynomial
  simp only [Polynomial.eval_finsetSum, descPochhammer_eval_eq_descFactorial, Fintype.card_embedding_eq,
    Fintype.card_fin]
  exact Finset.sum_congr rfl fun s _ => by rw [tokenCard]

end CrossPolytope

namespace CrossPolytope

open Polynomial OMA.S_oeis_a334279

private theorem poch_top (n : ℕ) : (descPochhammer ℤ n).coeff n = 1 := by
  simpa using (monic_descPochhammer ℤ n).coeff_natDegree

private theorem poch_above (m n : ℕ) (h : m < n) :
    (descPochhammer ℤ m).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa using h

private theorem twice_poch_second (m : ℕ) :
    2 * (descPochhammer ℤ (m+1)).coeff m = -(m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right ℤ (m+1), ← C_eq_natCast,
      coeff_mul_X_sub_C, poch_top]
    push_cast
    nlinarith

theorem nextToLeading (n : ℕ) (hn : 1 ≤ n) :
    (crossPolynomial n).coeff (2*n-1) = -(a046092 (n-1) : ℤ) := by
  classical
  set m := 2*n-1 with hmdef
  have hm : m + 1 = 2*n := by omega
  let d : ℤ := (descPochhammer ℤ (2*n)).coeff m
  have hterm (s : Finset (Fin n)) :
      (descPochhammer ℤ (2*n-s.card)).coeff m =
        (if s = ∅ then d else 0) + (if s.card = 1 then 1 else 0) := by
    by_cases h0 : s = ∅
    · simp [h0, d]
    by_cases h1 : s.card = 1
    · have h : 2*n-s.card = m := by omega
      rw [h]
      simp [h0, h1, poch_top]
    · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hlt : 2*n-s.card < m := by omega
      simp [h0, h1, poch_above _ _ hlt]
  rw [crossPolynomial, finsetSum_coeff]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have h0 : (∑ s : Finset (Fin n), if s = ∅ then d else 0) = d := by simp
  have h1 : (∑ s : Finset (Fin n), if s.card = 1 then (1 : ℤ) else 0) = n := by
    rw [← Finset.sum_filter]
    simp [Finset.univ_filter_card_eq, Finset.card_powersetCard]
  rw [h0,h1]
  have hd : 2 * d = -(m : ℤ) * ((m : ℤ) + 1) := by
    simpa only [hm, d] using twice_poch_second m
  have hmZ : (m : ℤ) = 2 * (n : ℤ) - 1 := by
    rw [hmdef, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hA : (a046092 (n-1) : ℤ) = 2 * ((n : ℤ)-1) * (n : ℤ) := by
    unfold a046092
    push_cast [Nat.cast_sub hn]
    ring
  rw [hmZ] at hd
  rw [hA]
  nlinarith

theorem crossPolynomial_choose (n : ℕ) : crossPolynomial n =
    ∑ j ∈ Finset.range (n+1), (n.choose j) • descPochhammer ℤ (2*n-j) := by
  unfold crossPolynomial
  simpa using (Finset.sum_powerset_apply_card
    (fun j => descPochhammer ℤ (2*n-j)) (x := (Finset.univ : Finset (Fin n))))


theorem chromatic_unique {n : ℕ} {P : Polynomial ℤ} (h : IsChromatic n P) :
    P = crossPolynomial n := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hcast : Set.Infinite (Set.range fun k : ℕ => (k : ℤ)) :=
    Set.infinite_range_of_injective Int.ofNat_injective
  refine hcast.mono ?_
  rintro x ⟨q,rfl⟩
  exact (h q).trans ((isChromatic_crossPolynomial n) q).symm

theorem every_chromatic_nextToLeading {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hp : IsChromatic n P) : P.coeff (2*n-1) = -(a046092 (n-1) : ℤ) := by
  rw [chromatic_unique hp, nextToLeading n hn]

end CrossPolytope

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334279.main) := by
  intro h
  have hpos := (h 2 (by decide) (CrossPolytope.crossPolynomial 2)
    (CrossPolytope.isChromatic_crossPolynomial 2)).2.2
  rw [CrossPolytope.nextToLeading 2 (by decide)] at hpos
  norm_num [OMA.S_oeis_a334279.a046092] at hpos
