import OMAStatements.S_mo_132762

/-!
Backward direction: constant `True` is guessed by `0`, OR over `S` by `∏_{i ∈ S} T_i` (a product
lies in a prime ideal iff a factor does). Forward direction: take `B = ℂ` and `𝔭 = 0`, so
`f(x) = 0 ↔ o {i | x i = 0}`. A polynomial vanishing at every nonzero point of a line vanishes on
the whole line, so `o` is monotone; if `o ∅` then `o` is constant `True`. Otherwise, a minimal
`U ⊆ T` with `o U` and no singleton below `T` would have two elements `a ≠ b`, and moving only
the coordinates `a, b` gives `h(u, v) = 0 ↔ u = v = 0`. For `v ≠ 0`, `u ↦ h(u, v)` has no root in
`ℂ`, so it is constant; hence `h(1, v) = h(0, v)` for `v ≠ 0`, and then also at `v = 0`, giving
`h(1, 0) = 0`, a contradiction.
-/

namespace OMA.P132762

open OMA.S_mo_132762 MvPolynomial Function

variable {n : ℕ}

noncomputable def line (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) :
    Polynomial ℂ :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (x i)) f

theorem line_eval (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) (c : ℂ) :
    (line f x j).eval c = eval (update x j c) f := by
  unfold line
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
  show eval _ f = _
  have e : (fun i => (Polynomial.aeval c) (if i = j then Polynomial.X else Polynomial.C (x i))) =
      update x j c := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h, update_of_ne h]
  rw [e]

theorem poly_zero (P : Polynomial ℂ) (h : ∀ c : ℂ, c ≠ 0 → P.eval c = 0) : P.eval 0 = 0 := by
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro c hc
    exact h c (by simpa using hc)
  rw [hP, Polynomial.eval_zero]

theorem line_zero (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n)
    (h : ∀ c : ℂ, c ≠ 0 → eval (update x j c) f = 0) : eval (update x j 0) f = 0 := by
  rw [← line_eval]
  exact poly_zero _ fun c hc => by rw [line_eval]; exact h c hc

open Classical in
noncomputable def ind (T : Set (Fin n)) : Fin n → ℂ := fun i => if i ∈ T then 0 else 1

theorem ind_pattern (T : Set (Fin n)) : {i | ind T i = 0} = T := by
  ext i
  simp only [ind, Set.mem_setOf_eq]
  split_ifs with h <;> simp [h]

theorem mono_step (f : MvPolynomial (Fin n) ℂ) (o : Set (Fin n) → Prop)
    (key : ∀ x, eval x f = 0 ↔ o {i | x i = 0}) (T : Set (Fin n)) (j : Fin n) (hT : o T) :
    o (insert j T) := by
  by_cases hj : j ∈ T
  · rwa [Set.insert_eq_of_mem hj]
  have hx : update (ind (insert j T)) j 0 = ind (insert j T) := by
    rw [update_eq_iff]
    refine ⟨by simp [ind], fun i _ => rfl⟩
  rw [← ind_pattern (insert j T), ← key, ← hx]
  apply line_zero
  intro c hc
  rw [key]
  convert hT using 1
  ext i
  by_cases hi : i = j
  · subst hi; simp [hc, hj]
  · simp only [Set.mem_setOf_eq, update_of_ne hi, ind]
    by_cases hiT : i ∈ T
    · rw [if_pos (Set.mem_insert_of_mem _ hiT)]; simp [hiT]
    · rw [if_neg (fun h => hiT ((Set.mem_insert_iff.1 h).resolve_left hi))]; simp [hiT]

theorem mono (f : MvPolynomial (Fin n) ℂ) (o : Set (Fin n) → Prop)
    (key : ∀ x, eval x f = 0 ↔ o {i | x i = 0}) {T U : Set (Fin n)} (hT : o T) (hTU : T ⊆ U) :
    o U := by
  classical
  have : ∀ s : Finset (Fin n), o (T ∪ ↑s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hT
    | insert a s _ ih =>
      rw [Finset.coe_insert, Set.union_insert]
      exact mono_step f o key _ a ih
  have hU : U = T ∪ ↑(Finset.univ.filter (· ∈ U)) := by
    ext i
    simp only [Set.mem_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun h => hTU h) id⟩
  rw [hU]
  exact this _

theorem no_two (f : MvPolynomial (Fin n) ℂ) (x0 : Fin n → ℂ) (a b : Fin n) (hab : a ≠ b)
    (h : ∀ u v : ℂ, eval (update (update x0 b v) a u) f = 0 ↔ (u = 0 ∧ v = 0)) : False := by
  have hconst : ∀ v : ℂ, v ≠ 0 →
      eval (update (update x0 b v) a 1) f = eval (update (update x0 b v) a 0) f := by
    intro v hv
    set P := line f (update x0 b v) a
    have hdeg : P.degree ≤ 0 := by
      by_contra hd
      push Not at hd
      obtain ⟨z, hz⟩ := Complex.exists_root hd
      have := (h z v).1 (by rw [← line_eval]; exact hz)
      exact hv this.2
    have hP := Polynomial.eq_C_of_degree_le_zero hdeg
    rw [← line_eval, ← line_eval]
    change P.eval 1 = P.eval 0
    rw [hP]
    simp
  have hQ := poly_zero (line f (update x0 a 1) b - line f (update x0 a 0) b) (fun v hv => by
    rw [Polynomial.eval_sub, line_eval, line_eval, update_comm hab, update_comm hab,
      hconst v hv, sub_self])
  rw [Polynomial.eval_sub, line_eval, line_eval, update_comm hab, update_comm hab,
    sub_eq_zero] at hQ
  have h0 := (h 0 0).2 ⟨rfl, rfl⟩
  rw [h0] at hQ
  have := ((h 1 0).1 hQ).1
  exact one_ne_zero this

end OMA.P132762

open OMA.S_mo_132762 OMA.P132762 MvPolynomial Function in
theorem OMA.solution : type_of% @OMA.S_mo_132762.main := by
  classical
  intro n _ o
  constructor
  · intro hE
    obtain ⟨f, hf⟩ := hE ℂ ⊥ Ideal.isPrime_bot
    have key : ∀ x, eval x f = 0 ↔ o {i | x i = 0} := by
      intro x
      simpa [Ideal.mem_bot] using hf x
    by_cases h0 : o ∅
    · exact Or.inl fun T => mono f o key h0 (Set.empty_subset T)
    right
    refine ⟨{i | o {i}}, fun T => ⟨fun hT => ?_, fun ⟨i, hiS, hiT⟩ =>
      mono f o key hiS (Set.singleton_subset_iff.2 hiT)⟩⟩
    by_contra hne
    obtain ⟨U0, hU0mem, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun U : Finset (Fin n) => ↑U ⊆ T ∧ o ↑U) Finset.card
      ⟨Finset.univ.filter (· ∈ T), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter]
        exact ⟨fun i hi => hi, by simpa using hT⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU0mem hmin
    obtain ⟨hU0T, hoU0⟩ := hU0mem
    have hsmall : ∀ W : Set (Fin n), W ⊆ ↑U0 → W ≠ ↑U0 → ¬ o W := by
      intro W hW hne' hoW
      have hlt : W.toFinset ⊂ U0 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => hW (by simpa using hi), fun heq => hne' ?_⟩
        rw [← heq, Set.coe_toFinset]
      have := hmin W.toFinset ⟨by rw [Set.coe_toFinset]; exact hW.trans hU0T,
        by rw [Set.coe_toFinset]; exact hoW⟩
      exact absurd (Finset.card_lt_card hlt) (not_lt.2 this)
    have hcard : 1 < U0.card := by
      by_contra hc
      push Not at hc
      interval_cases hc' : U0.card
      · rw [Finset.card_eq_zero] at hc'
        rw [hc', Finset.coe_empty] at hoU0
        exact h0 hoU0
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc'
        rw [ha, Finset.coe_singleton] at hoU0 hU0T
        exact hne ⟨a, hoU0, hU0T rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    apply no_two f (ind ↑U0) a b hab
    intro u v
    rw [key]
    constructor
    · intro ho
      by_contra hne2
      apply hsmall _ _ _ ho
      · intro i hi
        simp only [Set.mem_setOf_eq] at hi
        by_cases hia : i = a
        · rw [hia]; exact ha
        by_cases hib : i = b
        · rw [hib]; exact hb
        rw [update_of_ne hia, update_of_ne hib] at hi
        by_contra hiU
        simp [ind, hiU] at hi
      · intro heq
        rcases not_and_or.1 hne2 with hu | hv
        · have : a ∈ {i | update (update (ind ↑U0) b v) a u i = 0} := by rw [heq]; exact ha
          simp only [Set.mem_setOf_eq, update_self] at this
          exact hu this
        · have : b ∈ {i | update (update (ind ↑U0) b v) a u i = 0} := by rw [heq]; exact hb
          simp only [Set.mem_setOf_eq, update_of_ne hab.symm, update_self] at this
          exact hv this
    · rintro ⟨rfl, rfl⟩
      convert hoU0 using 1
      ext i
      simp only [Set.mem_setOf_eq]
      by_cases hia : i = a
      · subst hia; simp [ha]
      by_cases hib : i = b
      · subst hib; simp [hb, update_of_ne hia]
      rw [update_of_ne hia, update_of_ne hib]
      simp only [ind]
      split_ifs with h <;> simp [h]
  · rintro (hall | ⟨S, hS⟩) B _ p hp
    · exact ⟨0, fun x => by simp [hall]⟩
    · refine ⟨∏ i ∈ S.toFinset, X i, fun x => ?_⟩
      rw [map_prod, hS]
      simp only [eval_X]
      rw [Ideal.IsPrime.prod_mem_iff]
      simp [Set.Nonempty]
