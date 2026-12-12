import OMAStatements.S_mse_122690

open OMA.S_mse_122690

private lemma verifies_mem {L : Bits → Prop} {P : Polynomial ℕ} {V : Bits → Bits → Bool}
    (h : verifies L P V) {x u : Bits}
    (hlen : u.length ≤ P.eval x.length) (hV : V x u = true) : L x :=
  (h x).mpr ⟨u, hlen, hV⟩

private lemma verifies_not_mem {L : Bits → Prop} {P : Polynomial ℕ} {V : Bits → Bits → Bool}
    (h : verifies (fun x => ¬ L x) P V) {x u : Bits}
    (hlen : u.length ≤ P.eval x.length) (hV : V x u = true) : ¬ L x :=
  (h x).mpr ⟨u, hlen, hV⟩

private lemma witness_bound {P Q : Polynomial ℕ} {n u v : ℕ}
    (hu : u ≤ P.eval n) (hv : v ≤ Q.eval n) :
    u + v + 2 ≤ (P + Q + Polynomial.C 2).eval n := by
  have h : u + v + 2 ≤ P.eval n + Q.eval n + 2 := by
    exact Nat.add_le_add (Nat.add_le_add hu hv) (le_refl 2)
  simpa [Polynomial.eval_add, Polynomial.eval_C] using h

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  classical
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  constructor
  · intro h
    by_cases hL : L x
    · by_cases hM : M x
      · cases answer with
        | false =>
            obtain ⟨u, hu_len, huV⟩ := (a₁ x).mp hL
            obtain ⟨v, hv_len, hvV⟩ := (b₁ x).mp hM
            refine ⟨u, v, true, true, hu_len, hv_len, witness_bound hu_len hv_len, ?_⟩
            simp [combine, huV, hvV]
        | true =>
            have hfalse : False := by simpa [hL, hM] using h
            exact hfalse.elim
      · cases answer with
        | false =>
            exfalso
            exact h (Or.inl ⟨hL, hM⟩)
        | true =>
            obtain ⟨u, hu_len, huV⟩ := (a₁ x).mp hL
            obtain ⟨v, hv_len, hvV⟩ := (b₀ x).mp hM
            refine ⟨u, v, true, false, hu_len, hv_len, witness_bound hu_len hv_len, ?_⟩
            simp [combine, huV, hvV]
    · by_cases hM : M x
      · cases answer with
        | false =>
            exfalso
            exact h (Or.inr ⟨hM, hL⟩)
        | true =>
            obtain ⟨u, hu_len, huV⟩ := (a₀ x).mp hL
            obtain ⟨v, hv_len, hvV⟩ := (b₁ x).mp hM
            refine ⟨u, v, false, true, hu_len, hv_len, witness_bound hu_len hv_len, ?_⟩
            simp [combine, huV, hvV]
      · cases answer with
        | false =>
            obtain ⟨u, hu_len, huV⟩ := (a₀ x).mp hL
            obtain ⟨v, hv_len, hvV⟩ := (b₀ x).mp hM
            refine ⟨u, v, false, false, hu_len, hv_len, witness_bound hu_len hv_len, ?_⟩
            simp [combine, huV, hvV]
        | true =>
            have hfalse : False := by simpa [hL, hM] using h
            exact hfalse.elim
  · intro hex
    rcases hex with ⟨u, v, a, b, hu_len, hv_len, hsum, hcomb⟩
    cases answer with
    | false =>
        intro hR
        cases a with
        | false =>
            cases b with
            | false =>
                simp [combine] at hcomb
                have hnotL : ¬ L x := verifies_not_mem a₀ hu_len hcomb.1
                have hnotM : ¬ M x := verifies_not_mem b₀ hv_len hcomb.2
                rcases hR with ⟨hL, _⟩ | ⟨hM, _⟩
                · exact hnotL hL
                · exact hnotM hM
            | true =>
                have hfalse : False := by
                  simpa [combine] using hcomb
                exact hfalse.elim
        | true =>
            cases b with
            | false =>
                have hfalse : False := by
                  simpa [combine] using hcomb
                exact hfalse.elim
            | true =>
                simp [combine] at hcomb
                have hL : L x := verifies_mem a₁ hu_len hcomb.1
                have hM : M x := verifies_mem b₁ hv_len hcomb.2
                rcases hR with ⟨hL', hnotM⟩ | ⟨hM', hnotL⟩
                · exact hnotM hM
                · exact hnotL hL
    | true =>
        cases a with
        | false =>
            cases b with
            | false =>
                have hfalse : False := by
                  simpa [combine] using hcomb
                exact hfalse.elim
            | true =>
                simp [combine] at hcomb
                have hnotL : ¬ L x := verifies_not_mem a₀ hu_len hcomb.1
                have hM : M x := verifies_mem b₁ hv_len hcomb.2
                exact Or.inr ⟨hM, hnotL⟩
        | true =>
            cases b with
            | false =>
                simp [combine] at hcomb
                have hL : L x := verifies_mem a₁ hu_len hcomb.1
                have hnotM : ¬ M x := verifies_not_mem b₀ hv_len hcomb.2
                exact Or.inl ⟨hL, hnotM⟩
            | true =>
                have hfalse : False := by
                  simpa [combine] using hcomb
                exact hfalse.elim
