import OMAStatements.S_mo_507151

private lemma infinite_pigeonhole {α : Type*} [Finite α] (s : Set ℕ) (hs : s.Infinite)
    (f : ℕ → α) : ∃ c : α, (s ∩ f ⁻¹' {c}).Infinite := by
  by_contra h
  push Not at h
  have hfin : (⋃ c : α, s ∩ f ⁻¹' {c}).Finite := Set.finite_iUnion h
  have hsub : s ⊆ ⋃ c : α, s ∩ f ⁻¹' {c} := fun x hx =>
    Set.mem_iUnion.mpr ⟨f x, hx, rfl⟩
  exact hs (hfin.subset hsub)

private lemma infinite_ramsey_pairs {M : ℕ} (k : ℕ → ℕ → Fin M) :
    ∃ (I : Set ℕ) (d : Fin M), I.Infinite ∧ ∀ n ∈ I, ∀ m ∈ I, n < m → k n m = d := by
  classical
  let step : {s : Set ℕ // s.Infinite} → (ℕ × Fin M) × {s : Set ℕ // s.Infinite} :=
    fun ⟨s, hs⟩ =>
      let a := Nat.find hs.nonempty
      have hs_gt : (s ∩ Set.Ioi a).Infinite := by
        have hdiff : (s \ Set.Iic a).Infinite := hs.sdiff (Set.finite_Iic a)
        refine hdiff.mono fun x hx => ⟨hx.1, ?_⟩
        simp only [Set.mem_sdiff, Set.mem_Iic, not_le] at hx
        exact hx.2
      let hc := infinite_pigeonhole (s ∩ Set.Ioi a) hs_gt (k a)
      let c := Classical.choose hc
      let hs' := Classical.choose_spec hc
      ((a, c), ⟨(s ∩ Set.Ioi a) ∩ k a ⁻¹' {c}, hs'⟩)
  let seq : ℕ → {s : Set ℕ // s.Infinite} :=
    fun n => (fun p => (step p).2)^[n] ⟨Set.univ, Set.infinite_univ⟩
  let a : ℕ → ℕ := fun n => (step (seq n)).1.1
  let c : ℕ → Fin M := fun n => (step (seq n)).1.2
  have hseq_succ : ∀ n, seq (n + 1) = (step (seq n)).2 := fun n =>
    Function.iterate_succ_apply' (fun p => (step p).2) n ⟨Set.univ, Set.infinite_univ⟩
  have ha_mem : ∀ n, a n ∈ (seq n).1 := fun n => Nat.find_spec (seq n).2.nonempty
  have hsub_step : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 ∩ Set.Ioi (a n) := by
    intro n x hx
    rw [hseq_succ] at hx
    exact hx.1
  have hcol_step : ∀ n, ∀ x ∈ (seq (n + 1)).1, k (a n) x = c n := by
    intro n x hx
    rw [hseq_succ] at hx
    exact hx.2
  have hsub_le : ∀ {i j}, i ≤ j → (seq j).1 ⊆ (seq i).1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact fun x hx => ih (hsub_step m hx).1
  have ha_lt : ∀ {i j}, i < j → a i < a j := by
    intro i j hij
    have hmem : a j ∈ (seq (i + 1)).1 := hsub_le hij (ha_mem j)
    exact (hsub_step i hmem).2
  have ha_strict : StrictMono a := fun _ _ h => ha_lt h
  have hcol : ∀ {i j}, i < j → k (a i) (a j) = c i := by
    intro i j hij
    exact hcol_step i (a j) (hsub_le hij (ha_mem j))
  obtain ⟨d, hd⟩ := infinite_pigeonhole Set.univ Set.infinite_univ c
  let J : Set ℕ := Set.univ ∩ c ⁻¹' {d}
  refine ⟨a '' J, d, hd.image ha_strict.injective.injOn, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hlt
  have hij : i < j := ha_strict.lt_iff_lt.mp hlt
  rw [hcol hij]
  exact hi.2

theorem OMA.solution : type_of% @OMA.S_mo_507151.main := by
  intro E _ _ _ _ ε _ x _ hsep M hM k _
  obtain ⟨I, d, hI, hconst⟩ := infinite_ramsey_pairs k
  let zero : Fin M := ⟨0, by omega⟩
  have hphase0 : OMA.S_mo_507151.phase M zero = 1 := by
    simp [OMA.S_mo_507151.phase, zero]
  refine ⟨I, hI, d, fun _ => zero, ?_, ?_⟩
  · intro n hn m hm hnm
    rw [hconst n hn m hm hnm, hphase0]
    simp
  · intro n hn m hm hne
    rw [hphase0]
    refine ⟨by simp, ?_, ?_⟩
    · simpa using (hsep n m hne).1
    · simpa using (hsep n m hne).2
