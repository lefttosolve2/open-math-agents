import OMAStatements.S_mo_140398

-- Problem: Counting plane curves over various fields
-- Upstream: formal-conjectures statements/mo-140398.lean:0 (declaration OMA.S_mo_140398.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_140398

private def conjV (v : V) : V := fun j => star (v j)

private def conjA {d : ℕ} (a : Coeff d) : Coeff d := fun i j => star (a i j)

private lemma conjV_conjV (v : V) : conjV (conjV v) = v := by
  funext j
  simp [conjV]

private lemma conjV_smul (s : ℂ) (v : V) : conjV (s • v) = star s • conjV v := by
  funext j
  simp [conjV, Complex.star_def]

private lemma conjV_zero : conjV 0 = 0 := by
  funext j
  simp [conjV]

private lemma conjV_ne_zero {v : V} (hv : v ≠ 0) : conjV v ≠ 0 := by
  intro h
  apply hv
  rw [← conjV_conjV v, h, conjV_zero]

private lemma val_conjA {d : ℕ} (a : Coeff d) (t : ℂ) :
    val (conjA a) t = conjV (val a (star t)) := by
  funext j
  simp only [val, conjA, conjV, Complex.star_def, map_sum, map_mul, map_pow, star_star]
  simp [Complex.conj_conj]

private lemma topv_conjA {d : ℕ} (a : Coeff d) : topv (conjA a) = conjV (topv a) :=
  rfl

private lemma good_conjA {d : ℕ} {a : Coeff d} (ha : good a) : good (conjA a) := by
  obtain ⟨htop, hval, E, hE⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rw [topv_conjA]
    exact conjV_ne_zero htop
  · intro t
    rw [val_conjA]
    exact conjV_ne_zero (hval (star t))
  · classical
    refine ⟨E.image star, ?_⟩
    intro t ht u s hEq
    have ht' : star t ∉ E := by
      intro hmem
      apply ht
      refine Finset.mem_image.mpr ⟨star t, hmem, star_star t⟩
    rw [val_conjA, val_conjA] at hEq
    have hEq' : val a (star t) = star s • val a (star u) := by
      have := congrArg conjV hEq
      rwa [conjV_conjV, conjV_smul, conjV_conjV] at this
    have hst : star t = star u := hE (star t) ht' (star u) (star s) hEq'
    simpa only [star_star] using congrArg star hst

private lemma conjC_cone {d : ℕ} (a : Coeff d) : conjC (cone a) = cone (conjA a) := by
  ext v
  simp only [conjC, cone, Set.mem_setOf_eq]
  constructor
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      have h' : conjV v = s • val a t := h
      have := congrArg conjV h'
      rw [conjV_conjV, conjV_smul] at this
      rw [val_conjA, star_star]
      exact this
    · right
      refine ⟨star s, ?_⟩
      have h' : conjV v = s • topv a := h
      have := congrArg conjV h'
      rw [conjV_conjV, conjV_smul] at this
      rw [topv_conjA]
      exact this
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      change conjV v = star s • val a (star t)
      have := congrArg conjV h
      rw [val_conjA, conjV_smul, conjV_conjV] at this
      exact this
    · right
      refine ⟨star s, ?_⟩
      change conjV v = star s • topv a
      have := congrArg conjV h
      rw [topv_conjA, conjV_smul, conjV_conjV] at this
      exact this

private lemma conjC_conjC (C : Set V) : conjC (conjC C) = C := by
  ext v
  simp [conjC]

private lemma conjC_mem_curves {d : ℕ} {p : Fin (3 * d - 1) → Fin 3 → ℝ}
    {C : Set V} (hC : C ∈ curves d p) : conjC C ∈ curves d p := by
  obtain ⟨⟨a, ha, rfl⟩, hp⟩ := hC
  refine ⟨⟨conjA a, good_conjA ha, conjC_cone a⟩, ?_⟩
  intro i
  change (fun j => star ((p i j : ℂ))) ∈ cone a
  simpa [Complex.star_def] using hp i

private lemma involution_fixed_parity {α : Type*} [DecidableEq α] (f : α → α)
    [DecidablePred (fun x => f x = x)]
    (hinv : ∀ x, f (f x) = x) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → (∀ x ∈ S, f x ∈ S) →
      (S.filter (fun x => f x = x)).card % 2 = n % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hclosed
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      by_cases hfix : f x = x
      · let S' := S.erase x
        have hcard' : S'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hx, hcard]
        have hpos : 0 < n := by
          rw [← hcard]; exact Finset.card_pos.mpr ⟨x, hx⟩
        have hcl' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          rw [Finset.mem_erase] at hy ⊢
          refine ⟨fun hfy => hy.1 ?_, hclosed y hy.2⟩
          have := congrArg f hfy
          rw [hinv, hfix] at this
          exact this
        have hfilt : S.filter (fun y => f y = y) = insert x (S'.filter (fun y => f y = y)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
          by_cases hyx : y = x
          · subst hyx; simp [hx, hfix]
          · simp [hyx]
        have hxnot : x ∉ S'.filter (fun y => f y = y) := by simp [S']
        have hstep := ih (n - 1) (by omega) S' hcard' hcl'
        rw [hfilt, Finset.card_insert_of_notMem hxnot]
        omega
      · let S' := (S.erase x).erase (f x)
        have hfx : f x ∈ S := hclosed x hx
        have hfx_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfix, hfx⟩
        have hcard1 : (S.erase x).card = n - 1 := by
          rw [Finset.card_erase_of_mem hx, hcard]
        have hcard' : S'.card = n - 2 := by
          rw [Finset.card_erase_of_mem hfx_er, hcard1]
          omega
        have hge2 : 2 ≤ n := by
          have hsub : ({x, f x} : Finset α) ⊆ S := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hx; exact hfx
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hfix), hcard] at h2
          exact h2
        have hcl' : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          simp only [S', Finset.mem_erase] at hy ⊢
          refine ⟨fun hfy => hy.2.1 ?_, fun hfy => hy.1 ?_, hclosed y hy.2.2⟩
          · have := congrArg f hfy; rwa [hinv, hinv] at this
          · have := congrArg f hfy; rwa [hinv] at this
        have hfilt : S.filter (fun y => f y = y) = S'.filter (fun y => f y = y) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase, S']
          constructor
          · rintro ⟨hyS, hfy⟩
            refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
            · intro h; subst h; rw [hinv] at hfy; exact hfix hfy.symm
            · intro h; subst h; exact hfix hfy
          · rintro ⟨⟨_, _, hyS⟩, hfy⟩
            exact ⟨hyS, hfy⟩
        have hstep := ih (n - 2) (by omega) S' hcard' hcl'
        rw [hfilt]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.card_empty] at hcard
      subst hcard
      simp

theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  intro d N _ p _ S hS hcard
  have hclosed : ∀ C ∈ S, conjC C ∈ S := by
    intro C hC
    have hmem : C ∈ curves d p := by rw [← hS]; exact hC
    have hmem' : conjC C ∈ curves d p := conjC_mem_curves hmem
    rwa [← hS, Finset.mem_coe] at hmem'
  letI : DecidableEq (Set V) := Classical.decEq _
  exact involution_fixed_parity conjC conjC_conjC N S hcard hclosed
