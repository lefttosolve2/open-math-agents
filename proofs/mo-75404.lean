import OMAStatements.S_mo_75404

open Finset Equiv Matrix OMA.S_mo_75404

private lemma supported_of_pos {n c : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hr : ∀ i, ∑ j, M i j = c) (hc : ∀ j, ∑ i, M i j = c)
    (i j : Fin n) (hij : 0 < M i j) : ∃ σ ∈ supported M, σ j = i := by
  classical
  have hcp : (0 : ℝ) < c := by
    exact_mod_cast hij.trans_le ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_eq (hr i))
  let D : Matrix (Fin n) (Fin n) ℝ := fun a b ↦ (M b a : ℝ) / c
  have hD : D ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun a b ↦ by dsimp [D]; positivity, ?_, ?_⟩
    · intro a
      simp [D, ← sum_div, ← Nat.cast_sum, hc, hcp.ne']
    · intro a
      simp [D, ← sum_div, ← Nat.cast_sum, hr, hcp.ne']
  obtain ⟨w, hw, _, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  have he' (a b : Fin n) : (∑ σ, if σ a = b then w σ else 0) = D a b := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A a b) he
    simpa [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      mul_ite] using h
  have hp : 0 < D j i := by dsimp [D]; positivity
  have hex : ∃ σ : Perm (Fin n), 0 < (if σ j = i then w σ else 0) := by
    by_contra! h
    exact hp.not_ge (he' j i ▸ sum_nonpos (fun σ _ ↦ h σ))
  obtain ⟨σ, hσ⟩ := hex
  have hji : σ j = i := by split at hσ <;> simp_all
  have hpos : 0 < w σ := by simpa [hji] using hσ
  refine ⟨σ, mem_filter.mpr ⟨mem_univ _, fun a ha ↦ ?_⟩, hji⟩
  have hle : w σ ≤ D a (σ a) := by
    rw [← he']
    simpa using (single_le_sum
      (f := fun τ : Perm (Fin n) ↦ if τ a = σ a then w τ else 0)
      (fun τ _ ↦ by split <;> simp_all) (mem_univ σ))
  simp [D, ha] at hle
  exact hpos.not_ge hle

private lemma prod_add_ones {ι : Type*} (a : ι → ℕ) (s : Finset ι)
    (ha : ∀ i ∈ s, a i = 1 ∨ a i = 2) :
    (∏ i ∈ s, a i) + (s.filter fun i ↦ a i = 1).card ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht := ih (fun j hj ↦ ha j (mem_insert_of_mem hj))
    have hp : 1 ≤ (2 : ℕ) ^ s.card := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rcases ha i (mem_insert_self i s) with h | h <;>
      simp [prod_insert hi, filter_insert, hi, h, pow_succ] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_75404.main := by
  classical
  intro n c M hM hr hc
  let P := supported M
  have hv (σ : Perm (Fin n)) (hσ : σ ∈ P) (j : Fin n) : M (σ j) j = 1 ∨ M (σ j) j = 2 := by
    have h := (mem_filter.mp hσ).2 j
    have h' := hM (σ j) j
    omega
  have hper : M.permanent = ∑ σ ∈ P, ∏ j, M (σ j) j := by
    unfold Matrix.permanent P supported
    rw [sum_filter]
    apply sum_congr rfl
    intro σ _
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact prod_eq_zero (mem_univ j) hj
  let Q : Finset (Perm (Fin n) × Fin n) :=
    (P ×ˢ univ).filter fun x ↦ M (x.1 x.2) x.2 = 1
  have hcover : (entries M 1).card ≤ Q.card := by
    apply card_le_card_of_surjOn (fun x : Perm (Fin n) × Fin n ↦ (x.1 x.2, x.2))
    rintro ⟨i,j⟩ hij
    have h : M i j = 1 := (mem_filter.mp hij).2
    obtain ⟨σ, hσ, hσj⟩ := supported_of_pos hr hc i j (by simp [h])
    refine ⟨(σ,j), mem_filter.mpr ⟨mem_product.mpr ⟨hσ, mem_univ _⟩, ?_⟩, ?_⟩
    · simpa [hσj] using h
    · simp [hσj]
  have hQ : Q.card = ∑ σ ∈ P, (univ.filter fun j ↦ M (σ j) j = 1).card := by
    simp only [Q, card_eq_sum_ones, sum_filter, sum_product]
  constructor
  · calc
      M.permanent + (entries M 1).card ≤ M.permanent + Q.card := Nat.add_le_add_left hcover _
      _ = ∑ σ ∈ P, ((∏ j, M (σ j) j) + (univ.filter fun j ↦ M (σ j) j = 1).card) := by
        rw [hper, hQ, sum_add_distrib]
      _ ≤ ∑ _σ ∈ P, 2 ^ n := sum_le_sum (fun σ hσ ↦ by
        simpa using prod_add_ones (fun j ↦ M (σ j) j) univ (fun j _ ↦ hv σ hσ j))
      _ = 2 ^ n * P.card := by simp [Nat.mul_comm]
  · rw [hper]
    calc
      _ ≤ ∑ _σ ∈ P, 2 ^ min n (entries M 2).card := by
        apply sum_le_sum
        intro σ hσ
        let T := univ.filter fun j ↦ M (σ j) j = 2
        have ht : ∏ j, M (σ j) j = (2 : ℕ) ^ T.card := by
          calc
            _ = ∏ j : Fin n, if M (σ j) j = 2 then 2 else 1 := by
              apply prod_congr rfl
              intro j _
              rcases hv σ hσ j with h | h <;> simp [h]
            _ = _ := by rw [Finset.prod_ite]; simp [T]
        rw [ht]
        apply Nat.pow_le_pow_right (by decide)
        apply le_min
        · simpa [T] using card_filter_le univ (fun j ↦ M (σ j) j = 2)
        · exact card_le_card_of_injOn (fun j ↦ (σ j, j))
            (fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
            (fun _ _ _ _ he ↦ congrArg Prod.snd he)
      _ = _ := by simp [Nat.mul_comm, P]
