import OMAStatements.S_oeis_a126397

open OMA.S_oeis_a126397 PowerSeries

private def W (n : ℕ) (k : Fin 10) : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range 10).filter fun s =>
    s (Fin.last n) = k.1 ∧ ∀ i : Fin n, s i.succ ≤ s i.castSucc + 2 ∧ s i.castSucc ≤ s i.succ + 2

private theorem memW {n : ℕ} {k : Fin 10} {s : Fin (n + 1) → ℕ} :
    s ∈ W n k ↔ (∀ i, s i < 10) ∧ s (Fin.last n) = k.1 ∧
      ∀ i : Fin n, s i.succ ≤ s i.castSucc + 2 ∧ s i.castSucc ≤ s i.succ + 2 := by
  simp [W, Fintype.mem_piFinset]

private def nbr (k : Fin 10) : Finset (Fin 10) :=
  Finset.univ.filter fun j => k.1 ≤ j.1 + 2 ∧ j.1 ≤ k.1 + 2

private def f : ℕ → Fin 10 → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ j ∈ nbr k, f n j

private theorem cardW (n : ℕ) (k : Fin 10) : (W n k).card = f n k := by
  induction n generalizing k with
  | zero =>
    rw [f, Finset.card_eq_one]
    refine ⟨fun _ => k.1, ?_⟩
    ext s; simp only [memW, Finset.mem_singleton]
    refine ⟨fun ⟨_, h0, _⟩ => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0,
      fun h => by subst h; exact ⟨fun _ => k.2, rfl, fun i => i.elim0⟩⟩
  | succ n ih =>
    have hstep : W (n + 1) k = (nbr k).biUnion fun j =>
        (W n j).image fun t => (Fin.snoc t k.1 : Fin (n + 1 + 1) → ℕ) := by
      ext s; rw [Finset.mem_biUnion, memW]
      constructor
      · rintro ⟨hr, hl, hst⟩
        have hlast := hst (Fin.last n)
        rw [Fin.succ_last, hl] at hlast
        refine ⟨⟨s (Fin.last n).castSucc, hr _⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩,
          Finset.mem_image.2 ⟨Fin.init s, memW.2 ⟨fun i => hr i.castSucc, rfl, fun i => by
            have h := hst i.castSucc; rwa [Fin.succ_castSucc] at h⟩, ?_⟩⟩
        show (Fin.snoc (Fin.init s) k.1 : Fin (n + 1 + 1) → ℕ) = s
        rw [← hl]; exact Fin.snoc_init_self s
      · rintro ⟨j, hj, hs⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨hr, hl, hst⟩ := memW.1 ht
        refine ⟨fun i => Fin.lastCases (by simp [k.2]) (fun i' => by simp [hr i']) i, by simp, fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hl]
          exact (Finset.mem_filter.1 hj).2
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hst i'
    rw [hstep, Finset.card_biUnion, f]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
        have h' := congrArg Fin.init h; simpa using h'), ih j]
    · intro j _ j' _ hjj'
      refine Finset.disjoint_left.2 fun s hs hs' => hjj' ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨t', ht', e⟩ := Finset.mem_image.1 hs'
      have h3 := congrFun e (Fin.last n).castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h3
      exact Fin.ext (((memW.1 ht).2.1.symm.trans h3.symm).trans (memW.1 ht').2.1)

private theorem a_zero : a 0 = 1 := by
  unfold a; rw [Finset.card_eq_one]
  refine ⟨fun i => i.elim0, ?_⟩
  ext s; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
  exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

private theorem a_succ (m : ℕ) : a (m + 1) = ∑ k : Fin 10, f m k := by
  let S := (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range 10).filter
    fun s => ∀ i j : Fin (m + 1), j.val = i.val + 1 → s j ≤ s i + 2 ∧ s i ≤ s j + 2
  change S.card = _
  have hmaps : Set.MapsTo (fun s : Fin (m + 1) → ℕ => s (Fin.last m)) (S : Set _) (Finset.range 10 : Set ℕ) :=
    fun s hs => Finset.mem_coe.2 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1 (Fin.last m))
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    show ∑ k : Fin 10, f m k = ∑ k ∈ Finset.range 10, if hk : k < 10 then f m ⟨k, hk⟩ else 0 by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ => by simp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 10 := Finset.mem_range.1 hk
  rw [dif_pos hk', ← cardW m ⟨k, hk'⟩]
  congr 1; ext s
  simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, memW]
  refine ⟨fun ⟨⟨hr, hadj⟩, hl⟩ => ⟨hr, hl, fun i => hadj i.castSucc i.succ (by simp)⟩,
    fun ⟨hr, hl, hadj⟩ => ⟨⟨hr, fun i j hij => ?_⟩, hl⟩⟩
  have hi : i.val < m := by omega
  have h := hadj ⟨i.val, hi⟩
  rwa [show (⟨i.val, hi⟩ : Fin m).castSucc = i from Fin.ext rfl,
    show (⟨i.val, hi⟩ : Fin m).succ = j from Fin.ext (by simp [hij])] at h

theorem OMA.solution : type_of% @OMA.S_oeis_a126397.main := by
  have hf : ∀ m k, f (m + 4) k + 11 * f (m + 2) k = 7 * f (m + 3) k + f m k := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      intro k
      have hs (r : ℕ) : f (m + 1 + r) k = ∑ j ∈ nbr k, f (m + r) j := by
        rw [show m + 1 + r = (m + r) + 1 by omega]; rfl
      rw [hs 4, hs 2, hs 3, show f (m + 1) k = ∑ j ∈ nbr k, f m j from rfl]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => ih j
  have hrec : ∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 11 * a (n - 2) + a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hsum : a (m + 5) + 11 * a (m + 3) = 7 * a (m + 4) + a (m + 1) := by
      simp only [a_succ, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hf m k
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 4 = m + 1 by omega]
    omega
  refine ⟨hrec, ?_⟩
  let F : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  have e : F * (1 - 7 * X + 11 * X ^ 2 - X ^ 4) =
      F - C (7 : ℚ) * (F * X ^ 1) + C 11 * (F * X ^ 2) - F * X ^ 4 := by
    rw [map_ofNat C 7, map_ofNat C 11]; ring
  have e2 : (1 + 3 * X - 15 * X ^ 2 + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) =
      X ^ 0 + C 3 * X ^ 1 - C 15 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
    rw [map_ofNat C 3, map_ofNat C 15, map_ofNat C 2]; ring
  change F * _ = _; rw [e, e2]; ext m
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge m 5 with hm | hm
  · have v0 : (a 0 : ℚ) = 1 := by exact_mod_cast a_zero
    have v1 : (a 1 : ℚ) = 10 := by exact_mod_cast (a_succ 0).trans (by decide)
    have v2 : (a 2 : ℚ) = 44 := by exact_mod_cast (a_succ 1).trans (by decide)
    have v3 : (a 3 : ℚ) = 200 := by exact_mod_cast (a_succ 2).trans (by decide)
    have v4 : (a 4 : ℚ) = 918 := by exact_mod_cast (a_succ 3).trans (by decide)
    interval_cases m <;> (simp (disch := omega) only [if_pos, if_neg]; simp only [v0, v1, v2, v3, v4]; norm_num)
  · simp (disch := omega) only [if_pos, if_neg]
    have hq : (a m : ℚ) = 7 * (a (m - 1) : ℚ) - 11 * (a (m - 2) : ℚ) + (a (m - 4) : ℚ) := by
      exact_mod_cast hrec m (by omega)
    linarith
