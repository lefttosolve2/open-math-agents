import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2

-- Step Erdos142.erdos_142.variants.lower.R40.H3.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R40.H3.R2
-- Credit: @tarnhold

/-! Greedy covering of `Icc 1 (4 ^ j)` by `t` translates of a dense subset `S`. -/

open scoped Classical

private lemma greedy_shift_step (N : ℕ) (hN : 1 ≤ N) (S U : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ v : ℕ, 2 * N * (U.filter (fun x => ¬ ∃ y ∈ S, x + N = y + v)).card ≤
      (2 * N - S.card) * U.card := by
  let D : Finset ℕ := Finset.Icc 1 (2 * N)
  have hD_card : D.card = 2 * N := by
    dsimp [D]
    rw [Nat.card_Icc]
    omega
  have hD_ne : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let hits : ℕ → Finset ℕ := fun v => U.filter (fun x => ∃ y ∈ S, x + N = y + v)
  have hsum : ∑ v ∈ D, (hits v).card = U.card * S.card := by
    have hmaps : ∀ p ∈ U ×ˢ S, p.1 + N - p.2 ∈ D := by
      intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      have hx' := Finset.mem_Icc.mp (hU hx)
      have hy' := Finset.mem_Icc.mp (hS hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => p.1 + N - p.2) (s := U ×ˢ S) (t := D) hmaps
    rw [Finset.card_product] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hbij : ((U ×ˢ S).filter (fun p => p.1 + N - p.2 = v)).card = (hits v).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpUS, hpv⟩ := Finset.mem_filter.mp hp
        obtain ⟨hxU, hyS⟩ := Finset.mem_product.mp hpUS
        have hx' := Finset.mem_Icc.mp (hU hxU)
        have hy' := Finset.mem_Icc.mp (hS hyS)
        exact Finset.mem_filter.mpr ⟨hxU, p.2, hyS, by omega⟩
      · intro p1 hp1 p2 hp2 hfst
        obtain ⟨hp1US, hp1v⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2US, hp2v⟩ := Finset.mem_filter.mp hp2
        have h1x := Finset.mem_Icc.mp (hU (Finset.mem_product.mp hp1US).1)
        have h1y := Finset.mem_Icc.mp (hS (Finset.mem_product.mp hp1US).2)
        have h2x := Finset.mem_Icc.mp (hU (Finset.mem_product.mp hp2US).1)
        have h2y := Finset.mem_Icc.mp (hS (Finset.mem_product.mp hp2US).2)
        ext
        · exact hfst
        · omega
      · intro x hx
        obtain ⟨hxU, y, hyS, hxy⟩ := Finset.mem_filter.mp hx
        refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyS⟩, ?_⟩, rfl⟩
        dsimp only
        omega
    exact hbij.symm
  obtain ⟨v0, _, hvmax⟩ := Finset.exists_max_image D (fun v => (hits v).card) hD_ne
  have hhit_ge : U.card * S.card ≤ 2 * N * (hits v0).card := by
    calc
      U.card * S.card = ∑ v ∈ D, (hits v).card := hsum.symm
      _ ≤ ∑ _v ∈ D, (hits v0).card := Finset.sum_le_sum fun v hv => hvmax v hv
      _ = D.card * (hits v0).card := by simp
      _ = 2 * N * (hits v0).card := by rw [hD_card]
  have hsplit : (hits v0).card + (U.filter (fun x => ¬ ∃ y ∈ S, x + N = y + v0)).card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (p := fun x => ∃ y ∈ S, x + N = y + v0)
  have hS_le : S.card ≤ 2 * N := by
    have h1 : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  refine ⟨v0, ?_⟩
  have hmul_sub : (2 * N - S.card) * U.card + S.card * U.card = 2 * N * U.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS_le]
  nlinarith

private lemma greedy_cover_iter (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    ∀ k : ℕ, ∃ v : Fin k → ℕ,
      (2 * N) ^ k * ((Finset.Icc 1 N).filter (fun x => ∀ c : Fin k, ¬ ∃ y ∈ S, x + N = y + v c)).card ≤
        (2 * N - S.card) ^ k * N := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp only [pow_zero, one_mul]
    have hle : ((Finset.Icc 1 N).filter (fun x => ∀ c : Fin 0, ¬ ∃ y ∈ S, x + N = y + Fin.elim0 c)).card ≤
        (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    omega
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    let U : Finset ℕ := (Finset.Icc 1 N).filter (fun x => ∀ c : Fin k, ¬ ∃ y ∈ S, x + N = y + v c)
    obtain ⟨vnew, hvnew⟩ := greedy_shift_step N hN S U hS (Finset.filter_subset _ _)
    let v' : Fin (k + 1) → ℕ := Fin.snoc v vnew
    refine ⟨v', ?_⟩
    have hfilt : (Finset.Icc 1 N).filter (fun x => ∀ c : Fin (k + 1), ¬ ∃ y ∈ S, x + N = y + v' c) =
        U.filter (fun x => ¬ ∃ y ∈ S, x + N = y + vnew) := by
      ext x
      simp only [U, Finset.mem_filter, v']
      constructor
      · rintro ⟨hx, hall⟩
        refine ⟨⟨hx, fun c => ?_⟩, ?_⟩
        · have hc := hall c.castSucc
          rwa [Fin.snoc_castSucc] at hc
        · have hl := hall (Fin.last k)
          rwa [Fin.snoc_last] at hl
      · rintro ⟨⟨hx, hall⟩, hlast⟩
        refine ⟨hx, fun c => ?_⟩
        refine Fin.lastCases ?_ ?_ c
        · rwa [Fin.snoc_last]
        · intro i
          rw [Fin.snoc_castSucc]
          exact hall i
    rw [hfilt]
    calc
      (2 * N) ^ (k + 1) * (U.filter (fun x => ¬ ∃ y ∈ S, x + N = y + vnew)).card
          = (2 * N) ^ k * (2 * N * (U.filter (fun x => ¬ ∃ y ∈ S, x + N = y + vnew)).card) := by
            rw [pow_succ]; ring
      _ ≤ (2 * N) ^ k * ((2 * N - S.card) * U.card) := Nat.mul_le_mul_left _ hvnew
      _ = (2 * N - S.card) * ((2 * N) ^ k * U.card) := by ring
      _ ≤ (2 * N - S.card) * ((2 * N - S.card) ^ k * N) := Nat.mul_le_mul_left _ hv
      _ = (2 * N - S.card) ^ (k + 1) * N := by rw [pow_succ]; ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2.H1 := by
  intro j t hj ht S hS hdense
  let N : ℕ := 4 ^ j
  have hN1 : 1 ≤ N := Nat.one_le_pow j 4 (by decide)
  obtain ⟨v, hv⟩ := greedy_cover_iter N hN1 S hS t
  let U : Finset ℕ := (Finset.Icc 1 N).filter (fun x => ∀ c : Fin t, ¬ ∃ y ∈ S, x + N = y + v c)
  have hU_empty : U = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    by_contra hne
    push Not at hne
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hne
    have hle_nat : (2 * N) ^ t ≤ (2 * N - S.card) ^ t * N := by
      calc
        (2 * N) ^ t = (2 * N) ^ t * 1 := (mul_one _).symm
        _ ≤ (2 * N) ^ t * U.card := Nat.mul_le_mul_left _ hUpos
        _ ≤ (2 * N - S.card) ^ t * N := hv
    have hS_le : S.card ≤ 2 * N := by
      have h1 : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      rw [Nat.card_Icc] at h1
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h2N_pos : (0 : ℝ) < (2 * N : ℝ) := by positivity
    have hle_real : ((2 * N : ℝ)) ^ t ≤ ((2 * N : ℝ) - (S.card : ℝ)) ^ t * (N : ℝ) := by
      have hcast : ((2 * N - S.card : ℕ) : ℝ) = (2 * N : ℝ) - (S.card : ℝ) := by
        rw [Nat.cast_sub hS_le]
        push_cast
        ring
      have h' : (((2 * N) ^ t : ℕ) : ℝ) ≤ (((2 * N - S.card) ^ t * N : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      push_cast at h'
      rwa [hcast] at h'
    have hratio : (1 : ℝ) ≤ (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ t * (N : ℝ) := by
      have hpow_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ t := pow_pos h2N_pos t
      have hdiv : ((2 * (N : ℝ) - (S.card : ℝ)) / (2 * (N : ℝ))) = 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
        field_simp
      rw [← hdiv, div_pow, div_mul_eq_mul_div, one_le_div hpow_pos]
      exact hle_real
    have hbase_nn : 0 ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one h2N_pos]
      exact_mod_cast hS_le
    have hexp1 : 1 - (S.card : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) := by
      have := Real.add_one_le_exp (-((S.card : ℝ) / (2 * (N : ℝ))))
      linarith
    have hexp_pow : (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ t ≤
        Real.exp (-((t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by
      calc
        (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ t
            ≤ (Real.exp (-((S.card : ℝ) / (2 * (N : ℝ))))) ^ t :=
              pow_le_pow_left₀ hbase_nn hexp1 t
        _ = Real.exp ((t : ℝ) * (-((S.card : ℝ) / (2 * (N : ℝ))))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-((t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by ring_nf
    have hdense_real : 8 * (j : ℝ) * (N : ℝ) ≤ (t : ℝ) * (S.card : ℝ) := by
      exact_mod_cast hdense
    have harg_le : -((t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ))) ≤ -(4 * (j : ℝ)) := by
      have h1 : 4 * (j : ℝ) ≤ (t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)) := by
        rw [le_div_iff₀ h2N_pos]
        linarith
      linarith
    have hexp_le : Real.exp (-((t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) ≤ Real.exp (-(4 * (j : ℝ))) :=
      Real.exp_le_exp.mpr harg_le
    have h1_le : (1 : ℝ) ≤ Real.exp (-(4 * (j : ℝ))) * (N : ℝ) := by
      calc
        (1 : ℝ) ≤ (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ t * (N : ℝ) := hratio
        _ ≤ Real.exp (-((t : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_pow hN_pos.le
        _ ≤ Real.exp (-(4 * (j : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_le hN_pos.le
    have h4_lt_exp4 : (4 : ℝ) < Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2 : (4 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
      have h3 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hN_lt_exp : (N : ℝ) < Real.exp (4 * (j : ℝ)) := by
      have hN_eq : (N : ℝ) = (4 : ℝ) ^ j := by dsimp [N]; push_cast; rfl
      have hexp_eq : Real.exp (4 * (j : ℝ)) = (Real.exp 4) ^ j := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hN_eq, hexp_eq]
      exact pow_lt_pow_left₀ h4_lt_exp4 (by norm_num) (by omega)
    have hprod_lt : Real.exp (-(4 * (j : ℝ))) * (N : ℝ) < 1 := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp (4 * (j : ℝ)) := Real.exp_pos _
      rw [inv_mul_lt_iff₀ hexp_pos, mul_one]
      exact hN_lt_exp
    linarith
  have hcover : ∀ x ∈ Finset.Icc 1 N, ∃ c : Fin t, ∃ y ∈ S, x + N = y + v c := by
    intro x hx
    by_contra hall
    have hall' : ∀ c : Fin t, ¬ ∃ y ∈ S, x + N = y + v c := by
      intro c hc
      exact hall ⟨c, hc⟩
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hall'⟩
    rw [hU_empty] at hxU
    exact Finset.notMem_empty x hxU
  let c0 : Fin t := ⟨0, by omega⟩
  let f : ℕ → Fin t := fun x =>
    if h : x ∈ Finset.Icc 1 N then (hcover x h).choose else c0
  refine ⟨f, fun c => ⟨N, v c, ?_⟩⟩
  intro x hx hfx
  have hspec := (hcover x hx).choose_spec
  have hfeq : f x = (hcover x hx).choose := dif_pos hx
  rw [← hfeq, hfx] at hspec
  exact hspec
