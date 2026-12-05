import OMAStatements.S_mo_503550

/-!
# Proof for MathOverflow 503550

We prove `frakB ≤ frakO` via Ilya Bogdanov's order-pattern diagonalization.
For each permutation `α : Equiv.Perm ℕ`, define the monotone step function
`step α k = max k (sup_{j ≤ sup_{i ≤ k} α i} α⁻¹ j)` and
`boundFn α n = sup_{i ≤ (step α)^[n] n} α i`.

Given any family `A` of permutations covering every permutation pattern, the
family `F = {boundFn α | α ∈ A}` has size at most `|A|` and cannot be
eventually dominated by any `g : ℕ → ℕ`: otherwise, defining a strictly
increasing sequence `c` with `g n < c n` and `c 0 ≥ 2`, and extending the
partial injection `4m + 2 ↦ 4 c (m + 1)`, `4m + 8 ↦ 4 c (m + 1) - 2` to a
permutation `b`, any representation `b = pattern α U` with `∀ᶠ n, boundFn α n ≤ g n`
yields an `N ≥ max N₀ (e_U 2)` where induction on `m < N` forces
`e_U (4m + 2) ≤ (step α)^[m] N`, giving
`α (e_U (4(N-1)+2)) ≤ boundFn α N ≤ g N < 4 c N = b (4(N-1)+2) ≤ α (e_U (4(N-1)+2))`.
-/

namespace OMA.S_mo_503550_Proof

open OMA.S_mo_503550 (pattern frakO frakB)

private lemma pattern_le (α : Equiv.Perm ℕ) (U : Set ℕ) (n : ℕ) :
    pattern α U n ≤ α (Nat.nth (· ∈ U) n) := by
  unfold pattern
  calc ((α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) n))).ncard
      ≤ (Set.Iio (α (Nat.nth (· ∈ U) n))).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio _)
    _ = α (Nat.nth (· ∈ U) n) := by
        rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private lemma pattern_lt_imp (α : Equiv.Perm ℕ) (U : Set ℕ) {m n : ℕ}
    (h : pattern α U m < pattern α U n) :
    α (Nat.nth (· ∈ U) m) < α (Nat.nth (· ∈ U) n) := by
  by_contra! hle
  have hsub : (α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) n)) ⊆
      (α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) m)) :=
    Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hle)
  have hle_pat : pattern α U n ≤ pattern α U m := by
    unfold pattern
    exact Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
  omega

private lemma pattern_univ (b : Equiv.Perm ℕ) (n : ℕ) :
    pattern b Set.univ n = b n := by
  unfold pattern
  have hnth : Nat.nth (· ∈ (Set.univ : Set ℕ)) n = n := by
    simp
  rw [hnth, Set.image_univ_of_surjective b.surjective, Set.univ_inter,
    ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private def prefMax (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup f

private lemma le_prefMax (f : ℕ → ℕ) {i k : ℕ} (hik : i ≤ k) : f i ≤ prefMax f k :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))

private lemma prefMax_mono (f : ℕ → ℕ) : Monotone (prefMax f) := fun _ _ h =>
  Finset.sup_mono fun _ hx =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ h))

private def step (α : Equiv.Perm ℕ) (k : ℕ) : ℕ :=
  max k (prefMax (fun i => α.symm i) (prefMax α k))

private lemma le_step (α : Equiv.Perm ℕ) (k : ℕ) : k ≤ step α k :=
  le_max_left _ _

private lemma step_mono (α : Equiv.Perm ℕ) : Monotone (step α) := by
  intro a b hab
  exact max_le_max hab (prefMax_mono _ (prefMax_mono _ hab))

private lemma le_iterate_step (α : Equiv.Perm ℕ) (m k : ℕ) :
    k ≤ (step α)^[m] k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (le_step α _)

private lemma iterate_step_mono_count (α : Equiv.Perm ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    (step α)^[m₁] k ≤ (step α)^[m₂] k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact le_iterate_step α d _

private def boundFn (α : Equiv.Perm ℕ) (n : ℕ) : ℕ :=
  prefMax α ((step α)^[n] n)

private def domFn : ℕ ⊕ ℕ → ℕ
  | Sum.inl m => 4 * m + 2
  | Sum.inr m => 4 * m + 8

private lemma domFn_inj : Function.Injective domFn := by
  intro x y h
  cases x <;> cases y <;> simp [domFn] at h ⊢ <;> omega

private def ranFn (c : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ
  | Sum.inl m => 4 * c (m + 1)
  | Sum.inr m => 4 * c (m + 1) - 2

private lemma ranFn_inj {c : ℕ → ℕ} (hc_mono : StrictMono c) (hc_ge : ∀ n, 2 ≤ c n) :
    Function.Injective (ranFn c) := by
  intro x y h
  rcases x with m₁ | m₁ <;> rcases y with m₂ | m₂ <;> simp only [ranFn] at h
  · have : c (m₁ + 1) = c (m₂ + 1) := by omega
    congr 1; exact Nat.succ.inj (hc_mono.injective this)
  · have hge := hc_ge (m₂ + 1)
    omega
  · have hge := hc_ge (m₁ + 1)
    omega
  · have h1 := hc_ge (m₁ + 1)
    have h2 := hc_ge (m₂ + 1)
    have : c (m₁ + 1) = c (m₂ + 1) := by omega
    congr 1; exact Nat.succ.inj (hc_mono.injective this)

private lemma odd_notMem_range_domFn (k : ℕ) : 2 * k + 1 ∉ Set.range domFn := by
  rintro ⟨x, hx⟩
  cases x <;> simp [domFn] at hx <;> omega

private lemma odd_notMem_range_ranFn (c : ℕ → ℕ) (k : ℕ) :
    2 * k + 1 ∉ Set.range (ranFn c) := by
  rintro ⟨x, hx⟩
  cases x <;> simp [ranFn] at hx <;> omega

private noncomputable def buildPerm (c : ℕ → ℕ) (hc_mono : StrictMono c)
    (hc_ge : ∀ n, 2 ≤ c n) :
    {b : Equiv.Perm ℕ // ∀ m, b (4 * m + 2) = 4 * c (m + 1) ∧
      b (4 * m + 8) = 4 * c (m + 1) - 2} := by
  classical
  let D : Set ℕ := Set.range domFn
  let R : Set ℕ := Set.range (ranFn c)
  have hD_inf : (Dᶜ).Infinite := by
    have hsub : Set.range (fun k : ℕ => 2 * k + 1) ⊆ Dᶜ := by
      rintro _ ⟨k, rfl⟩
      exact odd_notMem_range_domFn k
    exact (Set.infinite_range_of_injective (fun a b h => by omega)).mono hsub
  have hR_inf : (Rᶜ).Infinite := by
    have hsub : Set.range (fun k : ℕ => 2 * k + 1) ⊆ Rᶜ := by
      rintro _ ⟨k, rfl⟩
      exact odd_notMem_range_ranFn c k
    exact (Set.infinite_range_of_injective (fun a b h => by omega)).mono hsub
  haveI : Infinite ↥(Dᶜ) := Set.infinite_coe_iff.mpr hD_inf
  haveI : Infinite ↥(Rᶜ) := Set.infinite_coe_iff.mpr hR_inf
  have hcard : Cardinal.mk ↥(Dᶜ) = Cardinal.mk ↥(Rᶜ) := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]
  let eCompl : ↥(Dᶜ) ≃ ↥(Rᶜ) := Classical.choice (Cardinal.eq.mp hcard)
  let eDR : ↥D ≃ ↥R :=
    (Equiv.ofInjective domFn domFn_inj).symm.trans
      (Equiv.ofInjective (ranFn c) (ranFn_inj hc_mono hc_ge))
  let b : Equiv.Perm ℕ :=
    (Equiv.Set.sumCompl D).symm.trans ((Equiv.sumCongr eDR eCompl).trans (Equiv.Set.sumCompl R))
  refine ⟨b, fun m => ?_⟩
  have h1 : b (domFn (Sum.inl m)) = ranFn c (Sum.inl m) := by
    have hmem : domFn (Sum.inl m) ∈ D := ⟨Sum.inl m, rfl⟩
    have hsym : (Equiv.ofInjective domFn domFn_inj).symm ⟨domFn (Sum.inl m), hmem⟩ =
        Sum.inl m := by
      apply (Equiv.ofInjective domFn domFn_inj).injective
      ext
      simp
    change (Equiv.Set.sumCompl R)
      ((Equiv.sumCongr eDR eCompl) ((Equiv.Set.sumCompl D).symm (domFn (Sum.inl m)))) =
      ranFn c (Sum.inl m)
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hmem, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
    dsimp only [eDR]
    rw [Equiv.trans_apply, hsym]
    rfl
  have h2 : b (domFn (Sum.inr m)) = ranFn c (Sum.inr m) := by
    have hmem : domFn (Sum.inr m) ∈ D := ⟨Sum.inr m, rfl⟩
    have hsym : (Equiv.ofInjective domFn domFn_inj).symm ⟨domFn (Sum.inr m), hmem⟩ =
        Sum.inr m := by
      apply (Equiv.ofInjective domFn domFn_inj).injective
      ext
      simp
    change (Equiv.Set.sumCompl R)
      ((Equiv.sumCongr eDR eCompl) ((Equiv.Set.sumCompl D).symm (domFn (Sum.inr m)))) =
      ranFn c (Sum.inr m)
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hmem, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
    dsimp only [eDR]
    rw [Equiv.trans_apply, hsym]
    rfl
  exact ⟨h1, h2⟩

private def seqC (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0 + 2
  | n + 1 => seqC g n + g (n + 1) + 1

private lemma exists_avoiding_perm_of_dominated
    (A : Set (Equiv.Perm ℕ)) (g : ℕ → ℕ)
    (hdom : ∀ α ∈ A, ∀ᶠ n in Filter.atTop, boundFn α n ≤ g n) :
    ∃ b : Equiv.Perm ℕ, ∀ α ∈ A, ∀ U : Set ℕ, U.Infinite →
      ¬ ∀ n, b n = pattern α U n := by
  let c : ℕ → ℕ := seqC g
  have hc_ge : ∀ n, 2 ≤ c n := by
    intro n
    induction n with
    | zero => simp [c, seqC]
    | succ n ih =>
        have hstep : c (n + 1) = c n + g (n + 1) + 1 := rfl
        omega
  have hc_mono : StrictMono c := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hstep : c (n + 1) = c n + g (n + 1) + 1 := rfl
    omega
  have hg_lt : ∀ n, g n < c n := by
    intro n
    cases n with
    | zero => simp [c, seqC]
    | succ n =>
        have hstep : c (n + 1) = c n + g (n + 1) + 1 := rfl
        omega
  obtain ⟨b, hb_spec⟩ := buildPerm c hc_mono hc_ge
  refine ⟨b, fun α hα U hU hpat => ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdom α hα)
  let u : ℕ → ℕ := Nat.nth (· ∈ U)
  have hu_mono : StrictMono u := Nat.nth_strictMono hU
  set N : ℕ := max (max N₀ (u 2)) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hu2N : u 2 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hind : ∀ m : ℕ, m ≤ N - 1 → u (4 * m + 2) ≤ (step α)^[m] N := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using hu2N
    | succ m ih =>
        intro hm
        have hm' : m ≤ N - 1 := by omega
        have hprev : u (4 * m + 2) ≤ (step α)^[m] N := ih hm'
        have hlt_b : b (4 * m + 8) < b (4 * m + 2) := by
          rw [(hb_spec m).1, (hb_spec m).2]
          have := hc_ge (m + 1)
          omega
        have hlt_pat : pattern α U (4 * m + 8) < pattern α U (4 * m + 2) := by
          simpa only [← hpat] using hlt_b
        have hlt_α : α (u (4 * m + 8)) < α (u (4 * m + 2)) :=
          pattern_lt_imp α U hlt_pat
        have hle_M : α (u (4 * m + 2)) ≤ prefMax α ((step α)^[m] N) :=
          le_prefMax α hprev
        have hle_inv : u (4 * m + 8) ≤
            prefMax (fun i => α.symm i) (prefMax α ((step α)^[m] N)) := by
          simpa using le_prefMax (fun i => α.symm i) (le_trans hlt_α.le hle_M)
        have hle_step : u (4 * m + 8) ≤ (step α)^[m + 1] N := by
          rw [Function.iterate_succ_apply']
          exact le_trans hle_inv (le_max_right _ _)
        have hlt_u : u (4 * (m + 1) + 2) < u (4 * m + 8) :=
          hu_mono (by omega)
        exact hlt_u.le.trans hle_step
  have hM0 := hind (N - 1) le_rfl
  have hstep_le : (step α)^[N - 1] N ≤ (step α)^[N] N :=
    iterate_step_mono_count α (Nat.sub_le N 1) N
  have hle_bound : α (u (4 * (N - 1) + 2)) ≤ boundFn α N :=
    le_prefMax α (hM0.trans hstep_le)
  have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  have hg_chain : boundFn α N ≤ g N := hN₀ N hN0
  have hlt_c : g N < 4 * c N := by
    have := hg_lt N
    omega
  have hb_val : 4 * c N = b (4 * (N - 1) + 2) := by
    rw [(hb_spec (N - 1)).1, hN_eq]
  have hpat_le : pattern α U (4 * (N - 1) + 2) ≤ α (u (4 * (N - 1) + 2)) :=
    pattern_le α U (4 * (N - 1) + 2)
  rw [← hpat] at hpat_le
  omega

private lemma main_proof : frakB ≤ frakO := by
  refine le_csInf ?_ ?_
  · refine ⟨Cardinal.mk (Set.univ : Set (Equiv.Perm ℕ)), Set.univ, rfl, fun b => ?_⟩
    exact ⟨b, Set.mem_univ b, Set.univ, Set.infinite_univ, fun n => (pattern_univ b n).symm⟩
  · rintro κ ⟨A, rfl, hcov⟩
    let F : Set (ℕ → ℕ) := Set.range (fun α : A => boundFn α.1)
    have hF_unb : ¬ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in Filter.atTop, f n ≤ g n := by
      rintro ⟨g, hg⟩
      have hdom : ∀ α ∈ A, ∀ᶠ n in Filter.atTop, boundFn α n ≤ g n :=
        fun α hα => hg (boundFn α) ⟨⟨α, hα⟩, rfl⟩
      obtain ⟨b, hb⟩ := exists_avoiding_perm_of_dominated A g hdom
      obtain ⟨α, hα, U, hU, hpat⟩ := hcov b
      exact hb α hα U hU hpat
    have hB_le : frakB ≤ Cardinal.mk F :=
      csInf_le (OrderBot.bddBelow _) ⟨F, rfl, hF_unb⟩
    have hF_le : Cardinal.mk F ≤ Cardinal.mk A := Cardinal.mk_range_le
    exact hB_le.trans hF_le

end OMA.S_mo_503550_Proof

theorem OMA.solution : type_of% @OMA.S_mo_503550.main :=
  OMA.S_mo_503550_Proof.main_proof
