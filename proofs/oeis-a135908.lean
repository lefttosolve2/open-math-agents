import OMAStatements.S_oeis_a135908

/-!
# OEIS A135908: clique number of the commuting graph of the symmetric group S_n

We prove that the clique number `a n` of the commuting graph of `S_n` equals `0` for `n < 3` and
`g n - 1` for `n ≥ 3`, where `g n` is the maximum order of an abelian subgroup of `S_n`
(`g 0 = g 1 = 1`, `g 2 = 2`, `g 3 = 3`, `g 4 = 4`, and `g (n + 5) = 3 * g (n + 2)`). From this
closed form we deduce both the linear recurrence for `n > 7` and the formal power series identity.
-/

namespace OMA.S_oeis_a135908

private def g : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => 3 * g (n + 2)

private lemma g_add_three (n : ℕ) (hn : 2 ≤ n) : g (n + 3) = 3 * g n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma le_g : ∀ n : ℕ, n ≤ g n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
    have ih := le_g (n + 2)
    change n + 5 ≤ 3 * g (n + 2)
    omega

private lemma g_pos (n : ℕ) : 1 ≤ g n := by
  cases n with
  | zero => decide
  | succ k => have := le_g (k + 1); omega

private lemma g_mul_le : ∀ n : ℕ, ∀ a b : ℕ, a + b = n → g a * g b ≤ g (a + b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    by_cases ha : 5 ≤ a
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      have h1 : g (a' + 5) = 3 * g (a' + 2) := rfl
      have h2 : g (a' + 5 + b) = 3 * g (a' + 2 + b) := by
        have := g_add_three (a' + 2 + b) (by omega)
        rwa [show a' + 2 + b + 3 = a' + 5 + b by omega] at this
      rw [h1, h2, mul_assoc]
      exact Nat.mul_le_mul_left 3 (ih (a' + 2 + b) (by omega) (a' + 2) b rfl)
    · by_cases hb : 5 ≤ b
      · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
        have h1 : g (b' + 5) = 3 * g (b' + 2) := rfl
        have h2 : g (a + (b' + 5)) = 3 * g (a + (b' + 2)) := by
          have := g_add_three (a + (b' + 2)) (by omega)
          rwa [show a + (b' + 2) + 3 = a + (b' + 5) by omega] at this
        rw [h1, h2, mul_left_comm]
        exact Nat.mul_le_mul_left 3 (ih (a + (b' + 2)) (by omega) a (b' + 2) rfl)
      · interval_cases a <;> interval_cases b <;> decide

private lemma prod_g_le_g_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, g (f i) ≤ g (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [g]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (Nat.mul_le_mul_left (g (f x)) ih).trans (g_mul_le _ (f x) (∑ i ∈ s, f i) rfl)

private lemma card_abelian_subgroup_le {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α)) [Fintype H]
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    Fintype.card H ≤ g (Fintype.card α) := by
  classical
  let q : α → Quotient (MulAction.orbitRel H α) := Quotient.mk (MulAction.orbitRel H α)
  let x₀ : Quotient (MulAction.orbitRel H α) → α := fun ω => Classical.choose (Quotient.exists_rep ω)
  have hx₀ : ∀ ω, q (x₀ ω) = ω := fun ω => Classical.choose_spec (Quotient.exists_rep ω)
  let φ : H → (ω : Quotient (MulAction.orbitRel H α)) → {x : α // q x = ω} :=
    fun h ω => ⟨h.1 (x₀ ω), by
      have hrel : (MulAction.orbitRel H α) (h.1 (x₀ ω)) (x₀ ω) := ⟨h, rfl⟩
      exact (Quotient.sound hrel).trans (hx₀ ω)⟩
  have hφ_inj : Function.Injective φ := by
    intro h₁ h₂ hφ
    apply Subtype.ext
    ext y
    let ω := q y
    have hqy : q y = q (x₀ ω) := (hx₀ ω).symm
    obtain ⟨t, ht⟩ := Quotient.exact hqy
    have hty : t.1 (x₀ ω) = y := ht
    have hval : h₁.1 (x₀ ω) = h₂.1 (x₀ ω) := congrArg Subtype.val (congrFun hφ ω)
    calc
      h₁.1 y = h₁.1 (t.1 (x₀ ω)) := by rw [hty]
      _ = (h₁.1 * t.1) (x₀ ω) := rfl
      _ = (t.1 * h₁.1) (x₀ ω) := by rw [hcomm h₁.1 h₁.2 t.1 t.2]
      _ = t.1 (h₁.1 (x₀ ω)) := rfl
      _ = t.1 (h₂.1 (x₀ ω)) := by rw [hval]
      _ = (t.1 * h₂.1) (x₀ ω) := rfl
      _ = (h₂.1 * t.1) (x₀ ω) := by rw [hcomm t.1 t.2 h₂.1 h₂.2]
      _ = h₂.1 (t.1 (x₀ ω)) := rfl
      _ = h₂.1 y := by rw [hty]
  calc
    Fintype.card H
      ≤ Fintype.card ((ω : Quotient (MulAction.orbitRel H α)) → {x : α // q x = ω}) :=
        Fintype.card_le_of_injective φ hφ_inj
    _ = ∏ ω : Quotient (MulAction.orbitRel H α), Fintype.card {x : α // q x = ω} :=
        Fintype.card_pi
    _ ≤ ∏ ω : Quotient (MulAction.orbitRel H α), g (Fintype.card {x : α // q x = ω}) :=
        Finset.prod_le_prod' fun ω _ => le_g _
    _ ≤ g (∑ ω : Quotient (MulAction.orbitRel H α), Fintype.card {x : α // q x = ω}) :=
        prod_g_le_g_sum Finset.univ _
    _ = g (Fintype.card α) := by
        rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv q)]

private lemma perm_comm_of_lt_three (n : ℕ) (hn : n < 3) (σ τ : Equiv.Perm (Fin n)) :
    σ * τ = τ * σ := by
  interval_cases n
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · revert σ τ; decide

private lemma exists_noncomm_of_ne_one {n : ℕ} (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ τ : Equiv.Perm (Fin n), σ * τ ≠ τ * σ := by
  have hx : ∃ x : Fin n, σ x ≠ x := by
    by_contra hall
    push Not at hall
    exact hσ (Equiv.ext hall)
  obtain ⟨x, hx⟩ := hx
  have hcard : ({x, σ x} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_two (a := x) (b := σ x)
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  refine ⟨Equiv.swap x y, ?_⟩
  intro hcomm
  have h1 := Equiv.congr_fun hcomm x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
  rw [Equiv.swap_apply_of_ne_of_ne hx (Ne.symm hy.2)] at h1
  exact hy.1 (σ.injective h1)

private lemma exists_comm_finset_cyclic (k : ℕ) [NeZero k] :
    ∃ s : Finset (Equiv.Perm (Fin k)), s.card = k ∧ ∀ σ ∈ s, ∀ τ ∈ s, σ * τ = τ * σ := by
  refine ⟨Finset.univ.image (fun x : Fin k => Equiv.addRight x), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro x y h
      have := Equiv.congr_fun h 0
      simpa using this
  · intro σ hσ τ hτ
    rcases Finset.mem_image.mp hσ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hτ with ⟨y, _, rfl⟩
    ext z
    simp [Equiv.Perm.mul_apply, add_right_comm]

private lemma exists_comm_finset : ∀ n : ℕ,
    ∃ s : Finset (Equiv.Perm (Fin n)), s.card = g n ∧ ∀ σ ∈ s, ∀ τ ∈ s, σ * τ = τ * σ
  | 0 => ⟨{1}, by simp [g], by simp⟩
  | 1 => ⟨{1}, by simp [g], by simp⟩
  | 2 => exists_comm_finset_cyclic 2
  | 3 => exists_comm_finset_cyclic 3
  | 4 => exists_comm_finset_cyclic 4
  | n + 5 => by
    obtain ⟨s₁, hs₁_card, hs₁_comm⟩ := exists_comm_finset (n + 2)
    obtain ⟨s₂, hs₂_card, hs₂_comm⟩ := exists_comm_finset 3
    let eEquiv : Fin (n + 2) ⊕ Fin 3 ≃ Fin (n + 5) := finSumFinEquiv (m := n + 2) (n := 3)
    let e : Equiv.Perm (Fin (n + 2)) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin (n + 5)) :=
      fun p => eEquiv.permCongr (p.1.sumCongr p.2)
    have he_inj : Function.Injective e := by
      intro p q h
      have h' : p.1.sumCongr p.2 = q.1.sumCongr q.2 := eEquiv.permCongr.injective h
      apply Prod.ext
      · ext x
        have h1 := Equiv.congr_fun h' (Sum.inl x)
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h1
        exact congrArg Fin.val h1
      · ext x
        have h2 := Equiv.congr_fun h' (Sum.inr x)
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h2
        exact congrArg Fin.val h2
    have he_mul : ∀ p q, e p * e q = e (p.1 * q.1, p.2 * q.2) := by
      intro p q
      ext z
      dsimp only [e]
      simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      congr 1
      cases eEquiv.symm z <;> rfl
    refine ⟨(s₁ ×ˢ s₂).image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ he_inj, Finset.card_product, hs₁_card, hs₂_card]
      change g (n + 2) * 3 = 3 * g (n + 2)
      ring
    · intro σ hσ τ hτ
      rcases Finset.mem_image.mp hσ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hτ with ⟨q, hq, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [he_mul, he_mul, hs₁_comm p.1 hp1 q.1 hq1, hs₂_comm p.2 hp2 q.2 hq2]

private lemma closure_comm {G : Type*} [Group G] {s : Set G}
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x := by
  have h1 : ∀ x ∈ s, Subgroup.closure s ≤ Subgroup.centralizer {x} := fun x hx =>
    (Subgroup.closure_le _).mpr fun y hy z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact hcomm x hx y hy
  have h2 : Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure s : Set G) :=
    (Subgroup.closure_le _).mpr fun x hx y hy =>
      (h1 x hx hy x (Set.mem_singleton x)).symm
  intro x hx y hy
  exact h2 hy x hx

private lemma a_eq (n : ℕ) : a n = if n < 3 then 0 else g n - 1 := by
  split_ifs with hn
  · unfold a
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hs_empty : s = ∅ := by
      ext σ
      simp only [Finset.notMem_empty, iff_false]
      intro hσ
      obtain ⟨τ, hτ⟩ := hs.1 σ hσ
      exact hτ (perm_comm_of_lt_three n hn σ τ)
    simp [hs_empty]
  · push Not at hn
    apply le_antisymm
    · unfold a
      apply Finset.sup_le
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have h1_not_mem : (1 : Equiv.Perm (Fin n)) ∉ s := by
        intro h1
        obtain ⟨τ, hτ⟩ := hs.1 1 h1
        simp at hτ
      let H : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure (s : Set (Equiv.Perm (Fin n)))
      have hH_comm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x :=
        closure_comm (fun x hx y hy => hs.2 x hx y hy)
      classical
      have hle : s.card + 1 ≤ Fintype.card H := by
        have hsub : insert (1 : Equiv.Perm (Fin n)) s ⊆ Finset.univ.image (fun x : H => x.1) := by
          intro x hx
          rw [Finset.mem_image]
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact ⟨⟨1, H.one_mem⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨x, Subgroup.subset_closure hxs⟩, Finset.mem_univ _, rfl⟩
        calc
          s.card + 1 = (insert (1 : Equiv.Perm (Fin n)) s).card :=
            (Finset.card_insert_of_notMem h1_not_mem).symm
          _ ≤ (Finset.univ.image (fun x : H => x.1)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset H).card := Finset.card_image_le
          _ = Fintype.card H := Finset.card_univ
      have hcardH := card_abelian_subgroup_le H hH_comm
      rw [Fintype.card_fin] at hcardH
      omega
    · obtain ⟨s, hs_card, hs_comm⟩ := exists_comm_finset n
      let s' := s.erase 1
      have hs'_mem : s' ∈ (Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))).filter (fun t =>
          (∀ x ∈ t, ∃ h : Equiv.Perm (Fin n), x * h ≠ h * x) ∧
            ∀ x ∈ t, ∀ y ∈ t, x * y = y * x) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro x hx
          exact exists_noncomm_of_ne_one hn (Finset.ne_of_mem_erase hx)
        · intro x hx y hy
          exact hs_comm x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have h1 : g n - 1 ≤ s'.card := by
        rw [← hs_card]
        exact Finset.pred_card_le_card_erase
      exact h1.trans (Finset.le_sup (f := Finset.card) hs'_mem)

private lemma a_recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  have h1 : a n = g n - 1 := by rw [a_eq, if_neg (by omega)]
  have h2 : a (n - 1) = g (n - 1) - 1 := by rw [a_eq, if_neg (by omega)]
  have h3 : a (n - 3) = g (n - 3) - 1 := by rw [a_eq, if_neg (by omega)]
  have h4 : a (n - 4) = g (n - 4) - 1 := by rw [a_eq, if_neg (by omega)]
  have hg1 : g n = 3 * g (n - 3) := by
    have := g_add_three (n - 3) (by omega)
    rwa [show n - 3 + 3 = n by omega] at this
  have hg2 : g (n - 1) = 3 * g (n - 4) := by
    have := g_add_three (n - 4) (by omega)
    rwa [show n - 4 + 3 = n - 1 by omega] at this
  have hp1 := g_pos n
  have hp2 := g_pos (n - 1)
  have hp3 := g_pos (n - 3)
  have hp4 := g_pos (n - 4)
  rw [h1, h2, h3, h4]
  omega

private lemma coeff_X_pow_mul_eq (k n : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * F) =
      if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  by_cases h : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul]
  · rw [if_neg h, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    simp at hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

end OMA.S_oeis_a135908

open PowerSeries OMA.S_oeis_a135908 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135908.main := by
  refine ⟨a_recurrence, ?_⟩
  let F : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)
  have hlhs : F * ((X - 1) * (3 * X ^ 3 - 1)) =
      F - X ^ 1 * F - C (3 : ℤ) * (X ^ 3 * F) + C (3 : ℤ) * (X ^ 4 * F) := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : (-X ^ 3 * (3 * X ^ 3 - 2 * X ^ 2 - X - 2) : PowerSeries ℤ) =
      C (2 : ℤ) * X ^ 3 + X ^ 4 + C (2 : ℤ) * X ^ 5 - C (3 : ℤ) * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, F]
  by_cases hn : 7 < n
  · have hrec := a_recurrence n hn
    have hn1 : 1 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hne3 : n ≠ 3 := by omega
    have hne4 : n ≠ 4 := by omega
    have hne5 : n ≠ 5 := by omega
    have hne6 : n ≠ 6 := by omega
    simp only [hn1, hn3, hn4, hne3, hne4, hne5, hne6, ↓reduceIte, mul_zero, add_zero, sub_zero]
    omega
  · interval_cases n <;> simp [a_eq, g]
