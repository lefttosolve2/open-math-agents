import OMAStatements.S_mo_477522

open Polynomial OMA.S_mo_477522
open scoped BigOperators Polynomial

private def CoeffInterval (p : ℝ[X]) : Prop :=
  (∀ k, 0 ≤ p.coeff k) ∧ ∃ l u : ℕ, l ≤ u ∧ ∀ k, 0 < p.coeff k ↔ l ≤ k ∧ k ≤ u

private theorem interval_mul_linear {p : ℝ[X]} (hp : CoeffInterval p) {a : ℝ} (ha : 0 ≤ a) :
    CoeffInterval ((X + C a) * p) := by
  obtain ⟨h₀, l, u, hlu, hpos⟩ := hp
  have hfirst : (((X : ℝ[X]) + C a) * p).coeff 0 = a * p.coeff 0 := by
    simp [add_mul]
  have hsucc (k : ℕ) :
      (((X : ℝ[X]) + C a) * p).coeff (k + 1) = p.coeff k + a * p.coeff (k + 1) := by
    simp [add_mul, coeff_X_mul, coeff_C_mul]
  constructor
  · rintro (_ | k)
    · rw [hfirst]; exact mul_nonneg ha (h₀ _)
    · rw [hsucc]; exact add_nonneg (h₀ _) (mul_nonneg ha (h₀ _))
  · by_cases hz : a = 0
    · refine ⟨l + 1, u + 1, by omega, ?_⟩
      rintro (_ | k)
      · simp [hz]
      · rw [hsucc, hz, zero_mul, add_zero, hpos]
        omega
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      refine ⟨l, u + 1, by omega, ?_⟩
      rintro (_ | k)
      · rw [hfirst, mul_pos_iff_of_pos_left ha', hpos]
        omega
      · rw [hsucc]
        have hiff : 0 < p.coeff k + a * p.coeff (k + 1) ↔
            0 < p.coeff k ∨ 0 < a * p.coeff (k + 1) := by
          have h1 := h₀ k
          have h2 := mul_nonneg ha (h₀ (k + 1))
          constructor <;> intro h
          · by_contra! hh
            linarith
          · rcases h with h | h <;> linarith
        rw [hiff, mul_pos_iff_of_pos_left ha', hpos, hpos]
        omega

private theorem roots_nonpos {p : ℝ[X]} (hp : p ≠ 0) (hpos : ∀ k, 0 ≤ p.coeff k)
    {x : ℝ} (hx : x ∈ p.roots) : x ≤ 0 := by
  by_contra! h
  have hpv : 0 < p.eval x := by
    rw [eval_eq_sum_range]
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (hpos k) (pow_nonneg h.le _)
    · refine ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      apply mul_pos _ (pow_pos h _)
      exact lt_of_le_of_ne (hpos _) (Ne.symm (leadingCoeff_ne_zero.mpr hp))
  exact hpv.ne' ((mem_roots hp).mp hx)

private theorem interval_of_splits {p : ℝ[X]} (hp : p ≠ 0)
    (hpos : ∀ k, 0 ≤ p.coeff k) (hs : p.Splits) : CoeffInterval p := by
  have hlead : 0 < p.leadingCoeff :=
    lt_of_le_of_ne (hpos _) (Ne.symm (leadingCoeff_ne_zero.mpr hp))
  have hroots : ∀ t ∈ p.roots, t ≤ 0 := fun _ h => roots_nonpos hp hpos h
  have hmul (rs : Multiset ℝ) (hrs : ∀ t ∈ rs, t ≤ 0) :
      CoeffInterval ((rs.map fun t => X - C t).prod * C p.leadingCoeff) := by
    induction rs using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
      refine ⟨fun k => ?_, 0, 0, le_rfl, fun k => ?_⟩
      · cases k <;> simp [hlead.le]
      · cases k <;> simp [hlead]
    | cons t ts ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, sub_eq_add_neg, ← map_neg]
      exact interval_mul_linear (ih (fun t ht => hrs t (Multiset.mem_cons_of_mem ht)))
        (neg_nonneg.mpr (hrs t (Multiset.mem_cons_self _ _)))
  have hh := hmul p.roots hroots
  rwa [mul_comm, ← hs.eq_prod_roots] at hh

private theorem chosen_coeff (a : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    (chosen a s).coeff k = if k ∈ s then a k else 0 := by
  classical
  simp only [chosen, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : k ∈ s
  · rw [Finset.sum_eq_single k]
    · simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun hm => (hm h).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : b ≠ k := fun e => h (e ▸ hb)
    simp [Ne.symm hn]

theorem OMA.solution : type_of% @OMA.S_mo_477522.main := by
  classical
  intro n a ha _
  unfold options intervals
  symm
  refine Finset.card_bij (fun ij _ => Finset.Icc ij.1 ij.2) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    rcases h with ⟨⟨hi, hj⟩, hij, hs⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨i, by simp [hij]⟩, hs⟩
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hk).2.trans_lt hj)
  · rintro ⟨i, j⟩ hi ⟨l, u⟩ hu h
    simp only [Finset.mem_filter] at hi hu
    have h₁ := hi.2.1
    have h₂ := hu.2.1
    have hl : i = l := by
      have hm₁ : i ∈ Finset.Icc l u := h ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₁⟩
      have hm₂ : l ∈ Finset.Icc i j := h.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₂⟩
      exact le_antisymm (Finset.mem_Icc.mp hm₂).1 (Finset.mem_Icc.mp hm₁).1
    have hu' : j = u := by
      have hm₁ : j ∈ Finset.Icc l u := h ▸ Finset.mem_Icc.mpr ⟨h₁, le_rfl⟩
      have hm₂ : u ∈ Finset.Icc i j := h.symm ▸ Finset.mem_Icc.mpr ⟨h₂, le_rfl⟩
      exact le_antisymm (Finset.mem_Icc.mp hm₁).2 (Finset.mem_Icc.mp hm₂).2
    exact Prod.ext hl hu'
  · intro s hs
    obtain ⟨hsub, hne, hsplit⟩ := Finset.mem_filter.mp hs
    have hle (k : ℕ) (hk : k ∈ s) : k ≤ n := by
      have e := Finset.mem_range.mp (Finset.mem_powerset.mp hsub hk)
      omega
    have hnonneg (k : ℕ) : 0 ≤ (chosen a s).coeff k := by
      rw [chosen_coeff]
      split_ifs with hk
      · exact (ha k (hle k hk)).le
      · exact le_rfl
    have hiff (k : ℕ) : 0 < (chosen a s).coeff k ↔ k ∈ s := by
      rw [chosen_coeff]
      by_cases hk : k ∈ s <;> simp [hk, ha, hle]
    have hnonzero : chosen a s ≠ 0 := by
      obtain ⟨k, hk⟩ := hne
      intro e
      have h := (hiff k).mpr hk
      simp [e] at h
    obtain ⟨_, l, u, hlu, hu⟩ := interval_of_splits hnonzero hnonneg hsplit
    have he : Finset.Icc l u = s := by
      ext k
      rw [Finset.mem_Icc, ← hu, hiff]
    have hu' : u ∈ s := he ▸ Finset.mem_Icc.mpr ⟨hlu, le_rfl⟩
    refine ⟨(l, u), ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hle u hu'; omega, by have := hle u hu'; omega⟩, hlu, he.symm ▸ hsplit⟩
