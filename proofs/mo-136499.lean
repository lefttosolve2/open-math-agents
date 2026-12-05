import OMAStatements.S_mo_136499

namespace OMA.P_mo_136499

open scoped BigOperators

private lemma multiset_sum_eq (m : Multiset ℕ) :
    ∑ k ∈ m.toFinset, k * m.count k = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp [ha]
      have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [hto, ← Finset.add_sum_erase _ _ ha_mem, Multiset.sum_cons]
      have hrest : ∑ x ∈ s.toFinset.erase a, x * (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, x * s.count x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest, Multiset.count_cons_self]
      have ih' : a * s.count a + ∑ x ∈ s.toFinset.erase a, x * s.count x = s.sum := by
        rw [Finset.add_sum_erase s.toFinset (fun x => x * s.count x) ha_mem]
        exact ih
      linarith
    · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp
      have ha_nmem : a ∉ s.toFinset := by simpa using ha
      rw [hto, Finset.sum_insert ha_nmem, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, mul_one]
      have hrest : ∑ x ∈ s.toFinset, x * (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset, x * s.count x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha_nmem (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest, ih]

private lemma multiset_prod_eq (m : Multiset ℕ) :
    ∏ k ∈ m.toFinset, k ^ m.count k = m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp [ha]
      have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [hto, ← Finset.mul_prod_erase _ _ ha_mem, Multiset.prod_cons]
      have hrest : ∏ x ∈ s.toFinset.erase a, x ^ (a ::ₘ s).count x =
          ∏ x ∈ s.toFinset.erase a, x ^ s.count x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest, Multiset.count_cons_self, pow_succ', mul_assoc]
      have ih' : a ^ s.count a * ∏ x ∈ s.toFinset.erase a, x ^ s.count x = s.prod := by
        rw [Finset.mul_prod_erase s.toFinset (fun x => x ^ s.count x) ha_mem]
        exact ih
      rw [ih']
    · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp
      have ha_nmem : a ∉ s.toFinset := by simpa using ha
      rw [hto, Finset.prod_insert ha_nmem, Multiset.prod_cons, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, pow_one]
      have hrest : ∏ x ∈ s.toFinset, x ^ (a ::ₘ s).count x =
          ∏ x ∈ s.toFinset, x ^ s.count x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha_nmem (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest, ih]

private lemma multiset_eq_replicate {α : Type*} {m : Multiset α} {a : α}
    (h : ∀ x ∈ m, x = a) : m = Multiset.replicate m.card a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : x = a := h x (Multiset.mem_cons_self x s)
    have hs : ∀ y ∈ s, y = a := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hih := ih hs
    rw [Multiset.card_cons]
    conv_lhs => rw [hx, hih]
    rfl

private lemma pow_mul_fac_dvd_mul_fac {k : ℕ} (hk : 0 < k) (c : ℕ) :
    k ^ c * c.factorial ∣ (k * c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hpos : 0 < k * (c + 1) := mul_pos hk (Nat.succ_pos c)
    have hle : k * c ≤ k * (c + 1) - 1 := by
      have : k * (c + 1) = k * c + k := by ring
      omega
    have hfac1 : (k * c).factorial ∣ (k * (c + 1) - 1).factorial :=
      Nat.factorial_dvd_factorial hle
    have hfac2 : (k * (c + 1)).factorial = (k * (c + 1)) * (k * (c + 1) - 1).factorial := by
      simpa using (Nat.mul_factorial_pred hpos.ne').symm
    have hdvd : (k ^ c * c.factorial) * (k * (c + 1)) ∣
        (k * (c + 1) - 1).factorial * (k * (c + 1)) :=
      mul_dvd_mul (ih.trans hfac1) dvd_rfl
    have hL : (k ^ c * c.factorial) * (k * (c + 1)) = k ^ (c + 1) * (c + 1).factorial := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    have hR : (k * (c + 1) - 1).factorial * (k * (c + 1)) = (k * (c + 1)).factorial := by
      rw [mul_comm, ← hfac2]
    rwa [hL, hR] at hdvd

private lemma weight_denom_dvd_factorial {n : ℕ} (p : Nat.Partition n) :
    (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial) ∣ n.factorial := by
  have hdvd1 :
      (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial) ∣
        ∏ k ∈ p.parts.toFinset, (k * p.parts.count k).factorial := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun k hk => ?_
    have hk_pos : 0 < k := p.parts_pos (Multiset.mem_toFinset.mp hk)
    exact pow_mul_fac_dvd_mul_fac hk_pos (p.parts.count k)
  have hdvd2 :
      (∏ k ∈ p.parts.toFinset, (k * p.parts.count k).factorial) ∣ n.factorial := by
    refine ⟨Nat.multinomial p.parts.toFinset (fun k => k * p.parts.count k), ?_⟩
    rw [Nat.multinomial_spec, multiset_sum_eq, p.parts_sum]
  exact hdvd1.trans hdvd2

private noncomputable def fullCycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro i hi
    rw [Multiset.mem_add] at hi
    rcases hi with hi | hi
    · rw [Equiv.Perm.mem_cycleType_iff] at hi
      rcases hi with ⟨c, _, _, _, hc, rfl⟩
      exact Finset.card_pos.mpr hc.nonempty_support
    · rw [(Multiset.mem_replicate.mp hi).2]
      norm_num
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.cycleType.sum ≤ n := by
      rw [Equiv.Perm.sum_cycleType]
      simpa using (Finset.card_le_univ σ.support)
    omega

private lemma cycleType_eq_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (fullCycleType σ).parts.filter (fun k => 1 < k) = σ.cycleType := by
  simp only [fullCycleType, Multiset.filter_add]
  have h1 : σ.cycleType.filter (fun k => 1 < k) = σ.cycleType := by
    rw [Multiset.filter_eq_self]
    intro a ha
    rw [Equiv.Perm.mem_cycleType_iff] at ha
    rcases ha with ⟨c, _, _, _, hc, rfl⟩
    exact Nat.lt_of_lt_of_le (by norm_num) hc.two_le_card_support
  have h2 : (Multiset.replicate (n - σ.cycleType.sum) 1).filter (fun k => 1 < k) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [(Multiset.mem_replicate.mp ha).2]
    decide
  rw [h1, h2, add_zero]

private lemma fullCycleType_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Nat.Partition n) :
    fullCycleType σ = p ↔ σ.cycleType = p.parts.filter (fun k => 1 < k) := by
  constructor
  · rintro rfl
    exact (cycleType_eq_filter σ).symm
  · intro h
    ext1
    have hp := (Multiset.filter_add_not (fun k : ℕ => 1 < k) p.parts).symm
    have hones : p.parts.filter (fun k : ℕ => ¬ 1 < k) =
        Multiset.replicate (p.parts.filter (fun k : ℕ => ¬ 1 < k)).card 1 := by
      refine multiset_eq_replicate fun x hx => ?_
      rw [Multiset.mem_filter] at hx
      have hx_pos := p.parts_pos hx.1
      omega
    have hcard : (p.parts.filter (fun k : ℕ => ¬ 1 < k)).card = n - σ.cycleType.sum := by
      have hsum := congrArg Multiset.sum hp
      rw [p.parts_sum, Multiset.sum_add, ← h, hones, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hsum
      omega
    rw [hp, ← h, hones, hcard]
    rfl

private lemma card_fullCycleType_eq {n : ℕ} (p : Nat.Partition n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p)).card : ℚ) =
      (n.factorial : ℚ) * OMA.S_mo_136499.cycleTypeWeight p := by
  let m := p.parts.filter (fun k : ℕ => 1 < k)
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullCycleType σ = p) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fullCycleType_eq_iff σ p
  rw [hfilt]
  have hcard := Equiv.Perm.card_of_cycleType (Fin n) m
  have hm_sum : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← p.parts_sum]
    rcases Multiset.le_iff_exists_add.mp (Multiset.filter_le (fun k : ℕ => 1 < k) p.parts) with ⟨d, hd⟩
    conv_rhs => rw [hd, Multiset.sum_add]
    dsimp only [m]
    omega
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha => by
    rw [Multiset.mem_filter] at ha
    have ha_pos := p.parts_pos ha.1
    omega
  have hcard_finset : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m)).card =
      n.factorial /
        ((n - m.sum).factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial) := by
    rw [if_pos ⟨hm_sum, hm_ge2⟩, Fintype.card_fin] at hcard
    rw [← hcard]
  have hp_decomp : p.parts = m + Multiset.replicate (p.parts.count 1) 1 := by
    have hp := (Multiset.filter_add_not (fun k : ℕ => 1 < k) p.parts).symm
    have h1 : p.parts.filter (fun k : ℕ => ¬ 1 < k) = Multiset.replicate (p.parts.count 1) 1 := by
      have hrep : p.parts.filter (fun k : ℕ => ¬ 1 < k) =
          Multiset.replicate (p.parts.filter (fun k : ℕ => ¬ 1 < k)).card 1 := by
        refine multiset_eq_replicate fun x hx => ?_
        rw [Multiset.mem_filter] at hx
        have hx_pos := p.parts_pos hx.1
        omega
      have hcnt : (p.parts.filter (fun k : ℕ => ¬ 1 < k)).card = p.parts.count 1 := by
        have hc : (p.parts.filter (fun k : ℕ => ¬ 1 < k)).count 1 = p.parts.count 1 :=
          Multiset.count_filter_of_pos (by decide : ¬ 1 < 1)
        conv_lhs at hc => rw [hrep]
        simpa using hc
      rwa [hcnt] at hrep
    rwa [h1] at hp
  have hn_sub : n - m.sum = p.parts.count 1 := by
    have hsum := congrArg Multiset.sum hp_decomp
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    omega
  have hm_prod : m.prod = ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k := by
    rw [multiset_prod_eq p.parts, hp_decomp, Multiset.prod_add, Multiset.prod_replicate,
      one_pow, mul_one]
  have hm_fac : (p.parts.count 1).factorial * ∏ k ∈ m.toFinset, (m.count k).factorial =
      ∏ k ∈ p.parts.toFinset, (p.parts.count k).factorial := by
    have h1_nmem : 1 ∉ m.toFinset := by
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      intro h
      omega
    have hm_count : ∀ k ∈ m.toFinset, m.count k = p.parts.count k := fun k hk => by
      have hk1 : 1 < k := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hk)).2
      rw [Multiset.count_filter_of_pos hk1]
    have hprod_m : ∏ k ∈ m.toFinset, (m.count k).factorial =
        ∏ k ∈ m.toFinset, (p.parts.count k).factorial :=
      Finset.prod_congr rfl fun k hk => by rw [hm_count k hk]
    rw [hprod_m]
    by_cases h1p : 1 ∈ p.parts.toFinset
    · have hto : p.parts.toFinset = insert 1 m.toFinset := by
        ext k
        dsimp only [m]
        simp only [Multiset.mem_toFinset, Finset.mem_insert, Multiset.mem_filter]
        constructor
        · intro hk
          by_cases hk1 : k = 1
          · exact Or.inl hk1
          · right
            have hpos := p.parts_pos hk
            exact ⟨hk, by omega⟩
        · rintro (rfl | ⟨hk, _⟩)
          · exact Multiset.mem_toFinset.mp h1p
          · exact hk
      rw [hto, Finset.prod_insert h1_nmem]
    · have hcnt0 : p.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h1p)
      have hto : p.parts.toFinset = m.toFinset := by
        ext k
        dsimp only [m]
        simp only [Multiset.mem_toFinset, Multiset.mem_filter]
        constructor
        · intro hk
          have hk1 : k ≠ 1 := fun heq => h1p (Multiset.mem_toFinset.mpr (heq ▸ hk))
          have hpos := p.parts_pos hk
          exact ⟨hk, by omega⟩
        · exact fun hk => hk.1
      rw [hcnt0, Nat.factorial_zero, one_mul, hto]
  let z : ℕ := ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial
  have hz_eq : (n - m.sum).factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial = z := by
    rw [hn_sub, hm_prod]
    calc
      (p.parts.count 1).factorial * (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k) *
          ∏ k ∈ m.toFinset, (m.count k).factorial
        = (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k) *
            ((p.parts.count 1).factorial * ∏ k ∈ m.toFinset, (m.count k).factorial) := by ring
      _ = (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k) *
            ∏ k ∈ p.parts.toFinset, (p.parts.count k).factorial := by rw [hm_fac]
      _ = z := (Finset.prod_mul_distrib).symm
  have hz_dvd : z ∣ n.factorial := weight_denom_dvd_factorial p
  have hz_pos : 0 < z := by
    refine Finset.prod_pos fun k hk => mul_pos ?_ (Nat.factorial_pos _)
    exact pow_pos (p.parts_pos (Multiset.mem_toFinset.mp hk)) _
  rw [hcard_finset, hz_eq, Nat.cast_div hz_dvd (Nat.cast_ne_zero.mpr hz_pos.ne')]
  simp [OMA.S_mo_136499.cycleTypeWeight, z, div_eq_mul_inv]

private lemma cycle_invariant_sub {n : ℕ} {σ c : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    (hc : c ∈ σ.cycleFactorsFinset) (hA : A.image σ = A) {x : Fin n}
    (hx_supp : x ∈ c.support) (hxA : x ∈ A) : c.support ⊆ A := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc
  rcases hc with ⟨hc_cyc, hc_eq⟩
  intro y hy_supp
  have hsame : c.SameCycle x y :=
    hc_cyc.sameCycle (Equiv.Perm.mem_support.mp hx_supp) (Equiv.Perm.mem_support.mp hy_supp)
  obtain ⟨k, _, _, hk⟩ := hsame.exists_pow_eq
  have hpow : ∀ t : ℕ, (c ^ t) x ∈ c.support ∧ (c ^ t) x ∈ A := by
    intro t
    induction t with
    | zero => exact ⟨hx_supp, hxA⟩
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hc_mem : c ((c ^ t) x) ∈ c.support :=
        Equiv.Perm.mem_support.mpr (fun heq => by
          have := c.injective heq
          exact Equiv.Perm.mem_support.mp ih.1 this)
      have hσ_mem : σ ((c ^ t) x) ∈ A := by
        rw [← hA]
        exact Finset.mem_image_of_mem σ ih.2
      rw [hc_eq _ ih.1] at hc_mem ⊢
      exact ⟨hc_mem, hσ_mem⟩
  rw [← hk]
  exact (hpow k).2

private lemma cycle_supports_disjoint {n : ℕ} {σ c₁ c₂ : Equiv.Perm (Fin n)}
    (hc₁ : c₁ ∈ σ.cycleFactorsFinset) (hc₂ : c₂ ∈ σ.cycleFactorsFinset) (hne : c₁ ≠ c₂) :
    Disjoint c₁.support c₂.support := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  have hc₁' := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁)
  have hc₂' := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂)
  have hpow : ∀ t : ℕ, (c₁ ^ t) x ∈ c₁.support ∧ (c₁ ^ t) x ∈ c₂.support ∧ (c₁ ^ t) x = (c₂ ^ t) x := by
    intro t
    induction t with
    | zero => exact ⟨hx₁, hx₂, rfl⟩
    | succ t ih =>
      simp_rw [pow_succ', Equiv.Perm.mul_apply]
      have h1 : c₁ ((c₁ ^ t) x) ∈ c₁.support :=
        Equiv.Perm.mem_support.mpr fun h0 =>
          Equiv.Perm.mem_support.mp ih.1 (c₁.injective h0)
      have h2 : c₂ ((c₂ ^ t) x) ∈ c₂.support :=
        Equiv.Perm.mem_support.mpr fun h0 =>
          Equiv.Perm.mem_support.mp (ih.2.2 ▸ ih.2.1) (c₂.injective h0)
      have heq_step : c₁ ((c₁ ^ t) x) = c₂ ((c₂ ^ t) x) := by
        rw [hc₁'.2 _ ih.1, ← ih.2.2, hc₂'.2 _ ih.2.1]
      rw [heq_step] at h1 ⊢
      exact ⟨h1, h2, rfl⟩
  have hsupp_eq : c₁.support = c₂.support := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, _, _, hk⟩ := (hc₁'.1.sameCycle (Equiv.Perm.mem_support.mp hx₁)
        (Equiv.Perm.mem_support.mp hy)).exists_pow_eq
      rw [← hk]
      exact (hpow k).2.1
    · intro hy
      obtain ⟨k, _, _, hk⟩ := (hc₂'.1.sameCycle (Equiv.Perm.mem_support.mp hx₂)
        (Equiv.Perm.mem_support.mp hy)).exists_pow_eq
      rw [← hk, ← (hpow k).2.2]
      exact (hpow k).1
  ext y
  by_cases hy : y ∈ c₁.support
  · rw [hc₁'.2 y hy, hc₂'.2 y (hsupp_eq ▸ hy)]
  · have hy2 : y ∉ c₂.support := hsupp_eq ▸ hy
    rw [Equiv.Perm.notMem_support.mp hy, Equiv.Perm.notMem_support.mp hy2]

private lemma biUnion_cycleSupports_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.cycleFactorsFinset.biUnion Equiv.Perm.support = σ.support := by
  have hsub : σ.cycleFactorsFinset.biUnion Equiv.Perm.support ⊆ σ.support := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨c, hc, hxc⟩
    have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
    rw [Equiv.Perm.mem_support, ← hc'.2 x hxc]
    exact Equiv.Perm.mem_support.mp hxc
  have hdisj : (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      Equiv.Perm.support := fun c₁ hc₁ c₂ hc₂ hne => cycle_supports_disjoint hc₁ hc₂ hne
  have hcard : (σ.cycleFactorsFinset.biUnion Equiv.Perm.support).card = σ.support.card := by
    rw [Finset.card_biUnion hdisj, ← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def]
    simp
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

private lemma fixed_subset_exists_subsum {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : ℕ) :
    (∃ A : Finset (Fin n), A.image σ = A ∧ A.card = s) ↔
      ∃ m : Multiset ℕ, m ≤ (fullCycleType σ).parts ∧ m.sum = s := by
  constructor
  · rintro ⟨A, hA_inv, rfl⟩
    let S := σ.cycleFactorsFinset.filter (fun c => ∃ x ∈ c.support, x ∈ A)
    let F := A.filter (fun x => σ x = x)
    have hdisjS : (S : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support :=
      fun c₁ hc₁ c₂ hc₂ hne =>
        cycle_supports_disjoint (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne
    have hS_sub : S.biUnion Equiv.Perm.support ⊆ A := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨c, hc, hxc⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨y, hy_supp, hyA⟩
      exact cycle_invariant_sub (Finset.mem_filter.mp hc).1 hA_inv hy_supp hyA hxc
    have hA_eq : A = S.biUnion Equiv.Perm.support ∪ F := by
      ext x
      constructor
      · intro hxA
        by_cases hx_fix : σ x = x
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, hx_fix⟩)
        · rw [Finset.mem_union]
          left
          have hx_supp : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx_fix
          rw [← biUnion_cycleSupports_eq σ, Finset.mem_biUnion] at hx_supp
          rcases hx_supp with ⟨c, hc, hxc⟩
          exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, x, hxc, hxA⟩, hxc⟩
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hS_sub hx
        · exact (Finset.mem_filter.mp hx).1
    have hSF_disj : Disjoint (S.biUnion Equiv.Perm.support) F := by
      rw [Finset.disjoint_left]
      intro x hxS hxF
      rw [Finset.mem_biUnion] at hxS
      rcases hxS with ⟨c, hc, hxc⟩
      have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_filter.mp hc).1
      have hx_fix : σ x = x := (Finset.mem_filter.mp hxF).2
      rw [← hc'.2 x hxc] at hx_fix
      exact Equiv.Perm.mem_support.mp hxc hx_fix
    have hF_le : F.card ≤ n - σ.cycleType.sum := by
      have hsubF : F ⊆ Finset.univ.filter (fun x => σ x = x) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcard_fix : (Finset.univ.filter (fun x => σ x = x)).card = n - σ.support.card := by
        have hcomp : Finset.univ.filter (fun x => σ x = x) = σ.supportᶜ := by
          ext x
          simp [Equiv.Perm.mem_support]
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
      rw [Equiv.Perm.sum_cycleType, ← hcard_fix]
      exact Finset.card_le_card hsubF
    refine ⟨S.val.map (Finset.card ∘ Equiv.Perm.support) + Multiset.replicate F.card 1, ?_, ?_⟩
    · refine add_le_add ?_ ?_
      · rw [Equiv.Perm.cycleType_def]
        exact Multiset.map_le_map ((Multiset.le_iff_subset S.nodup).mpr fun c hc => by
          change c ∈ S at hc
          dsimp only [S] at hc
          exact (Finset.mem_filter.mp hc).1)
      · rw [Multiset.le_iff_exists_add]
        refine ⟨Multiset.replicate (n - σ.cycleType.sum - F.card) 1, ?_⟩
        rw [← Multiset.replicate_add]
        congr 1
        omega
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have hsum_S : (S.val.map (Finset.card ∘ Equiv.Perm.support)).sum =
          (S.biUnion Equiv.Perm.support).card := by
        rw [Finset.card_biUnion hdisjS]
        simp
      rw [hsum_S, hA_eq, Finset.card_union_of_disjoint hSF_disj]
  · rintro ⟨m, hm_le, rfl⟩
    let m₁ := m.filter (fun k => 1 < k)
    let m₂ := m.filter (fun k => ¬ 1 < k)
    have hm_split : m = m₁ + m₂ := (Multiset.filter_add_not (fun k : ℕ => 1 < k) m).symm
    have hm₁_le : m₁ ≤ σ.cycleType := by
      calc
        m₁ ≤ (fullCycleType σ).parts.filter (fun k => 1 < k) :=
          Multiset.filter_le_filter _ hm_le
        _ = σ.cycleType := cycleType_eq_filter σ
    have hm₂_le : m₂ ≤ Multiset.replicate (n - σ.cycleType.sum) 1 := by
      have hfilt : (fullCycleType σ).parts.filter (fun k => ¬ 1 < k) =
          Multiset.replicate (n - σ.cycleType.sum) 1 := by
        simp only [fullCycleType, Multiset.filter_add]
        have h1 : σ.cycleType.filter (fun k => ¬ 1 < k) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro a ha
          rw [Equiv.Perm.mem_cycleType_iff] at ha
          rcases ha with ⟨c, _, _, _, hc, rfl⟩
          exact not_not.mpr (Nat.lt_of_lt_of_le (by norm_num) hc.two_le_card_support)
        have h2 : (Multiset.replicate (n - σ.cycleType.sum) 1).filter (fun k => ¬ 1 < k) =
            Multiset.replicate (n - σ.cycleType.sum) 1 := by
          rw [Multiset.filter_eq_self]
          intro a ha
          rw [(Multiset.mem_replicate.mp ha).2]
          decide
        rw [h1, h2, zero_add]
      rw [← hfilt]
      exact Multiset.filter_le_filter _ hm_le
    have hex_sub_multiset : ∀ (f : Equiv.Perm (Fin n) → ℕ)
        (t : Multiset (Equiv.Perm (Fin n))) (k : Multiset ℕ),
        k ≤ t.map f → ∃ s : Multiset (Equiv.Perm (Fin n)), s ≤ t ∧ s.map f = k := by
      intro f t k hk
      induction k using Multiset.induction_on generalizing t with
      | empty => exact ⟨0, Multiset.zero_le _, by simp⟩
      | cons a k ih =>
        have ha_mem : a ∈ t.map f := Multiset.mem_of_le hk (Multiset.mem_cons_self a k)
        rcases Multiset.mem_map.mp ha_mem with ⟨x, hx_mem, hfx⟩
        have hk' : k ≤ (t.erase x).map f := by
          have ht_map : a ::ₘ (t.erase x).map f = t.map f := by
            conv_rhs => rw [← Multiset.cons_erase hx_mem]
            simp [hfx]
          rw [← ht_map] at hk
          rw [Multiset.le_iff_count] at hk ⊢
          intro y
          have hy := hk y
          by_cases hya : y = a
          · subst hya
            simp only [Multiset.count_cons_self] at hy
            omega
          · simp only [Multiset.count_cons_of_ne hya] at hy
            exact hy
        obtain ⟨s, hs_le, hs_map⟩ := ih (t.erase x) hk'
        refine ⟨x ::ₘ s, ?_, by simp [hfx, hs_map]⟩
        rw [← Multiset.cons_erase hx_mem]
        exact Multiset.cons_le_cons x hs_le
    rw [Equiv.Perm.cycleType_def] at hm₁_le
    obtain ⟨S_m, hSm_le, hSm_map⟩ :=
      hex_sub_multiset (Finset.card ∘ Equiv.Perm.support) σ.cycleFactorsFinset.val m₁ hm₁_le
    have hSm_nodup : S_m.Nodup := Multiset.nodup_of_le hSm_le σ.cycleFactorsFinset.nodup
    let S : Finset (Equiv.Perm (Fin n)) := ⟨S_m, hSm_nodup⟩
    have hS_sub : S ⊆ σ.cycleFactorsFinset := fun c hc => by
      change c ∈ S_m at hc
      exact Multiset.subset_of_le hSm_le hc
    have hm₂_card : m₂.card ≤ n - σ.cycleType.sum := by
      have := Multiset.card_le_card hm₂_le
      simpa using this
    have hm₂_sum : m₂.sum = m₂.card := by
      have hrep : m₂ = Multiset.replicate m₂.card 1 :=
        multiset_eq_replicate fun x hx =>
          (Multiset.mem_replicate.mp (Multiset.subset_of_le hm₂_le hx)).2
      conv_lhs => rw [hrep]
      simp
    have hcard_fix : m₂.card ≤ (Finset.univ.filter (fun x : Fin n => σ x = x)).card := by
      have hcomp : Finset.univ.filter (fun x : Fin n => σ x = x) = σ.supportᶜ := by
        ext x
        simp [Equiv.Perm.mem_support]
      rw [hcomp, Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType]
      exact hm₂_card
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hcard_fix
    let A : Finset (Fin n) := S.biUnion Equiv.Perm.support ∪ F
    have hdisjS : (S : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support :=
      fun c₁ hc₁ c₂ hc₂ hne => cycle_supports_disjoint (hS_sub hc₁) (hS_sub hc₂) hne
    have hSF_disj : Disjoint (S.biUnion Equiv.Perm.support) F := by
      rw [Finset.disjoint_left]
      intro x hxS hxF
      rw [Finset.mem_biUnion] at hxS
      rcases hxS with ⟨c, hc, hxc⟩
      have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hS_sub hc)
      have hx_fix : σ x = x := (Finset.mem_filter.mp (hF_sub hxF)).2
      rw [← hc'.2 x hxc] at hx_fix
      exact Equiv.Perm.mem_support.mp hxc hx_fix
    refine ⟨A, ?_, ?_⟩
    · have hS_inv : ∀ c ∈ S, c.support.image σ = c.support := fun c hc => by
        have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hS_sub hc)
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [← hc'.2 x hx]
          exact Equiv.Perm.mem_support.mpr fun h0 =>
            Equiv.Perm.mem_support.mp hx (c.injective h0)
        · rw [Finset.card_image_of_injective _ σ.injective]
      have hF_inv : F.image σ = F := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hyF, rfl⟩
          have hy_fix : σ y = y := (Finset.mem_filter.mp (hF_sub hyF)).2
          rwa [hy_fix]
        · intro hxF
          exact ⟨x, hxF, (Finset.mem_filter.mp (hF_sub hxF)).2⟩
      dsimp only [A]
      have hbi : (S.biUnion Equiv.Perm.support).image σ = S.biUnion Equiv.Perm.support := by
        ext x
        simp only [Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro ⟨y, ⟨c, hc, hyc⟩, rfl⟩
          refine ⟨c, hc, ?_⟩
          rw [← hS_inv c hc]
          exact Finset.mem_image_of_mem σ hyc
        · rintro ⟨c, hc, hxc⟩
          have hx_im : x ∈ c.support.image σ := (hS_inv c hc).symm ▸ hxc
          rcases Finset.mem_image.mp hx_im with ⟨y, hyc, rfl⟩
          exact ⟨y, ⟨c, hc, hyc⟩, rfl⟩
      rw [Finset.image_union, hbi, hF_inv]
    · dsimp only [A]
      rw [Finset.card_union_of_disjoint hSF_disj, Finset.card_biUnion hdisjS, hF_card, ← hm₂_sum]
      have hsum_S : ∑ c ∈ S, c.support.card = m₁.sum := by
        have h : (S.val.map (Finset.card ∘ Equiv.Perm.support)).sum = m₁.sum := by
          rw [hSm_map]
        simpa [S] using h
      rw [hsum_S, ← Multiset.sum_add, ← hm_split]

private lemma shareFixedSize_iff_shareSubsum {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    OMA.S_mo_136499.ShareFixedSize σ τ ↔
      OMA.S_mo_136499.ShareSubsum (fullCycleType σ) (fullCycleType τ) := by
  constructor
  · rintro ⟨A, B, hA, hB, hA_pos, hA_lt, hAB⟩
    obtain ⟨mA, hmA_le, hmA_sum⟩ := (fixed_subset_exists_subsum σ A.card).mp ⟨A, hA, rfl⟩
    obtain ⟨mB, hmB_le, hmB_sum⟩ := (fixed_subset_exists_subsum τ B.card).mp ⟨B, hB, rfl⟩
    exact ⟨mA, mB, hmA_le, hmB_le, by omega, by omega, by omega⟩
  · rintro ⟨mA, mB, hmA_le, hmB_le, hmA_pos, hmA_lt, hmAB⟩
    obtain ⟨A, hA, hAc⟩ := (fixed_subset_exists_subsum σ mA.sum).mpr ⟨mA, hmA_le, rfl⟩
    obtain ⟨B, hB, hBc⟩ := (fixed_subset_exists_subsum τ mB.sum).mpr ⟨mB, hmB_le, rfl⟩
    exact ⟨A, B, hA, hB, by omega, by omega, by omega⟩

end OMA.P_mo_136499

open scoped BigOperators

/-- Proof of the exact partition-weighted cycle-type formula for two independent uniform
random permutations sharing no nontrivial invariant subset cardinality. -/
theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n _
  classical
  let goodSet : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun pair => ¬ OMA.S_mo_136499.ShareFixedSize pair.1 pair.2)
  have hcard_eq :
      Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ¬ OMA.S_mo_136499.ShareFixedSize pair.1 pair.2 } = goodSet.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  have hfib :
      goodSet.card = ∑ pq : Nat.Partition n × Nat.Partition n,
        (goodSet.filter (fun pair =>
          (OMA.P_mo_136499.fullCycleType pair.1, OMA.P_mo_136499.fullCycleType pair.2) = pq)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hterm : ∀ p q : Nat.Partition n,
      (goodSet.filter (fun pair =>
        (OMA.P_mo_136499.fullCycleType pair.1, OMA.P_mo_136499.fullCycleType pair.2) = (p, q))).card =
      if OMA.S_mo_136499.ShareSubsum p q then 0 else
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => OMA.P_mo_136499.fullCycleType σ = p)).card *
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => OMA.P_mo_136499.fullCycleType τ = q)).card := by
    intro p q
    by_cases hsh : OMA.S_mo_136499.ShareSubsum p q
    · rw [if_pos hsh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro pair hp
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro heq
      have h1 : OMA.P_mo_136499.fullCycleType pair.1 = p := (Prod.ext_iff.mp heq).1
      have h2 : OMA.P_mo_136499.fullCycleType pair.2 = q := (Prod.ext_iff.mp heq).2
      apply hp
      rw [OMA.P_mo_136499.shareFixedSize_iff_shareSubsum, h1, h2]
      exact hsh
    · rw [if_neg hsh]
      have hset : goodSet.filter (fun pair =>
          (OMA.P_mo_136499.fullCycleType pair.1, OMA.P_mo_136499.fullCycleType pair.2) = (p, q)) =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => OMA.P_mo_136499.fullCycleType σ = p)) ×ˢ
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => OMA.P_mo_136499.fullCycleType τ = q)) := by
        ext pair
        simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Prod.ext_iff]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          rw [OMA.P_mo_136499.shareFixedSize_iff_shareSubsum, h1, h2]
          exact hsh
      rw [hset, Finset.card_product]
  rw [hfib, Fintype.sum_prod_type]
  simp_rw [hterm, Nat.cast_sum, Finset.sum_div, OMA.S_mo_136499.partitionProbability]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hsh : OMA.S_mo_136499.ShareSubsum p q
  · simp [hsh]
  · simp only [if_neg hsh, Nat.cast_mul]
    rw [OMA.P_mo_136499.card_fullCycleType_eq p, OMA.P_mo_136499.card_fullCycleType_eq q]
    have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    field_simp [hfac_ne]

