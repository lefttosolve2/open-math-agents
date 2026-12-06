import OMAStatements.S_mo_338247

open Filter Topology

namespace OMA.S_mo_338247

/-- number of residues u mod m with u and n - u units -/
noncomputable def gU (n m : ℕ) : ℕ :=
  Nat.card {u : ZMod m // IsUnit u ∧ IsUnit ((n : ZMod m) - u)}

lemma gU_mul (n m₁ m₂ : ℕ) (h : m₁.Coprime m₂) :
    gU n (m₁ * m₂) = gU n m₁ * gU n m₂ := by
  unfold gU
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.trans ?_ Equiv.subtypeProdEquivProd
  refine (ZMod.chineseRemainder h).toEquiv.subtypeEquiv ?_
  intro u
  have e1 : IsUnit ((ZMod.chineseRemainder h) u) ↔ IsUnit u :=
    MulEquiv.isUnit_map (ZMod.chineseRemainder h).toMulEquiv
  have e2 : IsUnit ((ZMod.chineseRemainder h) ((n : ZMod (m₁ * m₂)) - u)) ↔
      IsUnit ((n : ZMod (m₁ * m₂)) - u) :=
    MulEquiv.isUnit_map (ZMod.chineseRemainder h).toMulEquiv
  rw [← e1, ← e2, map_sub, map_natCast, Prod.isUnit_iff, Prod.isUnit_iff]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_natCast, Prod.snd_natCast]
  tauto

lemma gU_prime (n p : ℕ) (hp : p.Prime) :
    gU n p = p - (if p ∣ n then 1 else 2) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold gU
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun u : ZMod p => IsUnit u ∧ IsUnit ((n : ZMod p) - u)) =
      Finset.univ \ {0, (n : ZMod p)} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, isUnit_iff_ne_zero, sub_ne_zero]
    tauto
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  congr 1
  split_ifs with hd
  · have : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
    rw [this]; simp
  · have : (n : ZMod p) ≠ 0 := fun h0 => hd ((ZMod.natCast_eq_zero_iff n p).mp h0)
    rw [Finset.card_pair (Ne.symm this)]


lemma gU_one (n : ℕ) : gU n 1 = 1 := by
  unfold gU
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, ?_, ?_⟩⟩⟩ <;>
    exact isUnit_of_subsingleton _

lemma gU_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    gU n (∏ p ∈ s, p) = ∏ p ∈ s, (p - (if p ∣ n then 1 else 2)) := by
  induction s using Finset.induction_on with
  | empty => simp [gU_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpa (hs' q hq)).mpr (fun h => ha (h ▸ hq))
    rw [gU_mul n _ _ hcop, gU_prime n a hpa, ih hs']

lemma primesThrough_prime {z p : ℕ} (h : p ∈ primesThrough z) : p.Prime := by
  unfold primesThrough at h; exact (Finset.mem_filter.mp h).2

lemma cutoff_spec (n : ℕ) (hn : 2 ≤ n) :
    (cutoff n).Prime ∧ primorial (cutoff n) ≤ n ∧ cutoff n ≤ n := by
  have hne : ((primesThrough n).filter fun p => primorial p ≤ n).Nonempty := by
    refine ⟨2, ?_⟩
    have h2 : primorial 2 = 2 := by decide
    simp only [Finset.mem_filter, primesThrough, Finset.mem_range]
    exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  have hc : cutoff n = p := by unfold cutoff; rw [hsup]; rfl
  rw [hc]
  simp only [Finset.mem_filter, primesThrough, Finset.mem_range] at hp
  exact ⟨hp.1.2, hp.2, by omega⟩

lemma primorial_ne_zero (z : ℕ) : primorial z ≠ 0 := by
  unfold primorial
  rw [Finset.prod_ne_zero_iff]
  intro p hp; exact (primesThrough_prime hp).ne_zero

lemma goldbachRough_eq_gU (n : ℕ) (hn : 2 ≤ n) :
    goldbachRough n = gU n (primorial (cutoff n)) := by
  obtain ⟨hq, hM, -⟩ := cutoff_spec n hn
  set M := primorial (cutoff n) with hMdef
  have hM0 : M ≠ 0 := primorial_ne_zero _
  have hM1 : M ≠ 1 := by
    intro h1
    have : cutoff n ∣ M := Finset.dvd_prod_of_mem _ (by
      simp only [primesThrough, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq⟩)
    rw [h1] at this
    exact hq.ne_one (Nat.dvd_one.mp this)
  have : NeZero M := ⟨hM0⟩
  unfold goldbachRough gU
  simp only
  rw [← hMdef, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_nbij' (fun a : ℕ => (a : ZMod M))
    (fun u : ZMod M => (if u.val = 0 then M else u.val : ℕ))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨(ZMod.isUnit_iff_coprime a M).mpr ha.2.2.1, ?_⟩
    have := (ZMod.isUnit_iff_coprime (n - a) M).mpr ha.2.2.2
    rwa [Nat.cast_sub (by omega)] at this
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    have hcast : (((if u.val = 0 then M else u.val : ℕ)) : ZMod M) = u := by
      split_ifs with h0
      · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero u).mp h0).symm
      · exact ZMod.natCast_zmod_val u
    have hle : (if u.val = 0 then M else u.val) ≤ M := by
      split_ifs; · rfl
      · exact (ZMod.val_lt u).le
    have hcop : (if u.val = 0 then M else u.val).Coprime M := by
      rw [← ZMod.isUnit_iff_coprime, hcast]; exact hu.1
    have hne : (if u.val = 0 then M else u.val) ≠ M := by
      intro h; rw [h] at hcop; exact hM1 (by simpa using hcop)
    refine ⟨⟨?_, hle⟩, by omega, hcop, ?_⟩
    · split_ifs with h0
      · omega
      · omega
    · rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub (by omega), hcast]; exact hu.2
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha
    simp only [ZMod.val_natCast]
    rcases Nat.lt_or_ge a M with h | h
    · rw [Nat.mod_eq_of_lt h]; simp; omega
    · have : a = M := by omega
      subst this; simp
  · intro u hu
    simp only
    split_ifs with h0
    · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero u).mp h0).symm
    · exact ZMod.natCast_zmod_val u

theorem goldbach_exact (n : ℕ) (hn : 2 ≤ n) :
    (goldbachRough n : ℝ) = (primorial (cutoff n) : ℝ) * goldbachProduct n := by
  rw [goldbachRough_eq_gU n hn]
  unfold primorial goldbachProduct
  rw [gU_prod n _ (fun p hp => primesThrough_prime hp), Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 := (primesThrough_prime hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  split_ifs with hd
  · rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring
  · rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring

lemma mem_primesThrough {z p : ℕ} : p ∈ primesThrough z ↔ p ≤ z ∧ p.Prime := by
  simp only [primesThrough, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma primorial_ge_mul {q p : ℕ} (hpq : q < p) (hp : p.Prime) :
    p * primorial q ≤ primorial p := by
  unfold primorial
  have hnot : p ∉ primesThrough q := fun h => by
    have := (mem_primesThrough.mp h).1; omega
  rw [show p * ∏ r ∈ primesThrough q, r = ∏ r ∈ insert p (primesThrough q), r from
    (Finset.prod_insert (f := fun r => r) hnot).symm]
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro r hr
    rw [Finset.mem_insert] at hr
    rcases hr with rfl | hr
    · exact mem_primesThrough.mpr ⟨le_rfl, hp⟩
    · have := mem_primesThrough.mp hr
      exact mem_primesThrough.mpr ⟨by omega, this.2⟩
  · intro r hr _
    exact (primesThrough_prime hr).one_lt.le

lemma le_primorial {q : ℕ} (hq : q.Prime) : q ≤ primorial q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (primorial_ne_zero q))
    (Finset.dvd_prod_of_mem _ (mem_primesThrough.mpr ⟨le_rfl, hq⟩))

lemma cutoff_two_primorial {q : ℕ} (hq : q.Prime) :
    cutoff (2 * primorial q) = q := by
  have hP := le_primorial hq
  unfold cutoff
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    simp only [Finset.mem_filter] at hp
    show p ≤ q
    have hpp := primesThrough_prime hp.1
    by_contra hlt
    push Not at hlt
    have h1 := primorial_ge_mul hlt hpp
    have h3 : 3 ≤ p := by
      have := hq.two_le
      omega
    have : 3 * primorial q ≤ p * primorial q := Nat.mul_le_mul_right _ h3
    have hP0 := primorial_ne_zero q
    have := hp.2
    omega
  · apply Finset.le_sup (f := id)
    simp only [Finset.mem_filter]
    exact ⟨mem_primesThrough.mpr ⟨by omega, hq⟩, by omega⟩

lemma goldbachProduct_ne_zero (x : ℕ) : goldbachProduct (2 * x) ≠ 0 := by
  unfold goldbachProduct
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp := primesThrough_prime hp
  have hp2 := hpp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
  split_ifs with hd
  · have : (1:ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  · have hp3 : 3 ≤ p := by
      rcases Nat.lt_or_ge p 3 with h | h
      · have : p = 2 := by omega
        subst this; exact absurd (dvd_mul_right 2 x) hd
      · exact h
    have hpR3 : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have : (2:ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith

theorem goldbach_not_tendsto : ¬ Tendsto (fun x : ℕ =>
      (goldbachRough (2 * x) : ℝ) / (((2 * x : ℕ) : ℝ) * goldbachProduct (2 * x))) atTop (𝓝 1) := by
  intro h
  have hev := (h.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0:ℝ) < 1/4)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes N
  have hx := hN (primorial q) (le_trans hqN (le_primorial hq))
  have hq2 := hq.two_le
  rw [goldbach_exact _ (by have := le_primorial hq; omega), cutoff_two_primorial hq] at hx
  have hG := goldbachProduct_ne_zero (primorial q)
  have hP : (primorial q : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero q
  have : (primorial q : ℝ) * goldbachProduct (2 * primorial q) /
      (((2 * primorial q : ℕ) : ℝ) * goldbachProduct (2 * primorial q)) = 1 / 2 := by
    push_cast; field_simp
  rw [this, Real.dist_eq] at hx
  norm_num [abs_of_neg] at hx

/-- tuple residues count mod m -/
noncomputable def tU {k : ℕ} (h : Fin k → ℕ) (m : ℕ) : ℕ :=
  Nat.card {u : ZMod m // ∀ i, IsUnit (u + (h i : ZMod m))}

lemma tU_mul {k : ℕ} (h : Fin k → ℕ) (m₁ m₂ : ℕ) (hc : m₁.Coprime m₂) :
    tU h (m₁ * m₂) = tU h m₁ * tU h m₂ := by
  unfold tU
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.trans ?_ Equiv.subtypeProdEquivProd
  refine (ZMod.chineseRemainder hc).toEquiv.subtypeEquiv ?_
  intro u
  have e : ∀ i, IsUnit ((ZMod.chineseRemainder hc) (u + (h i : ZMod (m₁ * m₂)))) ↔
      IsUnit (u + (h i : ZMod (m₁ * m₂))) := fun i =>
    MulEquiv.isUnit_map (ZMod.chineseRemainder hc).toMulEquiv
  simp only [← e, map_add, map_natCast, Prod.isUnit_iff, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
  exact ⟨fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩, fun H i => ⟨H.1 i, H.2 i⟩⟩

lemma tU_one {k : ℕ} (h : Fin k → ℕ) : tU h 1 = 1 := by
  unfold tU
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨0, fun i => isUnit_of_subsingleton _⟩⟩⟩

lemma tU_prime {k : ℕ} (h : Fin k → ℕ) (p : ℕ) (hp : p.Prime) :
    tU h p = p - residueCount h p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold tU
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun u : ZMod p => ∀ i, IsUnit (u + (h i : ZMod p))) =
      Finset.univ \ ((Finset.univ : Finset (Fin k)).image fun i => -(h i : ZMod p)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, isUnit_iff_ne_zero, not_exists]
    refine forall_congr' fun i => ?_
    constructor
    · intro H E; apply H; rw [← E]; ring
    · intro H E; apply H; linear_combination -E
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  congr 1
  unfold residueCount
  -- both images are in bijection
  have : ((Finset.univ : Finset (Fin k)).image fun i => -(h i : ZMod p)) =
      (((Finset.univ : Finset (Fin k)).image fun i => h i % p).image
        fun r : ℕ => -(r : ZMod p)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp [ZMod.natCast_mod]
  rw [this, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  simp only [neg_inj] at hab
  rw [ZMod.natCast_eq_natCast_iff'] at hab
  simpa [Nat.mod_mod] using hab

lemma tU_prod {k : ℕ} (h : Fin k → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    tU h (∏ p ∈ s, p) = ∏ p ∈ s, (p - residueCount h p) := by
  induction s using Finset.induction_on with
  | empty => simp [tU_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpa (hs' q hq)).mpr (fun h => ha (h ▸ hq))
    rw [tU_mul h _ _ hcop, tU_prime h a hpa, ih hs']

/-- full-period count: any block of `M` consecutive integers -/
lemma period_count {k : ℕ} (h : Fin k → ℕ) (M a : ℕ) (hM : M ≠ 0) :
    ((Finset.Ioc a (a + M)).filter fun b => ∀ i, Nat.Coprime (b + h i) M).card = tU h M := by
  have : NeZero M := ⟨hM⟩
  unfold tU
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_nbij' (fun b : ℕ => (b : ZMod M))
    (fun u : ZMod M => a + 1 + (u - ((a + 1 : ℕ) : ZMod M)).val)
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro i
    have := (ZMod.isUnit_iff_coprime (b + h i) M).mpr (hb.2 i)
    simpa using this
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    have hv := ZMod.val_lt (u - ((a + 1 : ℕ) : ZMod M))
    refine ⟨⟨by omega, by omega⟩, fun i => ?_⟩
    rw [← ZMod.isUnit_iff_coprime]
    have := hu i
    push_cast [ZMod.natCast_zmod_val]
    convert this using 1
    ring
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hb
    simp only
    have hb' : b = (a + 1) + (b - (a + 1)) := by omega
    have hlt : b - (a + 1) < M := by omega
    conv_lhs => rw [hb']
    rw [Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  · intro u hu
    simp only
    push_cast [ZMod.natCast_zmod_val]
    ring

open ArithmeticFunction in
lemma sum_log_eq_sum_vonMangoldt (n : ℕ) :
    ∑ m ∈ Finset.Ioc 0 n, Real.log m = ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∀ m ∈ Finset.Ioc 0 n, Real.log m =
      ∑ d ∈ Finset.Ioc 0 n, if d ∣ m then Λ d else 0 := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [← vonMangoldt_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hm0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hm.2⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  exact Nat.Ioc_filter_dvd_card_eq_div n d

open ArithmeticFunction in
lemma psi_nat_eq (n : ℕ) : Chebyshev.psi n = ∑ d ∈ Finset.Ioc 0 n, Λ d := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le n)]
  simp

lemma sum_log_eq_log_factorial (n : ℕ) :
    ∑ m ∈ Finset.Ioc 0 n, Real.log m = Real.log (n.factorial) := by
  rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; norm_cast; omega

open ArithmeticFunction in
theorem mertens1_vonMangoldt (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1 ≤ ∑ d ∈ Finset.Ioc 0 n, Λ d / d ∧
    ∑ d ∈ Finset.Ioc 0 n, Λ d / d ≤ Real.log n + (Real.log 4 + 4) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hid := sum_log_eq_sum_vonMangoldt n
  rw [sum_log_eq_log_factorial] at hid
  have hS : ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) ≤
      n * ∑ d ∈ Finset.Ioc 0 n, Λ d / d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hdR : (0:ℝ) < d := by exact_mod_cast hd.1
    have : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
    have hl := @vonMangoldt_nonneg d
    calc Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d * (n / d) := mul_le_mul_of_nonneg_left this hl
      _ = n * (Λ d / d) := by ring
  have hS2 : n * ∑ d ∈ Finset.Ioc 0 n, Λ d / d - Chebyshev.psi n ≤
      ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
    rw [psi_nat_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hdR : (0:ℝ) < d := by exact_mod_cast hd.1
    have : (n:ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
      have h1 := Nat.lt_div_mul_add (a := n) (b := d) hd.1
      have h2 : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h1
      rw [div_sub_one hdR.ne', div_le_iff₀ hdR]; linarith
    have hl := @vonMangoldt_nonneg d
    calc n * (Λ d / d) - Λ d = Λ d * (n / d - 1) := by field_simp
      _ ≤ Λ d * ((n / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left this hl
  have hup : Real.log (n.factorial) ≤ n * Real.log n := by
    rw [← sum_log_eq_log_factorial]
    calc ∑ m ∈ Finset.Ioc 0 n, Real.log m ≤ ∑ m ∈ Finset.Ioc 0 n, Real.log n := by
          apply Finset.sum_le_sum; intro m hm; rw [Finset.mem_Ioc] at hm
          apply Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      _ = n * Real.log n := by simp
  have hlo : n * Real.log n - n ≤ Real.log (n.factorial) := by
    have := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    linarith
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) hnR.le
  constructor
  · by_contra hc; push Not at hc
    have : n * ∑ d ∈ Finset.Ioc 0 n, Λ d / d < n * (Real.log n - 1) :=
      mul_lt_mul_of_pos_left hc hnR
    nlinarith
  · by_contra hc; push Not at hc
    have : n * (Real.log n + (Real.log 4 + 4)) < n * ∑ d ∈ Finset.Ioc 0 n, Λ d / d :=
      mul_lt_mul_of_pos_left hc hnR
    nlinarith

lemma le_cutoff {q x : ℕ} (hq : q.Prime) (hx : primorial q ≤ x) : q ≤ cutoff x := by
  unfold cutoff
  apply Finset.le_sup (f := id)
  simp only [Finset.mem_filter]
  exact ⟨mem_primesThrough.mpr ⟨(le_primorial hq).trans hx, hq⟩, hx⟩

lemma tendsto_cutoff : Tendsto cutoff atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes N
  exact ⟨primorial q, fun x hx => hqN.trans (le_cutoff hq hx)⟩


noncomputable def fac {k : ℕ} (h : Fin k → ℕ) (p : ℕ) : ℝ :=
  (1 - (residueCount h p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ k

noncomputable def Dprod {k : ℕ} (h : Fin k → ℕ) (q : ℕ) : ℝ :=
  ∏ p ∈ primesThrough q, (1 - (residueCount h p : ℝ) / p)

noncomputable def mprod (q : ℕ) : ℝ := ∏ p ∈ primesThrough q, (1 - 1 / (p : ℝ))

lemma Dprod_eq {k : ℕ} (h : Fin k → ℕ) (q : ℕ) :
    Dprod h q = (∏ p ∈ primesThrough q, fac h p) * mprod q ^ k := by
  unfold Dprod mprod fac
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (primesThrough_prime hp).two_le
  have : (1 - 1 / (p:ℝ)) ≠ 0 := by
    have : 1 / (p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  exact (div_mul_cancel₀ _ (pow_ne_zero k this)).symm

lemma mprod_pos (q : ℕ) : 0 < mprod q := by
  unfold mprod
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (primesThrough_prime hp).two_le
  have : 1 / (p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith



lemma nlbC {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h2 : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := (Real.log_inv _).symm
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [h2]
    have h4 : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith

lemma residueCount_large {k : ℕ} (h : Fin k → ℕ) (hmono : StrictMono h) (p : ℕ)
    (hp : ∑ i, h i < p) : residueCount h p = k := by
  unfold residueCount
  have hlt : ∀ i, h i < p := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) hp
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] at hab
    exact hmono.injective hab

lemma fac_pos {k : ℕ} (h : Fin k → ℕ) (hadm : Admissible h) {p : ℕ} (hp : p.Prime) :
    0 < fac h p := by
  unfold fac
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : (residueCount h p : ℝ) < p := by exact_mod_cast hadm p hp
  have : 1 / (p:ℝ) < 1 := by rw [div_lt_one hp0]; linarith
  apply div_pos
  · rw [sub_pos, div_lt_one hp0]; exact h1
  · apply pow_pos; linarith

lemma log_fac_bound {k : ℕ} (h : Fin k → ℕ) (hmono : StrictMono h) {p : ℕ} (hp : p.Prime)
    (hB : ∑ i, h i < p) (hk : 2 * k ≤ p) :
    |Real.log (fac h p)| ≤ (2 * (k:ℝ) ^ 2 + 2 * k) * (1 / (p:ℝ)) ^ 2 := by
  unfold fac
  rw [residueCount_large h hmono p hB]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  set u := 1 / (p:ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu]; gcongr
  have hku : (k:ℝ) * u ≤ 1 / 2 := by
    rw [hu, mul_one_div, div_le_iff₀ hp0]
    have : (2 * k : ℝ) ≤ p := by exact_mod_cast hk
    linarith
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hA := nlbC (mul_nonneg hk0 hu0.le) hku
  have hB' := nlbC hu0.le hu1
  have e1 : (k:ℝ) / p = k * u := by rw [hu, mul_one_div]
  rw [e1, Real.log_div (by linarith) (pow_ne_zero _ (by linarith)), Real.log_pow]
  rw [abs_le]
  constructor
  · nlinarith [mul_pos hu0 hu0]
  · nlinarith [mul_pos hu0 hu0]

lemma singular_tendsto {k : ℕ} (h : Fin k → ℕ) (hmono : StrictMono h) (hadm : Admissible h) :
    Tendsto (fun q => ∏ p ∈ primesThrough q, fac h p) atTop (𝓝 (singularSeries h)) ∧
      singularSeries h ≠ 0 := by
  set g : ℕ → ℝ := fun p => if p.Prime then fac h p else 1 with hg
  have hpos : ∀ p, 0 < g p := by
    intro p; simp only [hg]; split_ifs with hp
    · exact fac_pos h hadm hp
    · exact one_pos
  have hS : singularSeries h = ∏' p, g p := rfl
  have hsum : Summable (fun p => Real.log (g p)) := by
    have hs : Summable (fun n : ℕ => (2 * (k:ℝ) ^ 2 + 2 * k) * (1 / (n:ℝ)) ^ 2) := by
      have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (k:ℝ) ^ 2 + 2 * k)
      simpa [one_div, inv_pow] using this
    apply Summable.of_norm_bounded_eventually_nat hs
    filter_upwards [eventually_gt_atTop (∑ i, h i), eventually_ge_atTop (2 * k)] with p h1 h2
    rw [Real.norm_eq_abs]
    simp only [hg]
    split_ifs with hp
    · exact log_fac_bound h hmono hp h1 h2
    · simp; positivity
  have hprod := Real.hasProd_of_hasSum_log hpos hsum.hasSum
  have hval : singularSeries h = Real.exp (∑' p, Real.log (g p)) := by
    rw [hS]; exact hprod.tprod_eq
  refine ⟨?_, by rw [hval]; exact (Real.exp_pos _).ne'⟩
  rw [hval]
  have := hprod.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  apply this.congr
  intro q
  simp only [Function.comp, primesThrough, hg]
  rw [Finset.prod_filter]

noncomputable def aP (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - 1 / (n:ℝ)) else 0
noncomputable def AP (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), aP n
noncomputable def cR (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ 2 ^ Nat.log 2 n = n then 1 / (Nat.log 2 n : ℝ) else 0
noncomputable def CR (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), cR n

lemma AP_eq (q : ℕ) : AP q = ∑ p ∈ primesThrough q, -Real.log (1 - 1 / (p:ℝ)) := by
  unfold AP primesThrough aP
  rw [Finset.sum_filter]

lemma mprod_eq_exp (q : ℕ) : mprod q = Real.exp (-AP q) := by
  rw [AP_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  unfold mprod
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (primesThrough_prime hp).two_le
  have : 1 / (p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [neg_neg, Real.exp_log (by linarith)]

noncomputable def m2a (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0
noncomputable def m2S (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), m2a n
noncomputable def m2p (n : ℕ) : ℝ := if n.Prime then 1 / (n:ℝ) else 0
noncomputable def m2P (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), m2p n
noncomputable def m2g (n : ℕ) : ℝ := 1 / Real.log n

lemma m2p_eq (n : ℕ) : m2p n = m2a n * m2g n := by
  unfold m2p m2a m2g
  split_ifs with hp
  · have h1 : (1:ℝ) < n := by exact_mod_cast hp.one_lt
    have hl : Real.log n ≠ 0 := (Real.log_pos h1).ne'
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  · simp

lemma m2_abel (N : ℕ) : m2P (N + 2) = m2S (N + 2) * m2g (N + 2) +
    ∑ j ∈ Finset.range N, m2S (j + 2) * (m2g (j + 2) - m2g (j + 3)) := by
  induction N with
  | zero =>
    simp only [m2P, m2S, Finset.sum_range_succ, Finset.sum_range_zero, m2p_eq]
    simp [m2a, Nat.not_prime_zero, Nat.not_prime_one]
  | succ N ih =>
    have h1 : m2P (N + 1 + 2) = m2P (N + 2) + m2p (N + 3) := Finset.sum_range_succ _ _
    have h2 : m2S (N + 1 + 2) = m2S (N + 2) + m2a (N + 3) := Finset.sum_range_succ _ _
    rw [h1, h2, Finset.sum_range_succ, ih, m2p_eq]
    ring

open ArithmeticFunction in
lemma m2_np_summable : Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / n) := by
  have := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (a := (0 : ZMod 1))
  convert this using 3 with n
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim ((n : ZMod 1)) 0]

open ArithmeticFunction in
lemma m2S_bound : ∃ C, ∀ N : ℕ, 1 ≤ N → |m2S N - Real.log N| ≤ C := by
  set K := ∑' n : ℕ, (if n.Prime then 0 else Λ n) / n with hK
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else Λ n) / (n:ℝ) := by
    intro n; split_ifs
    · simp
    · exact div_nonneg vonMangoldt_nonneg (by positivity)
  have hK0 : 0 ≤ K := tsum_nonneg hnn
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K + Real.log 4 + 5, fun N hN => ?_⟩
  have hm := mertens1_vonMangoldt N hN
  have hsub : ∑ d ∈ Finset.Ioc 0 N, Λ d / d = ∑ d ∈ Finset.range (N + 1), Λ d / d := by
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_Ioc] at hx; simp only [Finset.mem_range]; omega
    · intro x hx hx'
      simp only [Finset.mem_Ioc, not_and, not_le] at hx'
      have : x = 0 := by by_contra h; have := hx' (by omega); simp at hx; omega
      subst this; simp
  have hsplit : ∑ d ∈ Finset.range (N + 1), Λ d / d =
      m2S N + ∑ n ∈ Finset.range (N + 1), (if n.Prime then 0 else Λ n) / n := by
    unfold m2S
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold m2a
    split_ifs with hp
    · rw [vonMangoldt_apply_prime hp]; simp
    · simp
  have hNP : ∑ n ∈ Finset.range (N + 1), (if n.Prime then 0 else Λ n) / (n:ℝ) ≤ K :=
    m2_np_summable.sum_le_tsum _ (fun i _ => hnn i)
  have hNP0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (if n.Prime then 0 else Λ n) / (n:ℝ) :=
    Finset.sum_nonneg (fun i _ => hnn i)
  rw [hsub, hsplit] at hm
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

lemma m2g_anti (j : ℕ) : 0 ≤ m2g (j + 2) - m2g (j + 3) := by
  unfold m2g
  have h1 : (1:ℝ) < ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hl := Real.log_pos h1
  have : Real.log ((j + 2 : ℕ) : ℝ) ≤ Real.log ((j + 3 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le hl this

lemma m2g_nonneg (n : ℕ) : 0 ≤ m2g n := by
  unfold m2g
  rcases Nat.lt_or_ge n 1 with h | h
  · have : n = 0 := by omega
    subst this; simp
  · have : (1:ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg zero_le_one (Real.log_nonneg this)

lemma m2_tel_summable : Summable (fun j : ℕ => m2g (j + 2) - m2g (j + 3)) := by
  refine summable_of_sum_range_le (c := m2g 2) m2g_anti (fun n => ?_)
  have : ∀ n : ℕ, ∑ j ∈ Finset.range n, (m2g (j + 2) - m2g (j + 3)) = m2g 2 - m2g (n + 2) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]; linarith [m2g_nonneg (n + 2)]

lemma m2_c_bound (j : ℕ) :
    |Real.log ((j + 2 : ℕ) : ℝ) * (m2g (j + 2) - m2g (j + 3)) -
      (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ)))| ≤
      m2g (j + 2) - m2g (j + 3) := by
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hA := m2g_anti j
  unfold m2g at hA ⊢
  set L := Real.log ((j + 2 : ℕ) : ℝ) with hLdef
  set L' := Real.log ((j + 3 : ℕ) : ℝ) with hL'def
  have hL : 0 < L := Real.log_pos (by push_cast; linarith)
  have hLL' : L ≤ L' := Real.log_le_log (by positivity) (by push_cast; linarith)
  have hL' : 0 < L' := by linarith
  have hu : L' - L ≤ 1 := by
    have h2 : (0:ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have := Real.log_le_sub_one_of_pos (show 0 < ((j + 3 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) by positivity)
    rw [Real.log_div (by positivity) h2.ne'] at this
    have h3 : ((j + 3 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) - 1 ≤ 1 := by
      rw [div_sub_one h2.ne', div_le_one h2]; push_cast; linarith
    linarith
  have hx1 : Real.log L' - Real.log L ≤ L' / L - 1 := by
    rw [← Real.log_div hL'.ne' hL.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hx2 : Real.log L - Real.log L' ≤ L / L' - 1 := by
    rw [← Real.log_div hL.ne' hL'.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  set A := 1 / L with hA'
  set B := 1 / L' with hB'
  have hLA : L * A = 1 := by rw [hA']; field_simp
  have hLB : L' * B = 1 := by rw [hB']; field_simp
  have e1 : L' / L = L' * A := by rw [hA']; ring
  have e2 : L / L' = L * B := by rw [hB']; ring
  rw [e1] at hx1; rw [e2] at hx2
  have hprod : 0 ≤ (1 - (L' - L)) * (A - B) := mul_nonneg (by linarith) hA
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma m2_main : ∃ L, Tendsto (fun N : ℕ => m2P N - Real.log (Real.log N)) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := m2S_bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl)
  set t : ℕ → ℝ := fun j => m2S (j + 2) * (m2g (j + 2) - m2g (j + 3)) -
    (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ))) with ht
  have htb : ∀ j, ‖t j‖ ≤ (C + 1) * (m2g (j + 2) - m2g (j + 3)) := by
    intro j
    rw [Real.norm_eq_abs]
    have h1 := hC (j + 2) (by omega)
    have h2 := m2_c_bound j
    have hd := m2g_anti j
    have e : t j = (m2S (j + 2) - Real.log ((j + 2 : ℕ) : ℝ)) * (m2g (j + 2) - m2g (j + 3)) +
      (Real.log ((j + 2 : ℕ) : ℝ) * (m2g (j + 2) - m2g (j + 3)) -
      (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ)))) := by
      rw [ht]; ring
    rw [e]
    calc _ ≤ |(m2S (j + 2) - Real.log ((j + 2 : ℕ) : ℝ)) * (m2g (j + 2) - m2g (j + 3))| +
          |Real.log ((j + 2 : ℕ) : ℝ) * (m2g (j + 2) - m2g (j + 3)) -
          (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ)))| :=
          abs_add_le _ _
      _ ≤ C * (m2g (j + 2) - m2g (j + 3)) + (m2g (j + 2) - m2g (j + 3)) := by
          rw [abs_mul, abs_of_nonneg hd]
          exact add_le_add (mul_le_mul_of_nonneg_right h1 hd) h2
      _ = _ := by ring
  have hts : Summable t := Summable.of_norm_bounded (m2_tel_summable.mul_left (C + 1)) htb
  have tel : ∀ N : ℕ, ∑ j ∈ Finset.range N, (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) -
      Real.log (Real.log ((j + 2 : ℕ) : ℝ))) =
      Real.log (Real.log ((N + 2 : ℕ) : ℝ)) - Real.log (Real.log ((2 : ℕ) : ℝ)) := by
    intro N; induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have : ((n + 1 + 2 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [this]; ring
  have hid : ∀ N : ℕ, m2P (N + 2) - Real.log (Real.log ((N + 2 : ℕ) : ℝ)) =
      m2S (N + 2) * m2g (N + 2) + ∑ j ∈ Finset.range N, t j -
        Real.log (Real.log ((2 : ℕ) : ℝ)) := by
    intro N
    rw [m2_abel, ht]
    simp only
    rw [Finset.sum_sub_distrib, tel]
    ring
  -- S g → 1
  have hg0 : Tendsto (fun N : ℕ => m2g (N + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)
    apply this.congr
    intro N; simp [m2g, Function.comp]
  have hSg : Tendsto (fun N : ℕ => m2S (N + 2) * m2g (N + 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => m2S (N + 2) * m2g (N + 2) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (by simpa using hg0.const_mul C)
      have hpos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_pos (by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
      have e : m2S (N + 2) * m2g (N + 2) - 1 =
          (m2S (N + 2) - Real.log ((N + 2 : ℕ) : ℝ)) * m2g (N + 2) := by
        unfold m2g; field_simp
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (m2g_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hC (N + 2) (by omega)) (m2g_nonneg _)
    have := h0.add_const 1
    simpa using this
  have hlim := (hSg.add hts.hasSum.tendsto_sum_nat).sub_const (Real.log (Real.log ((2 : ℕ) : ℝ)))
  refine ⟨1 + ∑' (b : ℕ), t b - Real.log (Real.log ((2 : ℕ) : ℝ)),
    (tendsto_add_atTop_iff_nat 2).mp ?_⟩
  apply hlim.congr
  intro N
  rw [hid N]

lemma m2_neglog {u : ℝ} (_h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h2 : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := (Real.log_inv _).symm
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [h2]
    have h4 : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith

lemma m2_diff_summable : Summable (fun n : ℕ => aP n - m2p n) := by
  have hs : Summable (fun n : ℕ => 2 * (1 / (n:ℝ)) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
    simpa [one_div, inv_pow] using this
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold aP m2p
    split_ifs with hp
    · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hu : 1 / (n:ℝ) ≤ 1 / 2 := by gcongr
      have := (m2_neglog (by positivity) hu).1
      linarith
    · simp
  · unfold aP m2p
    split_ifs with hp
    · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hu : 1 / (n:ℝ) ≤ 1 / 2 := by gcongr
      have := (m2_neglog (by positivity) hu).2
      linarith
    · simp

lemma M2 : ∃ L, Tendsto (fun N : ℕ => AP N - Real.log (Real.log N)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := m2_main
  have hd := (m2_diff_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (hd.add hL).congr (fun N => ?_)⟩
  simp only [Function.comp, AP, m2P, Finset.sum_sub_distrib]
  ring

lemma CR_eq (N : ℕ) : CR N = (harmonic (Nat.log 2 N) : ℝ) := by
  induction N with
  | zero => simp [CR, cR]
  | succ N ih =>
    unfold CR at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold cR
    split_ifs with hc
    · obtain ⟨h2, hp⟩ := hc
      set K := Nat.log 2 (N + 1) with hK
      have hK1 : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · rw [h] at hp; simp at hp; omega
        · exact h
      have hlog : Nat.log 2 N = K - 1 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 2 ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hK1]
          omega
        · rw [Nat.sub_add_cancel hK1]; omega
      rw [hlog]
      have : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
      conv_rhs => rw [this, harmonic_succ]
      push_cast
      rw [Nat.cast_sub hK1]
      simp
    · have hlog : Nat.log 2 N = Nat.log 2 (N + 1) := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · subst h0; simp
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have h1 := Nat.pow_log_le_self 2 (show N + 1 ≠ 0 by omega)
          have h3 : 2 ^ Nat.log 2 (N + 1) ≠ N + 1 := fun h => hc ⟨by omega, h⟩
          omega
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 1)
          omega
      rw [hlog, add_zero]

lemma tendsto_natlog2 : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  refine ⟨2 ^ K, fun N hN => ?_⟩
  have := Nat.log_mono_right (b := 2) hN
  rwa [Nat.log_pow (by norm_num)] at this

lemma CR_asymp : Tendsto (fun N : ℕ => CR N - Real.log (Real.log N)) atTop
    (𝓝 (Real.eulerMascheroniConstant - Real.log (Real.log 2))) := by
  have h1 := Real.tendsto_harmonic_sub_log.comp tendsto_natlog2
  -- ratio K log 2 / log N → 1
  have h2 : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 / Real.log N) atTop
      (𝓝 1) := by
    have hK : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_natlog2
    have hup : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℕ) : ℝ) / ((Nat.log 2 N : ℕ) + 1))
        atTop (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1:ℝ)).comp tendsto_natlog2
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0:ℝ) < N := by positivity
      have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      have h3 : (N:ℝ) < ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by exact_mod_cast this
      have h4 := Real.log_lt_log hNpos h3
      push_cast at h4
      rw [Real.log_pow] at h4
      push_cast at h4
      rw [div_le_div_iff₀ (by positivity) hpos]
      have : (0:ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by positivity
      nlinarith
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0:ℝ) < N := by positivity
      have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      rw [div_le_one hpos]
      have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
      have h3 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      have h4 := Real.log_le_log (by positivity) h3
      push_cast at h4
      rwa [Real.log_pow] at h4
  have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2)
  simp only [Real.log_one] at h3
  have := (h1.add h3).sub_const (Real.log (Real.log 2))
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0:ℝ) < N := by positivity
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hK1 : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN
  have hKpos : (0:ℝ) < ((Nat.log 2 N : ℕ) : ℝ) := by exact_mod_cast hK1
  simp only [Function.comp, CR_eq]
  rw [Real.log_div (by positivity) hpos.ne', Real.log_mul hKpos.ne'
    (Real.log_pos (by norm_num)).ne']
  ring

lemma neglog_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h2 : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := (Real.log_inv _).symm
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [h2]
    have h4 : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith

lemma cR_dirichlet {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun n : ℕ => cR n * (n:ℝ) ^ (-δ)) (-Real.log (1 - (2:ℝ) ^ (-δ))) := by
  have hx0 : 0 < (2:ℝ) ^ (-δ) := by positivity
  have hx1 : (2:ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := (2:ℝ) ^ (-δ))
    (by rw [abs_of_pos hx0]; exact hx1)
  have hinj : Function.Injective (fun k : ℕ => 2 ^ (k + 1)) := by
    intro a b hab
    have := Nat.pow_right_injective (le_refl 2) hab
    omega
  rw [← hinj.hasSum_iff]
  · convert hs using 1
    funext k
    simp only [Function.comp, cR]
    rw [Nat.log_pow (by norm_num)]
    rw [if_pos ⟨by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega, rfl⟩]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
    ring
  · intro n hn
    simp only [cR]
    rw [if_neg, zero_mul]
    rintro ⟨h2, hpow⟩
    apply hn
    refine ⟨Nat.log 2 n - 1, ?_⟩
    have : 1 ≤ Nat.log 2 n := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
      · rw [h] at hpow; simp at hpow; omega
      · exact h
    simp only
    rw [Nat.sub_add_cancel this, hpow]

lemma aP_summable {δ : ℝ} (hδ : 0 < δ) : Summable (fun n : ℕ => aP n * (n:ℝ) ^ (-δ)) := by
  have hs : Summable (fun n : ℕ => 2 * (n:ℝ) ^ (-1 - δ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold aP
    split_ifs with hp
    · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hu : 1 / (n:ℝ) ≤ 1 / 2 := by gcongr
      have := (neglog_bounds (by positivity) hu).1
      have : 0 < (n:ℝ) ^ (-δ) := by positivity
      have : 0 < 1 / (n:ℝ) := by positivity
      nlinarith
    · simp
  · unfold aP
    split_ifs with hp
    · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hu : 1 / (n:ℝ) ≤ 1 / 2 := by gcongr
      have hb := (neglog_bounds (by positivity) hu).2
      have h2 : -Real.log (1 - 1 / (n:ℝ)) ≤ 2 * (1 / n) := by
        have : 2 * (1 / (n:ℝ)) ^ 2 ≤ 1 / n := by
          rw [sq, ← mul_assoc]; apply mul_le_of_le_one_left (by positivity)
          rw [mul_one_div, div_le_one (by linarith)]; linarith
        linarith
      have hp0 : 0 < (n:ℝ) ^ (-δ) := by positivity
      calc -Real.log (1 - 1 / (n:ℝ)) * (n:ℝ) ^ (-δ) ≤ 2 * (1 / n) * (n:ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h2 hp0.le
        _ = 2 * (n:ℝ) ^ (-1 - δ) := by
            rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_neg_one]; ring
    · simp only [zero_mul]; positivity

noncomputable def bZ (δ : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1 - (n:ℝ) ^ (-(1 + δ))) else 0

lemma zeta_exp {δ : ℝ} (hδ : 0 < δ) :
    ((Real.exp (∑' n : ℕ, bZ δ n) : ℝ) : ℂ) = riemannZeta ((1 + δ : ℝ) : ℂ) := by
  have hs : 1 < (((1 + δ : ℝ)) : ℂ).re := by simp; linarith
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.ofReal_exp, Complex.ofReal_tsum]
  congr 1
  symm
  rw [← (Subtype.val_injective (p := Nat.Prime)).tsum_eq
    (f := fun n : ℕ => ((bZ δ n : ℝ) : ℂ))]
  · apply tsum_congr
    intro p
    have hp := p.2
    have hp1 : (1:ℝ) ≤ ((p:ℕ):ℝ) := by exact_mod_cast hp.one_le
    have hr : ((p:ℕ):ℝ) ^ (-(1 + δ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    simp only [bZ, if_pos hp]
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have : n.Prime := by
      by_contra h; apply hn; simp [bZ, h]
    exact ⟨⟨n, this⟩, rfl⟩

lemma diff_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    |aP n * (n:ℝ) ^ (-δ) - bZ δ n| ≤ 2 * (1 / (n:ℝ)) ^ 2 := by
  unfold aP bZ
  split_ifs with hp
  · have hn : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
    set u := 1 / (n:ℝ) with hu
    set v := (n:ℝ) ^ (-δ) with hv
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 / 2 := by rw [hu]; gcongr
    have hv0 : 0 < v := by positivity
    have hv1 : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have huv : (n:ℝ) ^ (-(1 + δ)) = u * v := by
      rw [neg_add, Real.rpow_add (by linarith), Real.rpow_neg_one, hu, hv, one_div]
    rw [huv]
    have hA := neglog_bounds hu0.le hu1
    have hB := neglog_bounds (mul_nonneg hu0.le hv0.le)
      (le_trans (mul_le_of_le_one_right hu0.le hv1) hu1)
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hv1 hv0.le, sq_nonneg u, mul_pos hu0 hv0]
    · nlinarith [sq_nonneg u, mul_pos hu0 hv0]
  · simp

lemma sum2 : Summable (fun n : ℕ => 2 * (1 / (n:ℝ)) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  simpa [one_div, inv_pow] using this

lemma bZ_summable {δ : ℝ} (hδ : 0 < δ) : Summable (bZ δ) := by
  have hs : Summable (fun n : ℕ => aP n * (n:ℝ) ^ (-δ) - bZ δ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * (1 / (n:ℝ)) ^ 2) ?_ ?_
    · exact sum2
    · intro n; rw [Real.norm_eq_abs]; exact diff_bound hδ n
  have := (aP_summable hδ).sub hs
  simpa using this

lemma zeta_log : Tendsto (fun δ : ℝ => (∑' n : ℕ, bZ δ n) + Real.log δ) (𝓝[>] 0) (𝓝 0) := by
  have hmap : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [Set.mem_Ioi] at hδ ⊢; linarith
  have h1 := ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.comp hmap
  have h0 : Tendsto (fun δ : ℝ => ((δ:ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto (0:ℝ))
    rw [Complex.ofReal_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h2 := (h0.mul h1).add_const 1
  rw [zero_mul, zero_add] at h2
  have h3 : Tendsto (fun δ : ℝ => δ * Real.exp (∑' n : ℕ, bZ δ n)) (𝓝[>] 0) (𝓝 1) := by
    have h4 : Tendsto (fun δ : ℝ => ((δ * Real.exp (∑' n : ℕ, bZ δ n) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 1) := by
      apply h2.congr'
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : (0:ℝ) < δ := hδ
      simp only [Function.comp]
      rw [Complex.ofReal_mul, zeta_exp hδ0]
      have : ((δ:ℝ):ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
      push_cast
      rw [show (1:ℂ) + δ - 1 = δ by ring, mul_sub, mul_one_div_cancel this]; ring
    have := (Complex.continuous_re.tendsto _).comp h4
    simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at this
    exact this
  have h5 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h3)
  rw [Real.log_one] at h5
  apply h5.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (0:ℝ) < δ := hδ
  simp only [Function.comp]
  rw [Real.log_mul hδ0.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma zeta_diff : Tendsto (fun δ : ℝ => ∑' n : ℕ, (aP n * (n:ℝ) ^ (-δ) - bZ δ n))
    (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0:ℝ))
    (f := fun δ n => aP n * (n:ℝ) ^ (-δ) - bZ δ n) (g := fun _ => (0:ℝ))
    (bound := fun n : ℕ => 2 * (1 / (n:ℝ)) ^ 2)
    sum2 ?_ ?_
  · simpa using this
  · intro n
    apply tendsto_nhdsWithin_of_tendsto_nhds
    unfold aP bZ
    split_ifs with hp
    · have hn : (1:ℝ) < n := by exact_mod_cast hp.one_lt
      have hc1 : ContinuousAt (fun δ : ℝ => (n:ℝ) ^ (-δ)) 0 :=
        (Real.continuousAt_const_rpow (by positivity)).comp continuousAt_neg
      have hc2 : ContinuousAt (fun δ : ℝ => -Real.log (1 - (n:ℝ) ^ (-(1 + δ)))) 0 := by
        have hin : ContinuousAt (fun δ : ℝ => 1 - (n:ℝ) ^ (-(1 + δ))) 0 :=
          continuousAt_const.sub ((Real.continuousAt_const_rpow (by positivity)).comp
            (continuousAt_const.add continuousAt_id).neg)
        have hne : (1 - (n:ℝ) ^ (-(1 + (0:ℝ)))) ≠ 0 := by
          have : (n:ℝ) ^ (-(1 + (0:ℝ))) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg hn (by norm_num)
          linarith
        exact (hin.log hne).neg
      have := (((continuousAt_const (y := -Real.log (1 - 1 / (n:ℝ)))).mul hc1).sub hc2).tendsto
      convert this using 2 <;> simp [Real.rpow_neg_one, one_div]
    · simp
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    intro n
    rw [Real.norm_eq_abs]
    exact diff_bound hδ n

lemma zeta_part : Tendsto (fun δ : ℝ => (∑' n : ℕ, aP n * (n:ℝ) ^ (-δ)) + Real.log δ)
    (𝓝[>] 0) (𝓝 0) := by
  have := zeta_diff.add zeta_log
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (0:ℝ) < δ := hδ
  rw [Summable.tsum_sub (aP_summable hδ0) (bZ_summable hδ0)]
  ring

lemma ref_part : Tendsto (fun δ : ℝ => -Real.log (1 - (2:ℝ) ^ (-δ)) + Real.log δ)
    (𝓝[>] 0) (𝓝 (-Real.log (Real.log 2))) := by
  have hd : HasDerivAt (fun t : ℝ => (2:ℝ) ^ (-t)) (-Real.log 2) 0 := by
    have h1 := (Real.hasStrictDerivAt_const_rpow (a := 2) (by norm_num) (-0)).hasDerivAt
    have h2 := h1.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).neg)
    have h3 : HasDerivAt (fun t : ℝ => (2:ℝ) ^ (-t)) ((2:ℝ) ^ (-(0:ℝ)) * Real.log 2 * -1) 0 :=
      h2
    exact h3.congr_deriv (by simp)
  have hsl := hd.tendsto_slope_zero_right
  have hq : Tendsto (fun t : ℝ => (1 - (2:ℝ) ^ (-t)) / t) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have := hsl.neg
    simp only [neg_neg] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, neg_zero, Real.rpow_zero, smul_eq_mul]
    field_simp
    ring
  have hl := ((Real.continuousAt_log (Real.log_pos (by norm_num)).ne').tendsto.comp hq).neg
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0:ℝ) < t := ht
  have hx1 : (2:ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simp only [Function.comp]
  rw [Real.log_div (by linarith) ht0.ne']
  ring

lemma bounded_of_tendsto (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L)) :
    ∃ B, ∀ m, |u m - L| ≤ B := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hu.eventually (Metric.closedBall_mem_nhds L (by norm_num : (0:ℝ) < 1)))
  refine ⟨1 + ∑ m ∈ Finset.range M, |u m - L|, fun m => ?_⟩
  rcases Nat.lt_or_ge m M with h | h
  · have := Finset.single_le_sum (f := fun m => |u m - L|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr h)
    linarith
  · have := hM m h
    rw [Real.dist_eq] at this
    have : 0 ≤ ∑ m ∈ Finset.range M, |u m - L| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith

lemma abel_identity (d G : ℕ → ℝ) (L : ℝ) (h0 : d 0 = 0) (h1 : G 1 = 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 2), d n * G n - L =
      ∑ m ∈ Finset.range N, (∑ n ∈ Finset.range (m + 2), d n - L) * (G (m + 1) - G (m + 2)) +
        (∑ n ∈ Finset.range (N + 2), d n - L) * G (N + 1) := by
  induction N with
  | zero => simp [Finset.sum_range_succ, h0, h1]
  | succ N ih =>
    simp only [show N + 1 + 2 = N + 2 + 1 from rfl, show N + 1 + 1 = N + 2 from rfl]
    rw [Finset.sum_range_succ (fun n => d n * G n) (N + 2), Finset.sum_range_succ d (N + 2),
      Finset.sum_range_succ _ N]
    linear_combination ih

lemma abel_thm (d : ℕ → ℝ) (L : ℝ) (hd0 : d 0 = 0)
    (hD : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), d n) atTop (𝓝 L))
    (hs : ∀ δ : ℝ, 0 < δ → Summable (fun n : ℕ => d n * (n:ℝ) ^ (-δ))) :
    Tendsto (fun δ : ℝ => ∑' n : ℕ, d n * (n:ℝ) ^ (-δ)) (𝓝[>] 0) (𝓝 L) := by
  set e : ℕ → ℝ := fun m => ∑ n ∈ Finset.range (m + 1), d n - L with he
  obtain ⟨B, hB⟩ := bounded_of_tendsto _ L hD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hD.eventually (Metric.closedBall_mem_nhds L (by linarith : (0:ℝ) < ε / 4)))
  -- key bound for each δ > 0
  have key : ∀ δ : ℝ, 0 < δ →
      |∑' n : ℕ, d n * (n:ℝ) ^ (-δ) - L| ≤ B * (1 - ((M + 1 : ℕ) : ℝ) ^ (-δ)) + ε / 4 := by
    intro δ hδ
    set F : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) ^ (-δ) with hF
    have hFanti : ∀ m, F (m + 1) ≤ F m := by
      intro m; simp only [hF]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    have hFpos : ∀ m, 0 ≤ F m := fun m => by simp only [hF]; positivity
    have hF0 : F 0 = 1 := by simp [hF]
    have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 2), d n * (n:ℝ) ^ (-δ) - L)
        atTop (𝓝 (∑' n : ℕ, d n * (n:ℝ) ^ (-δ) - L)) := by
      have := ((hs δ hδ).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
      exact this.sub_const L
    have hbound : ∀ N, M ≤ N →
        |∑ n ∈ Finset.range (N + 2), d n * (n:ℝ) ^ (-δ) - L| ≤
          B * (1 - F M) + ε / 4 := by
      intro N hN
      rw [abel_identity d (fun n => (n:ℝ) ^ (-δ)) L hd0 (by simp) N]
      have tele : ∀ a b : ℕ, a ≤ b → ∑ m ∈ Finset.Ico a b, (F m - F (m + 1)) = F a - F b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring
      have hsplit := Finset.sum_range_add_sum_Ico (fun m => e (m + 1) * (F m - F (m + 1))) hN
      have h1 : |∑ m ∈ Finset.range M, e (m + 1) * (F m - F (m + 1))| ≤ B * (1 - F M) := by
        calc _ ≤ ∑ m ∈ Finset.range M, |e (m + 1) * (F m - F (m + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range M, B * (F m - F (m + 1)) := by
              apply Finset.sum_le_sum; intro m _
              rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ F m - F (m + 1) by linarith [hFanti m])]
              exact mul_le_mul_of_nonneg_right (hB (m + 1)) (by linarith [hFanti m])
          _ = B * (1 - F M) := by
              rw [← Finset.mul_sum, Finset.range_eq_Ico, tele 0 M (Nat.zero_le _), hF0]
      have h2 : |∑ m ∈ Finset.Ico M N, e (m + 1) * (F m - F (m + 1)) + e (N + 1) * F N| ≤
          ε / 4 * F M := by
        calc _ ≤ |∑ m ∈ Finset.Ico M N, e (m + 1) * (F m - F (m + 1))| + |e (N + 1) * F N| :=
              abs_add_le _ _
          _ ≤ ∑ m ∈ Finset.Ico M N, ε / 4 * (F m - F (m + 1)) + ε / 4 * F N := by
              gcongr
              · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
                intro m hm
                rw [Finset.mem_Ico] at hm
                rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ F m - F (m + 1) by linarith [hFanti m])]
                apply mul_le_mul_of_nonneg_right _ (by linarith [hFanti m])
                have := hM (m + 1) (by omega)
                rw [Real.dist_eq] at this; exact this
              · rw [abs_mul, abs_of_nonneg (hFpos N)]
                apply mul_le_mul_of_nonneg_right _ (hFpos N)
                have := hM (N + 1) (by omega)
                rw [Real.dist_eq] at this; exact this
          _ = ε / 4 * F M := by rw [← Finset.mul_sum, tele M N hN]; ring
      have hFM : F M ≤ 1 := by
        have : ∀ m, F m ≤ 1 := by
          intro m; induction m with
          | zero => rw [hF0]
          | succ m ih => exact (hFanti m).trans ih
        exact this M
      have eq1 : ∑ m ∈ Finset.range N, (∑ n ∈ Finset.range (m + 2), d n - L) *
          (((m + 1 : ℕ) : ℝ) ^ (-δ) - ((m + 2 : ℕ) : ℝ) ^ (-δ)) +
          (∑ n ∈ Finset.range (N + 2), d n - L) * ((N + 1 : ℕ) : ℝ) ^ (-δ) =
          ∑ m ∈ Finset.range M, e (m + 1) * (F m - F (m + 1)) +
          (∑ m ∈ Finset.Ico M N, e (m + 1) * (F m - F (m + 1)) + e (N + 1) * F N) := by
        rw [← add_assoc, hsplit]
      rw [eq1]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ B * (1 - F M) + ε / 4 * F M := add_le_add h1 h2
        _ ≤ B * (1 - F M) + ε / 4 := by nlinarith
    exact le_of_tendsto (hlim.abs) (Filter.eventually_atTop.mpr ⟨M, hbound⟩)
  -- now δ → 0
  have hc : Tendsto (fun δ : ℝ => ((M + 1 : ℕ) : ℝ) ^ (-δ)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun δ : ℝ => ((M + 1 : ℕ) : ℝ) ^ (-δ)) 0 :=
      (Real.continuousAt_const_rpow (by positivity)).comp continuousAt_neg
    have := this.tendsto
    simp only [neg_zero, Real.rpow_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hc2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), B * (1 - ((M + 1 : ℕ) : ℝ) ^ (-δ)) < ε / 2 := by
    have : Tendsto (fun δ : ℝ => B * (1 - ((M + 1 : ℕ) : ℝ) ^ (-δ))) (𝓝[>] 0) (𝓝 0) := by
      have := (hc.const_sub 1).const_mul B
      simpa using this
    exact this.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hc2, self_mem_nhdsWithin] with δ h1 h2
  rw [Real.dist_eq]
  have := key δ h2
  linarith

lemma AP_limit : Tendsto (fun N : ℕ => AP N - Real.log (Real.log N)) atTop
    (𝓝 Real.eulerMascheroniConstant) := by
  obtain ⟨L, hL⟩ := M2
  have hC := CR_asymp
  set γ := Real.eulerMascheroniConstant
  -- d = aP - cR
  have hD : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (aP n - cR n)) atTop
      (𝓝 (L - (γ - Real.log (Real.log 2)))) := by
    have := hL.sub hC
    apply this.congr
    intro N
    rw [Finset.sum_sub_distrib]
    unfold AP CR; ring
  have hab := abel_thm (fun n => aP n - cR n) _ (by simp [aP, cR]) hD (fun δ hδ => by
    simpa [sub_mul] using (aP_summable hδ).sub (cR_dirichlet hδ).summable)
  have hab2 : Tendsto (fun δ : ℝ => ∑' n : ℕ, (aP n - cR n) * (n:ℝ) ^ (-δ)) (𝓝[>] 0)
      (𝓝 (0 - -Real.log (Real.log 2))) := by
    have := zeta_part.sub ref_part
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [sub_mul]
    rw [Summable.tsum_sub (aP_summable hδ) (cR_dirichlet hδ).summable,
      (cR_dirichlet hδ).tsum_eq]
    ring
  have := tendsto_nhds_unique hab hab2
  have hLg : L = γ := by linarith
  rw [← hLg]; exact hL

theorem mertens3 :
    Tendsto (fun q : ℕ => mprod q * Real.log q) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have := (Real.continuous_exp.tendsto _).comp (AP_limit.neg)
  apply this.congr'
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  simp only [Function.comp, mprod_eq_exp]
  rw [neg_sub, Real.exp_sub, Real.exp_log hl, Real.exp_neg]
  field_simp

lemma card_primesThrough_eq (q : ℕ) : (primesThrough q).card = Nat.primeCounting q := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]; rfl

lemma theta_nat_eq (q : ℕ) : Chebyshev.theta q = Real.log (primorial q) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]; rfl

lemma sqrt_log_div_tendsto :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.log x / x) atTop (𝓝 0) := by
  have h := (Asymptotics.isBigO_refl Real.sqrt atTop).mul_isLittleO
    (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num))
  have h2 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
    refine h.congr' (Eventually.of_forall fun x => rfl) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    show Real.sqrt x * x ^ (1 / 2 : ℝ) = x
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  exact h2.tendsto_div_nhds_zero

lemma theta_lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  have h1 := (sqrt_log_div_tendsto.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 20 by norm_num))
  have h2 := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 20 by norm_num))
  have h3 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 20 by norm_num))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with n h1 h2 h3 hn
  simp only [Function.comp, id] at h1 h2
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn0] at h1 h2 h3
  have ht := Chebyshev.theta_ge n
  have hl2 := Real.log_two_gt_d9
  have hlog : Real.log (n + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  norm_num at hl2
  nlinarith

lemma next_prime_bound (x : ℕ) (hx : 2 ≤ x) :
    Real.log x ≤ Real.log (primorial (cutoff x)) + Real.log (2 * (cutoff x : ℝ)) := by
  obtain ⟨hqp, hP, hqx⟩ := cutoff_spec x hx
  set q := cutoff x with hqdef
  have hex : ∃ p, q < p ∧ p.Prime := by
    obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (q + 1)
    exact ⟨p, by omega, h2⟩
  have hq' := Nat.find_spec hex
  have hmin : ∀ p, q < p → p.Prime → Nat.find hex ≤ p :=
    fun p h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  obtain ⟨b, hb, hqb, hb2⟩ := Nat.exists_prime_lt_and_le_two_mul q hqp.ne_zero
  have hq'2 : Nat.find hex ≤ 2 * q := (hmin b hqb hb).trans hb2
  have hset : primesThrough (Nat.find hex) = insert (Nat.find hex) (primesThrough q) := by
    ext p
    simp only [Finset.mem_insert, mem_primesThrough]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hpq : p ≤ q
      · exact Or.inr ⟨hpq, h2⟩
      · left; have := hmin p (by omega) h2; omega
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨le_rfl, hq'.2⟩
      · exact ⟨by omega, h2⟩
  have hnot : Nat.find hex ∉ primesThrough q := fun h => by
    have := (mem_primesThrough.mp h).1; omega
  have hprim : primorial (Nat.find hex) = Nat.find hex * primorial q := by
    unfold primorial; rw [hset, Finset.prod_insert hnot]
  have hlt : x < primorial (Nat.find hex) := by
    by_contra hle
    push_neg at hle
    have := le_cutoff hq'.2 hle
    omega
  have hle : x ≤ 2 * q * primorial q := by
    rw [hprim] at hlt
    have := Nat.mul_le_mul_right (primorial q) hq'2
    omega
  have hP0 : (0:ℝ) < primorial q := by exact_mod_cast Nat.pos_of_ne_zero (primorial_ne_zero q)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hqp.pos
  have hle' : (x:ℝ) ≤ 2 * q * primorial q := by exact_mod_cast hle
  rw [add_comm, ← Real.log_mul (by positivity) hP0.ne']
  exact Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) hle'

lemma eventually_cutoff_ge (N : ℕ) : ∀ᶠ x : ℕ in atTop, N ≤ cutoff x :=
  tendsto_cutoff.eventually (eventually_ge_atTop N)

lemma eventually_loglog_pos : ∀ᶠ x : ℕ in atTop, 0 < Real.log (Real.log x) := by
  have : Tendsto (fun x : ℕ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact this.eventually (eventually_gt_atTop 0)

lemma log_two_mul_div_tendsto :
    Tendsto (fun n : ℕ => Real.log (2 * (n:ℝ)) / n) atTop (𝓝 0) := by
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have := h2.add h1
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) hn0.ne', add_div]

lemma cutoff_facts : ∀ᶠ x : ℕ in atTop,
    2 ≤ x ∧ 3 ≤ cutoff x ∧ ((cutoff x : ℕ) : ℝ) / 4 ≤ Real.log (primorial (cutoff x)) ∧
    Real.log (primorial (cutoff x)) ≤ Real.log x ∧
    Real.log x ≤ Real.log (primorial (cutoff x)) + Real.log (2 * (cutoff x : ℝ)) ∧
    Real.log (primorial (cutoff x)) ≤ Real.log 4 * (cutoff x : ℝ) ∧
    Real.log (2 * (cutoff x : ℝ)) ≤ ((cutoff x : ℕ) : ℝ) / 4 := by
  have hA := tendsto_cutoff.eventually theta_lower
  have hB := tendsto_cutoff.eventually (log_two_mul_div_tendsto.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num)))
  filter_upwards [hA, hB, eventually_cutoff_ge 3, eventually_ge_atTop 2] with x hA hB h3 hx
  have hq0 : (0:ℝ) < cutoff x := by exact_mod_cast (show 0 < cutoff x by omega)
  rw [div_lt_iff₀ hq0] at hB
  rw [theta_nat_eq] at hA
  obtain ⟨-, hP, -⟩ := cutoff_spec x hx
  have hP0 : (0:ℝ) < primorial (cutoff x) := by
    exact_mod_cast Nat.pos_of_ne_zero (primorial_ne_zero _)
  refine ⟨hx, h3, hA, Real.log_le_log hP0 (by exact_mod_cast hP), next_prime_bound x hx, ?_, by linarith⟩
  rw [← theta_nat_eq]
  exact Chebyshev.theta_le_log4_mul_x hq0.le

lemma tendsto_log_cutoff : Tendsto (fun x : ℕ => Real.log (cutoff x)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_cutoff)

lemma log_cutoff_ratio :
    Tendsto (fun x : ℕ => Real.log (cutoff x) / Real.log (Real.log x)) atTop (𝓝 1) := by
  set C := Real.log 4 + Real.log (2 * Real.log 4)
  have hl4 : 1 < Real.log 4 := by
    have := Real.log_two_gt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num at this ⊢; linarith
  have hC : Tendsto (fun x : ℕ => C / Real.log (cutoff x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_cutoff
  have hup := hC.const_add 1
  have hlo := hC.const_sub 1
  rw [add_zero] at hup; rw [sub_zero] at hlo
  have hmain : Tendsto (fun x : ℕ => Real.log (Real.log x) / Real.log (cutoff x)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_ <;>
    filter_upwards [cutoff_facts] with x ⟨hx, h3, hA, hT, hU, hV, hW⟩
    all_goals
      have hq0 : (0:ℝ) < cutoff x := by exact_mod_cast (show 0 < cutoff x by omega)
      have hL : 0 < Real.log (cutoff x) :=
        Real.log_pos (by exact_mod_cast (show 1 < cutoff x by omega))
      have hT0 : 0 < Real.log (primorial (cutoff x)) := by linarith
      have hlow : Real.log (cutoff x) - Real.log 4 ≤ Real.log (Real.log x) := by
        have := Real.log_le_log (by positivity) (hA.trans hT)
        rw [Real.log_div hq0.ne' (by norm_num)] at this
        exact this
      have hhigh : Real.log (Real.log x) ≤ Real.log (2 * Real.log 4) + Real.log (cutoff x) := by
        rw [← Real.log_mul (by positivity) hq0.ne']
        apply Real.log_le_log (by linarith)
        nlinarith
      have hC0 : 0 ≤ Real.log (2 * Real.log 4) := Real.log_nonneg (by linarith)
      have hl40 : 0 ≤ Real.log 4 := by linarith
    · rw [← sub_nonneg]
      have e : Real.log (Real.log x) / Real.log (cutoff x) - (1 - C / Real.log (cutoff x)) =
          (Real.log (Real.log x) - Real.log (cutoff x) + C) / Real.log (cutoff x) := by
        field_simp; ring
      rw [e]; apply div_nonneg _ hL.le; simp only [C]; linarith
    · rw [← sub_nonneg]
      have e : 1 + C / Real.log (cutoff x) - Real.log (Real.log x) / Real.log (cutoff x) =
          (Real.log (cutoff x) + C - Real.log (Real.log x)) / Real.log (cutoff x) := by
        field_simp
      rw [e]; apply div_nonneg _ hL.le; simp only [C]; linarith
  have := hmain.inv₀ one_ne_zero
  rw [inv_one] at this
  apply this.congr'
  filter_upwards with x
  simp only [inv_div]

lemma pi_cutoff_ratio :
    Tendsto (fun x : ℕ => Real.log x /
      (Real.log (Real.log x) * (primesThrough (cutoff x)).card)) atTop (𝓝 1) := by
  -- A = log x / T
  have hA : Tendsto (fun x : ℕ => Real.log x / Real.log (primorial (cutoff x))) atTop (𝓝 1) := by
    have h0 := (log_two_mul_div_tendsto.comp tendsto_cutoff).const_mul 4
    rw [mul_zero] at h0
    have hup := h0.const_add 1
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [cutoff_facts] with x ⟨hx, h3, hA, hT, hU, hV, hW⟩
    all_goals
      have hq0 : (0:ℝ) < cutoff x := by exact_mod_cast (show 0 < cutoff x by omega)
      have hT0 : 0 < Real.log (primorial (cutoff x)) := by linarith
    · rw [le_div_iff₀ hT0]; linarith
    · simp only [Function.comp]
      rw [div_le_iff₀ hT0, add_mul, one_mul]
      have : Real.log (2 * (cutoff x : ℝ)) ≤
          4 * (Real.log (2 * (cutoff x : ℝ)) / (cutoff x : ℝ)) * Real.log (primorial (cutoff x)) := by
        rw [mul_comm 4, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
        have h1 : 1 ≤ 4 * Real.log (primorial (cutoff x)) / (cutoff x : ℝ) := by
          rw [le_div_iff₀ hq0]; linarith
        have h3' : (3:ℝ) ≤ cutoff x := by exact_mod_cast h3
        have h2 : 0 ≤ Real.log (2 * (cutoff x : ℝ)) :=
          Real.log_nonneg (by linarith)
        nlinarith
      linarith
  -- B' = π L / T
  obtain ⟨c, hc⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hc' := (tendsto_natCast_atTop_atTop.comp tendsto_cutoff).eventually hc
  have hB : Tendsto (fun x : ℕ => ((primesThrough (cutoff x)).card : ℝ) * Real.log (cutoff x) /
      Real.log (primorial (cutoff x))) atTop (𝓝 1) := by
    have hK : Tendsto (fun x : ℕ => 4 * |c| / Real.log (cutoff x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_cutoff
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
    filter_upwards [cutoff_facts, hc'] with x ⟨hx, h3, hA, hT, hU, hV, hW⟩ hc
    simp only [Function.comp, Nat.floor_natCast, theta_nat_eq] at hc
    have hq0 : (0:ℝ) < cutoff x := by exact_mod_cast (show 0 < cutoff x by omega)
    have hL : 0 < Real.log (cutoff x) :=
      Real.log_pos (by exact_mod_cast (show 1 < cutoff x by omega))
    have hT0 : 0 < Real.log (primorial (cutoff x)) := by linarith
    rw [card_primesThrough_eq]
    set P := ((Nat.primeCounting (cutoff x) : ℕ) : ℝ)
    set T := Real.log (primorial (cutoff x))
    set L := Real.log (cutoff x)
    set q := ((cutoff x : ℕ) : ℝ)
    have heq : P * L / T - 1 = (P - T / L) * (L / T) := by field_simp
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos (div_pos hL hT0)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < q / L ^ 2)] at hc
    calc |P - T / L| * (L / T) ≤ c * (q / L ^ 2) * (L / T) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ |c| * (q / L ^ 2) * (L / T) := by
          gcongr; exact le_abs_self c
      _ = |c| * q / (L * T) := by field_simp
      _ ≤ 4 * |c| / L := by
          rw [div_le_div_iff₀ (by positivity) hL]
          have := abs_nonneg c
          nlinarith [mul_le_mul_of_nonneg_left hA (mul_nonneg this hL.le)]
  have hBi := hB.inv₀ one_ne_zero
  rw [inv_one] at hBi
  have := (hA.mul hBi).mul (log_cutoff_ratio)
  rw [one_mul, one_mul] at this
  apply this.congr'
  filter_upwards [cutoff_facts, eventually_loglog_pos] with x ⟨hx, h3, hA, hT, hU, hV, hW⟩ hll
  have hq0 : (0:ℝ) < cutoff x := by exact_mod_cast (show 0 < cutoff x by omega)
  have hL : 0 < Real.log (cutoff x) :=
    Real.log_pos (by exact_mod_cast (show 1 < cutoff x by omega))
  have hT0 : 0 < Real.log (primorial (cutoff x)) := by linarith
  have hc : 0 < ((primesThrough (cutoff x)).card : ℝ) := by
    have : 2 ∈ primesThrough (cutoff x) := mem_primesThrough.mpr ⟨by omega, Nat.prime_two⟩
    exact_mod_cast Finset.card_pos.mpr ⟨2, this⟩
  field_simp

lemma Dprod_pos {k : ℕ} (h : Fin k → ℕ) (hadm : Admissible h) (q : ℕ) : 0 < Dprod h q := by
  unfold Dprod
  apply Finset.prod_pos
  intro p hp
  have hpp := primesThrough_prime hp
  have h1 := hadm p hpp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have : (residueCount h p : ℝ) < p := by exact_mod_cast h1
  rw [sub_pos, div_lt_one hp0]; exact this



-- immediately before `theorem part1` (it uses Dprod_pos, cutoff_spec, tendsto_cutoff, mem_primesThrough).
-- part1 needs no change: call `sieve_asymp h hadm` unchanged.

noncomputable def gCount (s : Finset ℕ) (F : ℕ → Finset ℕ) (A L : ℕ) : ℕ :=
  ((Finset.Ico A (A + L)).filter fun b => ∀ p ∈ s, b % p ∉ F p).card

noncomputable def nF (F : ℕ → Finset ℕ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (· ∈ F p)).card

lemma nF_le (F : ℕ → Finset ℕ) (p : ℕ) : nF F p ≤ p := by
  unfold nF
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma affine_card {p p' : ℕ} (hc : Nat.Coprime p' p) (hp' : 0 < p') (a : ℕ) (G : Finset ℕ) :
    ((Finset.range p').filter (fun r => (a + p * r) % p' ∈ G)).card =
      ((Finset.range p').filter (· ∈ G)).card := by
  set g : ℕ → ℕ := fun r => (a + p * r) % p' with hg
  have hinj : Set.InjOn g (Finset.range p' : Set ℕ) := by
    intro r1 h1 r2 h2 he
    simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
    have h3 : a + p * r1 ≡ a + p * r2 [MOD p'] := he
    have h4 : p * r1 ≡ p * r2 [MOD p'] := Nat.ModEq.add_left_cancel' a h3
    have h5 := Nat.ModEq.cancel_left_of_coprime hc h4
    unfold Nat.ModEq at h5
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h5
  have himg : (Finset.range p').image g = Finset.range p' := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_image] at hy
      obtain ⟨r, -, rfl⟩ := hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp')
    · rw [Finset.card_image_of_injOn hinj]
  rw [show ((Finset.range p').filter (· ∈ G)) = ((Finset.range p').image g).filter (· ∈ G) by
    rw [himg], Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]

lemma ceil_window {p a X t : ℕ} (hp : 0 < p) (ha : a < p) :
    (X + (p - 1 - a)) / p ≤ t ↔ X ≤ p * t + a := by
  have hdm := Nat.div_add_mod (X + (p - 1 - a)) p
  have hml := Nat.mod_lt (X + (p - 1 - a)) hp
  constructor
  · intro h
    have := Nat.mul_le_mul_left p h
    omega
  · intro h
    by_contra h'
    push_neg at h'
    have := Nat.mul_le_mul_left p (show t + 1 ≤ (X + (p - 1 - a)) / p by omega)
    rw [mul_add, mul_one] at this
    omega

lemma mod_cong (a p t q : ℕ) : (a + p * (t % q)) % q = (p * t + a) % q := by
  have h1 : p * (t % q) ≡ p * t [MOD q] := (Nat.mod_modEq t q).mul_left p
  have h2 : a + p * (t % q) ≡ a + p * t [MOD q] := h1.add_left a
  rw [add_comm (p * t) a]; exact h2

lemma mod_fiber_card (s : Finset ℕ) (F : ℕ → Finset ℕ) (p A L a : ℕ) (hp : 0 < p) (ha : a < p)
    (hs : ∀ q ∈ s, 0 < q) :
    (((Finset.Ico A (A + L)).filter fun b => ∀ q ∈ s, b % q ∉ F q).filter
        (fun b => b % p = a)).card =
      gCount s (fun q => (Finset.range q).filter (fun r => (a + p * r) % q ∈ F q))
        ((A + (p - 1 - a)) / p) ((A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p) := by
  unfold gCount
  have hle : (A + (p - 1 - a)) / p ≤ (A + L + (p - 1 - a)) / p :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_sub_cancel' hle]
  symm
  apply Finset.card_bij' (fun t _ => p * t + a) (fun b _ => b / p)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    rw [ceil_window hp ha] at h1
    have h2' : ¬ ((A + L + (p - 1 - a)) / p ≤ t) := by omega
    rw [ceil_window hp ha] at h2'
    refine ⟨⟨⟨h1, by omega⟩, fun q hq hmem => h3 q hq ?_⟩, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (hs q hq), by rw [mod_cong]; exact hmem⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
    have hb : p * (b / p) + a = b := by rw [← h4]; exact Nat.div_add_mod b p
    refine ⟨⟨?_, ?_⟩, fun q hq hmem => h3 q hq ?_⟩
    · rw [ceil_window hp ha]; omega
    · have : ¬ ((A + L + (p - 1 - a)) / p ≤ b / p) := by rw [ceil_window hp ha]; omega
      omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hmem
      rw [mod_cong, hb] at hmem; exact hmem.2
  · intro t _
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt ha, add_zero]
  · intro b hb
    simp only [Finset.mem_filter] at hb
    rw [← hb.2]; exact Nat.div_add_mod b p

lemma window_len (p A L a : ℕ) (hp : 0 < p) :
    |(((A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p : ℕ) : ℝ) - (L : ℝ) / p| ≤ 1 := by
  have hle : (A + (p - 1 - a)) / p ≤ (A + L + (p - 1 - a)) / p :=
    Nat.div_le_div_right (by omega)
  have e1 := Nat.div_add_mod (A + (p - 1 - a)) p
  have e2 := Nat.div_add_mod (A + L + (p - 1 - a)) p
  have m1 := Nat.mod_lt (A + (p - 1 - a)) hp
  have m2 := Nat.mod_lt (A + L + (p - 1 - a)) hp
  obtain ⟨d, hd⟩ : ∃ d, (A + L + (p - 1 - a)) / p = (A + (p - 1 - a)) / p + d :=
    ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  have hpd : p * ((A + L + (p - 1 - a)) / p) = p * ((A + (p - 1 - a)) / p) + p * d := by
    rw [hd]; ring
  have h1 : p * d ≤ L + p := by omega
  have h2 : L ≤ p * d + p := by omega
  have hdd : (A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p = d := by omega
  rw [hdd]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1' : (p:ℝ) * d ≤ L + p := by exact_mod_cast h1
  have h2' : (L:ℝ) ≤ p * d + p := by exact_mod_cast h2
  have : (d:ℝ) - L / p = (p * d - L) / p := by field_simp
  rw [this, abs_div, abs_of_pos hp', div_le_one hp', abs_le]
  constructor <;> linarith

lemma nF_shift {p q : ℕ} (hc : Nat.Coprime q p) (hq : 0 < q) (a : ℕ) (F : ℕ → Finset ℕ) :
    nF (fun q => (Finset.range q).filter (fun r => (a + p * r) % q ∈ F q)) q = nF F q := by
  unfold nF
  rw [← affine_card hc hq a (F q)]
  congr 1
  ext r; simp only [Finset.mem_filter, Finset.mem_range]; tauto

lemma sieve_gen (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : ∀ (F : ℕ → Finset ℕ) (A L : ℕ),
    |(gCount s F A L : ℝ) - L * ∏ p ∈ s, (1 - (nF F p : ℝ) / p)| ≤
      ∏ p ∈ s, (1 + (nF F p : ℝ)) - 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro F A L
    simp [gCount]
  | insert p s hps ih =>
    intro F A L
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have ih' := ih hs'
    have hp0 : 0 < p := hp.pos
    have hpR : (0:ℝ) < p := by exact_mod_cast hp0
    have hD0 : 0 ≤ ∏ q ∈ s, (1 - (nF F q : ℝ) / q) := Finset.prod_nonneg (fun q hq => by
      have := nF_le F q
      have hq0 : (0:ℝ) < q := by exact_mod_cast (hs' q hq).pos
      rw [sub_nonneg, div_le_one hq0]; exact_mod_cast this)
    have hD1 : ∏ q ∈ s, (1 - (nF F q : ℝ) / q) ≤ 1 := Finset.prod_le_one (fun q hq => by
      have := nF_le F q
      have hq0 : (0:ℝ) < q := by exact_mod_cast (hs' q hq).pos
      rw [sub_nonneg, div_le_one hq0]; exact_mod_cast this) (fun q hq => by
      have : 0 ≤ (nF F q : ℝ) / q := by positivity
      linarith)
    have hE0 : 1 ≤ ∏ q ∈ s, (1 + (nF F q : ℝ)) := by
      have : ∏ q ∈ s, (1:ℝ) ≤ ∏ q ∈ s, (1 + (nF F q : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun q _ => by
          have : (0:ℝ) ≤ nF F q := Nat.cast_nonneg _
          linarith)
      rwa [Finset.prod_const_one] at this
    set D := ∏ q ∈ s, (1 - (nF F q : ℝ) / q) with hD
    set E1 := ∏ q ∈ s, (1 + (nF F q : ℝ)) with hE
    set T := (Finset.range p).filter (· ∈ F p) with hT
    set S := (Finset.Ico A (A + L)).filter (fun b => ∀ q ∈ s, b % q ∉ F q) with hS
    have hdec : gCount s F A L = gCount (insert p s) F A L +
        ∑ a ∈ T, (S.filter fun b => b % p = a).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      have e1 : (Finset.Ico A (A + L)).filter (fun b => ∀ q ∈ insert p s, b % q ∉ F q) =
          S.filter (fun b => ¬ (b % p ∈ T)) := by
        ext b
        simp only [hS, hT, Finset.mem_filter, Finset.forall_mem_insert, Finset.mem_range,
          Nat.mod_lt _ hp0, true_and]
        tauto
      unfold gCount
      rw [e1]
      have hcs := Finset.card_filter_add_card_filter_not (s := S) (fun b => b % p ∈ T)
      rw [hS] at hcs ⊢
      omega
    have hc : ∀ a ∈ T, |((S.filter fun b => b % p = a).card : ℝ) - (L / p) * D| ≤ E1 := by
      intro a ha
      have ha' : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      rw [hS, mod_fiber_card s F p A L a hp0 ha' (fun q hq => (hs' q hq).pos)]
      have hn : ∀ q ∈ s, nF (fun q => (Finset.range q).filter
          (fun r => (a + p * r) % q ∈ F q)) q = nF F q := fun q hq => nF_shift
        ((Nat.coprime_primes (hs' q hq) hp).mpr (fun h => hps (h ▸ hq))) (hs' q hq).pos a F
      have := ih' (fun q => (Finset.range q).filter (fun r => (a + p * r) % q ∈ F q))
        ((A + (p - 1 - a)) / p) ((A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p)
      rw [Finset.prod_congr rfl (fun q hq => by rw [hn q hq] : ∀ q ∈ s,
          (1 - (nF (fun q => (Finset.range q).filter
            (fun r => (a + p * r) % q ∈ F q)) q : ℝ) / q) = 1 - (nF F q : ℝ) / q),
        Finset.prod_congr rfl (fun q hq => by rw [hn q hq] : ∀ q ∈ s,
          (1 + (nF (fun q => (Finset.range q).filter
            (fun r => (a + p * r) % q ∈ F q)) q : ℝ)) = 1 + (nF F q : ℝ))] at this
      have hw := window_len p A L a hp0
      set len : ℝ := (((A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p : ℕ) : ℝ)
      set c : ℝ := ((gCount s (fun q => (Finset.range q).filter (fun r => (a + p * r) % q ∈ F q))
        ((A + (p - 1 - a)) / p) ((A + L + (p - 1 - a)) / p - (A + (p - 1 - a)) / p) : ℕ) : ℝ)
      have h3 : |(len - L / p) * D| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hD0]
        nlinarith [abs_nonneg (len - L / p)]
      have hsplit : c - L / p * D = (c - len * D) + (len - L / p) * D := by ring
      rw [hsplit]
      calc _ ≤ |c - len * D| + |(len - L / p) * D| := abs_add_le _ _
        _ ≤ (E1 - 1) + 1 := add_le_add this h3
        _ = E1 := by ring
    have hsum : |(∑ a ∈ T, ((S.filter fun b => b % p = a).card : ℝ)) -
        (T.card : ℝ) * ((L / p) * D)| ≤ (T.card : ℝ) * E1 := by
      have : (T.card : ℝ) * ((L / p) * D) = ∑ a ∈ T, (L / p) * D := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [this, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ a ∈ T, |((S.filter fun b => b % p = a).card : ℝ) - (L / p) * D| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ T, E1 := Finset.sum_le_sum hc
        _ = T.card * E1 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hTc : T.card = nF F p := rfl
    rw [hTc] at hsum
    have hdecR : (gCount (insert p s) F A L : ℝ) =
        gCount s F A L - ∑ a ∈ T, ((S.filter fun b => b % p = a).card : ℝ) := by
      rw [hdec]; push_cast; ring
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hdecR]
    have ih0 := ih' F A L
    have hEq : (L:ℝ) * ((1 - nF F p / p) * D) = L * D - nF F p * ((L / p) * D) := by
      field_simp
    rw [hEq]
    rw [abs_le] at ih0 hsum ⊢
    have hn0 : (0:ℝ) ≤ nF F p := Nat.cast_nonneg _
    constructor <;> nlinarith

noncomputable def forb {k : ℕ} (h : Fin k → ℕ) (p : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin k)).image fun i => (p - h i % p) % p

lemma sub_mod_self_eq {p r : ℕ} (hr : r < p) : (p - r) % p = if r = 0 then 0 else p - r := by
  split_ifs with h
  · subst h; simp
  · exact Nat.mod_eq_of_lt (by omega)

lemma forb_iff {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : 0 < p) (b : ℕ) :
    b % p ∉ forb h p ↔ ∀ i, ¬ p ∣ b + h i := by
  unfold forb
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun i => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  have h1 := Nat.mod_lt b hp
  have h2 := Nat.mod_lt (h i) hp
  rw [sub_mod_self_eq h2]
  generalize b % p = r at h1 ⊢
  generalize h i % p = u at h2 ⊢
  rw [not_iff_not]
  by_cases hru : r + u < p
  · rw [Nat.mod_eq_of_lt hru]; split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

lemma nF_forb {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : 0 < p) : nF (forb h) p = residueCount h p := by
  unfold nF residueCount
  have hsub : forb h p ⊆ Finset.range p := by
    intro y hy; unfold forb at hy; simp only [Finset.mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy; exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  unfold forb
  rw [show (fun i => (p - h i % p) % p) = (fun r => (p - r) % p) ∘ (fun i => h i % p) from rfl,
    ← Finset.image_image]
  apply Finset.card_image_of_injOn
  intro r1 hr1 r2 hr2 he
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hr1 hr2
  obtain ⟨i, rfl⟩ := hr1; obtain ⟨j, rfl⟩ := hr2
  simp only at he
  rw [sub_mod_self_eq (Nat.mod_lt _ hp), sub_mod_self_eq (Nat.mod_lt _ hp)] at he
  have := Nat.mod_lt (h i) hp; have := Nat.mod_lt (h j) hp
  split_ifs at he <;> omega

lemma roughCount_eq {k : ℕ} (h : Fin k → ℕ) (x : ℕ) :
    roughCount h x = gCount (primesThrough (cutoff x)) (forb h) 1 x := by
  unfold roughCount gCount
  have hI : Finset.Icc 1 x = Finset.Ico 1 (1 + x) := by
    ext b; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro hb <;> omega
  rw [hI]
  congr 1
  apply Finset.filter_congr
  intro b _
  unfold primorial
  constructor
  · intro H p hp
    have hpp := primesThrough_prime hp
    rw [forb_iff h hpp.pos]
    intro i hdvd
    have := Nat.coprime_prod_right_iff.mp (H i) p hp
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mp (Nat.Coprime.symm this) hdvd
  · intro H i
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hpp := primesThrough_prime hp
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr
      (((forb_iff h hpp.pos b).mp (H p hp)) i))

lemma rough_err {k : ℕ} (h : Fin k → ℕ) (x : ℕ) :
    |(roughCount h x : ℝ) - x * Dprod h (cutoff x)| ≤
      ∏ p ∈ primesThrough (cutoff x), (1 + (residueCount h p : ℝ)) := by
  rw [roughCount_eq]
  have := sieve_gen (primesThrough (cutoff x)) (fun p hp => primesThrough_prime hp) (forb h) 1 x
  have hn : ∀ p ∈ primesThrough (cutoff x), nF (forb h) p = residueCount h p :=
    fun p hp => nF_forb h (primesThrough_prime hp).pos
  have e1 : ∏ p ∈ primesThrough (cutoff x), (1 - (nF (forb h) p : ℝ) / p) =
      Dprod h (cutoff x) := by
    unfold Dprod; exact Finset.prod_congr rfl (fun p hp => by rw [hn p hp])
  have e2 : ∏ p ∈ primesThrough (cutoff x), (1 + (nF (forb h) p : ℝ)) =
      ∏ p ∈ primesThrough (cutoff x), (1 + (residueCount h p : ℝ)) :=
    Finset.prod_congr rfl (fun p hp => by rw [hn p hp])
  rw [e1, e2] at this
  linarith

noncomputable def Pq {k : ℕ} (h : Fin k → ℕ) (q : ℕ) : ℝ :=
  ∏ p ∈ primesThrough q, ((1 + (residueCount h p : ℝ)) / ((p : ℝ) - residueCount h p))

lemma prim_Dprod {k : ℕ} (h : Fin k → ℕ) (q : ℕ) :
    (primorial q : ℝ) * Dprod h q = ∏ p ∈ primesThrough q, ((p : ℝ) - residueCount h p) := by
  unfold primorial Dprod
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have : (p:ℝ) ≠ 0 := by exact_mod_cast (primesThrough_prime hp).ne_zero
  field_simp

lemma ratio_le {k : ℕ} (h : Fin k → ℕ) (hadm : Admissible h) (x : ℕ)
    (hx : primorial (cutoff x) ≤ x) :
    (∏ p ∈ primesThrough (cutoff x), (1 + (residueCount h p : ℝ))) /
      (x * Dprod h (cutoff x)) ≤ Pq h (cutoff x) := by
  have hD := Dprod_pos h hadm (cutoff x)
  have hpos : ∀ p ∈ primesThrough (cutoff x), (0:ℝ) < (p:ℝ) - residueCount h p :=
    fun p hp => by
      have := hadm p (primesThrough_prime hp)
      have : (residueCount h p : ℝ) < p := by exact_mod_cast this
      linarith
  have hprod_pos : 0 < ∏ p ∈ primesThrough (cutoff x), ((p:ℝ) - residueCount h p) :=
    Finset.prod_pos hpos
  have hle : ∏ p ∈ primesThrough (cutoff x), ((p:ℝ) - residueCount h p) ≤
      x * Dprod h (cutoff x) := by
    rw [← prim_Dprod]
    apply mul_le_mul_of_nonneg_right _ hD.le
    exact_mod_cast hx
  unfold Pq
  rw [Finset.prod_div_distrib]
  exact div_le_div_of_nonneg_left (Finset.prod_nonneg (fun p _ => by positivity)) hprod_pos hle

lemma card_primesThrough (q : ℕ) : (primesThrough q).card = Nat.primeCounting q := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_eq_filter_range]
  rfl

lemma Pq_tendsto {k : ℕ} (h : Fin k → ℕ) (hadm : Admissible h) :
    Tendsto (fun q => Pq h q) atTop (𝓝 0) := by
  have hfac_pos : ∀ p, p.Prime →
      0 < (1 + (residueCount h p : ℝ)) / ((p:ℝ) - residueCount h p) := by
    intro p hp
    have := hadm p hp
    have : (residueCount h p : ℝ) < p := by exact_mod_cast this
    have : (0:ℝ) ≤ residueCount h p := Nat.cast_nonneg _
    apply div_pos <;> linarith
  have hfac_half : ∀ p, p.Prime → 3 * k + 2 < p →
      (1 + (residueCount h p : ℝ)) / ((p:ℝ) - residueCount h p) ≤ 1 / 2 := by
    intro p hp hq
    have hk : residueCount h p ≤ k := by
      unfold residueCount; exact (Finset.card_image_le).trans (by simp)
    have hkR : (residueCount h p : ℝ) ≤ k := by exact_mod_cast hk
    have hpR : (3 * k + 2 : ℝ) < p := by exact_mod_cast hq
    rw [div_le_iff₀ (by linarith)]
    linarith
  set q0 := 3 * k + 2
  set C := (primesThrough q0).card
  have hbound : ∀ q, q0 ≤ q →
      Pq h q ≤ Pq h q0 * (1 / 2) ^ ((primesThrough q).card - C) := by
    intro q hq
    have hsub : primesThrough q0 ⊆ primesThrough q := by
      intro p hp; rw [mem_primesThrough] at hp ⊢; exact ⟨hp.1.trans hq, hp.2⟩
    unfold Pq
    rw [← Finset.prod_sdiff hsub, mul_comm, ← Finset.card_sdiff_of_subset hsub]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
      (fun p hp => (hfac_pos p (primesThrough_prime hp)).le))
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun p hp => (hfac_pos p
      (primesThrough_prime (Finset.mem_sdiff.mp hp).1)).le)
    intro p hp
    rw [Finset.mem_sdiff, mem_primesThrough, mem_primesThrough] at hp
    apply hfac_half p hp.1.2
    by_contra hcon
    exact hp.2 ⟨by omega, hp.1.2⟩
  have hcard : Tendsto (fun q => (primesThrough q).card - C) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp Nat.tendsto_primeCounting) (N + C)
    exact ⟨M, fun q hq => by have := hM q hq; rw [card_primesThrough]; omega⟩
  have hg : Tendsto (fun q => Pq h q0 * (1 / 2 : ℝ) ^ ((primesThrough q).card - C)) atTop
      (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).comp hcard).const_mul (Pq h q0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Eventually.of_forall fun q =>
      Finset.prod_nonneg (fun p hp => (hfac_pos p (primesThrough_prime hp)).le)
  · filter_upwards [eventually_ge_atTop q0] with q hq
    exact hbound q hq

lemma sieve_asymp {k : ℕ} (h : Fin k → ℕ) (hadm : Admissible h) :
    Tendsto (fun x : ℕ => (roughCount h x : ℝ) / (x * Dprod h (cutoff x))) atTop (𝓝 1) := by
  have hP := (Pq_tendsto h hadm).comp tendsto_cutoff
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hP
  filter_upwards [eventually_ge_atTop 2] with x hx
  obtain ⟨-, hprim, -⟩ := cutoff_spec x hx
  have hD := Dprod_pos h hadm (cutoff x)
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxD : 0 < (x:ℝ) * Dprod h (cutoff x) := mul_pos hx0 hD
  rw [Real.norm_eq_abs, show (roughCount h x : ℝ) / (x * Dprod h (cutoff x)) - 1 =
    ((roughCount h x : ℝ) - x * Dprod h (cutoff x)) / (x * Dprod h (cutoff x)) by
      field_simp, abs_div, abs_of_pos hxD]
  calc _ ≤ (∏ p ∈ primesThrough (cutoff x), (1 + (residueCount h p : ℝ))) /
        (x * Dprod h (cutoff x)) := div_le_div_of_nonneg_right (rough_err h x) hxD.le
    _ ≤ _ := ratio_le h hadm x hprim

theorem part1 (k : ℕ) (h : Fin k → ℕ) (hmono : StrictMono h) (hadm : Admissible h) :
    let gamma := Real.eulerMascheroniConstant
    let roughMain := fun x : ℕ =>
      singularSeries h * Real.exp (-(k : ℝ) * gamma) * x / (Real.log (Real.log x)) ^ k
    let primeMain := fun x : ℕ => singularSeries h * x / (Real.log x) ^ k
    let factor := fun x : ℕ => ((primesThrough (cutoff x)).card * Real.exp (-gamma)) ^ k
    Tendsto (fun x : ℕ => (roughCount h x : ℝ) / roughMain x) atTop (𝓝 1) ∧
    (Tendsto (fun x : ℕ => (primeCount h x : ℝ) / ((roughCount h x : ℝ) / factor x))
        atTop (𝓝 1) ↔
      Tendsto (fun x : ℕ => (primeCount h x : ℝ) / primeMain x) atTop (𝓝 1)) := by
  intro gamma roughMain primeMain factor
  obtain ⟨hG, hS⟩ := singular_tendsto h hmono hadm
  have hR := sieve_asymp h hadm
  have hM := mertens3.comp tendsto_cutoff
  have hG' := hG.comp tendsto_cutoff
  have hL := log_cutoff_ratio
  have hP := pi_cutoff_ratio
  set S := singularSeries h
  -- ratio 1
  have key : Tendsto (fun x : ℕ => (roughCount h x : ℝ) / roughMain x) atTop (𝓝 1) := by
    have hlim : Tendsto (fun x : ℕ =>
        ((roughCount h x : ℝ) / (x * Dprod h (cutoff x))) *
        ((∏ p ∈ primesThrough (cutoff x), fac h p) / S) *
        (mprod (cutoff x) * Real.log (cutoff x) * Real.exp gamma) ^ k *
        (Real.log (Real.log x) / Real.log (cutoff x)) ^ k) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℕ => (∏ p ∈ primesThrough (cutoff x), fac h p) / S)
          atTop (𝓝 1) := by
        have := hG'.div_const S
        rwa [div_self hS] at this
      have h2 : Tendsto (fun x : ℕ => mprod (cutoff x) * Real.log (cutoff x) * Real.exp gamma)
          atTop (𝓝 1) := by
        have := hM.mul_const (Real.exp gamma)
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have h3 : Tendsto (fun x : ℕ => Real.log (Real.log x) / Real.log (cutoff x))
          atTop (𝓝 1) := by
        have := hL.inv₀ (by norm_num)
        simpa using this
      have := ((hR.mul h1).mul (h2.pow k)).mul (h3.pow k)
      simpa using this
    apply hlim.congr'
    filter_upwards [eventually_cutoff_ge 2, eventually_loglog_pos, eventually_gt_atTop 0]
      with x hx hll hx0
    have hD := Dprod_pos h hadm (cutoff x)
    rw [Dprod_eq] at hD ⊢
    have hlq : 0 < Real.log (cutoff x) :=
      Real.log_pos (by exact_mod_cast (show 1 < cutoff x by omega))
    have hx0' : (0:ℝ) < x := by exact_mod_cast hx0
    have hm : mprod (cutoff x) ≠ 0 := (mprod_pos _).ne'
    have hGn : (∏ p ∈ primesThrough (cutoff x), fac h p) ≠ 0 := by
      intro h0; rw [h0] at hD; simp at hD
    simp only [roughMain, gamma]
    rw [mul_pow, mul_pow, div_pow, neg_mul, Real.exp_neg, ← Real.exp_nat_mul]
    have he := Real.exp_pos (k * Real.eulerMascheroniConstant)
    have := pow_pos hlq k
    have := pow_pos hll k
    field_simp
    exact (mul_div_cancel_right₀ _ hS).symm
  have hT : Tendsto (fun x : ℕ => ((roughCount h x : ℝ) / factor x) / primeMain x)
      atTop (𝓝 1) := by
    have := key.mul (hP.pow k)
    simp only [one_pow, mul_one] at this
    apply this.congr'
    filter_upwards [eventually_cutoff_ge 2, eventually_loglog_pos, eventually_gt_atTop 1]
      with x hx hll hx1
    have hc : 0 < ((primesThrough (cutoff x)).card : ℝ) := by
      have : 2 ∈ primesThrough (cutoff x) := mem_primesThrough.mpr ⟨hx, Nat.prime_two⟩
      exact_mod_cast Finset.card_pos.mpr ⟨2, this⟩
    have hlx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
    have hx0' : (0:ℝ) < x := by positivity
    simp only [roughMain, primeMain, factor, gamma]
    rw [mul_pow, div_pow, mul_pow, neg_mul, Real.exp_neg, ← Real.exp_nat_mul, mul_neg,
      Real.exp_neg]
    have he := Real.exp_pos (k * Real.eulerMascheroniConstant)
    have := pow_pos hlx k
    have := pow_pos hll k
    have := pow_pos hc k
    field_simp
  have hRne : ∀ᶠ x : ℕ in atTop, ((roughCount h x : ℝ) / factor x) / primeMain x ≠ 0 :=
    hT.eventually_ne one_ne_zero
  refine ⟨key, fun H => ?_, fun H => ?_⟩
  · have := Tendsto.mul H hT
    rw [one_mul] at this
    apply this.congr'
    filter_upwards [hRne] with x hx
    have h1 : (roughCount h x : ℝ) / factor x ≠ 0 := by
      intro h0; apply hx; rw [h0, zero_div]
    have h2 : primeMain x ≠ 0 := by
      intro h0; apply hx; rw [h0, div_zero]
    try simp only [Pi.div_apply]
    generalize ((roughCount h x : ℝ) / factor x) = A at h1 ⊢
    generalize primeMain x = B at h2 ⊢
    field_simp
  · have := Tendsto.div H hT one_ne_zero
    rw [div_one] at this
    apply this.congr'
    filter_upwards [hRne] with x hx
    have h1 : (roughCount h x : ℝ) / factor x ≠ 0 := by
      intro h0; apply hx; rw [h0, zero_div]
    have h2 : primeMain x ≠ 0 := by
      intro h0; apply hx; rw [h0, div_zero]
    try simp only [Pi.div_apply]
    generalize ((roughCount h x : ℝ) / factor x) = A at h1 ⊢
    generalize primeMain x = B at h2 ⊢
    field_simp

end OMA.S_mo_338247

theorem OMA.solution : type_of% @OMA.S_mo_338247.main := by
  refine ⟨?_, OMA.S_mo_338247.goldbach_exact, OMA.S_mo_338247.goldbach_not_tendsto⟩
  intro k hk h _ hmono hadm
  exact OMA.S_mo_338247.part1 k h hmono hadm
