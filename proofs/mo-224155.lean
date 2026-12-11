import OMAStatements.S_mo_224155

namespace OMA.P_mo_224155

open OMA.S_mo_224155

/-!
# Proof of MO 224155: Centerless Finite Groups with Three Prime Divisors

We prove all three parts of `OMA.S_mo_224155.main` with zero additional imports beyond the
statement module:
1. General criteria for solvable and centerless finite groups (derived series last non-trivial term;
   non-trivial center of finite `p`-groups).
2. Sufficient conditions for `{p, q, r}`-groups: normal Sylow `r`-subgroup yields a non-trivial
   normal abelian subgroup `Z(R)`; Sylow towers yield solvability; every group of square-free
   three-prime order `p * q * r` (`p < q < r`) has a normal Sylow `r`-subgroup and is solvable.
3. Unboundedness and complete trichotomy for centerless `{2, 3, 5}`-groups via explicit finite
   constructions `(D₁₅)^k`, `(A₅)^k`, and `D₁₅ × (A₅)^k`, including a self-contained proof of the
   simplicity of `A₅`.
-/

/-! ## Section 0: Elementary Cardinality & Divisibility Helpers -/

private lemma fintype_card_mul_index {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [Fintype H] [Fintype (G ⧸ H)] :
    Fintype.card H * Fintype.card (G ⧸ H) = Fintype.card G := by
  have h := Subgroup.card_mul_index H
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card] at h

private lemma fintype_card_mul_index' {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [Fintype H] :
    Fintype.card H * H.index = Fintype.card G := by
  have h := Subgroup.card_mul_index H
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h

private lemma prime_factorization_of_ne {a b : ℕ} (ha : a.Prime) (hne : a ≠ b) :
    a.factorization b = 0 := by
  rw [ha.factorization, Finsupp.single_eq_of_ne hne.symm]

private lemma dvd_prime_mul_prime {a p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : a ∣ p * q) :
    a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  rcases Nat.dvd_mul.mp h with ⟨m, n, hm, hn, rfl⟩
  rcases (Nat.dvd_prime hp).mp hm with hm1 | hmp <;>
  rcases (Nat.dvd_prime hq).mp hn with hn1 | hnq
  · exact Or.inl (by rw [hm1, hn1, mul_one])
  · exact Or.inr (Or.inr (Or.inl (by rw [hm1, hnq, one_mul])))
  · exact Or.inr (Or.inl (by rw [hmp, hn1, mul_one]))
  · exact Or.inr (Or.inr (Or.inr (by rw [hmp, hnq])))

private lemma perm_mul_swap_mul_inv {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (x y : α) :
    π * Equiv.swap x y * π⁻¹ = Equiv.swap (π x) (π y) := by
  ext z
  change π (Equiv.swap x y (π⁻¹ z)) = Equiv.swap (π x) (π y) z
  by_cases hzx : z = π x
  · subst hzx
    simp [Equiv.swap_apply_left]
  · by_cases hzy : z = π y
    · subst hzy
      simp [Equiv.swap_apply_right]
    · have h1 : π⁻¹ z ≠ x := fun h => hzx (by rw [← h]; exact (Equiv.apply_symm_apply π z).symm)
      have h2 : π⁻¹ z ≠ y := fun h => hzy (by rw [← h]; exact (Equiv.apply_symm_apply π z).symm)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact Equiv.apply_symm_apply π z

/-! ## Section 1: General Criteria (Part 1) & Finite `p`-Group Solvability -/

private lemma part1_solvable_has_normal_abelian (G : Type) [Group G] [Fintype G]
    (hcard : 1 < Fintype.card G) (hsolv : Group.IsSolvable G) :
    HasNontrivialNormalAbelianSubgroup G := by
  classical
  have htop : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have hsub : Subsingleton G := by
      refine ⟨fun a b => ?_⟩
      have hab : a * b⁻¹ ∈ (⊤ : Subgroup G) := trivial
      rw [h, Subgroup.mem_bot] at hab
      exact mul_inv_eq_one.mp hab
    have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨n, hn⟩ := hsolv.solvable
  have h0 : derivedSeries G 0 ≠ ⊥ := by
    simpa only [derivedSeries_zero] using htop
  have hEx : ∃ k : ℕ, derivedSeries G k ≠ ⊥ ∧ derivedSeries G (k + 1) = ⊥ := by
    induction n with
    | zero => exact absurd hn h0
    | succ m ih =>
      by_cases hm : derivedSeries G m = ⊥
      · exact ih hm
      · exact ⟨m, hm, hn⟩
  rcases hEx with ⟨k, hkNe, hkSucc⟩
  refine ⟨derivedSeries G k, derivedSeries_normal G k, hkNe, ?_⟩
  rw [derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer] at hkSucc
  intro x hx y hy
  exact (hkSucc hx y hy).symm

private lemma isPGroup_of_primeFactors_subset_singleton {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hsub : ∀ q ∈ (Fintype.card G).primeFactors, q = p) :
    IsPGroup p G := by
  have hne : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hpow : Fintype.card G = p ^ (Fintype.card G).factorization p := by
    calc Fintype.card G
        = (Fintype.card G).factorization.prod (fun q k => q ^ k) :=
          (Nat.prod_factorization_pow_eq_self hne).symm
      _ = ∏ q ∈ (Fintype.card G).factorization.support, q ^ (Fintype.card G).factorization q := rfl
      _ = p ^ (Fintype.card G).factorization p := by
          by_cases hmem : p ∈ (Fintype.card G).factorization.support
          · have hsupp : (Fintype.card G).factorization.support = {p} := by
              ext q
              simp only [Nat.support_factorization, Finset.mem_singleton]
              exact ⟨fun hq => hsub q hq, fun hq => by subst hq; rwa [← Nat.support_factorization]⟩
            rw [hsupp, Finset.prod_singleton]
          · have hsupp : (Fintype.card G).factorization.support = ∅ := by
              ext q
              simp only [Nat.support_factorization, Finset.notMem_empty, iff_false]
              intro hq
              have hqp : q = p := hsub q hq
              subst hqp
              exact hmem (Nat.support_factorization (Fintype.card G) ▸ hq)
            have h0 : (Fintype.card G).factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [hsupp, Finset.prod_empty, h0, pow_zero]
  exact IsPGroup.of_card (by rw [Nat.card_eq_fintype_card]; exact hpow)

private lemma part1_centerless_two_primes (G : Type) [Group G] [Fintype G]
    (hcard : 1 < Fintype.card G) (hcent : IsCenterless G) :
    2 ≤ (primeDivisors G).card := by
  have hneEmpty : (primeDivisors G).Nonempty := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcard)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, Fintype.card_ne_zero⟩⟩
  by_contra hlt
  have hcard1 : (primeDivisors G).card = 1 := by
    have hpos : 0 < (primeDivisors G).card := Finset.card_pos.mpr hneEmpty
    omega
  obtain ⟨p, hpSet⟩ := Finset.card_eq_one.mp hcard1
  have hpMem : p ∈ primeDivisors G := by rw [hpSet]; exact Finset.mem_singleton_self p
  have hpPrime : p.Prime := (Nat.mem_primeFactors.mp hpMem).1
  have hPGroup : IsPGroup p G := isPGroup_of_primeFactors_subset_singleton (fun q hq => by
    change q ∈ primeDivisors G at hq
    rw [hpSet, Finset.mem_singleton] at hq
    exact hq)
  have : Fact p.Prime := ⟨hpPrime⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hCentNontriv : Nontrivial (Subgroup.center G) := hPGroup.center_nontrivial
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hCentNontriv
  rw [IsCenterless] at hcent
  rw [hcent, Subgroup.mem_bot] at hx hy
  apply hxy
  exact Subtype.ext (hx.trans hy.symm)

private lemma isSolvable_of_isPGroup_finite {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (G : Type*) [Group G] [Fintype G],
      Fintype.card G ≤ n → IsPGroup p G → Group.IsSolvable G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n with
  | zero =>
    intro G _ _ hle _
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  | succ n ih =>
    intro G _ _ hle hP
    by_cases hcard1 : Fintype.card G ≤ 1
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard1
      exact Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
    · have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hCentNontriv : Nontrivial (Subgroup.center G) := hP.center_nontrivial
      have hCentCard : 1 < Fintype.card (Subgroup.center G) :=
        Fintype.one_lt_card_iff_nontrivial.mpr hCentNontriv
      have : Group.IsSolvable (Subgroup.center G) :=
        Group.isSolvable_of_comm (fun a b => Subtype.ext (a.2.comm b.1))
      have hQuotCard : Fintype.card (G ⧸ Subgroup.center G) < Fintype.card G := by
        have hmul : Fintype.card (G ⧸ Subgroup.center G) * Fintype.card (Subgroup.center G) =
            Fintype.card G := by
          rw [mul_comm]
          exact fintype_card_mul_index (Subgroup.center G)
        nlinarith [Fintype.card_pos (α := G ⧸ Subgroup.center G)]
      have hQuotP : IsPGroup p (G ⧸ Subgroup.center G) :=
        hP.to_quotient (Subgroup.center G)
      have : Group.IsSolvable (G ⧸ Subgroup.center G) :=
        ih (G ⧸ Subgroup.center G) (by omega) hQuotP
      refine Group.isSolvable_of_ker_le_range (Subgroup.center G).subtype
        (QuotientGroup.mk' (Subgroup.center G)) ?_
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype]

/-! ## Section 2: Sufficient Conditions for `{p, q, r}`-Groups (Part 2) -/

private lemma part2_normal_sylow_has_normal_abelian
    (G : Type) [Group G] [Fintype G] (r : ℕ)
    (hrMem : r ∈ primeDivisors G) (hSyl : HasNormalSylow r G) :
    HasNontrivialNormalAbelianSubgroup G := by
  classical
  have hrPrime : r.Prime := (Nat.mem_primeFactors.mp hrMem).1
  have hrDvd : r ∣ Fintype.card G := (Nat.mem_primeFactors.mp hrMem).2.1
  have : Fact r.Prime := ⟨hrPrime⟩
  rcases hSyl with ⟨R, hRnorm⟩
  have hRcard : Nat.card (R : Subgroup G) = r ^ (Nat.card G).factorization r :=
    Sylow.card_eq_multiplicity R
  have hfactPos : 0 < (Nat.card G).factorization r := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.Prime.factorization_pos_of_dvd hrPrime Fintype.card_ne_zero hrDvd
  have hRgt1 : 1 < Fintype.card (R : Subgroup G) := by
    rw [← Nat.card_eq_fintype_card, hRcard]
    have hle : r ≤ r ^ (Nat.card G).factorization r := by
      simpa only [pow_one] using Nat.pow_le_pow_right hrPrime.pos hfactPos
    have hr1 : 1 < r := hrPrime.one_lt
    omega
  have : Nontrivial (R : Subgroup G) := Fintype.one_lt_card_iff_nontrivial.mp hRgt1
  have hRP : IsPGroup r (R : Subgroup G) := R.isPGroup'
  have hZRNontriv : Nontrivial (Subgroup.center (R : Subgroup G)) := hRP.center_nontrivial
  let Z : Subgroup G := (Subgroup.center (R : Subgroup G)).map (R : Subgroup G).subtype
  have hZnorm : Z.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨⟨x₀, hx₀R⟩, hx₀Z, rfl⟩
    have hgxR : g * x₀ * g⁻¹ ∈ (R : Subgroup G) := hRnorm.conj_mem x₀ hx₀R g
    refine ⟨⟨g * x₀ * g⁻¹, hgxR⟩, ?_, rfl⟩
    change ⟨g * x₀ * g⁻¹, hgxR⟩ ∈ Subgroup.center (R : Subgroup G)
    rw [Subgroup.mem_center_iff]
    rintro ⟨y, hyR⟩
    apply Subtype.ext
    change y * (g * x₀ * g⁻¹) = (g * x₀ * g⁻¹) * y
    have hgyR : g⁻¹ * y * g ∈ (R : Subgroup G) := by
      simpa only [inv_inv] using hRnorm.conj_mem y hyR g⁻¹
    have hcomm : (⟨g⁻¹ * y * g, hgyR⟩ : (R : Subgroup G)) * ⟨x₀, hx₀R⟩ =
        ⟨x₀, hx₀R⟩ * ⟨g⁻¹ * y * g, hgyR⟩ :=
      (Subgroup.mem_center_iff.mp hx₀Z) ⟨g⁻¹ * y * g, hgyR⟩
    have hcomm' : g⁻¹ * y * g * x₀ = x₀ * (g⁻¹ * y * g) := congrArg Subtype.val hcomm
    calc y * (g * x₀ * g⁻¹)
        = g * (g⁻¹ * y * g * x₀) * g⁻¹ := by group
      _ = g * (x₀ * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm']
      _ = g * x₀ * g⁻¹ * y := by group
  have hZne : Z ≠ ⊥ := by
    intro hZbot
    obtain ⟨a, b, hab⟩ := hZRNontriv
    have ha : (a.1 : G) ∈ Z := ⟨a.1, a.2, rfl⟩
    have hb : (b.1 : G) ∈ Z := ⟨b.1, b.2, rfl⟩
    rw [hZbot, Subgroup.mem_bot] at ha hb
    apply hab
    exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
  refine ⟨Z, hZnorm, hZne, ?_⟩
  rintro x ⟨x₀, hx₀, rfl⟩ y ⟨y₀, hy₀, rfl⟩
  have hc : y₀ * x₀ = x₀ * y₀ := (Subgroup.mem_center_iff.mp hx₀) y₀
  exact (congrArg Subtype.val hc).symm

private lemma part2_sylow_tower_solvable
    (G : Type) [Group G] [Fintype G] (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpi : primeDivisors G = {p, q, r})
    (R : Sylow r G) [hRnorm : (R : Subgroup G).Normal]
    (hQbar : HasNormalSylow q (G ⧸ (R : Subgroup G))) :
    Group.IsSolvable G ∧ HasNontrivialNormalAbelianSubgroup G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  rcases hQbar with ⟨Qbar, hQnorm⟩
  have : (Qbar : Subgroup (G ⧸ (R : Subgroup G))).Normal := hQnorm
  have : Group.IsSolvable (R : Subgroup G) :=
    isSolvable_of_isPGroup_finite hr (Fintype.card (R : Subgroup G)) (R : Subgroup G)
      le_rfl R.isPGroup'
  have : Group.IsSolvable (Qbar : Subgroup (G ⧸ (R : Subgroup G))) :=
    isSolvable_of_isPGroup_finite hq (Fintype.card (Qbar : Subgroup (G ⧸ (R : Subgroup G))))
      (Qbar : Subgroup (G ⧸ (R : Subgroup G))) le_rfl Qbar.isPGroup'
  let Q1 := G ⧸ (R : Subgroup G)
  let Q2 := Q1 ⧸ (Qbar : Subgroup Q1)
  have hCardQ1 : Fintype.card Q1 * Fintype.card (R : Subgroup G) = Fintype.card G := by
    rw [mul_comm]
    exact fintype_card_mul_index (R : Subgroup G)
  have hCardQ2 : Fintype.card Q2 * Fintype.card (Qbar : Subgroup Q1) = Fintype.card Q1 := by
    rw [mul_comm]
    exact fintype_card_mul_index (Qbar : Subgroup Q1)
  have hQ1NotDvdR : ¬ r ∣ Fintype.card Q1 := by
    intro hrdvd
    have hRcard : Fintype.card (R : Subgroup G) = r ^ (Fintype.card G).factorization r := by
      simpa only [Nat.card_eq_fintype_card] using Sylow.card_eq_multiplicity R
    have hpow : r ^ ((Fintype.card G).factorization r + 1) ∣ Fintype.card G := by
      set e := (Fintype.card G).factorization r
      rw [← hCardQ1, hRcard, pow_succ']
      exact mul_dvd_mul hrdvd dvd_rfl
    have hle : (Fintype.card G).factorization r + 1 ≤ (Fintype.card G).factorization r :=
      (Nat.Prime.pow_dvd_iff_le_factorization hr Fintype.card_ne_zero).mp hpow
    omega
  have hQ2NotDvdQ : ¬ q ∣ Fintype.card Q2 := by
    intro hqdvd
    have hQcard : Fintype.card (Qbar : Subgroup Q1) = q ^ (Fintype.card Q1).factorization q := by
      simpa only [Nat.card_eq_fintype_card] using Sylow.card_eq_multiplicity Qbar
    have hpow : q ^ ((Fintype.card Q1).factorization q + 1) ∣ Fintype.card Q1 := by
      set e := (Fintype.card Q1).factorization q
      rw [← hCardQ2, hQcard, pow_succ']
      exact mul_dvd_mul hqdvd dvd_rfl
    have hle : (Fintype.card Q1).factorization q + 1 ≤ (Fintype.card Q1).factorization q :=
      (Nat.Prime.pow_dvd_iff_le_factorization hq Fintype.card_ne_zero).mp hpow
    omega
  have hQ2P : IsPGroup p Q2 := by
    refine isPGroup_of_primeFactors_subset_singleton (fun s hs => ?_)
    have hsPrime : s.Prime := (Nat.mem_primeFactors.mp hs).1
    have hsDvdQ2 : s ∣ Fintype.card Q2 := (Nat.mem_primeFactors.mp hs).2.1
    have hsDvdQ1 : s ∣ Fintype.card Q1 := dvd_trans hsDvdQ2 (Dvd.intro _ hCardQ2)
    have hsDvdG : s ∣ Fintype.card G := dvd_trans hsDvdQ1 (Dvd.intro _ hCardQ1)
    have hsMem : s ∈ primeDivisors G :=
      Nat.mem_primeFactors.mpr ⟨hsPrime, hsDvdG, Fintype.card_ne_zero⟩
    rw [hpi] at hsMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsMem
    rcases hsMem with rfl | rfl | rfl
    · rfl
    · exact absurd hsDvdQ2 hQ2NotDvdQ
    · exact absurd hsDvdQ1 hQ1NotDvdR
  have : Group.IsSolvable Q2 :=
    isSolvable_of_isPGroup_finite hp (Fintype.card Q2) Q2 le_rfl hQ2P
  have : Group.IsSolvable Q1 := by
    refine Group.isSolvable_of_ker_le_range (Qbar : Subgroup Q1).subtype
      (QuotientGroup.mk' (Qbar : Subgroup Q1)) ?_
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
  have hSolvG : Group.IsSolvable G := by
    refine Group.isSolvable_of_ker_le_range (R : Subgroup G).subtype
      (QuotientGroup.mk' (R : Subgroup G)) ?_
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
  have hrMem : r ∈ primeDivisors G := by rw [hpi]; simp
  exact ⟨hSolvG, part2_normal_sylow_has_normal_abelian G r hrMem ⟨R, hRnorm⟩⟩

/-- In a group of order `p * q` with primes `p < q`, the Sylow `q`-subgroup is unique and normal. -/
private lemma normal_sylow_of_card_pq {G : Type*} [Group G] [Fintype G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Fintype.card G = p * q) :
    HasNormalSylow q G := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hQcard : Fintype.card (Q : Subgroup G) = q := by
    have hmul := Sylow.card_eq_multiplicity Q
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
    have hfact : (p * q).factorization q = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        hq.factorization_self, prime_factorization_of_ne hp (ne_of_lt hpq),
        zero_add]
    rw [hfact, pow_one] at hmul
    exact hmul
  have hQidx : (Q : Subgroup G).index = p := by
    have h := fintype_card_mul_index' (Q : Subgroup G)
    rw [hQcard, hcard, mul_comm p q] at h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h
  have hdvd : Nat.card (Sylow q G) ∣ p := by
    simpa only [hQidx] using Sylow.card_dvd_index Q
  have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  have hcard1 : Nat.card (Sylow q G) = 1 := by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact h1
    · rw [hp'] at hmod
      have hpMod : p % q = p := Nat.mod_eq_of_lt hpq
      have h1Mod : 1 % q = 1 := Nat.mod_eq_of_lt hq.one_lt
      change p % q = 1 % q at hmod
      rw [hpMod, h1Mod] at hmod
      exact absurd hmod (ne_of_gt hp.one_lt)
  have : Subsingleton (Sylow q G) := by
    rw [Nat.card_eq_fintype_card] at hcard1
    exact Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
  exact ⟨Q, Sylow.normal_of_subsingleton Q⟩

/-- Distinct subgroups of the same prime order `r` intersect trivially, so their non-identity
elements are pairwise disjoint and yield `n * (r - 1)` distinct elements of order `r`. -/
private lemma card_elements_of_prime_order {G : Type*} [Group G] [Fintype G]
    {r : ℕ} (hr : r.Prime) (hOrder : ∀ P : Sylow r G, Nat.card (P : Subgroup G) = r) :
    let S : Finset G := Finset.univ.filter (fun g : G => orderOf g = r)
    Fintype.card (Sylow r G) * (r - 1) ≤ S.card := by
  classical
  have hOrder' : ∀ P : Sylow r G, Fintype.card (P : Subgroup G) = r := fun P => by
    rw [← Nat.card_eq_fintype_card]; exact hOrder P
  intro S
  let f : Sylow r G → Finset G := fun P =>
    (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1))
  have hSub : ∀ P : Sylow r G, f P ⊆ S := by
    intro P g hg
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdvd : orderOf g ∣ r := by
      have h1 : orderOf (⟨g, hg.1⟩ : (P : Subgroup G)) ∣ Fintype.card (P : Subgroup G) :=
        orderOf_dvd_card
      rw [hOrder' P, ← Subgroup.orderOf_coe (⟨g, hg.1⟩ : (P : Subgroup G))] at h1
      exact h1
    rcases (Nat.dvd_prime hr).mp hdvd with h1 | hr'
    · exact absurd (orderOf_eq_one_iff.mp h1) hg.2
    · exact hr'
  have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow r G)) f := by
    intro P _ Q _ hPQ
    change Disjoint (f P) (f Q)
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    apply hPQ
    apply SetLike.ext'
    have hInter : (P : Subgroup G) ⊓ (Q : Subgroup G) = (P : Subgroup G) := by
      have hle : (P : Subgroup G) ⊓ (Q : Subgroup G) ≤ (P : Subgroup G) := inf_le_left
      have hdvd : Fintype.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣
          Fintype.card (P : Subgroup G) := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle
      rw [hOrder' P] at hdvd
      rcases (Nat.dvd_prime hr).mp hdvd with h1 | hr'
      · exfalso
        have hmem : g ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := ⟨hgP.1, hgQ.1⟩
        have hsub : Subsingleton ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        have hEq : (⟨g, hmem⟩ : ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) = 1 :=
          Subsingleton.elim _ _
        exact hgP.2 (congrArg Subtype.val hEq)
      · exact Subgroup.eq_of_le_of_card_ge hle (by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hOrder' P, hr'])
    have hPsubQ : (P : Subgroup G) ≤ (Q : Subgroup G) := by
      rw [← hInter]; exact inf_le_right
    have hEqSub : (P : Subgroup G) = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hPsubQ (by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hOrder' P, hOrder' Q])
    exact congrArg (fun K : Subgroup G => (K : Set G)) hEqSub
  have hCardF : ∀ P : Sylow r G, (f P).card = r - 1 := by
    intro P
    have hEq : f P = (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).erase 1 := by
      ext g
      simp only [f, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hEq, Finset.card_erase_of_mem (by simp)]
    have hCardP : (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).card =
        Fintype.card (P : Subgroup G) :=
      (Fintype.card_subtype _).symm
    rw [hCardP, hOrder' P]
  have hBi : (Finset.univ.biUnion f).card ≤ S.card := by
    refine Finset.card_le_card ?_
    rw [Finset.biUnion_subset]
    intro P _
    exact hSub P
  rw [Finset.card_biUnion hDisj] at hBi
  have hSum : ∑ P : Sylow r G, (f P).card = Fintype.card (Sylow r G) * (r - 1) := by
    simp only [hCardF, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rwa [hSum] at hBi

private lemma part2_card_pqr
    (G : Type) [Group G] [Fintype G] (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hcard : Fintype.card G = p * q * r) :
    HasNormalSylow r G ∧ HasNontrivialNormalAbelianSubgroup G ∧ Group.IsSolvable G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hpr : p < r := lt_trans hpq hqr
  have hOrderR : ∀ P : Sylow r G, Fintype.card (P : Subgroup G) = r := by
    intro P
    have h := Sylow.card_eq_multiplicity P
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h
    have hfact : (p * q * r).factorization r = 1 := by
      rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
        Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        hr.factorization_self,
        prime_factorization_of_ne hp (ne_of_lt hpr),
        prime_factorization_of_ne hq (ne_of_lt hqr)]
    rw [hfact, pow_one] at h
    exact h
  have hOrderQ : ∀ Q : Sylow q G, Fintype.card (Q : Subgroup G) = q := by
    intro Q
    have h := Sylow.card_eq_multiplicity Q
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h
    have hfact : (p * q * r).factorization q = 1 := by
      rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
        Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        hq.factorization_self,
        prime_factorization_of_ne hp (ne_of_lt hpq),
        prime_factorization_of_ne hr (ne_of_gt hqr)]
    rw [hfact, pow_one] at h
    exact h
  obtain ⟨R₀⟩ := (inferInstance : Nonempty (Sylow r G))
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow q G))
  have hRidx : (R₀ : Subgroup G).index = p * q := by
    have h := fintype_card_mul_index' (R₀ : Subgroup G)
    rw [hOrderR R₀, hcard, mul_comm (p * q) r] at h
    exact Nat.eq_of_mul_eq_mul_left hr.pos h
  have hQidx : (Q₀ : Subgroup G).index = p * r := by
    have h := fintype_card_mul_index' (Q₀ : Subgroup G)
    rw [hOrderQ Q₀, hcard] at h
    have h' : q * (Q₀ : Subgroup G).index = q * (p * r) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq.pos h'
  have hNrDvd : Fintype.card (Sylow r G) ∣ p * q := by
    rw [← Nat.card_eq_fintype_card, ← hRidx]
    exact Sylow.card_dvd_index R₀
  have hNrMod : Fintype.card (Sylow r G) ≡ 1 [MOD r] := by
    rw [← Nat.card_eq_fintype_card]
    exact card_sylow_modEq_one r G
  have hNqDvd : Fintype.card (Sylow q G) ∣ p * r := by
    rw [← Nat.card_eq_fintype_card, ← hQidx]
    exact Sylow.card_dvd_index Q₀
  have hNqMod : Fintype.card (Sylow q G) ≡ 1 [MOD q] := by
    rw [← Nat.card_eq_fintype_card]
    exact card_sylow_modEq_one q G
  have hNr1 : Fintype.card (Sylow r G) = 1 := by
    by_contra hNrNe1
    have hNrEq : Fintype.card (Sylow r G) = p * q := by
      rcases dvd_prime_mul_prime hp hq hNrDvd with h1 | hp' | hq' | hpq'
      · exact absurd h1 hNrNe1
      · exfalso
        rw [hp'] at hNrMod
        change p % r = 1 % r at hNrMod
        rw [Nat.mod_eq_of_lt hpr, Nat.mod_eq_of_lt hr.one_lt] at hNrMod
        exact absurd hNrMod (ne_of_gt hp.one_lt)
      · exfalso
        rw [hq'] at hNrMod
        change q % r = 1 % r at hNrMod
        rw [Nat.mod_eq_of_lt hqr, Nat.mod_eq_of_lt hr.one_lt] at hNrMod
        exact absurd hNrMod (ne_of_gt hq.one_lt)
      · exact hpq'
    by_cases hNq1 : Fintype.card (Sylow q G) = 1
    · -- Case `n_q = 1`: unique normal Sylow `q`-subgroup `Q₀ ⊴ G`
      have : Subsingleton (Sylow q G) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hNq1)
      have hQnorm : (Q₀ : Subgroup G).Normal := Sylow.normal_of_subsingleton Q₀
      have hCardQuot : Fintype.card (G ⧸ (Q₀ : Subgroup G)) = p * r := by
        have h := fintype_card_mul_index (Q₀ : Subgroup G)
        rw [hOrderQ Q₀, hcard] at h
        have h' : q * Fintype.card (G ⧸ (Q₀ : Subgroup G)) = q * (p * r) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hq.pos h'
      obtain ⟨Rbar, hRbarNorm⟩ := normal_sylow_of_card_pq hp hr hpr hCardQuot
      have hRbarCard : Fintype.card (Rbar : Subgroup (G ⧸ (Q₀ : Subgroup G))) = r := by
        have h := Sylow.card_eq_multiplicity Rbar
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardQuot] at h
        have hfact : (p * r).factorization r = 1 := by
          rw [Nat.factorization_mul hp.ne_zero hr.ne_zero, Finsupp.add_apply,
            hr.factorization_self, prime_factorization_of_ne hp (ne_of_lt hpr),
            zero_add]
        rw [hfact, pow_one] at h
        exact h
      let H : Subgroup G := (Rbar : Subgroup (G ⧸ (Q₀ : Subgroup G))).comap
        (QuotientGroup.mk' (Q₀ : Subgroup G))
      have hHnorm : H.Normal := Subgroup.Normal.comap hRbarNorm _
      have hHcard : Fintype.card H = q * r := by
        let φ : H →* G ⧸ (Q₀ : Subgroup G) := (QuotientGroup.mk' (Q₀ : Subgroup G)).comp H.subtype
        have hMap : φ.range = (Rbar : Subgroup (G ⧸ (Q₀ : Subgroup G))) := by
          ext x
          constructor
          · rintro ⟨⟨g, hg⟩, rfl⟩; exact hg
          · intro hx
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Q₀ : Subgroup G) x
            exact ⟨⟨g, hx⟩, rfl⟩
        have hKer : φ.ker.map H.subtype = (Q₀ : Subgroup G) := by
          ext g
          constructor
          · rintro ⟨⟨g', _⟩, hg', rfl⟩
            exact (QuotientGroup.eq_one_iff g').mp hg'
          · intro hgQ
            have hgH : g ∈ H := by
              change QuotientGroup.mk' (Q₀ : Subgroup G) g ∈ (Rbar : Subgroup (G ⧸ (Q₀ : Subgroup G)))
              have h1 : QuotientGroup.mk' (Q₀ : Subgroup G) g = 1 :=
                (QuotientGroup.eq_one_iff g).mpr hgQ
              rw [h1]; exact (Rbar : Subgroup (G ⧸ (Q₀ : Subgroup G))).one_mem
            exact ⟨⟨g, hgH⟩, (QuotientGroup.eq_one_iff g).mpr hgQ, rfl⟩
        have hKerCard : Fintype.card φ.ker = q := by
          have hEquiv := Subgroup.equivMapOfInjective φ.ker H.subtype H.subtype_injective
          rw [Fintype.card_congr hEquiv.toEquiv, hKer, hOrderQ Q₀]
        have hRangeCard : Fintype.card φ.range = r := by
          rw [← Nat.card_eq_fintype_card, hMap, Nat.card_eq_fintype_card, hRbarCard]
        have hFirst := fintype_card_mul_index φ.ker
        have hIso := QuotientGroup.quotientKerEquivRange φ
        have hQuotCard : Fintype.card (H ⧸ φ.ker) = r := by
          rw [Fintype.card_congr hIso.toEquiv, hRangeCard]
        rw [hKerCard, hQuotCard] at hFirst
        exact hFirst.symm
      obtain ⟨R₁, _⟩ := normal_sylow_of_card_pq hq hr hqr hHcard
      have hR1card : Fintype.card (R₁ : Subgroup H) = r := by
        have h := Sylow.card_eq_multiplicity R₁
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hHcard] at h
        have hfact : (q * r).factorization r = 1 := by
          rw [Nat.factorization_mul hq.ne_zero hr.ne_zero, Finsupp.add_apply,
            hr.factorization_self, prime_factorization_of_ne hq (ne_of_lt hqr),
            zero_add]
        rw [hfact, pow_one] at h
        exact h
      let R₂ : Subgroup G := (R₁ : Subgroup H).map H.subtype
      have hR2card : Fintype.card R₂ = r := by
        have hEquiv := Subgroup.equivMapOfInjective (R₁ : Subgroup H) H.subtype H.subtype_injective
        rw [← Fintype.card_congr hEquiv.toEquiv, hR1card]
      have hR2norm : R₂.Normal := by
        refine ⟨fun x hx g => ?_⟩
        let φ : H ≃* H :=
          { toFun := fun a => ⟨g * a.1 * g⁻¹, hHnorm.conj_mem a.1 a.2 g⟩
            invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa only [inv_inv] using hHnorm.conj_mem a.1 a.2 g⁻¹⟩
            left_inv := fun a => Subtype.ext (by change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1; group)
            right_inv := fun a => Subtype.ext (by change g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1; group)
            map_mul' := fun a b => Subtype.ext (by
              change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        have hMapEq : (R₁ : Subgroup H).map φ.toMonoidHom = (R₁ : Subgroup H) := by
          have hP' : IsPGroup r ((R₁ : Subgroup H).map φ.toMonoidHom) :=
            R₁.isPGroup'.map φ.toMonoidHom
          have hCardEq : Fintype.card ((R₁ : Subgroup H).map φ.toMonoidHom) = r := by
            have hEquiv := Subgroup.equivMapOfInjective (R₁ : Subgroup H) φ.toMonoidHom φ.injective
            rw [← Fintype.card_congr hEquiv.toEquiv, hR1card]
          have hSubR1 : ∀ P : Sylow r H, P = R₁ := by
            have hCardSyl : Nat.card (Sylow r H) = 1 := by
              have hIdxR1 : (R₁ : Subgroup H).index = q := by
                have h := fintype_card_mul_index' (R₁ : Subgroup H)
                rw [hR1card, hHcard, mul_comm q r] at h
                exact Nat.eq_of_mul_eq_mul_left hr.pos h
              have hd := Sylow.card_dvd_index R₁
              rw [hIdxR1] at hd
              have hm := card_sylow_modEq_one r H
              rcases (Nat.dvd_prime hq).mp hd with h1 | hq'
              · exact h1
              · rw [hq'] at hm
                change q % r = 1 % r at hm
                rw [Nat.mod_eq_of_lt hqr, Nat.mod_eq_of_lt hr.one_lt] at hm
                exact absurd hm (ne_of_gt hq.one_lt)
            have : Subsingleton (Sylow r H) := by
              rw [Nat.card_eq_fintype_card] at hCardSyl
              exact Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hCardSyl)
            intro P; exact Subsingleton.elim P R₁
          obtain ⟨P, hle⟩ := hP'.exists_le_sylow
          have hPeq := hSubR1 P
          rw [hPeq] at hle
          exact Subgroup.eq_of_le_of_card_ge hle (by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardEq, hR1card])
        rcases hx with ⟨a, ha, rfl⟩
        have hmem : φ a ∈ (R₁ : Subgroup H) := by
          rw [← hMapEq]
          exact ⟨a, ha, rfl⟩
        exact ⟨φ a, hmem, rfl⟩
      have hR2P : IsPGroup r R₂ := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hR2card, pow_one])
      obtain ⟨R₂syl, hR2le⟩ := hR2P.exists_le_sylow
      have hR2eq : R₂ = (R₂syl : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hR2le (by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hR2card, hOrderR R₂syl])
      have hR2sylNorm : (R₂syl : Subgroup G).Normal := hR2eq ▸ hR2norm
      have hOne : Fintype.card (Sylow r G) = 1 := by
        have hNormTop : Subgroup.normalizer (R₂syl : Set G) = ⊤ :=
          Subgroup.normalizer_eq_top_iff.mpr hR2sylNorm
        rw [← Nat.card_eq_fintype_card, Sylow.card_eq_index_normalizer R₂syl,
          hNormTop, Subgroup.index_top]
      exact hNrNe1 hOne
    · -- Case `n_q > 1`: element counting yields `1 + pq(r - 1) + r(q - 1) > pqr`
      have hNqGeR : r ≤ Fintype.card (Sylow q G) := by
        rcases dvd_prime_mul_prime hp hr hNqDvd with h1 | hp' | hr' | hpr'
        · exact absurd h1 hNq1
        · exfalso
          rw [hp'] at hNqMod
          change p % q = 1 % q at hNqMod
          rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.one_lt] at hNqMod
          exact absurd hNqMod (ne_of_gt hp.one_lt)
        · omega
        · rw [hpr']
          exact Nat.le_mul_of_pos_left r hp.pos
      let Sr : Finset G := Finset.univ.filter (fun g : G => orderOf g = r)
      let Sq : Finset G := Finset.univ.filter (fun g : G => orderOf g = q)
      have hSrCard : p * q * (r - 1) ≤ Sr.card := by
        have h := card_elements_of_prime_order hr (fun P : Sylow r G => by rw [Nat.card_eq_fintype_card]; exact hOrderR P)
        rwa [hNrEq] at h
      have hSqCard : r * (q - 1) ≤ Sq.card := by
        have h := card_elements_of_prime_order hq (fun Q : Sylow q G => by rw [Nat.card_eq_fintype_card]; exact hOrderQ Q)
        exact le_trans (Nat.mul_le_mul_right (q - 1) hNqGeR) h
      have hDisjRQ : Disjoint Sr Sq := by
        rw [Finset.disjoint_left]
        intro g hgr hgq
        simp only [Sr, Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hgr hgq
        omega
      have h1NotR : (1 : G) ∉ Sr := by
        simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]
        exact ne_of_lt hr.one_lt
      have h1NotQ : (1 : G) ∉ Sq := by
        simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]
        exact ne_of_lt hq.one_lt
      have hTotal : 1 + Sr.card + Sq.card ≤ Fintype.card G := by
        have hSub : insert (1 : G) (Sr ∪ Sq) ⊆ Finset.univ := Finset.subset_univ _
        have hCard := Finset.card_le_card hSub
        rw [Finset.card_univ, Finset.card_insert_of_notMem
          (by simp [h1NotR, h1NotQ]), Finset.card_union_of_disjoint hDisjRQ] at hCard
        omega
      rw [hcard] at hTotal
      have hInequality : p * q * r < 1 + p * q * (r - 1) + r * (q - 1) := by
        have hp1 : 1 ≤ p := hp.pos
        have hq1 : 1 ≤ q := hq.pos
        have hr1 : 1 ≤ r := hr.pos
        zify [hp1, hq1, hr1]
        nlinarith
      omega
  have : Subsingleton (Sylow r G) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hNr1)
  have hRnorm : (R₀ : Subgroup G).Normal := Sylow.normal_of_subsingleton R₀
  have hCardQuot : Fintype.card (G ⧸ (R₀ : Subgroup G)) = p * q := by
    have h := fintype_card_mul_index (R₀ : Subgroup G)
    rw [hOrderR R₀, hcard] at h
    have h' : r * Fintype.card (G ⧸ (R₀ : Subgroup G)) = r * (p * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hr.pos h'
  have hQbar : HasNormalSylow q (G ⧸ (R₀ : Subgroup G)) :=
    normal_sylow_of_card_pq hp hq hpq hCardQuot
  have hpi : primeDivisors G = {p, q, r} := by
    ext s
    simp only [primeDivisors, hcard, Nat.mem_primeFactors, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hsdvd, _⟩
      rcases hs.dvd_mul.mp hsdvd with hspq | hsr
      · rcases hs.dvd_mul.mp hspq with hsp | hsq
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).mp hsp)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp hsq))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hs hr).mp hsr))
    · rintro (hs | hs | hs)
      · rw [hs]
        exact ⟨hp, dvd_mul_of_dvd_left (dvd_mul_right p q) r,
          mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
      · rw [hs]
        exact ⟨hq, dvd_mul_of_dvd_left (dvd_mul_left q p) r,
          mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
      · rw [hs]
        exact ⟨hr, dvd_mul_left r (p * q),
          mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hTow := part2_sylow_tower_solvable G p q r hp hq hr hpi R₀ hQbar
  exact ⟨⟨R₀, hRnorm⟩, hTow.2, hTow.1⟩

/-! ## Section 3: Explicit Groups `D₁₅` and `A₅` & Centerless `{2, 3, 5}`-Trichotomy (Part 3) -/

/-- Explicit dihedral group `D₁₅ = C₁₅ ⋊ C₂` of order `30`, represented on `ZMod 15 × Bool`. -/
private structure D15 where
  rot : ZMod 15
  ref : Bool
  deriving DecidableEq

private instance : Fintype D15 where
  elems := (Finset.univ : Finset (ZMod 15 × Bool)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(x.rot, x.ref), rfl⟩

private lemma card_D15 : Fintype.card D15 = 30 := by
  change ((Finset.univ : Finset (ZMod 15 × Bool)).map _).card = 30
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool]

private instance : Group D15 where
  mul x y := ⟨if x.ref then x.rot - y.rot else x.rot + y.rot, xor x.ref y.ref⟩
  one := ⟨0, false⟩
  inv x := ⟨if x.ref then x.rot else -x.rot, x.ref⟩
  mul_assoc x y z := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    rcases z with ⟨e, f⟩
    cases b <;> cases d <;> cases f <;>
      exact congrArg₂ D15.mk (by dsimp [HMul.hMul, Mul.mul]; ring) rfl
  one_mul x := by
    rcases x with ⟨a, b⟩
    cases b <;> exact congrArg₂ D15.mk (zero_add a) rfl
  mul_one x := by
    rcases x with ⟨a, b⟩
    cases b
    · exact congrArg₂ D15.mk (add_zero a) rfl
    · exact congrArg₂ D15.mk (sub_zero a) rfl
  inv_mul_cancel x := by
    rcases x with ⟨a, b⟩
    cases b <;> exact congrArg₂ D15.mk (by dsimp [HMul.hMul, Mul.mul, One.one, Inv.inv]; ring) rfl

private lemma isCenterless_D15 : IsCenterless D15 := by
  rw [IsCenterless, eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have h1 := (Subgroup.mem_center_iff.mp hx) ⟨0, true⟩
  have h2 := (Subgroup.mem_center_iff.mp hx) ⟨1, false⟩
  rcases x with ⟨a, b⟩
  cases b
  · have ha : 0 - a = a + 0 := by
      have := congrArg D15.rot h1
      simpa [HMul.hMul, Mul.mul] using this
    have h2a : (2 : ZMod 15) * a = 0 := by
      have : a + a = 0 := by
        calc a + a = (0 - a) + a := by rw [ha, add_zero]
          _ = 0 := by ring
      simpa [two_mul] using this
    have ha0 : a = 0 := by
      have h8 : (8 : ZMod 15) * ((2 : ZMod 15) * a) = 0 := by rw [h2a, mul_zero]
      have h16 : (8 : ZMod 15) * (2 : ZMod 15) = 1 := by decide
      rw [← mul_assoc, h16, one_mul] at h8
      exact h8
    subst ha0; rfl
  · exfalso
    have hrot : 1 + a = a - 1 := by
      have := congrArg D15.rot h2
      simpa [HMul.hMul, Mul.mul] using this
    have h20 : (2 : ZMod 15) = 0 := by
      have : (1 + a) - (a - 1) = 0 := sub_eq_zero.mpr hrot
      have hEq : (1 + a) - (a - 1) = (2 : ZMod 15) := by ring
      rw [← hEq]; exact this
    exact (by decide : (2 : ZMod 15) ≠ 0) h20

private lemma isSolvable_D15 : Group.IsSolvable D15 := by
  let rotSub : Subgroup D15 :=
    { carrier := { x | x.ref = false }
      mul_mem' := by
        rintro ⟨a, b⟩ ⟨c, d⟩ hb hd
        change b = false at hb; change d = false at hd
        subst hb; subst hd; rfl
      one_mem' := rfl
      inv_mem' := by
        rintro ⟨a, b⟩ hb
        change b = false at hb
        subst hb; rfl }
  have : Group.IsSolvable rotSub := by
    refine Group.isSolvable_of_comm (fun x y => ?_)
    rcases x with ⟨⟨a, b⟩, hb⟩
    rcases y with ⟨⟨c, d⟩, hd⟩
    change b = false at hb; change d = false at hd
    subst hb; subst hd
    apply Subtype.ext
    change (⟨a + c, false⟩ : D15) = ⟨c + a, false⟩
    congr 1; ring
  let sgn : D15 →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (if x.ref then 1 else 0)
      map_one' := rfl
      map_mul' := by
        rintro ⟨_, b⟩ ⟨_, d⟩
        cases b <;> cases d
        · rfl
        · rfl
        · rfl
        · change Multiplicative.ofAdd (0 : ZMod 2) =
            Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          rw [← ofAdd_add]
          congr 1 }
  have : Group.IsSolvable (Multiplicative (ZMod 2)) :=
    Group.isSolvable_of_comm (fun a b => mul_comm a b)
  refine Group.isSolvable_of_ker_le_range rotSub.subtype sgn ?_
  intro x hx
  rw [Subgroup.range_subtype]
  change x.ref = false
  rcases x with ⟨_, b⟩
  cases b
  · rfl
  · exfalso
    change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2) at hx
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2)) hx

/-- The alternating group `A₅ = ker(sign : Perm (Fin 5) →* ℤˣ)`. -/
private abbrev A5 : Type := (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker

private lemma card_A5 : Fintype.card A5 = 60 := by
  classical
  have hSurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hIso := QuotientGroup.quotientKerEquivOfSurjective
    (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) hSurj
  let eBool : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by cases b <;> decide }
  have hIdx : Fintype.card (Equiv.Perm (Fin 5) ⧸
      (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker) = 2 := by
    rw [Fintype.card_congr (hIso.toEquiv.trans eBool), Fintype.card_bool]
  have hMul := fintype_card_mul_index (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker
  rw [hIdx, Fintype.card_perm, Fintype.card_fin] at hMul
  change Fintype.card A5 * 2 = 120 at hMul
  omega

/-- Construct the 3-cycle `(a b c) = swap a b * swap b c` in `A₅` for pairwise distinct `a, b, c`. -/
private def mkThreeCycle (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) : A5 :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap b c) = 1
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
    decide⟩

private lemma threeCycle_apply (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mkThreeCycle a b c hab hbc).1 a = b ∧
    (mkThreeCycle a b c hab hbc).1 b = c ∧
    (mkThreeCycle a b c hab hbc).1 c = a ∧
    ∀ x : Fin 5, x ≠ a → x ≠ b → x ≠ c → (mkThreeCycle a b c hab hbc).1 x = x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Equiv.swap a b (Equiv.swap b c a) = b
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  · change Equiv.swap a b (Equiv.swap b c b) = c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · change Equiv.swap a b (Equiv.swap b c c) = a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  · intro x hxa hxb hxc
    change Equiv.swap a b (Equiv.swap b c x) = x
    rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Given three pairwise distinct elements `a, b, c : Fin 5`, there exist the other two distinct
elements `d, e : Fin 5`. -/
private lemma exists_other_two (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e : Fin 5, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by
  let S : Finset (Fin 5) := Finset.univ \ {a, b, c}
  have hCard : S.card = 2 := by
    have hSub : ({a, b, c} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    have h3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, Finset.card_univ, Fintype.card_fin, h3]
  obtain ⟨d, e, hde, hEq⟩ := Finset.card_eq_two.mp hCard
  have hd : d ∈ S := by rw [hEq]; simp
  have he : e ∈ S := by rw [hEq]; simp
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hd he
  exact ⟨d, e, hde, hd.1, hd.2.1, hd.2.2, he.1, he.2.1, he.2.2⟩

/-- Any two 3-cycles in `A₅` are conjugate in `A₅`. -/
private lemma threeCycle_conj_c012 (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : A5, σ * mkThreeCycle 0 1 2 (by decide) (by decide) * σ⁻¹ =
      mkThreeCycle a b c hab hbc := by
  obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec⟩ := exists_other_two a b c hab hac hbc
  let f : Fin 5 → Fin 5 := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
  have hfInj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij hbc |
        exact absurd hij hda.symm | exact absurd hij hdb.symm | exact absurd hij hdc.symm |
        exact absurd hij hea.symm | exact absurd hij heb.symm | exact absurd hij hec.symm |
        exact absurd hij hde | exact absurd hij.symm hab | exact absurd hij.symm hac |
        exact absurd hij.symm hbc | exact absurd hij.symm hda.symm |
        exact absurd hij.symm hdb.symm | exact absurd hij.symm hdc.symm |
        exact absurd hij.symm hea.symm | exact absurd hij.symm heb.symm |
        exact absurd hij.symm hec.symm | exact absurd hij.symm hde
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
  have hτ0 : τ 0 = a := rfl
  have hτ1 : τ 1 = b := rfl
  have hτ2 : τ 2 = c := rfl
  have hConj : ∀ π : Equiv.Perm (Fin 5), π 0 = a → π 1 = b → π 2 = c →
      π * (Equiv.swap 0 1 * Equiv.swap 1 2) * π⁻¹ = Equiv.swap a b * Equiv.swap b c := by
    intro π h0 h1 h2
    calc π * (Equiv.swap 0 1 * Equiv.swap 1 2) * π⁻¹
        = (π * Equiv.swap 0 1 * π⁻¹) * (π * Equiv.swap 1 2 * π⁻¹) := by group
      _ = Equiv.swap (π 0) (π 1) * Equiv.swap (π 1) (π 2) := by
            rw [perm_mul_swap_mul_inv, perm_mul_swap_mul_inv]
      _ = Equiv.swap a b * Equiv.swap b c := by rw [h0, h1, h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hpos | hneg
  · refine ⟨⟨τ, hpos⟩, Subtype.ext (hConj τ hτ0 hτ1 hτ2)⟩
  · let τ' : Equiv.Perm (Fin 5) := τ * Equiv.swap 3 4
    have hpos' : Equiv.Perm.sign τ' = 1 := by
      simp only [τ', map_mul, hneg, Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
      decide
    have h0' : τ' 0 = a := by
      change τ (Equiv.swap 3 4 0) = a
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hτ0]
    have h1' : τ' 1 = b := by
      change τ (Equiv.swap 3 4 1) = b
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hτ1]
    have h2' : τ' 2 = c := by
      change τ (Equiv.swap 3 4 2) = c
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hτ2]
    refine ⟨⟨τ', hpos'⟩, Subtype.ext (hConj τ' h0' h1' h2')⟩

/-- Every product of two transpositions in `S₅` lies in any normal subgroup of `A₅` that contains
the 3-cycle `(0 1 2)`. -/
private lemma swap_mul_swap_mem_of_c012_mem {N : Subgroup A5} (hN : N.Normal)
    (h012 : mkThreeCycle 0 1 2 (by decide) (by decide) ∈ N)
    (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d) :
    (⟨Equiv.swap a b * Equiv.swap c d, by
      change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
      rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) ∈ N := by
  have hAll3 : ∀ x y z : Fin 5, ∀ hxy : x ≠ y, x ≠ z → ∀ hyz : y ≠ z,
      mkThreeCycle x y z hxy hyz ∈ N := by
    intro x y z hxy hxz hyz
    obtain ⟨σ, hσ⟩ := threeCycle_conj_c012 x y z hxy hxz hyz
    rw [← hσ]
    exact hN.conj_mem _ h012 σ
  by_cases hbc : b = c
  · subst hbc
    by_cases had : a = d
    · subst had
      have hEq : (⟨Equiv.swap a b * Equiv.swap b a, by
        change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap b a) = 1
        rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) = 1 := by
        apply Subtype.ext
        change Equiv.swap a b * Equiv.swap b a = 1
        rw [Equiv.swap_comm b a]
        exact Equiv.swap_mul_self a b
      rw [hEq]; exact N.one_mem
    · exact hAll3 a b d hab had hcd
  · by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        have hEq : (⟨Equiv.swap a b * Equiv.swap a b, by
          change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap a b) = 1
          rw [map_mul, Equiv.Perm.sign_swap hab]; decide⟩ : A5) = 1 := by
          apply Subtype.ext
          exact Equiv.swap_mul_self a b
        rw [hEq]; exact N.one_mem
      · have hEq : (⟨Equiv.swap a b * Equiv.swap a d, by
          change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap a d) = 1
          rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
          mkThreeCycle b a d hab.symm hcd := by
          apply Subtype.ext
          change Equiv.swap a b * Equiv.swap a d = Equiv.swap b a * Equiv.swap a d
          rw [Equiv.swap_comm a b]
        rw [hEq]; exact hAll3 b a d hab.symm hbd hcd
    · by_cases hbd : b = d
      · subst hbd
        have hEq : (⟨Equiv.swap a b * Equiv.swap c b, by
          change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c b) = 1
          rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
          mkThreeCycle a b c hab hbc := by
          apply Subtype.ext
          change Equiv.swap a b * Equiv.swap c b = Equiv.swap a b * Equiv.swap b c
          rw [Equiv.swap_comm c b]
        rw [hEq]; exact hAll3 a b c hab hac hbc
      · by_cases had : a = d
        · subst had
          have hEq : (⟨Equiv.swap a b * Equiv.swap c a, by
            change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c a) = 1
            rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
            mkThreeCycle b a c hab.symm hac := by
            apply Subtype.ext
            change Equiv.swap a b * Equiv.swap c a = Equiv.swap b a * Equiv.swap a c
            rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
          rw [hEq]; exact hAll3 b a c hab.symm hbc hac
        · have hProd : (⟨Equiv.swap a b * Equiv.swap c d, by
            change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
            rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
            mkThreeCycle a b c hab hbc * mkThreeCycle b c d hbc hcd := by
            apply Subtype.ext
            change Equiv.swap a b * Equiv.swap c d =
              (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d)
            rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]
          rw [hProd]
          exact N.mul_mem (hAll3 a b c hab hac hbc) (hAll3 b c d hbc hbd hcd)

/-- Every permutation in `A₅` is a product of pairs of transpositions, so any normal subgroup of
`A₅` containing `(0 1 2)` equals `⊤`. -/
private lemma eq_top_of_c012_mem {N : Subgroup A5} (hN : N.Normal)
    (h012 : mkThreeCycle 0 1 2 (by decide) (by decide) ∈ N) :
    N = ⊤ := by
  have hPair : ∀ (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d),
      (⟨Equiv.swap a b * Equiv.swap c d, by
        change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
        rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) ∈ N :=
    swap_mul_swap_mem_of_c012_mem hN h012
  have hStep : ∀ (k : ℕ) (g : Equiv.Perm (Fin 5)) (hg : Equiv.Perm.sign g = 1),
      (Finset.univ.filter (fun i : Fin 5 => g i ≠ i)).card ≤ k →
      (⟨g, hg⟩ : A5) ∈ N := by
    intro k
    induction k with
    | zero =>
      intro g hg hle
      have h1 : g = 1 := by
        apply Equiv.ext; intro i
        by_contra hne
        simp only [Equiv.Perm.one_apply] at hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin 5 => g j ≠ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin 5 => g j ≠ j)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hEq : (⟨g, hg⟩ : A5) = 1 := Subtype.ext h1
      rw [hEq]; exact N.one_mem
    | succ k ih =>
      intro g hg hle
      by_cases h1 : g = 1
      · have hEq : (⟨g, hg⟩ : A5) = 1 := Subtype.ext h1
        rw [hEq]; exact N.one_mem
      · have hEx : ∃ a : Fin 5, g a ≠ a := by
          by_contra hAll
          push Not at hAll
          exact h1 (Equiv.ext hAll)
        rcases hEx with ⟨a, ha⟩
        set b := g a
        have hba : b ≠ a := ha
        let g₁ : Equiv.Perm (Fin 5) := Equiv.swap a b * g
        have hg₁Sign : Equiv.Perm.sign g₁ = -1 := by
          simp only [g₁, map_mul, Equiv.Perm.sign_swap hba.symm, hg]; decide
        have hg₁Ne1 : g₁ ≠ 1 := by
          intro h
          rw [h, map_one] at hg₁Sign
          exact (by decide : (1 : ℤˣ) ≠ -1) hg₁Sign
        have hEx2 : ∃ c : Fin 5, g₁ c ≠ c := by
          by_contra hAll
          push Not at hAll
          exact hg₁Ne1 (Equiv.ext hAll)
        rcases hEx2 with ⟨c, hc⟩
        set d := g₁ c
        have hdc : d ≠ c := hc
        let g₂ : Equiv.Perm (Fin 5) := Equiv.swap c d * g₁
        have hg₂Sign : Equiv.Perm.sign g₂ = 1 := by
          simp only [g₂, map_mul, Equiv.Perm.sign_swap hdc.symm, hg₁Sign]; decide
        have hg₁a : g₁ a = a := by
          change Equiv.swap a b (g a) = a
          exact Equiv.swap_apply_right a b
        have hca : c ≠ a := fun h => by subst h; exact hc hg₁a
        have hda : d ≠ a := by
          intro h
          have : g₁ c = g₁ a := h.trans hg₁a.symm
          exact hca (g₁.injective this)
        have hg₂a : g₂ a = a := by
          change Equiv.swap c d (g₁ a) = a
          rw [hg₁a, Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm]
        have hSub : (Finset.univ.filter (fun i : Fin 5 => g₂ i ≠ i)) ⊂
            (Finset.univ.filter (fun i : Fin 5 => g i ≠ i)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            intro hgi
            have hg₁i : g₁ i = Equiv.swap a b i := by change Equiv.swap a b (g i) = _; rw [hgi]
            have hia : i ≠ a := fun h => hi (h ▸ hg₂a)
            have hib : i ≠ b := by
              intro h
              have : g b = b := h ▸ hgi
              have : g a = g b := this.symm
              exact hba (g.injective this).symm
            have hg₁i' : g₁ i = i := by
              rw [hg₁i, Equiv.swap_apply_of_ne_of_ne hia hib]
            have hic : i ≠ c := fun h => by subst h; exact hc hg₁i'
            have hid : i ≠ d := by
              intro h
              have : g₁ i = g₁ c := h ▸ hg₁i'
              exact hic (g₁.injective this)
            apply hi
            change Equiv.swap c d (g₁ i) = i
            rw [hg₁i', Equiv.swap_apply_of_ne_of_ne hic hid]
          · intro hEq
            have haMem : a ∈ Finset.univ.filter (fun i : Fin 5 => g i ≠ i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
            rw [← hEq] at haMem
            exact (Finset.mem_filter.mp haMem).2 hg₂a
        have hCardLt : (Finset.univ.filter (fun i : Fin 5 => g₂ i ≠ i)).card <
            (Finset.univ.filter (fun i : Fin 5 => g i ≠ i)).card :=
          Finset.card_lt_card hSub
        have hg₂Mem : (⟨g₂, hg₂Sign⟩ : A5) ∈ N := ih g₂ hg₂Sign (by omega)
        have hPairMem := hPair a b c d hba.symm hdc.symm
        have hProd : (⟨g, hg⟩ : A5) =
            (⟨Equiv.swap a b * Equiv.swap c d, by
              change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
              rw [map_mul, Equiv.Perm.sign_swap hba.symm, Equiv.Perm.sign_swap hdc.symm]; decide⟩ : A5) *
            (⟨g₂, hg₂Sign⟩ : A5) := by
          apply Subtype.ext
          change g = (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap c d * (Equiv.swap a b * g))
          rw [mul_assoc, ← mul_assoc (Equiv.swap c d), Equiv.swap_mul_self, one_mul,
            ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hProd]
        exact N.mul_mem hPairMem hg₂Mem
  rw [eq_top_iff]
  intro x _
  exact hStep 5 x.1 x.2 (by
    calc (Finset.univ.filter (fun i : Fin 5 => x.1 i ≠ i)).card
        ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp)

private lemma mem_five_elements {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (i : Fin 5) :
    i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
  have hS : ({a, b, c, d, e} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hUniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hS, Fintype.card_fin])
  have hi : i ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by rw [hUniv]; exact Finset.mem_univ i
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

/-- Self-contained proof that `A₅` is simple. -/
private lemma A5_isSimple : ∀ N : Subgroup A5, N.Normal → N ≠ ⊥ → N = ⊤ := by
  intro N hN hNe
  have hEx : ∃ x ∈ N, x ≠ 1 := by
    by_contra hAll
    push Not at hAll
    apply hNe
    rw [eq_bot_iff]
    exact hAll
  rcases hEx with ⟨x, hxN, hxNe1⟩
  have hHas3 : ∃ a b c : Fin 5, ∃ hab : a ≠ b, ∃ hac : a ≠ c, ∃ hbc : b ≠ c,
      mkThreeCycle a b c hab hbc ∈ N := by
    have hMove : ∃ a : Fin 5, x.1 a ≠ a := by
      by_contra hAll
      push Not at hAll
      exact hxNe1 (Subtype.ext (Equiv.ext hAll))
    rcases hMove with ⟨a, ha⟩
    set b := x.1 a
    have hab : a ≠ b := ha.symm
    by_cases hxb : x.1 b = a
    · -- Case 1: `x` swaps `a` and `b`; since `sign x = 1`, `x = swap a b * swap c d`
      have hxNeSwap : x.1 ≠ Equiv.swap a b := by
        intro hEq
        have hs : Equiv.Perm.sign x.1 = 1 := x.2
        rw [hEq, Equiv.Perm.sign_swap hab] at hs
        exact (by decide : (-1 : ℤˣ) ≠ 1) hs
      have hExC : ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ x.1 c ≠ c := by
        by_contra hAll
        push Not at hAll
        apply hxNeSwap
        apply Equiv.ext; intro i
        by_cases hia : i = a
        · rw [hia, Equiv.swap_apply_left]
        · by_cases hib : i = b
          · rw [hib, Equiv.swap_apply_right]; exact hxb
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
            exact hAll i hia hib
      rcases hExC with ⟨c, hca, hcb, hxc⟩
      set d := x.1 c
      have hdc : d ≠ c := hxc
      have hda : d ≠ a := fun h => hcb (x.1.injective (h.trans hxb.symm))
      have hdb : d ≠ b := fun h => hca (x.1.injective h)
      obtain ⟨e, heRest⟩ : ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
        obtain ⟨u, v, huv, hua, hub, huc, hva, hvb, hvc⟩ :=
          exists_other_two a b c hab hca.symm hcb.symm
        by_cases hdu : d = u
        · exact ⟨v, hva, hvb, hvc, hdu ▸ huv.symm⟩
        · exact ⟨u, hua, hub, huc, Ne.symm hdu⟩
      rcases heRest with ⟨hea, heb, hec, hed⟩
      have hAll5 := mem_five_elements hab hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm
        hdc.symm hec.symm hed.symm
      have hxd : x.1 d = c := by
        by_contra hne
        have hxdNotA : x.1 d ≠ a := fun h => hdb (x.1.injective (h.trans hxb.symm))
        have hxdNotB : x.1 d ≠ b := fun h => hda (x.1.injective h)
        have hxdNotD : x.1 d ≠ d := fun h => hdc (x.1.injective h)
        have hxde : x.1 d = e := by
          rcases hAll5 (x.1 d) with h | h | h | h | h
          · exact absurd h hxdNotA
          · exact absurd h hxdNotB
          · exact absurd h hne
          · exact absurd h hxdNotD
          · exact h
        have hxec : x.1 e = c := by
          rcases hAll5 (x.1 e) with h | h | h | h | h
          · exact absurd (x.1.injective (h.trans hxb.symm)) heb
          · exact absurd (x.1.injective h) hea
          · exact h
          · exact absurd (x.1.injective h) hec
          · exact absurd (x.1.injective (h.trans hxde.symm)) hed
        have hxForm : x.1 = Equiv.swap a b * (Equiv.swap c d * Equiv.swap d e) := by
          ext i
          rcases hAll5 i with rfl | rfl | rfl | rfl | rfl
          · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm,
              Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm, Equiv.swap_apply_left]
          · rw [hxb, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm,
              Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm, Equiv.swap_apply_right]
          · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hda hdb]
          · rw [hxde, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hec hed, Equiv.swap_apply_of_ne_of_ne hea heb]
          · rw [hxec, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hca hcb]
        have hs : Equiv.Perm.sign x.1 = 1 := x.2
        rw [hxForm, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hdc.symm,
          Equiv.Perm.sign_swap hed.symm] at hs
        exact (by decide : (-1 : ℤˣ) * (-1 * -1) ≠ 1) hs
      have hxe : x.1 e = e := by
        rcases hAll5 (x.1 e) with h | h | h | h | h
        · exact absurd (x.1.injective (h.trans hxb.symm)) heb
        · exact absurd (x.1.injective h) hea
        · exact absurd (x.1.injective (h.trans hxd.symm)) hed
        · exact absurd (x.1.injective h) hec
        · exact h
      let g : A5 := mkThreeCycle c d e hdc.symm hed.symm
      have hCommMem : x * (g * x⁻¹ * g⁻¹) ∈ N :=
        N.mul_mem hxN (hN.conj_mem x⁻¹ (N.inv_mem hxN) g)
      have hCommEq : x * (g * x⁻¹ * g⁻¹) = g := by
        have hga := threeCycle_apply c d e hdc.symm hec.symm hed.symm
        have hgi_a : g.1⁻¹ a = a := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact (hga.2.2.2 a hca.symm hda.symm hea.symm).symm
        have hgi_b : g.1⁻¹ b = b := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact (hga.2.2.2 b hcb.symm hdb.symm heb.symm).symm
        have hgi_c : g.1⁻¹ c = e := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.2.2.1.symm
        have hgi_d : g.1⁻¹ d = c := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.1.symm
        have hgi_e : g.1⁻¹ e = d := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.2.1.symm
        have hxi_a : x.1⁻¹ a = b := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxb.symm
        have hxi_b : x.1⁻¹ b = a := by rw [Equiv.Perm.inv_eq_iff_eq]
        have hxi_c : x.1⁻¹ c = d := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxd.symm
        have hxi_d : x.1⁻¹ d = c := by rw [Equiv.Perm.inv_eq_iff_eq]
        have hxi_e : x.1⁻¹ e = e := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxe.symm
        apply Subtype.ext
        ext i
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Equiv.Perm.mul_apply]
        rcases hAll5 i with hi | hi | hi | hi | hi <;> rw [hi]
        · rw [hgi_a, hxi_a, hga.2.2.2 b hcb.symm hdb.symm heb.symm, hxb,
            hga.2.2.2 a hca.symm hda.symm hea.symm]
        · rw [hgi_b, hxi_b, hga.2.2.2 a hca.symm hda.symm hea.symm,
            hga.2.2.2 b hcb.symm hdb.symm heb.symm]
        · rw [hgi_c, hxi_e, hga.2.2.1, hga.1]
        · rw [hgi_d, hxi_c, hga.2.1, hxe]
        · rw [hgi_e, hxi_d, hga.1, hxd, hga.2.2.1]
      rw [hCommEq] at hCommMem
      exact ⟨c, d, e, hdc.symm, hec.symm, hed.symm, hCommMem⟩
    · -- Case 2: `x b ≠ a`; set `c = x b`, so `a, b, c` are pairwise distinct
      set c := x.1 b
      have hac : a ≠ c := Ne.symm hxb
      have hbc : b ≠ c := fun h => hab (x.1.injective h)
      obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec⟩ := exists_other_two a b c hab hac hbc
      have hAll5 := mem_five_elements hab hac hda.symm hea.symm hbc hdb.symm heb.symm
        hdc.symm hec.symm hde
      by_cases hxc : x.1 c = a
      · -- Subcase 2a: `x` is the 3-cycle `(a b c)`
        have hxd : x.1 d = d := by
          rcases hAll5 (x.1 d) with h | h | h | h | h
          · exact absurd (x.1.injective (h.trans hxc.symm)) hdc
          · exact absurd (x.1.injective h) hda
          · exact absurd (x.1.injective h) hdb
          · exact h
          · exfalso
            have hxe : x.1 e = d := by
              rcases hAll5 (x.1 e) with h' | h' | h' | h' | h'
              · exact absurd (x.1.injective (h'.trans hxc.symm)) hec
              · exact absurd (x.1.injective h') hea
              · exact absurd (x.1.injective h') heb
              · exact h'
              · exact absurd (x.1.injective (h'.trans h.symm)) hde.symm
            have hxForm : x.1 = (Equiv.swap a b * Equiv.swap b c) * Equiv.swap d e := by
              ext i
              rcases hAll5 i with rfl | rfl | rfl | rfl | rfl
              · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm,
                  Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
              · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
              · rw [hxc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne heb hec, Equiv.swap_apply_of_ne_of_ne hea heb]
              · rw [hxe, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hdb hdc, Equiv.swap_apply_of_ne_of_ne hda hdb]
            have hs : Equiv.Perm.sign x.1 = 1 := x.2
            rw [hxForm, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
              Equiv.Perm.sign_swap hde] at hs
            exact (by decide : (-1 : ℤˣ) * -1 * -1 ≠ 1) hs
        have hxe : x.1 e = e := by
          rcases hAll5 (x.1 e) with h | h | h | h | h
          · exact absurd (x.1.injective (h.trans hxc.symm)) hec
          · exact absurd (x.1.injective h) hea
          · exact absurd (x.1.injective h) heb
          · exact absurd (x.1.injective (h.trans hxd.symm)) hde.symm
          · exact h
        have hxEq : x = mkThreeCycle a b c hab hbc := by
          have h3 := threeCycle_apply a b c hab hac hbc
          apply Subtype.ext
          apply Equiv.ext; intro i
          rcases hAll5 i with hi | hi | hi | hi | hi <;> rw [hi]
          · exact h3.1.symm
          · exact h3.2.1.symm
          · rw [hxc, h3.2.2.1]
          · rw [hxd, h3.2.2.2 d hda hdb hdc]
          · rw [hxe, h3.2.2.2 e hea heb hec]
        rw [hxEq] at hxN
        exact ⟨a, b, c, hab, hac, hbc, hxN⟩
      · -- Subcase 2b: `x` is a 5-cycle `(a b c d' e')`
        have hxcNotB : x.1 c ≠ b := fun h => hac.symm (x.1.injective h)
        have hxcNotC : x.1 c ≠ c := fun h => hbc.symm (x.1.injective h)
        have hFive : ∀ d' e' : Fin 5,
            d' ≠ e' → d' ≠ a → d' ≠ b → d' ≠ c → e' ≠ a → e' ≠ b → e' ≠ c →
            x.1 c = d' →
            ∃ u v w : Fin 5, ∃ huv : u ≠ v, ∃ huw : u ≠ w, ∃ hvw : v ≠ w,
              mkThreeCycle u v w huv hvw ∈ N := by
          intro d' e' hde' hda' hdb' hdc' hea' heb' hec' hxcd'
          have hAll5' := mem_five_elements hab hac hda'.symm hea'.symm hbc hdb'.symm heb'.symm
            hdc'.symm hec'.symm hde'
          have hxde' : x.1 d' = e' := by
            rcases hAll5' (x.1 d') with h | h | h | h | h
            · exfalso
              have hxee' : x.1 e' = e' := by
                rcases hAll5' (x.1 e') with h' | h' | h' | h' | h'
                · exact absurd (x.1.injective (h'.trans h.symm)) hde'.symm
                · exact absurd (x.1.injective h') hea'
                · exact absurd (x.1.injective h') heb'
                · exact absurd (x.1.injective (h'.trans hxcd'.symm)) hec'
                · exact h'
              have hxForm : x.1 = Equiv.swap a b * Equiv.swap b c * Equiv.swap c d' := by
                ext i
                rcases hAll5' i with rfl | rfl | rfl | rfl | rfl
                · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_of_ne_of_ne hac hda'.symm,
                    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
                · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_of_ne_of_ne hbc hdb'.symm,
                    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
                · rw [hxcd', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne hdb' hdc', Equiv.swap_apply_of_ne_of_ne hda' hdb']
                · rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
                · rw [hxee', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_of_ne_of_ne hec' hde'.symm,
                    Equiv.swap_apply_of_ne_of_ne heb' hec', Equiv.swap_apply_of_ne_of_ne hea' heb']
              have hs : Equiv.Perm.sign x.1 = 1 := x.2
              rw [hxForm, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
                Equiv.Perm.sign_swap hdc'.symm] at hs
              exact (by decide : (-1 : ℤˣ) * -1 * -1 ≠ 1) hs
            · exact absurd (x.1.injective h) hda'
            · exact absurd (x.1.injective h) hdb'
            · exact absurd (x.1.injective (h.trans hxcd'.symm)) hdc'
            · exact h
          have hxea' : x.1 e' = a := by
            rcases hAll5' (x.1 e') with h | h | h | h | h
            · exact h
            · exact absurd (x.1.injective h) hea'
            · exact absurd (x.1.injective h) heb'
            · exact absurd (x.1.injective (h.trans hxcd'.symm)) hec'
            · exact absurd (x.1.injective (h.trans hxde'.symm)) hde'.symm
          let g : A5 := mkThreeCycle a b c hab hbc
          have hCommMem : x * (g * x⁻¹ * g⁻¹) ∈ N :=
            N.mul_mem hxN (hN.conj_mem x⁻¹ (N.inv_mem hxN) g)
          have hCommEq : x * (g * x⁻¹ * g⁻¹) = mkThreeCycle a d' b hda'.symm hdb' := by
            have hga := threeCycle_apply a b c hab hac hbc
            have h3 := threeCycle_apply a d' b hda'.symm hab hdb'
            have hgi_a : g.1⁻¹ a = c := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.2.2.1.symm
            have hgi_b : g.1⁻¹ b = a := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.1.symm
            have hgi_c : g.1⁻¹ c = b := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hga.2.1.symm
            have hgi_d : g.1⁻¹ d' = d' := by
              rw [Equiv.Perm.inv_eq_iff_eq]; exact (hga.2.2.2 d' hda' hdb' hdc').symm
            have hgi_e : g.1⁻¹ e' = e' := by
              rw [Equiv.Perm.inv_eq_iff_eq]; exact (hga.2.2.2 e' hea' heb' hec').symm
            have hxi_a : x.1⁻¹ a = e' := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxea'.symm
            have hxi_b : x.1⁻¹ b = a := by rw [Equiv.Perm.inv_eq_iff_eq]
            have hxi_c : x.1⁻¹ c = b := by rw [Equiv.Perm.inv_eq_iff_eq]
            have hxi_d : x.1⁻¹ d' = c := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxcd'.symm
            have hxi_e : x.1⁻¹ e' = d' := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hxde'.symm
            apply Subtype.ext
            ext i
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Equiv.Perm.mul_apply]
            rcases hAll5' i with hi | hi | hi | hi | hi <;> rw [hi]
            · rw [hgi_a, hxi_c, hga.2.1, hxcd', h3.1]
            · rw [hgi_b, hxi_a, hga.2.2.2 e' hea' heb' hec', hxea', h3.2.2.1]
            · rw [hgi_c, hxi_b, hga.1, h3.2.2.2 c hac.symm hdc'.symm hbc.symm]
            · rw [hgi_d, hxi_d, hga.2.2.1, h3.2.1]
            · rw [hgi_e, hxi_e, hga.2.2.2 d' hda' hdb' hdc', hxde',
                h3.2.2.2 e' hea' hde'.symm heb']
          rw [hCommEq] at hCommMem
          exact ⟨a, d', b, hda'.symm, hab, hdb', hCommMem⟩
        rcases hAll5 (x.1 c) with h | h | h | h | h
        · exact absurd h hxc
        · exact absurd h hxcNotB
        · exact absurd h hxcNotC
        · exact hFive d e hde hda hdb hdc hea heb hec h
        · exact hFive e d hde.symm hea heb hec hda hdb hdc h
  rcases hHas3 with ⟨a, b, c, hab, hac, hbc, h3Mem⟩
  obtain ⟨σ, hσ⟩ := threeCycle_conj_c012 a b c hab hac hbc
  have h012 : mkThreeCycle 0 1 2 (by decide) (by decide) ∈ N := by
    have hEq : mkThreeCycle 0 1 2 (by decide) (by decide) =
        σ⁻¹ * mkThreeCycle a b c hab hbc * σ := by
      rw [← hσ]; group
    rw [hEq]
    simpa only [inv_inv] using hN.conj_mem _ h3Mem σ⁻¹
  exact eq_top_of_c012_mem hN h012

private lemma A5_not_comm : ¬ ∀ x y : A5, x * y = y * x := by
  intro hcomm
  let x : A5 := mkThreeCycle 0 1 2 (by decide) (by decide)
  let y : A5 := mkThreeCycle 0 1 3 (by decide) (by decide)
  have h := congrArg (fun z : A5 => z.1 0) (hcomm x y)
  revert h
  decide

private lemma isCenterless_A5 : IsCenterless A5 := by
  by_contra hne
  have htop : Subgroup.center A5 = ⊤ := A5_isSimple (Subgroup.center A5) inferInstance hne
  apply A5_not_comm
  intro x y
  have hx : x ∈ Subgroup.center A5 := by rw [htop]; trivial
  exact ((Subgroup.mem_center_iff.mp hx) y).symm

private lemma not_hasNormalAbelian_A5 : ¬ HasNontrivialNormalAbelianSubgroup A5 := by
  rintro ⟨N, hN, hNe, hComm⟩
  have htop : N = ⊤ := A5_isSimple N hN hNe
  apply A5_not_comm
  intro x y
  exact hComm x (by rw [htop]; trivial) y (by rw [htop]; trivial)

private lemma isCenterless_pi {ι : Type*} {G : Type*} [Group G] (h : IsCenterless G) :
    IsCenterless (ι → G) := by
  rw [IsCenterless, eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  ext i
  have hxi : x i ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    let y : ι → G := fun _ => g
    exact congrFun ((Subgroup.mem_center_iff.mp hx) y) i
  rw [h, Subgroup.mem_bot] at hxi
  exact hxi

private lemma isCenterless_prod {G H : Type*} [Group G] [Group H]
    (hG : IsCenterless G) (hH : IsCenterless H) :
    IsCenterless (G × H) := by
  rw [IsCenterless, eq_bot_iff]
  rintro ⟨a, b⟩ hab
  rw [Subgroup.mem_bot]
  have ha : a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact congrArg Prod.fst ((Subgroup.mem_center_iff.mp hab) (g, 1))
  have hb : b ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro h
    exact congrArg Prod.snd ((Subgroup.mem_center_iff.mp hab) (1, h))
  rw [hG, Subgroup.mem_bot] at ha
  rw [hH, Subgroup.mem_bot] at hb
  exact Prod.ext ha hb

private lemma isSolvable_pi_fin {G : Type*} [Group G] [Group.IsSolvable G] :
    ∀ k : ℕ, Group.IsSolvable (Fin k → G) := by
  intro k
  induction k with
  | zero =>
    exact Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
  | succ k ih =>
    have : Group.IsSolvable (Fin k → G) := ih
    let e : (Fin (k + 1) → G) ≃* G × (Fin k → G) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by ext i; rfl)
        map_mul' := fun _ _ => rfl }
    have : Group.IsSolvable (G × (Fin k → G)) := by
      refine Group.isSolvable_of_ker_le_range (MonoidHom.inl G (Fin k → G))
        (MonoidHom.snd G (Fin k → G)) ?_
      rintro ⟨a, b⟩ hab
      change b = 1 at hab
      subst hab
      exact ⟨a, rfl⟩
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private lemma primeFactors_30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hle : p ≤ 30 := Nat.le_of_dvd (by omega) hdvd
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        (exfalso; revert hp hdvd; decide)
  · rintro (rfl | rfl | rfl) <;> decide

private lemma primeFactors_60 : (60 : ℕ).primeFactors = {2, 3, 5} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hle : p ≤ 60 := Nat.le_of_dvd (by omega) hdvd
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        (exfalso; revert hp hdvd; decide)
  · rintro (rfl | rfl | rfl) <;> decide

private lemma primeFactors_30_pow {k : ℕ} (hk : 1 ≤ k) :
    (30 ^ k).primeFactors = {2, 3, 5} := by
  rw [Nat.primeFactors_pow 30 (by omega), primeFactors_30]

private lemma primeFactors_60_pow {k : ℕ} (hk : 1 ≤ k) :
    (60 ^ k).primeFactors = {2, 3, 5} := by
  rw [Nat.primeFactors_pow 60 (by omega), primeFactors_60]

private lemma primeFactors_30_mul_60_pow {k : ℕ} (hk : 1 ≤ k) :
    (30 * 60 ^ k).primeFactors = {2, 3, 5} := by
  rw [Nat.primeFactors_mul (by omega) (pow_ne_zero k (by omega)),
    primeFactors_30, primeFactors_60_pow hk, Finset.union_idempotent]

private lemma part3_trichotomy (k : ℕ) (hk : 1 ≤ k) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = 30 ^ k ∧
        primeDivisors G = {2, 3, 5} ∧
        IsCenterless G ∧
        Group.IsSolvable G ∧
        HasNontrivialNormalAbelianSubgroup G) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = 60 ^ k ∧
        primeDivisors G = {2, 3, 5} ∧
        IsCenterless G ∧
        ¬ Group.IsSolvable G ∧
        ¬ HasNontrivialNormalAbelianSubgroup G) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = 30 * 60 ^ k ∧
        primeDivisors G = {2, 3, 5} ∧
        IsCenterless G ∧
        ¬ Group.IsSolvable G ∧
        HasNontrivialNormalAbelianSubgroup G) := by
  have h3a : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 30 ^ k ∧
      primeDivisors G = {2, 3, 5} ∧
      IsCenterless G ∧
      Group.IsSolvable G ∧
      HasNontrivialNormalAbelianSubgroup G := by
    have : Group.IsSolvable D15 := isSolvable_D15
    have hCard : Fintype.card (Fin k → D15) = 30 ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, card_D15]
    have hPi : primeDivisors (Fin k → D15) = {2, 3, 5} := by
      rw [primeDivisors, hCard, primeFactors_30_pow hk]
    have hSolv : Group.IsSolvable (Fin k → D15) := isSolvable_pi_fin k
    have hGt1 : 1 < Fintype.card (Fin k → D15) := by
      rw [hCard]
      calc 1 < 30 ^ 1 := by omega
        _ ≤ 30 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact ⟨Fin k → D15, inferInstance, inferInstance, hCard, hPi,
      isCenterless_pi isCenterless_D15, hSolv,
      part1_solvable_has_normal_abelian (Fin k → D15) hGt1 hSolv⟩
  have hNotNormAbA5k : ¬ HasNontrivialNormalAbelianSubgroup (Fin k → A5) := by
    rintro ⟨N, hN, hNe, hComm⟩
    have hEx : ∃ x ∈ N, x ≠ 1 := by
      by_contra hAll
      push Not at hAll
      apply hNe
      rw [eq_bot_iff]
      exact hAll
    rcases hEx with ⟨x, hxN, hxNe1⟩
    have hExCoord : ∃ i : Fin k, x i ≠ 1 := by
      by_contra hAll
      push Not at hAll
      exact hxNe1 (funext hAll)
    rcases hExCoord with ⟨i, hi⟩
    let ev : (Fin k → A5) →* A5 := Pi.evalMonoidHom (fun _ : Fin k => A5) i
    have hSurj : Function.Surjective ev := fun a => ⟨fun _ => a, rfl⟩
    let M : Subgroup A5 := N.map ev
    have hMnorm : M.Normal := Subgroup.Normal.map hN ev hSurj
    have hMne : M ≠ ⊥ := by
      intro hbot
      have hmem : x i ∈ M := ⟨x, hxN, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hi hmem
    have hMcomm : ∀ u ∈ M, ∀ v ∈ M, u * v = v * u := by
      rintro u ⟨x₁, hx₁, rfl⟩ v ⟨x₂, hx₂, rfl⟩
      exact congrFun (hComm x₁ hx₁ x₂ hx₂) i
    exact not_hasNormalAbelian_A5 ⟨M, hMnorm, hMne, hMcomm⟩
  have hNotSolvA5k : ¬ Group.IsSolvable (Fin k → A5) := by
    intro hSolv
    have hGt1 : 1 < Fintype.card (Fin k → A5) := by
      rw [Fintype.card_fun, Fintype.card_fin, card_A5]
      calc 1 < 60 ^ 1 := by omega
        _ ≤ 60 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact hNotNormAbA5k (part1_solvable_has_normal_abelian (Fin k → A5) hGt1 hSolv)
  have h3b : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 60 ^ k ∧
      primeDivisors G = {2, 3, 5} ∧
      IsCenterless G ∧
      ¬ Group.IsSolvable G ∧
      ¬ HasNontrivialNormalAbelianSubgroup G := by
    have hCard : Fintype.card (Fin k → A5) = 60 ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, card_A5]
    have hPi : primeDivisors (Fin k → A5) = {2, 3, 5} := by
      rw [primeDivisors, hCard, primeFactors_60_pow hk]
    exact ⟨Fin k → A5, inferInstance, inferInstance, hCard, hPi,
      isCenterless_pi isCenterless_A5, hNotSolvA5k, hNotNormAbA5k⟩
  have h3c : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 30 * 60 ^ k ∧
      primeDivisors G = {2, 3, 5} ∧
      IsCenterless G ∧
      ¬ Group.IsSolvable G ∧
      HasNontrivialNormalAbelianSubgroup G := by
    have hCard : Fintype.card (D15 × (Fin k → A5)) = 30 * 60 ^ k := by
      rw [Fintype.card_prod, card_D15, Fintype.card_fun, Fintype.card_fin, card_A5]
    have hPi : primeDivisors (D15 × (Fin k → A5)) = {2, 3, 5} := by
      rw [primeDivisors, hCard, primeFactors_30_mul_60_pow hk]
    have hCent : IsCenterless (D15 × (Fin k → A5)) :=
      isCenterless_prod isCenterless_D15 (isCenterless_pi isCenterless_A5)
    have hNotSolv : ¬ Group.IsSolvable (D15 × (Fin k → A5)) := by
      intro hSolv
      have hSurj : Function.Surjective (MonoidHom.snd D15 (Fin k → A5)) :=
        fun y => ⟨(1, y), rfl⟩
      exact hNotSolvA5k (Group.isSolvable_of_surjective hSurj)
    have hD15NormAb : HasNontrivialNormalAbelianSubgroup D15 :=
      part1_solvable_has_normal_abelian D15 (by rw [card_D15]; omega) isSolvable_D15
    rcases hD15NormAb with ⟨N, hNnorm, hNne, hNcomm⟩
    have hProdNormAb : HasNontrivialNormalAbelianSubgroup (D15 × (Fin k → A5)) := by
      let M : Subgroup (D15 × (Fin k → A5)) := N.prod ⊥
      have hMnorm : M.Normal := by
        refine ⟨fun x hx g => ?_⟩
        rcases x with ⟨a, b⟩
        rcases g with ⟨u, v⟩
        rcases hx with ⟨ha, hb⟩
        change b ∈ (⊥ : Subgroup (Fin k → A5)) at hb
        rw [Subgroup.mem_bot] at hb
        subst hb
        refine ⟨hNnorm.conj_mem a ha u, ?_⟩
        change v * 1 * v⁻¹ = 1
        group
      have hMne : M ≠ ⊥ := by
        intro hbot
        apply hNne
        rw [eq_bot_iff]
        intro a ha
        have hmem : (a, (1 : Fin k → A5)) ∈ M := ⟨ha, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact congrArg Prod.fst hmem
      refine ⟨M, hMnorm, hMne, ?_⟩
      rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
      change b₁ ∈ (⊥ : Subgroup (Fin k → A5)) at hb₁
      change b₂ ∈ (⊥ : Subgroup (Fin k → A5)) at hb₂
      rw [Subgroup.mem_bot] at hb₁ hb₂
      subst hb₁; subst hb₂
      exact Prod.ext (hNcomm a₁ ha₁ a₂ ha₂) rfl
    exact ⟨D15 × (Fin k → A5), inferInstance, inferInstance, hCard, hPi, hCent, hNotSolv, hProdNormAb⟩
  exact ⟨h3a, h3b, h3c⟩

end OMA.P_mo_224155

theorem OMA.solution : type_of% @OMA.S_mo_224155.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G _ _ hcard hsolv
    exact OMA.P_mo_224155.part1_solvable_has_normal_abelian G hcard hsolv
  · intro G _ _ hcard hcent
    exact OMA.P_mo_224155.part1_centerless_two_primes G hcard hcent
  · intro G _ _ r hr hSyl
    exact OMA.P_mo_224155.part2_normal_sylow_has_normal_abelian G r hr hSyl
  · intro G _ _ p q r hp hq hr _ _ _ hpi R hRnorm hQbar
    exact OMA.P_mo_224155.part2_sylow_tower_solvable G p q r hp hq hr hpi R hQbar
  · intro G _ _ p q r hp hq hr hpq hqr hcard
    exact OMA.P_mo_224155.part2_card_pqr G p q r hp hq hr hpq hqr hcard
  · intro k hk
    exact OMA.P_mo_224155.part3_trichotomy k hk
