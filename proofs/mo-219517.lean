import OMAStatements.S_mo_219517

open Polynomial
open OMA.S_mo_219517 (digitBound)

private lemma digitBound_zero (p : ℕ) : digitBound p 0 = 1 := by
  simp [digitBound]

private lemma digitBound_pos_eq (p m : ℕ) (hp : 1 < p) (hm : 0 < m) :
    digitBound p m = (m % p + 1) * digitBound p (m / p) := by
  simp only [digitBound, Nat.digits_eq_cons_digits_div hp hm.ne', List.map_cons, List.prod_cons]

private noncomputable def slice {K : Type} [Field K] (p : ℕ) (f : K[X]) (r : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (f.natDegree + 1), C (f.coeff (p * j + r)) * X ^ j

private lemma coeff_slice {K : Type} [Field K] (p : ℕ) (hp : 0 < p) (f : K[X]) (r j : ℕ) :
    (slice p f r).coeff j = f.coeff (p * j + r) := by
  simp only [slice, finsetSum_coeff, coeff_C_mul_X_pow]
  have hswap : (∑ x ∈ Finset.range (f.natDegree + 1), if j = x then f.coeff (p * x + r) else 0) =
      ∑ x ∈ Finset.range (f.natDegree + 1), if x = j then f.coeff (p * x + r) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x = j
    · simp [h]
    · have h' : j ≠ x := Ne.symm h
      simp [h, h']
  rw [hswap, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs with hj
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : f.natDegree + 1 ≤ j := Nat.le_of_not_lt hj
    have h2 : j ≤ p * j := Nat.le_mul_of_pos_left j hp
    omega

private lemma slice_mul_expand_coeff {K : Type} [Field K] (p : ℕ) (hp : 0 < p)
    (g : ℕ → K[X]) (r n : ℕ) (hr : r < p) :
    (X ^ r * (expand K p) (g r)).coeff n =
      if r = n % p then (g r).coeff (n / p) else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h1 : r ≤ n <;> by_cases h2 : r = n % p
  · rw [if_pos h1, if_pos h2, coeff_expand hp]
    have hd : p ∣ n - r := by
      refine ⟨n / p, ?_⟩
      have := Nat.div_add_mod n p
      omega
    rw [if_pos hd]
    have hdiv : (n - r) / p = n / p := by
      have hnr : n - r = p * (n / p) := by
        have := Nat.div_add_mod n p
        omega
      rw [hnr, Nat.mul_div_right _ hp]
    rw [hdiv]
  · rw [if_pos h1, if_neg h2, coeff_expand hp]
    split_ifs with hd
    · exfalso
      apply h2
      obtain ⟨q, hq⟩ := hd
      have hnr : n = p * q + r := by omega
      subst hnr
      exact ((Nat.mul_add_mod_self_left p q r).trans (Nat.mod_eq_of_lt hr)).symm
    · rfl
  · exfalso
    apply h1
    rw [h2]
    exact Nat.mod_le n p
  · rw [if_neg h1, if_neg h2]

private lemma sum_X_pow_mul_expand_slice {K : Type} [Field K] (p : ℕ) (hp : 0 < p) (f : K[X]) :
    ∑ r ∈ Finset.range p, X ^ r * (expand K p) (slice p f r) = f := by
  ext n
  rw [finsetSum_coeff]
  have hmod : n % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt n hp)
  rw [Finset.sum_eq_single (n % p)]
  · rw [slice_mul_expand_coeff p hp (slice p f) (n % p) n (Nat.mod_lt n hp), if_pos rfl,
      coeff_slice p hp, Nat.div_add_mod]
  · intro r hr hne
    rw [slice_mul_expand_coeff p hp (slice p f) r n (Finset.mem_range.mp hr), if_neg hne]
  · intro hnot
    exact absurd hmod hnot

private lemma sum_X_pow_mul_expand_support_card {K : Type} [Field K] (p : ℕ) (hp : 0 < p)
    (g : ℕ → K[X]) :
    (∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r)).support.card =
      ∑ r ∈ Finset.range p, (g r).support.card := by
  have hcoeff : ∀ n : ℕ,
      (∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r)).coeff n = (g (n % p)).coeff (n / p) := by
    intro n
    rw [finsetSum_coeff, Finset.sum_eq_single (n % p)]
    · rw [slice_mul_expand_coeff p hp g (n % p) n (Nat.mod_lt n hp), if_pos rfl]
    · intro r hr hne
      rw [slice_mul_expand_coeff p hp g r n (Finset.mem_range.mp hr), if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hp)) hnot
  have hsupp : (∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r)).support =
      (Finset.range p).biUnion (fun r => (g r).support.image (fun j => p * j + r)) := by
    ext n
    simp only [Polynomial.mem_support_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, hcoeff n]
    constructor
    · intro hne
      exact ⟨n % p, Nat.mod_lt n hp, n / p, hne, Nat.div_add_mod n p⟩
    · rintro ⟨r, hr, j, hj, rfl⟩
      have hrm : (p * j + r) % p = r :=
        (Nat.mul_add_mod_self_left p j r).trans (Nat.mod_eq_of_lt hr)
      have hdm : (p * j + r) / p = j := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
      rwa [hrm, hdm]
  rw [hsupp, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    apply Finset.card_image_of_injective
    intro j₁ j₂ hj
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hj)
  · intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_image, Polynomial.mem_support_iff] at hn₁ hn₂
    rcases hn₁ with ⟨j₁, _, rfl⟩
    rcases hn₂ with ⟨j₂, _, heq⟩
    have hr₁' : r₁ < p := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < p := Finset.mem_range.mp hr₂
    have hmod := congrArg (· % p) heq
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₂',
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₁'] at hmod
    exact hne hmod.symm

private lemma expand_X_sub_C_pow_char {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : K) :
    (expand K p) (X - C (c ^ p)) = (X - C c) ^ p := by
  rw [map_sub, expand_X, expand_C, map_pow, sub_pow_char]

private lemma X_sub_C_pow_dvd_expand_sub {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : K) (f : K[X]) :
    (X - C c) ^ p ∣ (expand K p) (f - C (f.eval (c ^ p))) := by
  have hdiv : X - C (c ^ p) ∣ f - C (f.eval (c ^ p)) := by
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨(expand K p) q, ?_⟩
  rw [hq, map_mul, expand_X_sub_C_pow_char]

private lemma dvd_of_expand_dvd_sum {K : Type} [Field K] (p : ℕ) (hp : 0 < p)
    (Q : K[X]) (hQ : Q ≠ 0) (g : ℕ → K[X])
    (hdvd : (expand K p) Q ∣ ∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r)) :
    ∀ r < p, Q ∣ g r := by
  intro r hr
  let q := fun s => g s / Q
  let rem := fun s => g s % Q
  have hdiv_add : ∀ s, g s = Q * q s + rem s :=
    fun s => (EuclideanDomain.div_add_mod (g s) Q).symm
  let R : K[X] := ∑ s ∈ Finset.range p, X ^ s * (expand K p) (rem s)
  have hsplit : ∑ s ∈ Finset.range p, X ^ s * (expand K p) (g s) =
      (expand K p) Q * (∑ s ∈ Finset.range p, X ^ s * (expand K p) (q s)) + R := by
    calc ∑ s ∈ Finset.range p, X ^ s * (expand K p) (g s)
        = ∑ s ∈ Finset.range p, (X ^ s * ((expand K p) Q * (expand K p) (q s)) +
            X ^ s * (expand K p) (rem s)) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [hdiv_add s, map_add, map_mul, mul_add]
      _ = (∑ s ∈ Finset.range p, (expand K p) Q * (X ^ s * (expand K p) (q s))) + R := by
          rw [Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (expand K p) Q * (∑ s ∈ Finset.range p, X ^ s * (expand K p) (q s)) + R := by
          rw [Finset.mul_sum]
  have hRdvd : (expand K p) Q ∣ R := by
    have heq : R = (∑ s ∈ Finset.range p, X ^ s * (expand K p) (g s)) -
        (expand K p) Q * (∑ s ∈ Finset.range p, X ^ s * (expand K p) (q s)) := by
      rw [hsplit]
      ring
    rw [heq]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hrem0 : ∀ s < p, rem s = 0 := by
    intro s hs
    by_contra hs0
    have hRne : R ≠ 0 := by
      intro hR0
      have hc0 : R.coeff (p * (rem s).natDegree + s) = 0 := by rw [hR0, coeff_zero]
      have hc1 : R.coeff (p * (rem s).natDegree + s) = (rem s).leadingCoeff := by
        change (∑ s ∈ Finset.range p, X ^ s * (expand K p) (rem s)).coeff (p * (rem s).natDegree + s) =
          (rem s).coeff (rem s).natDegree
        rw [finsetSum_coeff, Finset.sum_eq_single s]
        · have hmod : (p * (rem s).natDegree + s) % p = s :=
            (Nat.mul_add_mod_self_left p _ s).trans (Nat.mod_eq_of_lt hs)
          have hdiv : (p * (rem s).natDegree + s) / p = (rem s).natDegree := by
            rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hs, add_zero]
          rw [slice_mul_expand_coeff p hp rem s _ hs, if_pos hmod.symm, hdiv]
        · intro t ht hne
          have hmod : (p * (rem s).natDegree + s) % p = s :=
            (Nat.mul_add_mod_self_left p _ s).trans (Nat.mod_eq_of_lt hs)
          rw [slice_mul_expand_coeff p hp rem t _ (Finset.mem_range.mp ht), if_neg]
          rw [hmod]
          exact hne
        · intro hnot
          exact absurd (Finset.mem_range.mpr hs) hnot
      rw [hc1] at hc0
      exact leadingCoeff_ne_zero.mpr hs0 hc0
    have hdeg_le : ((expand K p) Q).natDegree ≤ R.natDegree :=
      Polynomial.natDegree_le_of_dvd hRdvd hRne
    rw [natDegree_expand] at hdeg_le
    have hRlead : R.coeff R.natDegree ≠ 0 := by
      change R.leadingCoeff ≠ 0
      exact leadingCoeff_ne_zero.mpr hRne
    apply hRlead
    let t := R.natDegree % p
    have ht : t < p := Nat.mod_lt _ hp
    have hj_ge : Q.natDegree ≤ R.natDegree / p := by
      have : Q.natDegree * p ≤ (R.natDegree / p) * p + t := by
        simpa [t, Nat.div_add_mod' R.natDegree p] using hdeg_le
      nlinarith
    have hRt : R.coeff R.natDegree = (rem t).coeff (R.natDegree / p) := by
      conv_lhs => arg 1; change ∑ s ∈ Finset.range p, X ^ s * (expand K p) (rem s)
      rw [finsetSum_coeff, Finset.sum_eq_single t]
      · rw [slice_mul_expand_coeff p hp rem t _ ht, if_pos rfl]
      · intro u hu hne
        rw [slice_mul_expand_coeff p hp rem u _ (Finset.mem_range.mp hu), if_neg hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr ht) hnot
    rw [hRt]
    by_cases hremt : rem t = 0
    · simp [hremt]
    · have hlt_deg : (rem t).degree < Q.degree := EuclideanDomain.mod_lt (g t) hQ
      have hlt_nat : (rem t).natDegree < Q.natDegree :=
        Polynomial.natDegree_lt_natDegree hremt hlt_deg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt_nat hj_ge)
  rw [hdiv_add r, hrem0 r hr, add_zero]
  exact dvd_mul_right Q (q r)

private lemma sparse_small_deg {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ n : ℕ, ∀ (P : K[X]), P.natDegree ≤ n → P ≠ 0 → P.natDegree < p →
      ∀ (d : ℕ) (c : K), c ≠ 0 → (X - C c) ^ d ∣ P → d + 1 ≤ P.support.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hPn hP hPp d c hc hdvd
    cases d with
    | zero =>
        exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hP)
    | succ d' =>
        by_cases hP0 : P.coeff 0 = 0
        · obtain ⟨Q, hPQ⟩ := Polynomial.X_dvd_iff.mpr hP0
          have hQ0 : Q ≠ 0 := by
            intro hQ0
            apply hP
            rw [hPQ, hQ0, mul_zero]
          have hdegPQ : P.natDegree = Q.natDegree + 1 := by
            rw [hPQ, mul_comm, Polynomial.natDegree_mul_X hQ0]
          have hQp : Q.natDegree < p := by omega
          have hQdvd : (X - C c) ^ (d' + 1) ∣ Q := by
            obtain ⟨S, hS⟩ := hdvd
            rw [hPQ] at hS
            have hev := congrArg (eval 0) hS
            simp only [eval_mul, eval_X, zero_mul, eval_pow, eval_sub, eval_C, zero_sub] at hev
            have hpow_ne : (-c) ^ (d' + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hc)
            have hSev : S.eval 0 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hpow_ne
            have hSc0 : S.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hSev
            obtain ⟨T, hST⟩ := Polynomial.X_dvd_iff.mpr hSc0
            refine ⟨T, ?_⟩
            apply mul_left_cancel₀ (X_ne_zero : (X : K[X]) ≠ 0)
            calc X * Q = (X - C c) ^ (d' + 1) * (X * T) := by rw [← hST, hS]
              _ = X * ((X - C c) ^ (d' + 1) * T) := by ring
          have hcard : P.support.card = Q.support.card := by
            have hsupp : P.support = Q.support.image Nat.succ := by
              ext k
              simp only [Polynomial.mem_support_iff, Finset.mem_image]
              cases k with
              | zero => simp [hP0]
              | succ k =>
                  rw [hPQ, mul_comm, coeff_mul_X]
                  simp
            rw [hsupp, Finset.card_image_of_injective _ Nat.succ_injective]
          rw [hcard]
          exact ih (P.natDegree - 1) (by omega) Q (by omega) hQ0 hQp (d' + 1) c hc hQdvd
        · have hPc : P.eval c = 0 := by
            have hd1 : X - C c ∣ P := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero d')) hdvd
            exact Polynomial.dvd_iff_isRoot.mp hd1
          have hder0 : derivative P ≠ 0 := by
            intro hd0
            have hcoeff : ∀ k : ℕ, 1 ≤ k → P.coeff k = 0 := by
              intro k hk
              by_cases hkp : k ≤ P.natDegree
              · have hklt : k < p := lt_of_le_of_lt hkp hPp
                have hcast : ((k : ℕ) : K) ≠ 0 := by
                  rw [Ne, CharP.cast_eq_zero_iff K p]
                  exact Nat.not_dvd_of_pos_of_lt hk hklt
                have hcd : (derivative P).coeff (k - 1) = 0 := by rw [hd0, coeff_zero]
                rw [coeff_derivative, Nat.sub_add_cancel hk] at hcd
                have hk_cast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
                  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
                rw [hk_cast] at hcd
                exact (mul_eq_zero.mp hcd).resolve_right hcast
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hkp)
            have hPC : P = C (P.coeff 0) := by
              ext k
              cases k with
              | zero => rw [coeff_C_zero]
              | succ k =>
                  rw [coeff_C_succ, hcoeff (k + 1) (Nat.succ_pos k)]
            have hPc' : P.coeff 0 = 0 := by
              rw [hPC, eval_C] at hPc
              exact hPc
            exact hP0 hPc'
          have hPpos : 0 < P.natDegree := by
            by_contra h0
            have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
            have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
            have hPc' : P.coeff 0 = 0 := by
              rw [hPC, eval_C] at hPc
              exact hPc
            exact hP0 hPc'
          have hder_lt : (derivative P).natDegree < P.natDegree :=
            Polynomial.natDegree_derivative_lt hPpos.ne'
          have hder_dvd : (X - C c) ^ d' ∣ derivative P := by
            obtain ⟨S, hS⟩ := hdvd
            rw [hS, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
              Nat.add_sub_cancel]
            refine ⟨C ((d' : K) + 1) * S + (X - C c) * derivative S, ?_⟩
            rw [pow_succ']
            simp only [Nat.cast_add, Nat.cast_one, C_add, C_1, C_eq_natCast]
            ring
          have hsupp_sub : (derivative P).support ⊆ (P.support.erase 0).image (fun k => k - 1) := by
            intro m hm
            rw [Polynomial.mem_support_iff, coeff_derivative] at hm
            have hm1 : P.coeff (m + 1) ≠ 0 := left_ne_zero_of_mul hm
            rw [Finset.mem_image]
            refine ⟨m + 1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero m,
              Polynomial.mem_support_iff.mpr hm1⟩, Nat.succ_sub_one m⟩
          have h0mem : 0 ∈ P.support := Polynomial.mem_support_iff.mpr hP0
          have hcard_der : (derivative P).support.card ≤ P.support.card - 1 := by
            calc (derivative P).support.card
                ≤ ((P.support.erase 0).image (fun k => k - 1)).card :=
                  Finset.card_le_card hsupp_sub
              _ ≤ (P.support.erase 0).card := Finset.card_image_le
              _ = P.support.card - 1 := Finset.card_erase_of_mem h0mem
          have ih_res := ih (derivative P).natDegree (lt_of_lt_of_le hder_lt hPn)
            (derivative P) le_rfl hder0 (lt_trans hder_lt hPp) d' c hc hder_dvd
          have hpos_card : 1 ≤ P.support.card := Finset.card_pos.mpr ⟨0, h0mem⟩
          omega

private lemma first_part {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ m : ℕ, ∀ (c : K), c ≠ 0 → ∀ (f : K[X]), f ≠ 0 → f.rootMultiplicity c = m →
      digitBound p m ≤ f.support.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c hc f hf hrm
    have hp_prime : p.Prime := Fact.out
    have hp_pos : 0 < p := hp_prime.pos
    have hp_gt1 : 1 < p := hp_prime.one_lt
    cases m with
    | zero =>
        rw [digitBound_zero]
        exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hf)
    | succ m0 =>
        set m' := (m0 + 1) / p
        set d₀ := (m0 + 1) % p
        have hm_eq : m0 + 1 = p * m' + d₀ := (Nat.div_add_mod (m0 + 1) p).symm
        have hm'_lt : m' < m0 + 1 := Nat.div_lt_self (Nat.succ_pos m0) hp_gt1
        have hd₀_lt : d₀ < p := Nat.mod_lt _ hp_pos
        let g : ℕ → K[X] := slice p f
        have hf_sum : f = ∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r) :=
          (sum_X_pow_mul_expand_slice p hp_pos f).symm
        let Q : K[X] := (X - C (c ^ p)) ^ m'
        have hQne : Q ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
        have hexpQ : (expand K p) Q = (X - C c) ^ (p * m') := by
          dsimp [Q]
          rw [map_pow, expand_X_sub_C_pow_char, ← pow_mul, mul_comm]
        have hfdvd_pm : (X - C c) ^ (p * m') ∣ f := by
          have : p * m' ≤ f.rootMultiplicity c := by rw [hrm]; omega
          exact (Polynomial.le_rootMultiplicity_iff hf).mp this
        have hgdvd : ∀ r < p, Q ∣ g r := by
          apply dvd_of_expand_dvd_sum p hp_pos Q hQne g
          rw [hexpQ, ← hf_sum]
          exact hfdvd_pm
        let q : ℕ → K[X] := fun r => g r / Q
        have hgq : ∀ r < p, g r = Q * q r := by
          intro r hr
          exact (EuclideanDomain.mul_div_cancel' hQne (hgdvd r hr)).symm
        let H : K[X] := ∑ r ∈ Finset.range p, X ^ r * (expand K p) (q r)
        have hfH : f = (X - C c) ^ (p * m') * H := by
          calc f = ∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r) := hf_sum
            _ = ∑ r ∈ Finset.range p, X ^ r * ((expand K p) Q * (expand K p) (q r)) := by
              apply Finset.sum_congr rfl
              intro r hr
              rw [hgq r (Finset.mem_range.mp hr), map_mul]
            _ = (expand K p) Q * H := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              ring
            _ = (X - C c) ^ (p * m') * H := by rw [hexpQ]
        have hHne : H ≠ 0 := by
          intro hH0
          apply hf
          rw [hfH, hH0, mul_zero]
        have hHrm : H.rootMultiplicity c = d₀ := by
          have hsum := Polynomial.rootMultiplicity_mul (p := (X - C c) ^ (p * m')) (q := H) (x := c)
            (by rw [← hfH]; exact hf)
          rw [← hfH, hrm, Polynomial.rootMultiplicity_X_sub_C_pow] at hsum
          omega
        let a : ℕ → K := fun r => (q r).eval (c ^ p)
        let P : K[X] := ∑ r ∈ Finset.range p, C (a r) * X ^ r
        have hHPdvd : (X - C c) ^ p ∣ H - P := by
          have hsub : H - P = ∑ r ∈ Finset.range p, X ^ r * (expand K p) (q r - C (a r)) := by
            dsimp [H, P]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r _
            rw [map_sub, expand_C, mul_sub, mul_comm (C (a r)) (X ^ r)]
          rw [hsub]
          apply Finset.dvd_sum
          intro r _
          exact dvd_mul_of_dvd_right (X_sub_C_pow_dvd_expand_sub p c (q r)) _
        have hPne : P ≠ 0 := by
          intro hP0
          have hHp : (X - C c) ^ p ∣ H := by simpa [hP0] using hHPdvd
          have hle : p ≤ H.rootMultiplicity c := (Polynomial.le_rootMultiplicity_iff hHne).mpr hHp
          omega
        have hPdvd : (X - C c) ^ d₀ ∣ P := by
          have hHd0 : (X - C c) ^ d₀ ∣ H := (Polynomial.le_rootMultiplicity_iff hHne).mp (by omega)
          have hHPd0 : (X - C c) ^ d₀ ∣ H - P :=
            dvd_trans (pow_dvd_pow (X - C c) hd₀_lt.le) hHPdvd
          have : P = H - (H - P) := by ring
          rw [this]
          exact dvd_sub hHd0 hHPd0
        have hPdeg : P.natDegree < p := by
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          apply Finset.sup_lt_iff hp_pos |>.mpr
          intro r hr
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (a r) r) (Finset.mem_range.mp hr)
        have hPcard : d₀ + 1 ≤ P.support.card :=
          sparse_small_deg p P.natDegree P le_rfl hPne hPdeg d₀ c hc hPdvd
        have hPsupp_sub : P.support ⊆ Finset.range p := by
          intro r hr
          rw [Polynomial.mem_support_iff] at hr
          by_contra hnot
          apply hr
          dsimp [P]
          rw [finsetSum_coeff]
          apply Finset.sum_eq_zero
          intro s hs
          rw [coeff_C_mul_X_pow, if_neg]
          intro hsr
          exact hnot (hsr ▸ hs)
        have ha_ne : ∀ r ∈ P.support, a r ≠ 0 := by
          intro r hr
          have hr_lt : r ∈ Finset.range p := hPsupp_sub hr
          rw [Polynomial.mem_support_iff] at hr
          have hPc : P.coeff r = a r := by
            dsimp [P]
            rw [finsetSum_coeff, Finset.sum_eq_single r]
            · simp
            · intro s _ hne
              rw [coeff_C_mul_X_pow, if_neg hne.symm]
            · intro hnot
              exact absurd hr_lt hnot
          rwa [← hPc]
        have hg_bound : ∀ r ∈ P.support, digitBound p m' ≤ (g r).support.card := by
          intro r hr
          have hq_ev : (q r).eval (c ^ p) ≠ 0 := ha_ne r hr
          have hq_ndvd : ¬ (X - C (c ^ p)) ∣ q r := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot.def]
            exact hq_ev
          have hr_lt : r < p := Finset.mem_range.mp (hPsupp_sub hr)
          have hgr_ne : g r ≠ 0 := by
            intro h0
            have hq0 : q r = 0 := by dsimp [q]; rw [h0, EuclideanDomain.zero_div]
            apply hq_ev
            rw [hq0, eval_zero]
          have hgr_rm : (g r).rootMultiplicity (c ^ p) = m' := by
            apply le_antisymm
            · rw [Polynomial.rootMultiplicity_le_iff hgr_ne]
              intro hdvd
              rw [hgq r hr_lt] at hdvd
              have hd1 : Q * (X - C (c ^ p)) ∣ Q * q r := by
                simpa [Q, pow_succ] using hdvd
              exact hq_ndvd (mul_dvd_mul_iff_left hQne |>.mp hd1)
            · exact (Polynomial.le_rootMultiplicity_iff hgr_ne).mpr ⟨q r, hgq r hr_lt⟩
          exact ih m' hm'_lt (c ^ p) (pow_ne_zero p hc) (g r) hgr_ne hgr_rm
        have hfcard : f.support.card = ∑ r ∈ Finset.range p, (g r).support.card := by
          conv_lhs => rw [← sum_X_pow_mul_expand_slice p hp_pos f]
          exact sum_X_pow_mul_expand_support_card p hp_pos g
        calc digitBound p (m0 + 1)
            = (d₀ + 1) * digitBound p m' := digitBound_pos_eq p (m0 + 1) hp_gt1 (Nat.succ_pos m0)
          _ ≤ P.support.card * digitBound p m' := Nat.mul_le_mul_right _ hPcard
          _ = ∑ _r ∈ P.support, digitBound p m' := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ r ∈ P.support, (g r).support.card := Finset.sum_le_sum hg_bound
          _ ≤ ∑ r ∈ Finset.range p, (g r).support.card :=
              Finset.sum_le_sum_of_subset_of_nonneg hPsupp_sub (fun _ _ _ => Nat.zero_le _)
          _ = f.support.card := hfcard.symm

private lemma choose_cast_ne_zero {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d k : ℕ) (hd : d < p) (hk : k ≤ d) : ((d.choose k : ℕ) : K) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hdiv
  have hmul : d.choose k * k.factorial * (d - k).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hdvd_fac : p ∣ d.factorial := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
  have hle : p ≤ d := hp_prime.dvd_factorial.mp hdvd_fac
  omega

private lemma support_C_mul_eq {K : Type} [Field K] {a : K} (ha : a ≠ 0) (H : K[X]) :
    (C a * H).support = H.support := by
  ext k
  simp [Polynomial.mem_support_iff, ha]

private lemma second_part {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ m : ℕ, ∀ (c : K), c ≠ 0 → ((X - C c) ^ m).support.card = digitBound p m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c hc
    have hp_prime : p.Prime := Fact.out
    have hp_pos : 0 < p := hp_prime.pos
    have hp_gt1 : 1 < p := hp_prime.one_lt
    cases m with
    | zero =>
        have h1 : (1 : K[X]) = C 1 := C_1.symm
        rw [pow_zero, digitBound_zero, h1, Polynomial.support_C one_ne_zero, Finset.card_singleton]
    | succ m0 =>
        set m' := (m0 + 1) / p
        set d₀ := (m0 + 1) % p
        have hm_eq : m0 + 1 = p * m' + d₀ := (Nat.div_add_mod (m0 + 1) p).symm
        have hm'_lt : m' < m0 + 1 := Nat.div_lt_self (Nat.succ_pos m0) hp_gt1
        have hd₀_lt : d₀ < p := Nat.mod_lt _ hp_pos
        let H : K[X] := (X - C (c ^ p)) ^ m'
        have hexp : (X - C c) ^ (m0 + 1) =
            (X - C c) ^ d₀ * (expand K p) H := by
          conv_lhs => rw [hm_eq, pow_add, mul_comm, pow_mul, ← expand_X_sub_C_pow_char p c,
            ← map_pow]
        have hbinom : (X - C c) ^ d₀ =
            ∑ r ∈ Finset.range (d₀ + 1), C (((d₀.choose r : ℕ) : K) * (-c) ^ (d₀ - r)) * X ^ r := by
          rw [sub_eq_add_neg, add_pow]
          apply Finset.sum_congr rfl
          intro r _
          rw [← C_neg, ← map_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ r),
            ← map_mul, mul_comm ((-c) ^ (d₀ - r))]
        let g : ℕ → K[X] := fun r =>
          if r ≤ d₀ then C (((d₀.choose r : ℕ) : K) * (-c) ^ (d₀ - r)) * H else 0
        have hsum_eq : (X - C c) ^ (m0 + 1) = ∑ r ∈ Finset.range p, X ^ r * (expand K p) (g r) := by
          rw [hexp, hbinom, Finset.sum_mul]
          have hsub : Finset.range (d₀ + 1) ⊆ Finset.range p := by
            intro r hr
            rw [Finset.mem_range] at hr ⊢
            omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro r hr
            have hrle : r ≤ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            dsimp [g]
            rw [if_pos hrle]
            simp only [map_mul, expand_C]
            ring
          · intro r _ hnot
            have hrgt : ¬ r ≤ d₀ := by
              rw [Finset.mem_range] at hnot
              omega
            dsimp [g]
            rw [if_neg hrgt, map_zero, mul_zero]
        rw [hsum_eq, sum_X_pow_mul_expand_support_card p hp_pos g]
        have hsub : Finset.range (d₀ + 1) ⊆ Finset.range p := by
          intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        rw [← Finset.sum_subset hsub]
        · have hterm : ∀ r ∈ Finset.range (d₀ + 1), (g r).support.card = H.support.card := by
            intro r hr
            have hrle : r ≤ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            dsimp [g]
            rw [if_pos hrle]
            have hcoeff_ne : (((d₀.choose r : ℕ) : K) * (-c) ^ (d₀ - r)) ≠ 0 :=
              mul_ne_zero (choose_cast_ne_zero p d₀ r hd₀_lt hrle)
                (pow_ne_zero _ (neg_ne_zero.mpr hc))
            rw [support_C_mul_eq hcoeff_ne H]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
          rw [ih m' hm'_lt (c ^ p) (pow_ne_zero p hc),
            digitBound_pos_eq p (m0 + 1) hp_gt1 (Nat.succ_pos m0)]
        · intro r _ hnot
          have hrgt : ¬ r ≤ d₀ := by rw [Finset.mem_range] at hnot; omega
          dsimp [g]
          rw [if_neg hrgt, support_zero, Finset.card_empty]

theorem OMA.solution : type_of% @OMA.S_mo_219517.main := by
  intro p hp K _ _ c hc
  refine ⟨?_, ?_⟩
  · intro f hf
    exact first_part p (f.rootMultiplicity c) c hc f hf rfl
  · intro m
    exact ⟨Polynomial.rootMultiplicity_X_sub_C_pow c m, second_part p m c hc⟩
