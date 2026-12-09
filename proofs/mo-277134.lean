import OMAStatements.S_mo_277134

/-!
# Proof of triviality of Čech cohomology of `ℂ` on `{Spec ℤ_p}` and `{Spec ℝ} ∪ {Spec ℚ_p}`

We prove that the constant sheaf `ℂ` has trivial Čech cohomology (`H⁰ ≅ ℂ`, `Hⁿ = 0` for `n ≥ 1`)
in both the full ordered Čech complex and the strictly-increasing Čech complex on both coverings:
1. For any family of characteristic-0 fields `K i`, every idempotent in `K i ⊗[ℚ] B` lies in
   `F ⊗[ℚ] B` for a finite subextension `F/ℚ` of `K i` (via relative algebraic closure and
   regularity), yielding a well-defined `ℚ`-linear fiber-averaging operator via normalized trace.
2. Naturality of the averaging operators yields a contracting homotopy for the full ordered Čech
   complex and an inductive well-ordered exactness proof for the strictly-increasing complex.
3. For `{Spec ℤ_p}`, every finite tensor product `ℤ_{p_0} ⊗_ℤ ⋯ ⊗_ℤ ℤ_{p_n}` injects into
   `ℚ_{p_0} ⊗_ℚ ⋯ ⊗_ℚ ℚ_{p_n}` with bijective idempotents (surjective when distinct primes occur,
   and every idempotent lifts over `ℤ_p` when all primes coincide via a finite-subextension
   Hensel/p-adic clearing argument), transporting cohomology from `{Spec ℚ_p}` to `{Spec ℤ_p}`.
-/

namespace OMA.M1

open PrimeSpectrum

/-- In any commutative ring, two idempotents whose difference is nilpotent are equal. -/
lemma idem_eq_of_isNilpotent_sub {R : Type*} [CommRing R] {e₁ e₂ : R}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (hn : IsNilpotent (e₁ - e₂)) : e₁ = e₂ := by
  have h1 : e₁ * e₁ = e₁ := h₁
  have h2 : e₂ * e₂ = e₂ := h₂
  have hcube : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
    calc (e₁ - e₂) ^ 3
        = e₁ * e₁ * e₁ - 3 * (e₁ * e₁) * e₂ + 3 * e₁ * (e₂ * e₂) - e₂ * e₂ * e₂ := by ring
      _ = e₁ - e₂ := by rw [h1, h2, h1, h2]; ring
  have hodd : ∀ k : ℕ, (e₁ - e₂) ^ (2 * k + 1) = e₁ - e₂ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, pow_add, ih]
      calc (e₁ - e₂) * (e₁ - e₂) ^ 2 = (e₁ - e₂) ^ 3 := by ring
        _ = e₁ - e₂ := hcube
  rcases hn with ⟨m, hm⟩
  have h0 : (e₁ - e₂) ^ (2 * m + 1) = 0 := by
    have : 2 * m + 1 = m + (m + 1) := by omega
    rw [this, pow_add, hm, zero_mul]
  rw [hodd m] at h0
  exact sub_eq_zero.mp h0

/-- A nilpotent idempotent is zero. -/
lemma idem_eq_zero_of_isNilpotent {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (hn : IsNilpotent e) : e = 0 :=
  idem_eq_of_isNilpotent_sub he IsIdempotentElem.zero (by simpa using hn)

/-- If two idempotents have the same `basicOpen` in `PrimeSpectrum R`, they are equal. -/
lemma basicOpen_idem_inj {R : Type*} [CommRing R] {e₁ e₂ : R}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (h : basicOpen e₁ = basicOpen e₂) : e₁ = e₂ := by
  have h12 : e₁ * (1 - e₂) = 0 := by
    apply idem_eq_zero_of_isNilpotent (h₁.mul h₂.one_sub)
    rw [← basicOpen_eq_bot_iff, basicOpen_mul, h]
    apply TopologicalSpace.Opens.ext
    ext P
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_basicOpen,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro he2
    by_contra h1e2
    have hmul : e₂ * (1 - e₂) = 0 := by
      have : e₂ * e₂ = e₂ := h₂
      linear_combination -this
    have hmem : e₂ * (1 - e₂) ∈ P.asIdeal := by rw [hmul]; exact P.asIdeal.zero_mem
    rcases P.isPrime.mem_or_mem hmem with hP | hP
    · exact he2 hP
    · exact h1e2 hP
  have h21 : e₂ * (1 - e₁) = 0 := by
    apply idem_eq_zero_of_isNilpotent (h₂.mul h₁.one_sub)
    rw [← basicOpen_eq_bot_iff, basicOpen_mul, ← h]
    apply TopologicalSpace.Opens.ext
    ext P
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_basicOpen,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro he1
    by_contra h1e1
    have hmul : e₁ * (1 - e₁) = 0 := by
      have : e₁ * e₁ = e₁ := h₁
      linear_combination -this
    have hmem : e₁ * (1 - e₁) ∈ P.asIdeal := by rw [hmul]; exact P.asIdeal.zero_mem
    rcases P.isPrime.mem_or_mem hmem with hP | hP
    · exact he1 hP
    · exact h1e1 hP
  calc e₁ = e₁ * e₂ + e₁ * (1 - e₂) := by ring
    _ = e₁ * e₂ := by rw [h12, add_zero]
    _ = e₂ * e₁ + e₂ * (1 - e₁) := by rw [h21, add_zero]; ring
    _ = e₂ := by ring

/-- Lifting an almost-idempotent (with `a ^ 2 - a` nilpotent) to a genuine idempotent. -/
lemma exists_idem_of_isNilpotent_sq_sub {R : Type*} [CommRing R] {a : R}
    (h : IsNilpotent (a ^ 2 - a)) :
    ∃ e : R, IsIdempotentElem e ∧ IsNilpotent (e - a) := by
  have aux : ∀ n : ℕ, ∀ x : R, (x ^ 2 - x) ^ (2 ^ n) = 0 →
      ∃ e : R, IsIdempotentElem e ∧ IsNilpotent (e - x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨x, ?_, ⟨1, by simp⟩⟩
      simp only [pow_zero, pow_one, sub_eq_zero] at hx
      change x * x = x
      simpa [sq] using hx
    | succ n ih =>
      intro x hx
      let y : R := 3 * x ^ 2 - 2 * x ^ 3
      have hy_sq : y ^ 2 - y = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
        dsimp [y]; ring
      have hy_sub : y - x = (x ^ 2 - x) * (1 - 2 * x) := by
        dsimp [y]; ring
      have hy_pow : (y ^ 2 - y) ^ (2 ^ n) = 0 := by
        rw [hy_sq, mul_pow, ← pow_mul]
        have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
        rw [h2, hx, zero_mul]
      rcases ih y hy_pow with ⟨e, he, hny⟩
      refine ⟨e, he, ?_⟩
      have hnx : IsNilpotent (y - x) := by
        rw [hy_sub]
        exact Commute.isNilpotent_mul_right (Commute.all _ _) ⟨2 ^ (n + 1), hx⟩
      have : e - x = (e - y) + (y - x) := by ring
      rw [this]
      exact (Commute.all _ _).isNilpotent_add hny hnx
  rcases h with ⟨m, hm⟩
  have hle : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  refine aux m a ?_
  rw [← Nat.add_sub_of_le hle, pow_add, hm, zero_mul]

/-- The indicator locally constant function of an idempotent `e ∈ R` on `PrimeSpectrum R`. -/
noncomputable def indicatorIdem {R : Type*} [CommRing R] (e : R)
    (he : IsIdempotentElem e) : LocallyConstant (PrimeSpectrum R) ℂ where
  toFun := fun P => by classical exact if e ∈ P.asIdeal then 0 else 1
  isLocallyConstant := by
    classical
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hset : (fun P : PrimeSpectrum R => if e ∈ P.asIdeal then (0 : ℂ) else 1) ⁻¹' {0} =
          (basicOpen (1 - e) : Set (PrimeSpectrum R)) := by
        ext P
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, mem_basicOpen]
        constructor
        · intro h
          have heP : e ∈ P.asIdeal := by
            by_contra hne; simp [hne] at h
          intro h1e
          have : (1 : R) ∈ P.asIdeal := by
            have := P.asIdeal.add_mem heP h1e
            simpa using this
          exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
        · intro h1e
          have heP : e ∈ P.asIdeal := by
            have hmul : e * (1 - e) = 0 := by
              have : e * e = e := he
              linear_combination -this
            have hmem : e * (1 - e) ∈ P.asIdeal := by rw [hmul]; exact P.asIdeal.zero_mem
            exact (P.isPrime.mem_or_mem hmem).resolve_right h1e
          simp [heP]
      rw [hset]
      exact (basicOpen (1 - e)).isOpen
    · by_cases hz1 : z = 1
      · subst hz1
        have hset : (fun P : PrimeSpectrum R => if e ∈ P.asIdeal then (0 : ℂ) else 1) ⁻¹' {1} =
            (basicOpen e : Set (PrimeSpectrum R)) := by
          ext P
          simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, mem_basicOpen]
          by_cases heP : e ∈ P.asIdeal <;> simp [heP]
        rw [hset]
        exact (basicOpen e).isOpen
      · have hset : (fun P : PrimeSpectrum R => if e ∈ P.asIdeal then (0 : ℂ) else 1) ⁻¹' {z} =
            ∅ := by
          ext P
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          by_cases heP : e ∈ P.asIdeal
          · simp [heP, Ne.symm hz0]
          · simp [heP, Ne.symm hz1]
        rw [hset]
        exact isOpen_empty

lemma indicatorIdem_apply {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (P : PrimeSpectrum R) [Decidable (e ∈ P.asIdeal)] :
    indicatorIdem e he P = if e ∈ P.asIdeal then 0 else 1 := by
  dsimp [indicatorIdem]
  split_ifs <;> rfl

lemma comap_indicatorIdem {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {e : R} (he : IsIdempotentElem e) :
    LocallyConstant.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩
      (indicatorIdem e he) = indicatorIdem (φ e) (he.map φ) := by
  ext P
  classical
  change indicatorIdem e he (PrimeSpectrum.comap φ P) = indicatorIdem (φ e) (he.map φ) P
  rw [indicatorIdem_apply, indicatorIdem_apply]
  rfl

lemma indicatorIdem_one {R : Type*} [CommRing R] :
    indicatorIdem (1 : R) IsIdempotentElem.one = LocallyConstant.const _ 1 := by
  ext P
  classical
  rw [indicatorIdem_apply]
  change (if (1 : R) ∈ P.asIdeal then (0 : ℂ) else 1) = 1
  have h1 : (1 : R) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  simp [h1]

lemma indicatorIdem_zero {R : Type*} [CommRing R] :
    indicatorIdem (0 : R) IsIdempotentElem.zero = 0 := by
  ext P
  classical
  rw [indicatorIdem_apply]
  simp [P.asIdeal.zero_mem]

lemma isIdempotentElem_add_of_mul_eq_zero {R : Type*} [CommRing R] {e₁ e₂ : R}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hmul : e₁ * e₂ = 0) :
    IsIdempotentElem (e₁ + e₂) := by
  change (e₁ + e₂) * (e₁ + e₂) = e₁ + e₂
  have he1 : e₁ * e₁ = e₁ := h₁
  have he2 : e₂ * e₂ = e₂ := h₂
  calc (e₁ + e₂) * (e₁ + e₂) = e₁ * e₁ + 2 * (e₁ * e₂) + e₂ * e₂ := by ring
    _ = e₁ + e₂ := by rw [he1, he2, hmul]; ring

lemma indicatorIdem_add_of_mul_eq_zero {R : Type*} [CommRing R] {e₁ e₂ : R}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hmul : e₁ * e₂ = 0) :
    indicatorIdem (e₁ + e₂) (isIdempotentElem_add_of_mul_eq_zero h₁ h₂ hmul) =
      indicatorIdem e₁ h₁ + indicatorIdem e₂ h₂ := by
  ext P
  classical
  change indicatorIdem (e₁ + e₂) _ P = indicatorIdem e₁ h₁ P + indicatorIdem e₂ h₂ P
  simp only [indicatorIdem_apply]
  have hdisj : e₁ ∈ P.asIdeal ∨ e₂ ∈ P.asIdeal := by
    have : e₁ * e₂ ∈ P.asIdeal := by rw [hmul]; exact P.asIdeal.zero_mem
    exact P.isPrime.mem_or_mem this
  by_cases hp1 : e₁ ∈ P.asIdeal
  · by_cases hp2 : e₂ ∈ P.asIdeal
    · simp [hp1, hp2, P.asIdeal.add_mem hp1 hp2]
    · have h12 : e₁ + e₂ ∉ P.asIdeal := fun h =>
        hp2 (by simpa using P.asIdeal.sub_mem h hp1)
      simp [hp1, hp2, h12]
  · have hp2 : e₂ ∈ P.asIdeal := hdisj.resolve_left hp1
    have h12 : e₁ + e₂ ∉ P.asIdeal := fun h =>
      hp1 (by simpa using P.asIdeal.sub_mem h hp2)
    simp [hp1, hp2, h12]

lemma locallyConstant_finset_sum_apply {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (g : ι → LocallyConstant X ℂ) (x : X) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) x + (∑ i ∈ t, g i) x = g a x + ∑ i ∈ t, g i x
    rw [ih]

/-- Canonical decomposition of any `LocallyConstant (PrimeSpectrum R) ℂ` into a finite
partition of unity of pairwise orthogonal idempotents. -/
lemma exists_idem_partition {R : Type*} [CommRing R]
    (f : LocallyConstant (PrimeSpectrum R) ℂ) :
    ∃ (s : Finset ℂ) (e : ℂ → R) (he : ∀ c, IsIdempotentElem (e c)),
      (∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → e c₁ * e c₂ = 0) ∧
      (∑ c ∈ s, e c = 1) ∧
      (∀ c ∈ s, (f ⁻¹' {c} : Set (PrimeSpectrum R)) = (basicOpen (e c) : Set _)) ∧
      (f = ∑ c ∈ s, c • indicatorIdem (e c) (he c)) := by
  classical
  let s : Finset ℂ := f.range_finite.toFinset
  have hclop : ∀ c : ℂ, ∃ e : R, IsIdempotentElem e ∧
      (f ⁻¹' {c} : Set (PrimeSpectrum R)) = (basicOpen e : Set _) := by
    intro c
    have hc : IsClopen (f ⁻¹' {c}) :=
      ⟨f.isLocallyConstant.isClosed_fiber c, f.isLocallyConstant.isOpen_fiber c⟩
    exact (PrimeSpectrum.isClopen_iff).mp hc
  choose e he hfib using hclop
  have horth : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → e c₁ * e c₂ = 0 := by
    intro c₁ _ c₂ _ hne
    apply idem_eq_zero_of_isNilpotent ((he c₁).mul (he c₂))
    rw [← basicOpen_eq_bot_iff, basicOpen_mul]
    apply TopologicalSpace.Opens.ext
    ext P
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have hm1 : P ∈ (basicOpen (e c₁) : Set _) := h1
    have hm2 : P ∈ (basicOpen (e c₂) : Set _) := h2
    rw [← hfib c₁] at hm1
    rw [← hfib c₂] at hm2
    exact hne (hm1.symm.trans hm2)
  have hsum_idem : IsIdempotentElem (∑ c ∈ s, e c) := by
    change (∑ c ∈ s, e c) * (∑ c ∈ s, e c) = ∑ c ∈ s, e c
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
    rw [Finset.sum_eq_single c₁]
    · exact he c₁
    · intro c₂ hc₂ hne
      exact horth c₁ hc₁ c₂ hc₂ hne.symm
    · intro h; exact (h hc₁).elim
  have hsum_one : ∑ c ∈ s, e c = 1 := by
    apply basicOpen_idem_inj hsum_idem IsIdempotentElem.one
    apply TopologicalSpace.Opens.ext
    ext P
    simp only [basicOpen_one, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true,
      SetLike.mem_coe, mem_basicOpen]
    intro hmem
    have hPc : f P ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨P, rfl⟩
    have hnot : e (f P) ∉ P.asIdeal := by
      have : P ∈ f ⁻¹' {f P} := rfl
      rw [hfib (f P)] at this
      exact this
    have hmul : e (f P) * (∑ c ∈ s, e c) = e (f P) := by
      rw [Finset.mul_sum, Finset.sum_eq_single (f P)]
      · exact he (f P)
      · intro c hc hne
        exact horth (f P) hPc c hc hne.symm
      · intro h; exact (h hPc).elim
    exact hnot (by rw [← hmul]; exact P.asIdeal.mul_mem_left _ hmem)
  have hdecomp : f = ∑ c ∈ s, c • indicatorIdem (e c) (he c) := by
    ext P
    have hPc : f P ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨P, rfl⟩
    rw [locallyConstant_finset_sum_apply]
    rw [Finset.sum_eq_single (f P)]
    · change f P = f P * indicatorIdem (e (f P)) (he (f P)) P
      rw [indicatorIdem_apply]
      have hnot : e (f P) ∉ P.asIdeal := by
        have : P ∈ f ⁻¹' {f P} := rfl
        rw [hfib (f P)] at this
        exact this
      simp [hnot]
    · intro c hc hne
      change c * indicatorIdem (e c) (he c) P = 0
      rw [indicatorIdem_apply]
      have hmem : e c ∈ P.asIdeal := by
        by_contra hnot
        have : P ∈ (basicOpen (e c) : Set _) := hnot
        rw [← hfib c] at this
        exact hne this.symm
      simp [hmem]
    · intro h; exact (h hPc).elim
  exact ⟨s, e, he, horth, hsum_one, fun c _ => hfib c, hdecomp⟩

/-- If `φ : R →+* S` induces a bijection on idempotents, then `LocallyConstant.comap` along
`PrimeSpectrum.comap φ` is bijective. -/
lemma locallyConstant_comap_bijective_of_idem_bijective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S)
    (hbij : Function.Bijective (fun e : {e : R // IsIdempotentElem e} =>
      (⟨φ e.1, e.2.map φ⟩ : {e : S // IsIdempotentElem e}))) :
    Function.Bijective (LocallyConstant.comap
      ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩ :
        LocallyConstant (PrimeSpectrum R) ℂ → LocallyConstant (PrimeSpectrum S) ℂ) := by
  classical
  constructor
  · intro g₁ g₂ hEq
    ext P
    have hc : ∀ c : ℂ, (g₁ ⁻¹' {c} : Set (PrimeSpectrum R)) = g₂ ⁻¹' {c} := by
      intro c
      rcases (PrimeSpectrum.isClopen_iff).mp
        ⟨g₁.isLocallyConstant.isClosed_fiber c, g₁.isLocallyConstant.isOpen_fiber c⟩ with
        ⟨e₁, he₁, h₁⟩
      rcases (PrimeSpectrum.isClopen_iff).mp
        ⟨g₂.isLocallyConstant.isClosed_fiber c, g₂.isLocallyConstant.isOpen_fiber c⟩ with
        ⟨e₂, he₂, h₂⟩
      have h₁' : (g₁ ⁻¹' {c} : Set (PrimeSpectrum R)) = (basicOpen e₁ : Set _) := h₁
      have h₂' : (g₂ ⁻¹' {c} : Set (PrimeSpectrum R)) = (basicOpen e₂ : Set _) := h₂
      have hS : basicOpen (φ e₁) = basicOpen (φ e₂) := by
        apply TopologicalSpace.Opens.ext
        ext Q
        have hQ1 : Q ∈ (basicOpen (φ e₁) : Set _) ↔ g₁ (PrimeSpectrum.comap φ Q) = c := by
          have : PrimeSpectrum.comap φ Q ∈ (basicOpen e₁ : Set _) ↔
              PrimeSpectrum.comap φ Q ∈ (g₁ ⁻¹' {c} : Set _) := by rw [← h₁']
          simpa [SetLike.mem_coe, mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
            using this
        have hQ2 : Q ∈ (basicOpen (φ e₂) : Set _) ↔ g₂ (PrimeSpectrum.comap φ Q) = c := by
          have : PrimeSpectrum.comap φ Q ∈ (basicOpen e₂ : Set _) ↔
              PrimeSpectrum.comap φ Q ∈ (g₂ ⁻¹' {c} : Set _) := by rw [← h₂']
          simpa [SetLike.mem_coe, mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
            using this
        have hEqQ : g₁ (PrimeSpectrum.comap φ Q) = g₂ (PrimeSpectrum.comap φ Q) :=
          congrArg (fun k : LocallyConstant (PrimeSpectrum S) ℂ => k Q) hEq
        rw [hQ1, hQ2, hEqQ]
      have hφ : φ e₁ = φ e₂ := basicOpen_idem_inj (he₁.map φ) (he₂.map φ) hS
      have heEq : (⟨e₁, he₁⟩ : {e : R // IsIdempotentElem e}) = ⟨e₂, he₂⟩ :=
        hbij.1 (Subtype.ext hφ)
      have : e₁ = e₂ := congrArg Subtype.val heEq
      rw [h₁', h₂', this]
    have hP : P ∈ g₁ ⁻¹' {g₁ P} := rfl
    rw [hc (g₁ P)] at hP
    exact hP.symm
  · intro h
    rcases exists_idem_partition h with ⟨s, eS, heS, _, _, _, hdecomp⟩
    have hlift : ∀ c : ℂ, ∃ eR : R, IsIdempotentElem eR ∧ φ eR = eS c := by
      intro c
      rcases hbij.2 ⟨eS c, heS c⟩ with ⟨⟨eR, heR⟩, hEq⟩
      exact ⟨eR, heR, congrArg Subtype.val hEq⟩
    choose eR heR hφe using hlift
    refine ⟨∑ c ∈ s, c • indicatorIdem (eR c) (heR c), ?_⟩
    rw [hdecomp]
    ext Q
    change (∑ c ∈ s, c • indicatorIdem (eR c) (heR c)) (PrimeSpectrum.comap φ Q) =
      (∑ c ∈ s, c • indicatorIdem (eS c) (heS c)) Q
    rw [locallyConstant_finset_sum_apply, locallyConstant_finset_sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    change c * indicatorIdem (eR c) (heR c) (PrimeSpectrum.comap φ Q) =
      c * indicatorIdem (eS c) (heS c) Q
    congr 1
    have := congrArg (fun k : LocallyConstant (PrimeSpectrum S) ℂ => k Q)
      (comap_indicatorIdem φ (heR c))
    simpa [hφe c] using this

end OMA.M1

namespace OMA.M2

open Polynomial
open scoped Polynomial

/-- `F` is relatively algebraically closed in `A`. -/
def IsRelAlgClosed (F A : Type*) [Field F] [Field A] [Algebra F A] : Prop :=
  ∀ x : A, IsAlgebraic F x → x ∈ (algebraMap F A).range

/-- Coefficients of a product of linear factors `∏ (X - C r)` with algebraic `r` are algebraic. -/
lemma coeff_prod_X_sub_C_isAlgebraic {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (s : Multiset Ω) (hs : ∀ r ∈ s, IsAlgebraic F r) :
    ∀ k : ℕ, IsAlgebraic F ((s.map (fun r => X - C r)).prod.coeff k) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  | cons a t ih =>
    have ha : IsAlgebraic F a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, IsAlgebraic F r := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have iht := ih ht
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    set q : Polynomial Ω := (t.map (fun r => X - C r)).prod
    rw [mul_sub, coeff_sub, coeff_mul_C]
    refine IsAlgebraic.sub ?_ (IsAlgebraic.mul (iht k) ha)
    rcases k with _ | k
    · rw [coeff_mul_X_zero]; exact isAlgebraic_zero
    · rw [coeff_mul_X]; exact iht k

/-- If `F` is relatively algebraically closed in `A` and `p : F[X]` is monic irreducible,
then `p.map (algebraMap F A)` is irreducible in `A[X]`. -/
lemma irreducible_map_of_isRelAlgClosed {F A : Type*} [Field F] [Field A] [Algebra F A]
    (hclosed : IsRelAlgClosed F A) {p : F[X]} (hmon : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap F A)) := by
  have hmonA : (p.map (algebraMap F A)).Monic := hmon.map (algebraMap F A)
  have hdeg_pos : 0 < p.natDegree := hirr.natDegree_pos
  have hmem_F : ∀ q : A[X], q.Monic → q ∣ p.map (algebraMap F A) →
      ∃ q₀ : F[X], q₀.map (algebraMap F A) = q := by
    intro q hqmon hqdvd
    let Ω := AlgebraicClosure A
    have hqΩ_mon : (q.map (algebraMap A Ω)).Monic := hqmon.map (algebraMap A Ω)
    have hqΩ_split : (q.map (algebraMap A Ω)).Splits := IsAlgClosed.splits _
    have hqΩ_eq : q.map (algebraMap A Ω) =
        ((q.map (algebraMap A Ω)).roots.map (fun r => X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqΩ_mon
        hqΩ_split.natDegree_eq_card_roots.symm).symm
    have hroots_alg : ∀ r ∈ (q.map (algebraMap A Ω)).roots, IsAlgebraic F r := by
      intro r hr
      have hroot_q : (q.map (algebraMap A Ω)).IsRoot r :=
        (Polynomial.mem_roots hqΩ_mon.ne_zero).mp hr
      have hdvdΩ : q.map (algebraMap A Ω) ∣ p.map (algebraMap F Ω) := by
        rcases hqdvd with ⟨c, hc⟩
        refine ⟨c.map (algebraMap A Ω), ?_⟩
        have := congrArg (Polynomial.map (algebraMap A Ω)) hc
        simpa [Polynomial.map_map, IsScalarTower.algebraMap_eq F A Ω] using this
      rcases hdvdΩ with ⟨c, hc⟩
      have hroot_p : Polynomial.aeval r p = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hc, Polynomial.eval_mul, hroot_q,
          zero_mul]
      exact ⟨p, hirr.ne_zero, hroot_p⟩
    have hcoeff_mem : ∀ k : ℕ, ∃ c : F, algebraMap F A c = q.coeff k := by
      intro k
      have halgΩ : IsAlgebraic F (algebraMap A Ω (q.coeff k)) := by
        have hck : algebraMap A Ω (q.coeff k) = (q.map (algebraMap A Ω)).coeff k :=
          (Polynomial.coeff_map _ _).symm
        rw [hck, hqΩ_eq]
        exact coeff_prod_X_sub_C_isAlgebraic _ hroots_alg k
      have halgA : IsAlgebraic F (q.coeff k) := by
        rcases halgΩ with ⟨r, hr0, hr⟩
        refine ⟨r, hr0, ?_⟩
        apply (algebraMap A Ω).injective
        rw [map_zero]
        have hcomm : algebraMap A Ω (Polynomial.aeval (q.coeff k) r) =
            Polynomial.aeval (algebraMap A Ω (q.coeff k)) r :=
          (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F A Ω) (q.coeff k) r).symm
        rw [hcomm, hr]
      exact hclosed (q.coeff k) halgA
    choose c hc using hcoeff_mem
    let q₀ : F[X] := ∑ k ∈ q.support, Polynomial.monomial k (c k)
    refine ⟨q₀, ?_⟩
    ext k
    rw [Polynomial.coeff_map]
    dsimp [q₀]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ∈ q.support
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact (h hk).elim
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]
        exact (Polynomial.notMem_support_iff.mp hk).symm
      · intro j hj
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        simp [Polynomial.coeff_monomial, hjk]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : (p.map (algebraMap F A)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F A).injective] at h0
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      intro hg; rw [hg, zero_mul] at hgh; exact hmonA.ne_zero hgh
    have hh0 : h ≠ 0 := by
      intro hh; rw [hh, mul_zero] at hgh; exact hmonA.ne_zero hgh
    let u : A := g.leadingCoeff
    have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    let g' : A[X] := C u⁻¹ * g
    let h' : A[X] := C u * h
    have hgh' : p.map (algebraMap F A) = g' * h' := by
      dsimp [g', h']
      calc p.map (algebraMap F A) = g * h := hgh
        _ = (C u⁻¹ * C u) * (g * h) := by rw [← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
        _ = (C u⁻¹ * g) * (C u * h) := by ring
    have hg'mon : g'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hu]
    have hh'mon : h'.Monic := by
      have : (g' * h').Monic := hgh' ▸ hmonA
      exact Polynomial.Monic.of_mul_monic_left hg'mon this
    rcases hmem_F g' hg'mon ⟨h', hgh'⟩ with ⟨g₀, hg₀⟩
    rcases hmem_F h' hh'mon ⟨g', by rw [mul_comm]; exact hgh'⟩ with ⟨h₀, hh₀⟩
    have hp0 : p = g₀ * h₀ := by
      apply Polynomial.map_injective (algebraMap F A) (algebraMap F A).injective
      rw [Polynomial.map_mul, hg₀, hh₀, hgh']
    rcases hirr.isUnit_or_isUnit hp0 with hu₀ | hu₀
    · left
      have hu' : IsUnit g' := hg₀ ▸ hu₀.map (Polynomial.mapRingHom (algebraMap F A))
      have hg_eq : g = C u * g' := by
        dsimp [g']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      rw [hg_eq]
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)).mul hu'
    · right
      have hu' : IsUnit h' := hh₀ ▸ hu₀.map (Polynomial.mapRingHom (algebraMap F A))
      have hh_eq : h = C u⁻¹ * h' := by
        dsimp [h']; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      rw [hh_eq]
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hu))).mul hu'

/-- `A ⊗[F] (F[X] / (p)) ≃ₐ[A] A[X] / (p.map (algebraMap F A))`. -/
noncomputable def tensorQuotientEquiv {F A : Type*} [Field F] [Field A] [Algebra F A]
    (p : F[X]) :
    TensorProduct F A (F[X] ⧸ Ideal.span {p}) ≃ₐ[A]
      A[X] ⧸ Ideal.span {p.map (algebraMap F A)} := by
  let qF : F[X] →ₐ[F] F[X] ⧸ Ideal.span {p} := Ideal.Quotient.mkₐ F (Ideal.span {p})
  let qA : A[X] →ₐ[A] A[X] ⧸ Ideal.span {p.map (algebraMap F A)} :=
    Ideal.Quotient.mkₐ A (Ideal.span {p.map (algebraMap F A)})
  let mapFA : F[X] →ₐ[F] A[X] := Polynomial.mapAlgHom (Algebra.ofId F A)
  let rightHom : (F[X] ⧸ Ideal.span {p}) →ₐ[F] A[X] ⧸ Ideal.span {p.map (algebraMap F A)} :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) ((qA.restrictScalars F).comp mapFA) (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨c, rfl⟩
      rw [map_mul]
      have hp0 : ((qA.restrictScalars F).comp mapFA) p = 0 := by
        change Ideal.Quotient.mk (Ideal.span {p.map (algebraMap F A)})
          (p.map (algebraMap F A)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hp0, zero_mul])
  let toFun : TensorProduct F A (F[X] ⧸ Ideal.span {p}) →ₐ[A]
      A[X] ⧸ Ideal.span {p.map (algebraMap F A)} :=
    Algebra.TensorProduct.lift (Algebra.ofId A _) rightHom (fun _ _ => mul_comm _ _)
  let invPoly : A[X] →ₐ[A] TensorProduct F A (F[X] ⧸ Ideal.span {p}) :=
    Polynomial.aeval (1 ⊗ₜ[F] qF X)
  let invFun : (A[X] ⧸ Ideal.span {p.map (algebraMap F A)}) →ₐ[A]
      TensorProduct F A (F[X] ⧸ Ideal.span {p}) :=
    Ideal.Quotient.liftₐ (Ideal.span {p.map (algebraMap F A)}) invPoly (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨c, rfl⟩
      rw [map_mul]
      have hp0 : invPoly (p.map (algebraMap F A)) = 0 := by
        dsimp [invPoly]
        rw [Polynomial.aeval_map_algebraMap]
        have hcomp : Polynomial.aeval (1 ⊗ₜ[F] qF X) p =
            (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := F[X] ⧸ Ideal.span {p}))
              (Polynomial.aeval (qF X) p) := by
          rw [← Polynomial.aeval_algHom_apply]
          rfl
        rw [hcomp]
        have haeval : Polynomial.aeval (qF X) p = qF p := by
          rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left]
          rfl
        rw [haeval]
        have : qF p = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [this, map_zero]
      rw [hp0]
      exact zero_mul (invPoly c))
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change toFun (invFun (qA X)) = qA X
    have h1 : invFun (qA X) = 1 ⊗ₜ[F] qF X := by
      change invPoly X = 1 ⊗ₜ[F] qF X
      simp [invPoly]
    rw [h1]
    change (Algebra.ofId A _ 1) * rightHom (qF X) = qA X
    rw [map_one, one_mul]
    change qA (X.map (algebraMap F A)) = qA X
    simp
  · apply Algebra.TensorProduct.ext
    · ext
    · apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change invFun (toFun (1 ⊗ₜ[F] qF X)) = 1 ⊗ₜ[F] qF X
      have h1 : toFun (1 ⊗ₜ[F] qF X) = qA X := by
        change (Algebra.ofId A _ 1) * rightHom (qF X) = qA X
        rw [map_one, one_mul]
        change qA (X.map (algebraMap F A)) = qA X
        simp
      rw [h1]
      change invPoly X = 1 ⊗ₜ[F] qF X
      simp [invPoly]

/-- Finite simple extension `L = F⟮α⟯` is `F`-algebra isomorphic to `F[X] / (minpoly F α)`. -/
noncomputable def simpleExtQuotientEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (α : L) (hgen : IntermediateField.adjoin F ({α} : Set L) = ⊤) :
    (F[X] ⧸ Ideal.span {minpoly F α}) ≃ₐ[F] L := by
  have hsurj : Function.Surjective (Polynomial.aeval (R := F) α) := by
    let S : Subalgebra F L := (Polynomial.aeval (R := F) α).range
    have hinv : ∀ y ∈ S, y⁻¹ ∈ S := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0; rw [inv_zero]; exact S.zero_mem
      · have : FiniteDimensional F S :=
          Submodule.finiteDimensional_of_le (le_top : S.toSubmodule ≤ ⊤)
        let m : S →ₗ[F] S :=
          { toFun := fun z => ⟨y * z.1, S.mul_mem hy z.2⟩
            map_add' := fun z1 z2 => Subtype.ext (mul_add y z1.1 z2.1)
            map_smul' := fun c z => Subtype.ext (by simp [Algebra.smul_def]; ring) }
        have hm_inj : Function.Injective m := fun z1 z2 hz =>
          Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hz))
        have hm_surj : Function.Surjective m := LinearMap.injective_iff_surjective.mp hm_inj
        rcases hm_surj ⟨1, S.one_mem⟩ with ⟨z, hz⟩
        have hmul : y * z.1 = 1 := congrArg Subtype.val hz
        rw [← eq_inv_of_mul_eq_one_right hmul]
        exact z.2
    let K : IntermediateField F L := { S with inv_mem' := hinv }
    have hαK : α ∈ K := ⟨X, Polynomial.aeval_X α⟩
    have hle : IntermediateField.adjoin F ({α} : Set L) ≤ K :=
      IntermediateField.adjoin_simple_le_iff.mpr hαK
    intro x
    exact hle (by rw [hgen]; trivial)
  have hker : RingHom.ker (Polynomial.aeval (R := F) α) = Ideal.span {minpoly F α} := by
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]
  let e1 : (F[X] ⧸ RingHom.ker (Polynomial.aeval (R := F) α)) ≃ₐ[F] L :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  let e2 : (F[X] ⧸ Ideal.span {minpoly F α}) ≃ₐ[F]
      (F[X] ⧸ RingHom.ker (Polynomial.aeval (R := F) α)) :=
    Ideal.quotientEquivAlgOfEq F hker.symm
  exact e2.trans e1

/-- If `F` (char 0) is relatively algebraically closed in `A` and `L / F` is a finite field
extension, then `A ⊗[F] L` is a field (`IsField`). -/
lemma isField_tensorProduct_of_finite {F A L : Type*} [Field F] [CharZero F]
    [Field A] [Algebra F A] [Field L] [Algebra F L] [FiniteDimensional F L]
    (hclosed : IsRelAlgClosed F A) : IsField (TensorProduct F A L) := by
  rcases Field.exists_primitive_element F L with ⟨α, hα⟩
  have hint : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  let eL : (F[X] ⧸ Ideal.span {minpoly F α}) ≃ₐ[F] L := simpleExtQuotientEquiv α hα
  let e1 : TensorProduct F A L ≃ₐ[A] TensorProduct F A (F[X] ⧸ Ideal.span {minpoly F α}) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) eL.symm
  let e2 := tensorQuotientEquiv (F := F) (A := A) (minpoly F α)
  let e := e1.trans e2
  have hirrA : Irreducible ((minpoly F α).map (algebraMap F A)) :=
    irreducible_map_of_isRelAlgClosed hclosed (minpoly.monic hint) (minpoly.irreducible hint)
  have hmax : (Ideal.span {(minpoly F α).map (algebraMap F A)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirrA
  let fQ : Field (A[X] ⧸ Ideal.span {(minpoly F α).map (algebraMap F A)}) :=
    Ideal.Quotient.field _
  exact
    { exists_pair_ne := ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        have hex : e x ≠ 0 := fun h => hx (e.injective (by rw [h, map_zero]))
        refine ⟨e.symm (e x)⁻¹, ?_⟩
        apply e.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, map_one, mul_inv_cancel₀ hex] }

/-- If `F` (char 0) is relatively algebraically closed in `A` and `L / F` is a finite field
extension, then `L` is relatively algebraically closed in the field `A ⊗[F] L`. -/
lemma isRelAlgClosed_tensorProduct_of_finite {F A L : Type*} [Field F] [CharZero F]
    [Field A] [Algebra F A] [Field L] [Algebra F L] [FiniteDimensional F L]
    (hclosed : IsRelAlgClosed F A) :
    letI : Field (TensorProduct F A L) := (isField_tensorProduct_of_finite hclosed).toField
    letI : Algebra L (TensorProduct F A L) :=
      (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := L)).toRingHom.toAlgebra
    IsRelAlgClosed L (TensorProduct F A L) := by
  let hFL : Field (TensorProduct F A L) := (isField_tensorProduct_of_finite hclosed).toField
  let hAlgL : Algebra L (TensorProduct F A L) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := L)).toRingHom.toAlgebra
  have htower : IsScalarTower F L (TensorProduct F A L) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap F A x) ⊗ₜ[F] (1 : L) = (1 : A) ⊗ₜ[F] (algebraMap F L x)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul])
  intro z hz
  have hint : IsIntegral L z := hz.isIntegral
  let q : L[X] := minpoly L z
  have hq_mon : q.Monic := minpoly.monic hint
  have hq_irr : Irreducible q := minpoly.irreducible hint
  have hmax : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
  let M := L[X] ⧸ Ideal.span {q}
  let fM : Field M := Ideal.Quotient.field _
  have hfinL : FiniteDimensional L M := by
    let pb := AdjoinRoot.powerBasis hq_mon.ne_zero
    exact Module.Finite.of_basis pb.basis
  have hfinF : FiniteDimensional F M := Module.Finite.trans L M
  have hAM_field : IsField (TensorProduct F A M) := isField_tensorProduct_of_finite hclosed
  have hAM_dom : IsDomain (TensorProduct F A M) := hAM_field.isDomain
  let algLM : Algebra L (TensorProduct F A M) :=
    ((Algebra.TensorProduct.includeRight (R := F) (A := A) (B := M)).toRingHom.comp
      (algebraMap L M)).toAlgebra
  have htowAM : IsScalarTower F L (TensorProduct F A M) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap F A x) ⊗ₜ[F] (1 : M) =
        (1 : A) ⊗ₜ[F] (algebraMap L M (algebraMap F L x))
      rw [← IsScalarTower.algebraMap_apply F L M, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  let mapAM : TensorProduct F A L →ₐ[L] TensorProduct F A M :=
    { (Algebra.TensorProduct.map (AlgHom.id F A) (IsScalarTower.toAlgHom F L M)) with
      commutes' := fun l => by
        change (1 : A) ⊗ₜ[F] (algebraMap L M l) = (1 : A) ⊗ₜ[F] (algebraMap L M l)
        rfl }
  let incRM : M →ₐ[L] TensorProduct F A M :=
    { (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := M)) with
      commutes' := fun l => rfl }
  let ψ1 : TensorProduct L (TensorProduct F A L) M →ₐ[L] TensorProduct F A M :=
    Algebra.TensorProduct.lift mapAM incRM (fun _ _ => mul_comm _ _)
  let ψ2 : TensorProduct F A M →ₐ[F] TensorProduct L (TensorProduct F A L) M :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := TensorProduct F A L)
        (B := M)).restrictScalars F |>.comp Algebra.TensorProduct.includeLeft)
      ((Algebra.TensorProduct.includeRight (R := L) (A := TensorProduct F A L)
        (B := M)).restrictScalars F)
      (fun _ _ => mul_comm _ _)
  have hψ' : ∀ x, ψ2 (ψ1 x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a l =>
        have h1 : ψ1 ((a ⊗ₜ[F] l) ⊗ₜ[L] m) = a ⊗ₜ[F] (algebraMap L M l * m) := by
          change (a ⊗ₜ[F] (algebraMap L M l)) * ((1 : A) ⊗ₜ[F] m) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h1]
        have h2 : ψ2 (a ⊗ₜ[F] (algebraMap L M l * m)) =
            ((a ⊗ₜ[F] (1 : L)) ⊗ₜ[L] (1 : M)) *
              ((1 : TensorProduct F A L) ⊗ₜ[L] (algebraMap L M l * m)) := rfl
        rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        change ((1 : A) ⊗ₜ[F] l) * (a ⊗ₜ[F] (1 : L)) = a ⊗ₜ[F] l
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      | add y1 y2 hy1 hy2 =>
        rw [TensorProduct.add_tmul, map_add, map_add, hy1, hy2]
    | add x y hx hy => simp [hx, hy]
  have hQ_dom : IsDomain ((TensorProduct F A L)[X] ⧸
      Ideal.span {q.map (algebraMap L (TensorProduct F A L))}) := by
    let eQ := tensorQuotientEquiv (F := L) (A := TensorProduct F A L) q
    have hinj : Function.Injective (ψ1.toRingHom.comp eQ.symm.toRingHom) := by
      intro x y hxy
      apply eQ.symm.injective
      have := congrArg ψ2 hxy
      simpa [hψ'] using this
    exact Function.Injective.isDomain (ψ1.toRingHom.comp eQ.symm.toRingHom) hinj
  have hroot : (q.map (algebraMap L (TensorProduct F A L))).IsRoot z := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hdvd : (X - C z) ∣ q.map (algebraMap L (TensorProduct F A L)) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨r, hr⟩
  let mkQ := Ideal.Quotient.mk (Ideal.span {q.map (algebraMap L (TensorProduct F A L))})
  have hprod0 : mkQ (X - C z) * mkQ r = 0 := by
    rw [← map_mul, ← hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hdeg_q : (q.map (algebraMap L (TensorProduct F A L))).natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap L (TensorProduct F A L)).injective q
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr
    exact (hq_mon.map (algebraMap L (TensorProduct F A L))).ne_zero hr
  have hdeg_r : r.natDegree + 1 = q.natDegree := by
    have := congrArg Polynomial.natDegree hr
    rw [hdeg_q, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hr0,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hr_ne0 : mkQ r ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hle := Polynomial.natDegree_le_of_dvd h0 hr0
    rw [hdeg_q] at hle
    omega
  have hXz0 : mkQ (X - C z) = 0 :=
    (hQ_dom.to_noZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hprod0).resolve_right hr_ne0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hXz0
  have hle1 : q.natDegree ≤ 1 := by
    have := Polynomial.natDegree_le_of_dvd hXz0 (Polynomial.X_sub_C_ne_zero z)
    rw [hdeg_q, Polynomial.natDegree_X_sub_C] at this
    exact this
  have hdeg1 : q.natDegree = 1 := by
    have := hq_irr.natDegree_pos
    omega
  have hq_eq : q = X + C (q.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp only [coeff_add, coeff_C_succ, add_zero, Nat.zero_add]
      rw [coeff_X_one, ← hdeg1]
      exact hq_mon.coeff_natDegree
    · simp only [coeff_add, coeff_X, coeff_C_succ, add_zero]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]
  have hz_eq : z + algebraMap L (TensorProduct F A L) (q.coeff 0) = 0 := by
    have := minpoly.aeval L z
    change Polynomial.aeval z q = 0 at this
    rw [hq_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this
  refine ⟨-(q.coeff 0), ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left hz_eq).symm

/-- Existence of an `F`-linear functional `ℓ : A →ₗ[F] F` sending `1 ↦ 1`. -/
lemma exists_linear_retract {F A : Type*} [Field F] [Field A] [Algebra F A] :
    ∃ ℓ : A →ₗ[F] F, ℓ 1 = 1 := by
  let S : Submodule F A := Submodule.span F {(1 : A)}
  rcases Submodule.exists_isCompl S with ⟨W, hW⟩
  let e : (S × W) ≃ₗ[F] A := Submodule.prodEquivOfIsCompl S W hW
  let toRange : S →ₗ[F] LinearMap.range (Algebra.linearMap F A) :=
    { toFun := fun x : S => ⟨x.1, by
        rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        change algebraMap F A c = x.1
        rw [Algebra.algebraMap_eq_smul_one, hc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toF : S →ₗ[F] F :=
    (LinearEquiv.ofInjective (Algebra.linearMap F A)
      (algebraMap F A).injective).symm.toLinearMap.comp toRange
  let ℓ : A →ₗ[F] F := toF.comp ((LinearMap.fst F S W).comp e.symm.toLinearMap)
  refine ⟨ℓ, ?_⟩
  have h1S : (1 : A) ∈ S := Submodule.subset_span (Set.mem_singleton 1)
  have he1 : e (⟨1, h1S⟩, 0) = 1 := by change (1 : A) + 0 = 1; exact add_zero 1
  have hes : e.symm 1 = (⟨1, h1S⟩, 0) := e.symm_apply_eq.mpr he1.symm
  change toF (LinearMap.fst F S W (e.symm 1)) = 1
  rw [hes]
  change (LinearEquiv.ofInjective (Algebra.linearMap F A) (algebraMap F A).injective).symm
    ⟨1, ⟨1, map_one (algebraMap F A)⟩⟩ = 1
  apply (LinearEquiv.ofInjective (Algebra.linearMap F A) (algebraMap F A).injective).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (map_one (algebraMap F A)).symm

/-- Coefficientwise application of an `F`-linear map `ℓ : A →ₗ[F] F` to `A[X]`. -/
noncomputable def applyCoeff {F A : Type*} [Field F] [Field A] [Algebra F A]
    (ℓ : A →ₗ[F] F) (p : A[X]) : F[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (ℓ (p.coeff i))

lemma applyCoeff_coeff {F A : Type*} [Field F] [Field A] [Algebra F A]
    (ℓ : A →ₗ[F] F) (p : A[X]) (k : ℕ) :
    (applyCoeff ℓ p).coeff k = ℓ (p.coeff k) := by
  classical
  dsimp [applyCoeff]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    · intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [Polynomial.coeff_monomial, hjk]

lemma applyCoeff_eval {F A : Type*} [Field F] [Field A] [Algebra F A]
    (ℓ : A →ₗ[F] F) (p : A[X]) (c : F) :
    (applyCoeff ℓ p).eval c = ℓ (p.eval (algebraMap F A c)) := by
  classical
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1) (by
    have : (applyCoeff ℓ p).natDegree ≤ p.natDegree := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [applyCoeff_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
    omega)]
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [applyCoeff_coeff, ← map_pow, mul_comm (p.coeff k), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

lemma applyCoeff_ne_zero_of_monic {F A : Type*} [Field F] [Field A] [Algebra F A]
    {ℓ : A →ₗ[F] F} (hℓ : ℓ 1 = 1) {g : A[X]} (hg : g.Monic) :
    applyCoeff ℓ g ≠ 0 := by
  intro h0
  have := congrArg (fun p : F[X] => p.coeff g.natDegree) h0
  rw [applyCoeff_coeff, hg.coeff_natDegree, hℓ, coeff_zero] at this
  exact one_ne_zero this

/-- Canonical map `FractionRing F[X] →+* FractionRing A[X]` induced by `algebraMap F A`. -/
noncomputable def fracPolyMap (F A : Type*) [Field F] [Field A] [Algebra F A] :
    FractionRing F[X] →+* FractionRing A[X] :=
  IsLocalization.map (M := nonZeroDivisors F[X]) (T := nonZeroDivisors A[X])
    (FractionRing A[X]) (Polynomial.mapRingHom (algebraMap F A))
    (fun x hx => by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      rw [mem_nonZeroDivisors_iff_ne_zero] at hx
      intro h0
      exact hx (Polynomial.map_injective (algebraMap F A) (algebraMap F A).injective
        (by simpa using h0)))

lemma fracPolyMap_algebraMap {F A : Type*} [Field F] [Field A] [Algebra F A] (p : F[X]) :
    fracPolyMap F A (algebraMap F[X] (FractionRing F[X]) p) =
      algebraMap A[X] (FractionRing A[X]) (p.map (algebraMap F A)) :=
  IsLocalization.map_eq (M := nonZeroDivisors F[X]) (T := nonZeroDivisors A[X]) _ p

/-- If `F` (char 0) is relatively algebraically closed in `A`, then `FractionRing F[X]` is
relatively algebraically closed in `FractionRing A[X]`. -/
lemma isRelAlgClosed_fractionRing_poly {F A : Type*} [Field F] [CharZero F]
    [Field A] [Algebra F A] (hclosed : IsRelAlgClosed F A) :
    letI : Algebra (FractionRing F[X]) (FractionRing A[X]) := (fracPolyMap F A).toAlgebra
    IsRelAlgClosed (FractionRing F[X]) (FractionRing A[X]) := by
  classical
  let mapP : F[X] →+* A[X] := Polynomial.mapRingHom (algebraMap F A)
  have hmapP_inj : Function.Injective mapP :=
    Polynomial.map_injective (algebraMap F A) (algebraMap F A).injective
  let mapFA : FractionRing F[X] →+* FractionRing A[X] := fracPolyMap F A
  let algFA : Algebra (FractionRing F[X]) (FractionRing A[X]) := mapFA.toAlgebra
  intro z hz
  rcases IsFractionRing.div_surjective (A := A[X]) z with ⟨f0, g0, hg0_nzd, rfl⟩
  have hg0_ne : g0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg0_nzd
  let u : A := g0.leadingCoeff
  have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
  let f : A[X] := C u⁻¹ * f0
  let g : A[X] := C u⁻¹ * g0
  have hg_mon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hu]
  have hz_eq : algebraMap A[X] (FractionRing A[X]) f0 /
      algebraMap A[X] (FractionRing A[X]) g0 =
      algebraMap A[X] (FractionRing A[X]) f / algebraMap A[X] (FractionRing A[X]) g := by
    have hCu : algebraMap A[X] (FractionRing A[X]) (C u⁻¹) ≠ 0 := by
      intro h0
      have h1 : C u⁻¹ = (0 : A[X]) :=
        IsFractionRing.injective A[X] (FractionRing A[X]) (by simpa using h0)
      exact inv_ne_zero hu (C_eq_zero.mp h1)
    dsimp [f, g]
    rw [map_mul, map_mul, mul_div_mul_left _ _ hCu]
  rw [hz_eq] at hz ⊢
  rcases hz with ⟨Q, hQ0, hQz⟩
  have hQ_coeffs : ∀ i : ℕ, ∃ a b : F[X], b ≠ 0 ∧
      Q.coeff i = algebraMap F[X] (FractionRing F[X]) a /
        algebraMap F[X] (FractionRing F[X]) b := by
    intro i
    rcases IsFractionRing.div_surjective (A := F[X]) (Q.coeff i) with ⟨a, b, hb, hab⟩
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hab.symm⟩
  choose a b hb_ne hQ_ab using hQ_coeffs
  let D : F[X] := ∏ i ∈ Q.support, b i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i
  let Pcoeff : ℕ → F[X] := fun i =>
    if i ∈ Q.support then a i * (∏ j ∈ Q.support.erase i, b j) else 0
  have hPcoeff_eq : ∀ i, algebraMap F[X] (FractionRing F[X]) (Pcoeff i) =
      algebraMap F[X] (FractionRing F[X]) D * Q.coeff i := by
    intro i
    by_cases hi : i ∈ Q.support
    · dsimp [Pcoeff, D]
      rw [if_pos hi, hQ_ab i, ← Finset.mul_prod_erase Q.support b hi]
      have hbi : algebraMap F[X] (FractionRing F[X]) (b i) ≠ 0 := by
        intro h0
        exact hb_ne i (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h0))
      rw [map_mul, map_mul]
      field_simp [hbi]
    · dsimp [Pcoeff]
      rw [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hPcoeff_lead : Pcoeff Q.natDegree ≠ 0 := by
    intro h0
    have := hPcoeff_eq Q.natDegree
    rw [h0, map_zero] at this
    have hD0 : algebraMap F[X] (FractionRing F[X]) D ≠ 0 := by
      intro h; exact hD_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h))
    have hQl : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    exact (mul_ne_zero hD0 hQl) this.symm
  let d := Q.natDegree
  have hhom : ∑ i ∈ Finset.range (d + 1),
      (Pcoeff i).map (algebraMap F A) * f ^ i * g ^ (d - i) = 0 := by
    apply IsFractionRing.injective A[X] (FractionRing A[X])
    rw [map_zero, map_sum]
    have hg_ne' : algebraMap A[X] (FractionRing A[X]) g ≠ 0 := by
      intro h0
      exact hg_mon.ne_zero (IsFractionRing.injective A[X] (FractionRing A[X]) (by simpa using h0))
    have h1 : ∀ i ∈ Finset.range (d + 1),
        algebraMap A[X] (FractionRing A[X])
          ((Pcoeff i).map (algebraMap F A) * f ^ i * g ^ (d - i)) =
        (mapFA (algebraMap F[X] (FractionRing F[X]) D)) *
          (algebraMap A[X] (FractionRing A[X]) g) ^ d *
          (mapFA (Q.coeff i) * (algebraMap A[X] (FractionRing A[X]) f /
            algebraMap A[X] (FractionRing A[X]) g) ^ i) := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmap_comm : algebraMap A[X] (FractionRing A[X]) ((Pcoeff i).map (algebraMap F A)) =
          mapFA (algebraMap F[X] (FractionRing F[X]) (Pcoeff i)) :=
        (fracPolyMap_algebraMap (Pcoeff i)).symm
      rw [map_mul, map_mul, map_pow, map_pow, hmap_comm, hPcoeff_eq i, map_mul, div_pow]
      have hpow : (algebraMap A[X] (FractionRing A[X]) g) ^ d /
          (algebraMap A[X] (FractionRing A[X]) g) ^ i =
          (algebraMap A[X] (FractionRing A[X]) g) ^ (d - i) := by
        rw [div_eq_iff (pow_ne_zero i hg_ne'), ← pow_add, Nat.sub_add_cancel hid]
      rw [← hpow]
      field_simp [hg_ne']
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have haeval : ∑ i ∈ Finset.range (d + 1),
        mapFA (Q.coeff i) * (algebraMap A[X] (FractionRing A[X]) f /
          algebraMap A[X] (FractionRing A[X]) g) ^ i = 0 := by
      have := hQz
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at this
      exact this
    rw [haeval, mul_zero]
  rcases exists_linear_retract (F := F) (A := A) with ⟨ℓ, hℓ⟩
  let f1 : F[X] := applyCoeff ℓ f
  let g1 : F[X] := applyCoeff ℓ g
  have hg1_ne : g1 ≠ 0 := applyCoeff_ne_zero_of_monic hℓ hg_mon
  let H : A[X] := f * g1.map (algebraMap F A) - g * f1.map (algebraMap F A)
  have hH_zero_at : ∀ c : F, g.eval (algebraMap F A c) ≠ 0 →
      (Pcoeff d).eval c ≠ 0 → H.eval (algebraMap F A c) = 0 := by
    intro c hgc hPc
    let y : A := f.eval (algebraMap F A c) / g.eval (algebraMap F A c)
    have hy_alg : IsAlgebraic F y := by
      let Qc : F[X] := ∑ i ∈ Finset.range (d + 1),
        Polynomial.monomial i ((Pcoeff i).eval c)
      have hQc_ne : Qc ≠ 0 := by
        intro h0
        have := congrArg (fun p : F[X] => p.coeff d) h0
        dsimp [Qc] at this
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d] at this
        · simp at this; exact hPc this
        · intro j _ hjd; simp [Polynomial.coeff_monomial, hjd]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
      refine ⟨Qc, hQc_ne, ?_⟩
      have hQc_deg : Qc.natDegree = d := by
        apply le_antisymm
        · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro k hk
          dsimp [Qc]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
          intro j hj
          have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
          simp [Polynomial.coeff_monomial, hjk]
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          dsimp [Qc]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
          · simp; exact hPc
          · intro j _ hjd; simp [Polynomial.coeff_monomial, hjd]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hQc_deg]
      have hsum0 := congrArg (Polynomial.eval (algebraMap F A c)) hhom
      rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hsum0
      have heval_map : ∀ p : F[X], (p.map (algebraMap F A)).eval (algebraMap F A c) =
          algebraMap F A (p.eval c) := fun p => by
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ p (RingHom.id F) (algebraMap F A) c).symm
      have hdiv : ∑ i ∈ Finset.range (d + 1),
          algebraMap F A (Qc.coeff i) * y ^ i =
          (∑ i ∈ Finset.range (d + 1),
            ((Pcoeff i).map (algebraMap F A) * f ^ i * g ^ (d - i)).eval (algebraMap F A c)) /
            (g.eval (algebraMap F A c)) ^ d := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hQci : Qc.coeff i = (Pcoeff i).eval c := by
          dsimp [Qc]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro h; exact (h hi).elim
        rw [hQci, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_pow, heval_map]
        change algebraMap F A ((Pcoeff i).eval c) *
            (f.eval (algebraMap F A c) / g.eval (algebraMap F A c)) ^ i =
          algebraMap F A ((Pcoeff i).eval c) * f.eval (algebraMap F A c) ^ i *
            g.eval (algebraMap F A c) ^ (d - i) / g.eval (algebraMap F A c) ^ d
        rw [div_pow]
        have hpow : g.eval (algebraMap F A c) ^ d =
            g.eval (algebraMap F A c) ^ (d - i) * g.eval (algebraMap F A c) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hid]
        rw [hpow]
        field_simp [hgc]
      rw [hdiv, hsum0, zero_div]
    rcases hclosed y hy_alg with ⟨lam, hlam⟩
    have hfg : f.eval (algebraMap F A c) = algebraMap F A lam * g.eval (algebraMap F A c) :=
      (div_eq_iff hgc).mp hlam.symm
    have hlfg : f1.eval c = lam * g1.eval c := by
      dsimp [f1, g1]
      rw [applyCoeff_eval, applyCoeff_eval, hfg, ← Algebra.smul_def, map_smul, smul_eq_mul]
    have heval_map : ∀ p : F[X], (p.map (algebraMap F A)).eval (algebraMap F A c) =
        algebraMap F A (p.eval c) := fun p => by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ p (RingHom.id F) (algebraMap F A) c).symm
    dsimp only [H]
    rw [Polynomial.eval_sub, Polynomial.eval_mul (p := f), Polynomial.eval_mul (p := g),
      heval_map, heval_map, hfg, hlfg, map_mul]
    ring
  have hH0 : H = 0 := by
    by_contra hHne
    let bad : Set F :=
      {c : F | g.eval (algebraMap F A c) = 0} ∪
      {c : F | (Pcoeff d).eval c = 0} ∪
      {c : F | H.eval (algebraMap F A c) = 0}
    have hbad_fin : bad.Finite := by
      have h1 : ({c : F | g.eval (algebraMap F A c) = 0}).Finite :=
        (g.roots.toFinset.finite_toSet).preimage (algebraMap F A).injective.injOn |>.subset
          (fun c hc => by
            simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
            exact (Polynomial.mem_roots hg_mon.ne_zero).mpr hc)
      have h2 : ({c : F | (Pcoeff d).eval c = 0}).Finite :=
        ((Pcoeff d).roots.toFinset.finite_toSet).subset (fun c hc => by
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          exact (Polynomial.mem_roots hPcoeff_lead).mpr hc)
      have h3 : ({c : F | H.eval (algebraMap F A c) = 0}).Finite :=
        (H.roots.toFinset.finite_toSet).preimage (algebraMap F A).injective.injOn |>.subset
          (fun c hc => by
            simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
            exact (Polynomial.mem_roots hHne).mpr hc)
      exact (h1.union h2).union h3
    have hinf : (Set.univ : Set F).Infinite := Set.infinite_univ
    rcases (hinf.sdiff hbad_fin).nonempty with ⟨c, _, hc⟩
    have hc1 : g.eval (algebraMap F A c) ≠ 0 := fun h => hc (Or.inl (Or.inl h))
    have hc2 : (Pcoeff d).eval c ≠ 0 := fun h => hc (Or.inl (Or.inr h))
    have hc3 : H.eval (algebraMap F A c) ≠ 0 := fun h => hc (Or.inr h)
    exact hc3 (hH_zero_at c hc1 hc2)
  have hfg1 : f * g1.map (algebraMap F A) = g * f1.map (algebraMap F A) := sub_eq_zero.mp hH0
  refine ⟨algebraMap F[X] (FractionRing F[X]) f1 / algebraMap F[X] (FractionRing F[X]) g1, ?_⟩
  change mapFA (algebraMap F[X] (FractionRing F[X]) f1 /
      algebraMap F[X] (FractionRing F[X]) g1) = _
  rw [map_div₀]
  have hf1_c : mapFA (algebraMap F[X] (FractionRing F[X]) f1) =
      algebraMap A[X] (FractionRing A[X]) (f1.map (algebraMap F A)) :=
    fracPolyMap_algebraMap f1
  have hg1_c : mapFA (algebraMap F[X] (FractionRing F[X]) g1) =
      algebraMap A[X] (FractionRing A[X]) (g1.map (algebraMap F A)) :=
    fracPolyMap_algebraMap g1
  rw [hf1_c, hg1_c]
  have hg1_ne' : algebraMap A[X] (FractionRing A[X]) (g1.map (algebraMap F A)) ≠ 0 := by
    intro h0
    have h1 : g1.map (algebraMap F A) = 0 :=
      IsFractionRing.injective A[X] (FractionRing A[X]) (h0.trans (map_zero _).symm)
    exact hg1_ne (hmapP_inj (h1.trans (map_zero _).symm))
  have hg_ne' : algebraMap A[X] (FractionRing A[X]) g ≠ 0 := by
    intro h0
    exact hg_mon.ne_zero (IsFractionRing.injective A[X] (FractionRing A[X]) (by simpa using h0))
  rw [div_eq_div_iff hg1_ne' hg_ne', ← map_mul, ← map_mul, mul_comm (f1.map _), ← hfg1, mul_comm]

/-- A simple transcendental extension `L = F⟮α⟯` is `F`-algebra isomorphic to
`FractionRing F[X]`. -/
lemma exists_transcendentalEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    (α : L) (htrans : ¬ IsAlgebraic F α)
    (hgen : IntermediateField.adjoin F ({α} : Set L) = ⊤) :
    Nonempty (L ≃ₐ[F] FractionRing F[X]) := by
  have hinj : Function.Injective (Polynomial.aeval (R := F) α) := by
    intro p q hpq
    by_contra hne
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
    have h0 : Polynomial.aeval (R := F) α (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact htrans ⟨p - q, hsub, h0⟩
  let φ : FractionRing F[X] →ₐ[F] L :=
    IsFractionRing.liftAlgHom (K := FractionRing F[X]) (g := Polynomial.aeval (R := F) α) hinj
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hφ_surj : Function.Surjective φ := by
    let S : Subalgebra F L := φ.range
    have hinv : ∀ y ∈ S, y⁻¹ ∈ S := by
      rintro y ⟨x, rfl⟩
      exact ⟨x⁻¹, map_inv₀ φ x⟩
    let K : IntermediateField F L := { S with inv_mem' := hinv }
    have hαK : α ∈ K := by
      refine ⟨algebraMap F[X] (FractionRing F[X]) X, ?_⟩
      change IsLocalization.lift _ (algebraMap F[X] (FractionRing F[X]) X) = α
      rw [IsLocalization.lift_eq]
      exact Polynomial.aeval_X α
    have hle : IntermediateField.adjoin F ({α} : Set L) ≤ K :=
      IntermediateField.adjoin_simple_le_iff.mpr hαK
    intro y
    exact hle (by rw [hgen]; trivial)
  exact ⟨(AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

/-- Canonical injective map `A ⊗[F] FractionRing F[X] → FractionRing A[X]`. -/
lemma exists_tensorProduct_poly_inj {F A : Type*} [Field F] [Field A] [Algebra F A] :
    letI : Algebra (FractionRing F[X]) (TensorProduct F A (FractionRing F[X])) :=
      (Algebra.TensorProduct.includeRight (R := F) (A := A)
        (B := FractionRing F[X])).toRingHom.toAlgebra
    letI : Algebra (FractionRing F[X]) (FractionRing A[X]) := (fracPolyMap F A).toAlgebra
    ∃ Φ : TensorProduct F A (FractionRing F[X]) →ₐ[FractionRing F[X]] FractionRing A[X],
      Function.Injective Φ ∧
      ∀ (a : A) (r : FractionRing F[X]),
        Φ (a ⊗ₜ[F] r) = algebraMap A[X] (FractionRing A[X]) (C a) * fracPolyMap F A r := by
  classical
  let algK1 : Algebra (FractionRing F[X]) (TensorProduct F A (FractionRing F[X])) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := A)
      (B := FractionRing F[X])).toRingHom.toAlgebra
  let algK2 : Algebra (FractionRing F[X]) (FractionRing A[X]) := (fracPolyMap F A).toAlgebra
  let φA : A →ₐ[F] FractionRing A[X] :=
    { toRingHom := (algebraMap A[X] (FractionRing A[X])).comp Polynomial.C
      commutes' := fun r => by
        change algebraMap A[X] (FractionRing A[X]) (C (algebraMap F A r)) =
          algebraMap F (FractionRing A[X]) r
        rw [IsScalarTower.algebraMap_apply F A[X] (FractionRing A[X])]
        rfl }
  let φK : FractionRing F[X] →ₐ[F] FractionRing A[X] :=
    { toRingHom := fracPolyMap F A
      commutes' := fun r => by
        change fracPolyMap F A (algebraMap F (FractionRing F[X]) r) =
          algebraMap F (FractionRing A[X]) r
        have h1 : algebraMap F (FractionRing F[X]) r =
            algebraMap F[X] (FractionRing F[X]) (C r) := rfl
        rw [h1, fracPolyMap_algebraMap, Polynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F A[X] (FractionRing A[X])]
        rfl }
  let ΦF : TensorProduct F A (FractionRing F[X]) →ₐ[F] FractionRing A[X] :=
    Algebra.TensorProduct.lift φA φK (fun _ _ => Commute.all _ _)
  let Φ : TensorProduct F A (FractionRing F[X]) →ₐ[FractionRing F[X]] FractionRing A[X] :=
    { toRingHom := ΦF.toRingHom
      commutes' := fun r => by
        change ΦF ((1 : A) ⊗ₜ[F] r) = fracPolyMap F A r
        dsimp only [ΦF]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl }
  have hΦ_tmul : ∀ (a : A) (r : FractionRing F[X]),
      Φ (a ⊗ₜ[F] r) = algebraMap A[X] (FractionRing A[X]) (C a) * fracPolyMap F A r :=
    fun a r => by
      change ΦF (a ⊗ₜ[F] r) = _
      dsimp only [ΦF]
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
  refine ⟨Φ, ?_, hΦ_tmul⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  let bA := Module.Basis.ofVectorSpace F A
  let bK := bA.baseChange (FractionRing F[X])
  let z' : TensorProduct F (FractionRing F[X]) A :=
    Algebra.TensorProduct.comm F A (FractionRing F[X]) z
  let c := bK.repr z'
  have hz_sum : z = ∑ i ∈ c.support, bA i ⊗ₜ[F] c i := by
    have hz' : z' = ∑ i ∈ c.support, c i ⊗ₜ[F] bA i := by
      conv_lhs => rw [← bK.linearCombination_repr z']
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [bK, c, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
    have hcomm := congrArg (Algebra.TensorProduct.comm F (FractionRing F[X]) A) hz'
    have hinv : Algebra.TensorProduct.comm F (FractionRing F[X]) A z' = z := by
      dsimp [z']
      exact AlgEquiv.symm_apply_apply (Algebra.TensorProduct.comm F A (FractionRing F[X])) z
    rw [hinv, map_sum] at hcomm
    exact hcomm
  have hc_ab : ∀ i, ∃ a d : F[X], d ≠ 0 ∧
      c i = algebraMap F[X] (FractionRing F[X]) a / algebraMap F[X] (FractionRing F[X]) d := by
    intro i
    rcases IsFractionRing.div_surjective (A := F[X]) (c i) with ⟨a, d, hd, had⟩
    exact ⟨a, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, had.symm⟩
  choose a d hd_ne hc_eq using hc_ab
  let D : F[X] := ∏ i ∈ c.support, d i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  have hD_ne' : algebraMap F[X] (FractionRing F[X]) D ≠ 0 := by
    intro h0
    exact hD_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (h0.trans (map_zero _).symm))
  let p : _ → F[X] := fun i =>
    if i ∈ c.support then a i * (∏ j ∈ c.support.erase i, d j) else 0
  have hp_eq : ∀ i ∈ c.support,
      algebraMap F[X] (FractionRing F[X]) (p i) =
        algebraMap F[X] (FractionRing F[X]) D * c i := by
    intro i hi
    dsimp [p, D]
    rw [if_pos hi, hc_eq i, ← Finset.mul_prod_erase c.support d hi]
    have hdi : algebraMap F[X] (FractionRing F[X]) (d i) ≠ 0 := by
      intro h0
      exact hd_ne i (IsFractionRing.injective F[X] (FractionRing F[X]) (h0.trans (map_zero _).symm))
    rw [map_mul, map_mul]
    field_simp [hdi]
  have hmul0 : Φ (((1 : A) ⊗ₜ[F] algebraMap F[X] (FractionRing F[X]) D) * z) = 0 := by
    rw [map_mul, hz, mul_zero]
  have hmul_sum : ((1 : A) ⊗ₜ[F] algebraMap F[X] (FractionRing F[X]) D) * z =
      ∑ i ∈ c.support, bA i ⊗ₜ[F] algebraMap F[X] (FractionRing F[X]) (p i) := by
    conv_lhs => rw [hz_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hp_eq i hi]
  rw [hmul_sum, map_sum] at hmul0
  have hpoly_sum : ∑ i ∈ c.support, C (bA i) * (p i).map (algebraMap F A) = 0 := by
    apply IsFractionRing.injective A[X] (FractionRing A[X])
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hmul0
    rw [map_mul, hΦ_tmul, fracPolyMap_algebraMap]
  have hc0 : ∀ i ∈ c.support, c i = 0 := by
    intro i hi
    have hpi0 : p i = 0 := by
      ext k
      rw [Polynomial.coeff_zero]
      have hck := congrArg (fun q : A[X] => q.coeff k) hpoly_sum
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hck
      have hlin : ∑ j ∈ c.support, ((p j).coeff k) • bA j = 0 := by
        refine (Finset.sum_congr rfl fun j _ => ?_).trans hck
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, Algebra.smul_def]
      have hrepr := congrArg (fun v : A => bA.repr v i) hlin
      rw [map_zero, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
        Pi.zero_apply] at hrepr
      rw [Finset.sum_eq_single i] at hrepr
      · simpa [bA.repr_self] using hrepr
      · intro j _ hji
        simp [bA.repr_self, hji]
      · intro h; exact (h hi).elim
    have hDc : algebraMap F[X] (FractionRing F[X]) D * c i = 0 := by
      rw [← hp_eq i hi, hpi0, map_zero]
    exact (mul_eq_zero.mp hDc).resolve_left hD_ne'
  rw [hz_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [hc0 i hi, TensorProduct.tmul_zero]

/-- Right-tower associativity `(A ⊗[F] L) ⊗[L] M ≃ₐ[F] A ⊗[F] M` for `F ⊆ L ⊆ M`. -/
lemma exists_tensorAssoc_right {F A L M : Type*} [CommRing F] [CommRing A] [Algebra F A]
    [CommRing L] [Algebra F L] [CommRing M] [Algebra F M] [Algebra L M] [IsScalarTower F L M] :
    letI : Algebra L (TensorProduct F A L) :=
      (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := L)).toRingHom.toAlgebra
    Nonempty (TensorProduct L (TensorProduct F A L) M ≃ₐ[F] TensorProduct F A M) := by
  let algL : Algebra L (TensorProduct F A L) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := L)).toRingHom.toAlgebra
  have htow1 : IsScalarTower F L (TensorProduct F A L) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap F A x) ⊗ₜ[F] (1 : L) = (1 : A) ⊗ₜ[F] (algebraMap F L x)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul])
  let algLM : Algebra L (TensorProduct F A M) :=
    ((Algebra.TensorProduct.includeRight (R := F) (A := A) (B := M)).toRingHom.comp
      (algebraMap L M)).toAlgebra
  have htow2 : IsScalarTower F L (TensorProduct F A M) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (algebraMap F A x) ⊗ₜ[F] (1 : M) =
        (1 : A) ⊗ₜ[F] (algebraMap L M (algebraMap F L x))
      rw [← IsScalarTower.algebraMap_apply F L M, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  let mapAM : TensorProduct F A L →ₐ[L] TensorProduct F A M :=
    { (Algebra.TensorProduct.map (AlgHom.id F A) (IsScalarTower.toAlgHom F L M)) with
      commutes' := fun _ => rfl }
  let incRM : M →ₐ[L] TensorProduct F A M :=
    { (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := M)) with
      commutes' := fun _ => rfl }
  let ψ1L : TensorProduct L (TensorProduct F A L) M →ₐ[L] TensorProduct F A M :=
    Algebra.TensorProduct.lift mapAM incRM (fun _ _ => mul_comm _ _)
  let ψ1 : TensorProduct L (TensorProduct F A L) M →ₐ[F] TensorProduct F A M :=
    ψ1L.restrictScalars F
  let ψ2 : TensorProduct F A M →ₐ[F] TensorProduct L (TensorProduct F A L) M :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := TensorProduct F A L)
        (B := M)).restrictScalars F |>.comp Algebra.TensorProduct.includeLeft)
      ((Algebra.TensorProduct.includeRight (R := L) (A := TensorProduct F A L)
        (B := M)).restrictScalars F)
      (fun _ _ => mul_comm _ _)
  refine ⟨AlgEquiv.ofAlgHom ψ1 ψ2 ?_ ?_⟩
  · apply Algebra.TensorProduct.ext
    · ext a
      change ψ1 (((a ⊗ₜ[F] (1 : L)) ⊗ₜ[L] (1 : M)) * 1) = a ⊗ₜ[F] (1 : M)
      rw [mul_one]
      change (a ⊗ₜ[F] (algebraMap L M 1)) * ((1 : A) ⊗ₜ[F] (1 : M)) = a ⊗ₜ[F] (1 : M)
      rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
    · ext m
      change ψ1 (1 * ((1 : TensorProduct F A L) ⊗ₜ[L] m)) = (1 : A) ⊗ₜ[F] m
      rw [one_mul]
      change ((1 : A) ⊗ₜ[F] (algebraMap L M 1)) * ((1 : A) ⊗ₜ[F] m) = (1 : A) ⊗ₜ[F] m
      rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a l =>
        have h1 : ψ1 ((a ⊗ₜ[F] l) ⊗ₜ[L] m) = a ⊗ₜ[F] (algebraMap L M l * m) := by
          change (a ⊗ₜ[F] (algebraMap L M l)) * ((1 : A) ⊗ₜ[F] m) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        change ψ2 (ψ1 ((a ⊗ₜ[F] l) ⊗ₜ[L] m)) = (a ⊗ₜ[F] l) ⊗ₜ[L] m
        rw [h1]
        have h2 : ψ2 (a ⊗ₜ[F] (algebraMap L M l * m)) =
            ((a ⊗ₜ[F] (1 : L)) ⊗ₜ[L] (1 : M)) *
              ((1 : TensorProduct F A L) ⊗ₜ[L] (algebraMap L M l * m)) := rfl
        rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        change ((1 : A) ⊗ₜ[F] l) * (a ⊗ₜ[F] (1 : L)) = a ⊗ₜ[F] l
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      | add y1 y2 hy1 hy2 =>
        change ψ2 (ψ1 ((y1 + y2) ⊗ₜ[L] m)) = (y1 + y2) ⊗ₜ[L] m
        rw [TensorProduct.add_tmul, map_add, map_add]
        exact congrArg₂ (· + ·) hy1 hy2
    | add x y hx hy =>
      change ψ2 (ψ1 (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy

/-- Left-tower associativity `K ⊗[E] (E ⊗[F] B) ≃ₐ[F] K ⊗[F] B` sending
`1 ⊗ₜ[E] eE` to `map (toAlgHom F E K) id eE`. -/
lemma exists_tensorAssoc_left {F E K B : Type*} [CommRing F] [CommRing E] [Algebra F E]
    [CommRing K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [CommRing B] [Algebra F B] :
    ∃ e : TensorProduct E K (TensorProduct F E B) ≃ₐ[F] TensorProduct F K B,
      ∀ x : TensorProduct F E B,
        e ((1 : K) ⊗ₜ[E] x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E K) (AlgHom.id F B) x := by
  let incLK : K →ₐ[E] TensorProduct F K B :=
    { (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := K) (B := B)) with
      commutes' := fun _ => rfl }
  let mapKB : TensorProduct F E B →ₐ[E] TensorProduct F K B :=
    { (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E K) (AlgHom.id F B)) with
      commutes' := fun _ => rfl }
  let φ1E : TensorProduct E K (TensorProduct F E B) →ₐ[E] TensorProduct F K B :=
    Algebra.TensorProduct.lift incLK mapKB (fun _ _ => Commute.all _ _)
  let φ1 : TensorProduct E K (TensorProduct F E B) →ₐ[F] TensorProduct F K B :=
    φ1E.restrictScalars F
  let φ2 : TensorProduct F K B →ₐ[F] TensorProduct E K (TensorProduct F E B) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := E) (S := E) (A := K)
        (B := TensorProduct F E B)).restrictScalars F)
      (((Algebra.TensorProduct.includeRight (R := E) (A := K)
        (B := TensorProduct F E B)).restrictScalars F).comp
        Algebra.TensorProduct.includeRight)
      (fun _ _ => Commute.all _ _)
  have h12 : φ1.comp φ2 = AlgHom.id F (TensorProduct F K B) := by
    apply Algebra.TensorProduct.ext
    · ext k
      change φ1 (φ2 (k ⊗ₜ[F] (1 : B))) = k ⊗ₜ[F] (1 : B)
      dsimp only [φ1, φ1E, φ2]
      rw [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change (Algebra.TensorProduct.lift incLK mapKB (fun _ _ => Commute.all _ _))
        (k ⊗ₜ[E] (1 : TensorProduct F E B)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · ext b
      change φ1 (φ2 ((1 : K) ⊗ₜ[F] b)) = (1 : K) ⊗ₜ[F] b
      dsimp only [φ1, φ1E, φ2]
      rw [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change (Algebra.TensorProduct.lift incLK mapKB (fun _ _ => Commute.all _ _))
        ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] b)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change (algebraMap E K 1) ⊗ₜ[F] b = (1 : K) ⊗ₜ[F] b
      rw [map_one]
  have h21 : φ2.comp φ1 = AlgHom.id F (TensorProduct E K (TensorProduct F E B)) := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul e b =>
        have h1 : φ1 (k ⊗ₜ[E] (e ⊗ₜ[F] b)) = (k * algebraMap E K e) ⊗ₜ[F] b := by
          dsimp only [φ1, φ1E]
          rw [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul]
          change (k ⊗ₜ[F] (1 : B)) * (algebraMap E K e ⊗ₜ[F] b) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        change φ2 (φ1 (k ⊗ₜ[E] (e ⊗ₜ[F] b))) = k ⊗ₜ[E] (e ⊗ₜ[F] b)
        rw [h1]
        have h2 : φ2 ((k * algebraMap E K e) ⊗ₜ[F] b) =
            ((k * algebraMap E K e) ⊗ₜ[E] (1 : TensorProduct F E B)) *
              ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] b)) := by
          dsimp only [φ2]
          rw [Algebra.TensorProduct.lift_tmul]
          rfl
        rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          mul_comm k (algebraMap E K e), ← Algebra.smul_def, TensorProduct.smul_tmul]
        congr 1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add y1 y2 hy1 hy2 =>
        change φ2 (φ1 (k ⊗ₜ[E] (y1 + y2))) = k ⊗ₜ[E] (y1 + y2)
        rw [TensorProduct.tmul_add, map_add, map_add]
        exact congrArg₂ (· + ·) hy1 hy2
    | add x y hx hy =>
      change φ2 (φ1 (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  refine ⟨AlgEquiv.ofAlgHom φ1 φ2 h12 h21, fun x => ?_⟩
  change φ1 ((1 : K) ⊗ₜ[E] x) = _
  dsimp only [φ1, φ1E]
  rw [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private lemma isDomain_of_injective_right_algHom {F A F₁ L A₁ : Type u} [Field F] [Field A]
    [Algebra F A] [Field F₁] [Algebra F F₁] [Field L] [Algebra F L] [Algebra F₁ L]
    [IsScalarTower F F₁ L] [Field A₁] [Algebra F₁ A₁]
    (hdom1 : IsDomain (TensorProduct F₁ A₁ L))
    (Ψ : letI : Algebra F₁ (TensorProduct F A F₁) :=
           (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := F₁)).toRingHom.toAlgebra
         TensorProduct F A F₁ →ₐ[F₁] A₁)
    (hΨ : Function.Injective Ψ) :
    IsDomain (TensorProduct F A L) := by
  let _ : Algebra F₁ (TensorProduct F A F₁) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := F₁)).toRingHom.toAlgebra
  let mapL : TensorProduct F₁ (TensorProduct F A F₁) L →ₐ[F₁] TensorProduct F₁ A₁ L :=
    Algebra.TensorProduct.map Ψ (AlgHom.id F₁ L)
  have hmapL_inj : Function.Injective mapL := by
    have hflat := Module.Flat.rTensor_preserves_injective_linearMap (R := F₁) (M := L)
      Ψ.toLinearMap hΨ
    have heq : (mapL : TensorProduct F₁ (TensorProduct F A F₁) L → TensorProduct F₁ A₁ L) =
        LinearMap.rTensor L Ψ.toLinearMap := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    rw [heq]
    exact hflat
  rcases exists_tensorAssoc_right (F := F) (A := A) (L := F₁) (M := L) with ⟨eAssoc⟩
  exact Function.Injective.isDomain (mapL.toRingHom.comp eAssoc.symm.toRingHom)
    (hmapL_inj.comp eAssoc.symm.injective)

/-- If `F` (char 0) is relatively algebraically closed in `A`, and `L / F` is generated by
`k` elements as a field extension, then `A ⊗[F] L` is an integral domain. -/
lemma isDomain_tensorProduct_of_fg :
    ∀ (k : ℕ) {F A L : Type u} [Field F] [CharZero F] [Field A] [Algebra F A]
      [Field L] [Algebra F L] (_hclosed : IsRelAlgClosed F A)
      (s : Fin k → L) (_hgen : IntermediateField.adjoin F (Set.range s) = ⊤),
      IsDomain (TensorProduct F A L)
  | 0, F, A, L, _, _, _, _, _, _, hclosed, s, hgen => by
    have hbot : (⊥ : IntermediateField F L) = ⊤ := by
      have hempty : Set.range s = ∅ := Set.range_eq_empty s
      rw [hempty, IntermediateField.adjoin_empty] at hgen
      exact hgen
    have hsurj : Function.Surjective (algebraMap F L) := by
      intro x
      have hx : x ∈ (⊥ : IntermediateField F L) := by rw [hbot]; trivial
      exact IntermediateField.mem_bot.mp hx
    let eL : F ≃ₐ[F] L :=
      AlgEquiv.ofBijective (Algebra.ofId F L) ⟨(algebraMap F L).injective, hsurj⟩
    let e : TensorProduct F A L ≃ₐ[F] A :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[F] A) eL.symm).trans
        (Algebra.TensorProduct.rid F F A)
    exact Function.Injective.isDomain e.toRingHom e.injective
  | k + 1, F, A, L, _, _, _, _, _, _, hclosed, s, hgen => by
    let F₁ : IntermediateField F L := IntermediateField.adjoin F ({s 0} : Set L)
    have : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap F F₁).injective
    have hgen1 : IntermediateField.adjoin F₁ (Set.range (fun i : Fin k => s i.succ)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let K : IntermediateField F L :=
        (IntermediateField.adjoin F₁ (Set.range (fun i : Fin k => s i.succ))).restrictScalars F
      have hs0 : s 0 ∈ K := by
        have h0 : s 0 ∈ F₁ := IntermediateField.mem_adjoin_simple_self F (s 0)
        exact IntermediateField.algebraMap_mem _ (⟨s 0, h0⟩ : F₁)
      have hsucc : ∀ i : Fin k, s i.succ ∈ K := fun i =>
        IntermediateField.subset_adjoin F₁ _ ⟨i, rfl⟩
      have hrange : Set.range s ⊆ (K : Set L) := by
        rintro _ ⟨i, rfl⟩
        exact Fin.cases hs0 hsucc i
      have hle : IntermediateField.adjoin F (Set.range s) ≤ K :=
        IntermediateField.adjoin_le_iff.mpr hrange
      exact hle (by rw [hgen]; trivial)
    by_cases halg : IsAlgebraic F (s 0)
    · have : FiniteDimensional F F₁ :=
        IntermediateField.adjoin.finiteDimensional halg.isIntegral
      let _ : Field (TensorProduct F A F₁) := (isField_tensorProduct_of_finite hclosed).toField
      let _ : Algebra F₁ (TensorProduct F A F₁) :=
        (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := F₁)).toRingHom.toAlgebra
      have hclosed1 : IsRelAlgClosed F₁ (TensorProduct F A F₁) :=
        isRelAlgClosed_tensorProduct_of_finite hclosed
      have hdom1 : IsDomain (TensorProduct F₁ (TensorProduct F A F₁) L) :=
        isDomain_tensorProduct_of_fg k hclosed1 (fun i => s i.succ) hgen1
      rcases exists_tensorAssoc_right (F := F) (A := A) (L := F₁) (M := L) with ⟨eAssoc⟩
      exact Function.Injective.isDomain eAssoc.symm.toRingHom eAssoc.symm.injective
    · have hgen0 : IntermediateField.adjoin F ({(⟨s 0,
          IntermediateField.mem_adjoin_simple_self F (s 0)⟩ : F₁)} : Set F₁) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        let K : IntermediateField F L :=
          (IntermediateField.adjoin F ({(⟨s 0,
            IntermediateField.mem_adjoin_simple_self F (s 0)⟩ : F₁)} : Set F₁)).map F₁.val
        have hs0K : s 0 ∈ K :=
          ⟨⟨s 0, IntermediateField.mem_adjoin_simple_self F (s 0)⟩,
            IntermediateField.mem_adjoin_simple_self F _, rfl⟩
        have hle : F₁ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hs0K
        rcases hle hx with ⟨y, hy, hyx⟩
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← hy_eq]
      have htrans0 : ¬ IsAlgebraic F (⟨s 0,
          IntermediateField.mem_adjoin_simple_self F (s 0)⟩ : F₁) := by
        rintro ⟨p, hp0, hp⟩
        apply halg
        refine ⟨p, hp0, ?_⟩
        have := congrArg F₁.val hp
        rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
        exact this
      rcases exists_transcendentalEquiv (F := F) (L := F₁) _ htrans0 hgen0 with ⟨e₁⟩
      let algK2 : Algebra (FractionRing F[X]) (FractionRing A[X]) := (fracPolyMap F A).toAlgebra
      let algF₁A₁ : Algebra F₁ (FractionRing A[X]) :=
        ((fracPolyMap F A).comp e₁.toRingHom).toAlgebra
      have hclosedK : IsRelAlgClosed (FractionRing F[X]) (FractionRing A[X]) :=
        isRelAlgClosed_fractionRing_poly hclosed
      have hclosed1 : IsRelAlgClosed F₁ (FractionRing A[X]) := by
        intro z hz
        rcases hz with ⟨Q, hQ0, hQz⟩
        have hzK : IsAlgebraic (FractionRing F[X]) z := by
          refine ⟨Q.map e₁.toRingHom, ?_, ?_⟩
          · intro h0
            exact hQ0 (Polynomial.map_injective e₁.toRingHom e₁.injective
              (h0.trans (Polynomial.map_zero e₁.toRingHom).symm))
          · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
            exact hQz
        rcases hclosedK z hzK with ⟨w, hw⟩
        refine ⟨e₁.symm w, ?_⟩
        change fracPolyMap F A (e₁ (e₁.symm w)) = z
        rw [AlgEquiv.apply_symm_apply]
        exact hw
      have hdom1 : IsDomain (TensorProduct F₁ (FractionRing A[X]) L) :=
        isDomain_tensorProduct_of_fg k hclosed1 (fun i => s i.succ) hgen1
      let _ : Algebra F₁ (TensorProduct F A F₁) :=
        (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := F₁)).toRingHom.toAlgebra
      let _ : Algebra (FractionRing F[X]) (TensorProduct F A (FractionRing F[X])) :=
        (Algebra.TensorProduct.includeRight (R := F) (A := A)
          (B := FractionRing F[X])).toRingHom.toAlgebra
      rcases exists_tensorProduct_poly_inj (F := F) (A := A) with ⟨Φ, hΦ_inj, hΦ_tmul⟩
      let cEquiv : TensorProduct F A F₁ ≃ₐ[F] TensorProduct F A (FractionRing F[X]) :=
        Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[F] A) e₁
      let Ψ : TensorProduct F A F₁ →ₐ[F₁] FractionRing A[X] :=
        { toRingHom := Φ.toRingHom.comp cEquiv.toRingHom
          commutes' := fun x => by
            change Φ (cEquiv ((1 : A) ⊗ₜ[F] x)) = fracPolyMap F A (e₁ x)
            have hc : cEquiv ((1 : A) ⊗ₜ[F] x) = (1 : A) ⊗ₜ[F] e₁ x := rfl
            rw [hc, hΦ_tmul, map_one, map_one, one_mul] }
      have hΨ_inj : Function.Injective Ψ := hΦ_inj.comp cEquiv.injective
      exact isDomain_of_injective_right_algHom hdom1 Ψ hΨ_inj

/-- If `F` (char 0) is relatively algebraically closed in `A`, then `A ⊗[F] L` is an integral
domain for EVERY field extension `L / F`. -/
lemma isDomain_tensorProduct_of_isRelAlgClosed {F A L : Type u} [Field F] [CharZero F]
    [Field A] [Algebra F A] [Field L] [Algebra F L] (hclosed : IsRelAlgClosed F A) :
    IsDomain (TensorProduct F A L) := by
  classical
  have hexists_fg : ∀ x : TensorProduct F A L, ∃ S : Finset L,
      x ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id F A)
        (IntermediateField.adjoin F (S : Set L)).val) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, 0, map_zero _⟩
    | tmul a l =>
      refine ⟨{l}, a ⊗ₜ[F] ⟨l, IntermediateField.subset_adjoin F _ (by simp)⟩, rfl⟩
    | add x y hx hy =>
      rcases hx with ⟨Sx, x0, rfl⟩
      rcases hy with ⟨Sy, y0, rfl⟩
      let S := Sx ∪ Sy
      let Lx := IntermediateField.adjoin F (Sx : Set L)
      let Ly := IntermediateField.adjoin F (Sy : Set L)
      let LS := IntermediateField.adjoin F (S : Set L)
      have hle_x : Lx ≤ LS :=
        IntermediateField.adjoin_le_iff.mpr (fun z hz =>
          IntermediateField.subset_adjoin F (S : Set L)
            (Finset.mem_coe.mpr (Finset.mem_union_left Sy (Finset.mem_coe.mp hz))))
      have hle_y : Ly ≤ LS :=
        IntermediateField.adjoin_le_iff.mpr (fun z hz =>
          IntermediateField.subset_adjoin F (S : Set L)
            (Finset.mem_coe.mpr (Finset.mem_union_right Sx (Finset.mem_coe.mp hz))))
      let ix : Lx →ₐ[F] LS := IntermediateField.inclusion hle_x
      let iy : Ly →ₐ[F] LS := IntermediateField.inclusion hle_y
      refine ⟨S, Algebra.TensorProduct.map (AlgHom.id F A) ix x0 +
        Algebra.TensorProduct.map (AlgHom.id F A) iy y0, ?_⟩
      rw [map_add]
      have hcx : (Algebra.TensorProduct.map (AlgHom.id F A) LS.val)
          (Algebra.TensorProduct.map (AlgHom.id F A) ix x0) =
          Algebra.TensorProduct.map (AlgHom.id F A) Lx.val x0 := by
        induction x0 using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      have hcy : (Algebra.TensorProduct.map (AlgHom.id F A) LS.val)
          (Algebra.TensorProduct.map (AlgHom.id F A) iy y0) =
          Algebra.TensorProduct.map (AlgHom.id F A) Ly.val y0 := by
        induction y0 using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      rw [hcx, hcy]
  have hnontriv : Nontrivial (TensorProduct F A L) := by
    have hdom0 : IsDomain (TensorProduct F A (⊥ : IntermediateField F L)) := by
      have hgen : IntermediateField.adjoin F
          (Set.range (Fin.elim0 : Fin 0 → (⊥ : IntermediateField F L))) = ⊤ := by
        rw [Set.range_eq_empty, IntermediateField.adjoin_empty, eq_top_iff]
        rintro ⟨x, hx⟩ _
        rcases IntermediateField.mem_bot.mp hx with ⟨r, rfl⟩
        exact IntermediateField.mem_bot.mpr ⟨r, Subtype.ext rfl⟩
      exact isDomain_tensorProduct_of_fg 0 hclosed Fin.elim0 hgen
    let ι : TensorProduct F A (⊥ : IntermediateField F L) →ₐ[F] TensorProduct F A L :=
      Algebra.TensorProduct.map (AlgHom.id F A) (⊥ : IntermediateField F L).val
    have hι_inj : Function.Injective ι := by
      have hflat := Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := A)
        (⊥ : IntermediateField F L).val.toLinearMap (⊥ : IntermediateField F L).val.injective
      have heq : (ι : TensorProduct F A (⊥ : IntermediateField F L) → TensorProduct F A L) =
          LinearMap.lTensor A (⊥ : IntermediateField F L).val.toLinearMap := by
        funext z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      rw [heq]
      exact hflat
    exact ⟨⟨ι 0, ι 1, fun h => zero_ne_one (hι_inj h)⟩⟩
  have hnozd : NoZeroDivisors (TensorProduct F A L) := by
    refine ⟨fun {x y} hxy => ?_⟩
    rcases hexists_fg x with ⟨Sx, x0, hx0⟩
    rcases hexists_fg y with ⟨Sy, y0, hy0⟩
    let S := Sx ∪ Sy
    let L0 := IntermediateField.adjoin F (S : Set L)
    have hle_x : IntermediateField.adjoin F (Sx : Set L) ≤ L0 :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz =>
        IntermediateField.subset_adjoin F (S : Set L)
          (Finset.mem_coe.mpr (Finset.mem_union_left Sy (Finset.mem_coe.mp hz))))
    have hle_y : IntermediateField.adjoin F (Sy : Set L) ≤ L0 :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz =>
        IntermediateField.subset_adjoin F (S : Set L)
          (Finset.mem_coe.mpr (Finset.mem_union_right Sx (Finset.mem_coe.mp hz))))
    let x1 : TensorProduct F A L0 :=
      Algebra.TensorProduct.map (AlgHom.id F A) (IntermediateField.inclusion hle_x) x0
    let y1 : TensorProduct F A L0 :=
      Algebra.TensorProduct.map (AlgHom.id F A) (IntermediateField.inclusion hle_y) y0
    let ι : TensorProduct F A L0 →ₐ[F] TensorProduct F A L :=
      Algebra.TensorProduct.map (AlgHom.id F A) L0.val
    have hx1_gen : ∀ z, ι (Algebra.TensorProduct.map (AlgHom.id F A)
        (IntermediateField.inclusion hle_x) z) =
        Algebra.TensorProduct.map (AlgHom.id F A)
          (IntermediateField.adjoin F (Sx : Set L)).val z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [ι]
      | tmul a b => rfl
      | add u v hu hv => simp [ι, map_add, hu, hv]
    have hy1_gen : ∀ z, ι (Algebra.TensorProduct.map (AlgHom.id F A)
        (IntermediateField.inclusion hle_y) z) =
        Algebra.TensorProduct.map (AlgHom.id F A)
          (IntermediateField.adjoin F (Sy : Set L)).val z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [ι]
      | tmul a b => rfl
      | add u v hu hv => simp [ι, map_add, hu, hv]
    have hx1 : ι x1 = x := (hx1_gen x0).trans hx0
    have hy1 : ι y1 = y := (hy1_gen y0).trans hy0
    have hι_inj : Function.Injective ι := by
      have hflat := Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := A)
        L0.val.toLinearMap L0.val.injective
      have heq : (ι : TensorProduct F A L0 → TensorProduct F A L) =
          LinearMap.lTensor A L0.val.toLinearMap := by
        funext z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      rw [heq]
      exact hflat
    let s : Fin S.card → L0 := fun i =>
      ⟨(S.equivFin.symm i).1, IntermediateField.subset_adjoin F _ (S.equivFin.symm i).2⟩
    have hgen0 : IntermediateField.adjoin F (Set.range s) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ _
      let K : IntermediateField F L := (IntermediateField.adjoin F (Set.range s)).map L0.val
      have hSK : (S : Set L) ⊆ (K : Set L) := by
        intro w hw
        let i := S.equivFin ⟨w, hw⟩
        refine ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩, ?_⟩
        change (S.equivFin.symm (S.equivFin ⟨w, hw⟩)).1 = w
        rw [Equiv.symm_apply_apply]
      have hle : L0 ≤ K := IntermediateField.adjoin_le_iff.mpr hSK
      rcases hle hz with ⟨w, hw, hwz⟩
      have : w = ⟨z, hz⟩ := Subtype.ext hwz
      rwa [← this]
    have hdom0 : IsDomain (TensorProduct F A L0) :=
      isDomain_tensorProduct_of_fg S.card hclosed s hgen0
    have hmul0 : x1 * y1 = 0 := hι_inj (by rw [map_mul, map_zero, hx1, hy1, hxy])
    rcases hdom0.to_noZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hmul0 with h0 | h0
    · left; rw [← hx1, h0, map_zero]
    · right; rw [← hy1, h0, map_zero]
  exact {}

private lemma idem_eq_of_isNilpotent_sub_m2 {R : Type*} [CommRing R] {e₁ e₂ : R}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hn : IsNilpotent (e₁ - e₂)) :
    e₁ = e₂ := by
  have he1 : e₁ * e₁ = e₁ := h₁
  have he2 : e₂ * e₂ = e₂ := h₂
  have hcube : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
    calc (e₁ - e₂) ^ 3 = e₁ * (e₁ * e₁) - 3 * ((e₁ * e₁) * e₂) + 3 * (e₁ * (e₂ * e₂)) -
          e₂ * (e₂ * e₂) := by ring
      _ = e₁ * e₁ - 3 * (e₁ * e₂) + 3 * (e₁ * e₂) - e₂ * e₂ := by simp only [he1, he2]
      _ = e₁ - e₂ := by simp only [he1, he2]; ring
  have hpow : ∀ k : ℕ, (e₁ - e₂) ^ (2 * k + 1) = e₁ - e₂ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (e₁ - e₂) ^ (2 * (k + 1) + 1) = (e₁ - e₂) ^ (2 * k + 1) * (e₁ - e₂) ^ 2 := by ring
        _ = (e₁ - e₂) * (e₁ - e₂) ^ 2 := by rw [ih]
        _ = (e₁ - e₂) ^ 3 := by ring
        _ = e₁ - e₂ := hcube
  rcases hn with ⟨m, hm⟩
  have h0 : (e₁ - e₂) ^ (2 * m + 1) = 0 := by
    have : (e₁ - e₂) ^ (2 * m + 1) = (e₁ - e₂) ^ m * (e₁ - e₂) ^ (m + 1) := by ring
    rw [this, hm, zero_mul]
  exact sub_eq_zero.mp ((hpow m).symm.trans h0)

private lemma exists_idem_of_isNilpotent_sq_sub_m2 {R : Type*} [CommRing R] {x : R}
    (hn : IsNilpotent (x * x - x)) :
    ∃ e : R, IsIdempotentElem e ∧ IsNilpotent (e - x) := by
  have hstep : ∀ (k : ℕ) (y : R), (y * y - y) ^ (2 ^ k) = 0 →
      ∃ e : R, IsIdempotentElem e ∧ IsNilpotent (e - y) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [pow_zero, pow_one] at hy
      exact ⟨y, sub_eq_zero.mp hy, by rw [sub_self]; exact IsNilpotent.zero⟩
    | succ k ih =>
      intro y hy
      let y' : R := 3 * y ^ 2 - 2 * y ^ 3
      have hy'_eq : y' * y' - y' = (y * y - y) ^ 2 * (4 * y ^ 2 - 4 * y - 3) := by dsimp [y']; ring
      have hy'_pow : (y' * y' - y') ^ (2 ^ k) = 0 := by
        rw [hy'_eq, mul_pow, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring, hy, zero_mul]
      rcases ih y' hy'_pow with ⟨e, he, hnil⟩
      refine ⟨e, he, ?_⟩
      have hdiff : y' - y = -(y * y - y) * (2 * y - 1) := by dsimp [y']; ring
      have hnil' : IsNilpotent (y' - y) := by
        rw [hdiff]
        exact (Commute.all _ _).isNilpotent_mul_right (IsNilpotent.neg ⟨2 ^ (k + 1), hy⟩)
      have : e - y = (e - y') + (y' - y) := by ring
      rw [this]
      exact (Commute.all _ _).isNilpotent_add hnil hnil'
  rcases hn with ⟨m, hm⟩
  have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hm' : (x * x - x) ^ (2 ^ m) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hm, zero_mul]
  exact hstep m x hm'

/-- If `F` (char 0) is relatively algebraically closed in `A`, then for EVERY commutative
`F`-algebra `R`, every idempotent of `A ⊗[F] R` lies in `1 ⊗[F] R`. -/
lemma idem_mem_includeRight_of_isRelAlgClosed {F A R : Type u} [Field F] [CharZero F]
    [Field A] [Algebra F A] [CommRing R] [Algebra F R]
    (hclosed : IsRelAlgClosed F A) {e : TensorProduct F A R} (he : IsIdempotentElem e) :
    ∃ r : R, IsIdempotentElem r ∧ e = (1 : A) ⊗ₜ[F] r := by
  classical
  let S : Submodule F A := Submodule.span F {(1 : A)}
  rcases Submodule.exists_isCompl S with ⟨W, hW⟩
  let eSW : (S × W) ≃ₗ[F] A := Submodule.prodEquivOfIsCompl S W hW
  let eS : F ≃ₗ[F] S :=
    (LinearEquiv.ofInjective (Algebra.linearMap F A) (algebraMap F A).injective).trans
      (LinearEquiv.ofEq _ S (by
        ext x
        simp only [LinearMap.mem_range, S, Submodule.mem_span_singleton,
          Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]))
  let bS : Module.Basis Unit F S := (Module.Basis.singleton Unit F).map eS
  let bW := Module.Basis.ofVectorSpace F W
  let bA : Module.Basis (Unit ⊕ Module.Basis.ofVectorSpaceIndex F W) F A :=
    (bS.prod bW).map eSW
  have hbA_one : bA (Sum.inl ()) = 1 := by
    simp only [bA, bS, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Module.Basis.singleton_apply]
    change (eS 1).1 + 0 = 1
    rw [add_zero]
    change algebraMap F A 1 = 1
    exact map_one (algebraMap F A)
  let bR := bA.baseChange R
  let e' : TensorProduct F R A := Algebra.TensorProduct.comm F A R e
  let c := bR.repr e'
  have he_sum : e = ∑ i ∈ c.support, bA i ⊗ₜ[F] c i := by
    have he' : e' = ∑ i ∈ c.support, c i ⊗ₜ[F] bA i := by
      conv_lhs => rw [← bR.linearCombination_repr e']
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [bR, c, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
    have hcomm := congrArg (Algebra.TensorProduct.comm F R A) he'
    have hinv : Algebra.TensorProduct.comm F R A e' = e :=
      AlgEquiv.symm_apply_apply (Algebra.TensorProduct.comm F A R) e
    rw [hinv, map_sum] at hcomm
    exact hcomm
  have hprime : ∀ (Q : PrimeSpectrum R),
      (∀ j, c (Sum.inr j) ∈ Q.asIdeal) ∧
      (c (Sum.inl ()) * c (Sum.inl ()) - c (Sum.inl ()) ∈ Q.asIdeal) := by
    intro Q
    let L := FractionRing (R ⧸ Q.asIdeal)
    let ψ : R →ₐ[F] L := IsScalarTower.toAlgHom F R L
    have hker : ∀ r : R, ψ r = 0 ↔ r ∈ Q.asIdeal := by
      intro r
      change algebraMap (R ⧸ Q.asIdeal) L (Ideal.Quotient.mk Q.asIdeal r) = 0 ↔ r ∈ Q.asIdeal
      have hinj := IsFractionRing.injective (R ⧸ Q.asIdeal) L
      rw [← map_zero (algebraMap (R ⧸ Q.asIdeal) L), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    have hdom : IsDomain (TensorProduct F A L) := isDomain_tensorProduct_of_isRelAlgClosed hclosed
    let eL : TensorProduct F A L := Algebra.TensorProduct.map (AlgHom.id F A) ψ e
    have heL : IsIdempotentElem eL := he.map (Algebra.TensorProduct.map (AlgHom.id F A) ψ)
    have heL_or : eL = 0 ∨ eL = 1 := by
      have hmul : eL * (eL - 1) = 0 := by
        have : eL * eL = eL := heL
        linear_combination this
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let bL := bA.baseChange L
    let eL' : TensorProduct F L A := Algebra.TensorProduct.comm F A L eL
    have hrepr : ∀ i, bL.repr eL' i = ψ (c i) := by
      intro i
      have heL_sum : eL' = ∑ k ∈ c.support, ψ (c k) • bL k := by
        have h1 : eL = ∑ k ∈ c.support, bA k ⊗ₜ[F] ψ (c k) := by
          dsimp [eL]; rw [he_sum, map_sum]; rfl
        have h2 : eL' = ∑ k ∈ c.support, ψ (c k) ⊗ₜ[F] bA k := by
          dsimp [eL']; rw [h1, map_sum]; rfl
        rw [h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [bL, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
      rw [heL_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hi : i ∈ c.support
      · rw [Finset.sum_eq_single i]
        · simp [bL.repr_self]
        · intro k _ hki; simp [bL.repr_self, hki]
        · intro h; exact (h hi).elim
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
        · intro k hk
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [bL.repr_self, hki]
    rcases heL_or with h0 | h1
    · have heL'0 : eL' = 0 := by dsimp [eL']; rw [h0, map_zero]
      constructor
      · intro j; rw [← hker, ← hrepr, heL'0, map_zero]; rfl
      · rw [← hker, map_sub, map_mul, ← hrepr, heL'0, map_zero]; simp
    · have heL'1 : eL' = bL (Sum.inl ()) := by
        dsimp [eL']; rw [h1, map_one]
        simp [bL, Module.Basis.baseChange_apply, hbA_one]
        rfl
      constructor
      · intro j
        rw [← hker, ← hrepr, heL'1, bL.repr_self, Finsupp.single_apply]
        simp
      · rw [← hker, map_sub, map_mul, ← hrepr, heL'1, bL.repr_self, Finsupp.single_eq_same]
        simp
  have hnil_of_prime : ∀ r : R, (∀ Q : PrimeSpectrum R, r ∈ Q.asIdeal) → IsNilpotent r := by
    intro r hr
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    ext Q
    change r ∉ Q.asIdeal ↔ False
    simp [hr Q]
  have hnil_inr : ∀ j, IsNilpotent (c (Sum.inr j)) := fun j =>
    hnil_of_prime _ fun Q => (hprime Q).1 j
  have hnil_sq : IsNilpotent (c (Sum.inl ()) * c (Sum.inl ()) - c (Sum.inl ())) :=
    hnil_of_prime _ fun Q => (hprime Q).2
  rcases exists_idem_of_isNilpotent_sq_sub_m2 hnil_sq with ⟨r, hr_idem, hr_nil⟩
  refine ⟨r, hr_idem, ?_⟩
  have he_nil : IsNilpotent (e - (1 : A) ⊗ₜ[F] r) := by
    have hdiff : e - (1 : A) ⊗ₜ[F] r =
        (1 : A) ⊗ₜ[F] (c (Sum.inl ()) - r) +
        ∑ i ∈ c.support.erase (Sum.inl ()), bA i ⊗ₜ[F] c i := by
      rw [he_sum]
      by_cases hmem : Sum.inl () ∈ c.support
      · rw [← Finset.add_sum_erase c.support (fun i => bA i ⊗ₜ[F] c i) hmem, hbA_one,
          TensorProduct.tmul_sub]
        ring
      · rw [Finset.erase_eq_of_notMem hmem, Finsupp.notMem_support_iff.mp hmem, zero_sub,
          TensorProduct.tmul_neg]
        ring
    rw [hdiff]
    have h1 : IsNilpotent ((1 : A) ⊗ₜ[F] (c (Sum.inl ()) - r)) := by
      have : c (Sum.inl ()) - r = -(r - c (Sum.inl ())) := by ring
      rw [this]
      exact (IsNilpotent.neg hr_nil).map
        (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := R))
    have h2 : IsNilpotent (∑ i ∈ c.support.erase (Sum.inl ()), bA i ⊗ₜ[F] c i) := by
      refine Finset.sum_induction _ (fun z => IsNilpotent z)
        (fun _ _ ha hb => (Commute.all _ _).isNilpotent_add ha hb) IsNilpotent.zero ?_
      intro i hi
      rcases i with ⟨⟩ | j
      · exact ((Finset.mem_erase.mp hi).1 rfl).elim
      · have hprod : bA (Sum.inr j) ⊗ₜ[F] c (Sum.inr j) =
            (bA (Sum.inr j) ⊗ₜ[F] (1 : R)) * ((1 : A) ⊗ₜ[F] c (Sum.inr j)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hprod]
        exact (Commute.all _ _).isNilpotent_mul_left
          ((hnil_inr j).map (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := R)))
    exact (Commute.all _ _).isNilpotent_add h1 h2
  have hr_tmul_idem : IsIdempotentElem ((1 : A) ⊗ₜ[F] r) :=
    hr_idem.map (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := R))
  exact idem_eq_of_isNilpotent_sub_m2 he hr_tmul_idem he_nil

/-- Opaque wrapper around `IntermediateField ℚ K` whose sole `Algebra ℚ` instance is
`DivisionRing.toRatAlgebra`, eliminating `IntermediateField.algebra'` diamonds. -/
structure SubfieldWrap (K : Type) [Field K] [Algebra ℚ K] (F : IntermediateField ℚ K) : Type where
  toVal : ↥F

private def subfieldWrapEquiv {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : SubfieldWrap K F ≃ ↥F :=
  ⟨SubfieldWrap.toVal, SubfieldWrap.mk, fun _ => rfl, fun _ => rfl⟩

noncomputable instance subfieldWrapField {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : Field (SubfieldWrap K F) :=
  (subfieldWrapEquiv F).field

noncomputable def SubfieldWrap.toRingEquiv {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : SubfieldWrap K F ≃+* ↥F :=
  (subfieldWrapEquiv F).ringEquiv

instance subfieldWrapCharZero {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : CharZero (SubfieldWrap K F) :=
  ⟨fun m n h => by
    have h1 := congrArg (SubfieldWrap.toRingEquiv F) h
    rw [map_natCast, map_natCast] at h1
    exact Nat.cast_injective h1⟩

noncomputable instance subfieldWrapAlgebra {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : Algebra ℚ (SubfieldWrap K F) :=
  DivisionRing.toRatAlgebra

noncomputable def SubfieldWrap.val {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : SubfieldWrap K F →ₐ[ℚ] K :=
  let rh : SubfieldWrap K F →+* K :=
    (F.toSubfield.subtype).comp (SubfieldWrap.toRingEquiv F).toRingHom
  { toRingHom := rh
    commutes' := fun q => by
      change rh (algebraMap ℚ (SubfieldWrap K F) q) = algebraMap ℚ K q
      have h1 : algebraMap ℚ (SubfieldWrap K F) q = (q : SubfieldWrap K F) :=
        map_ratCast (algebraMap ℚ (SubfieldWrap K F)) q
      have h2 : algebraMap ℚ K q = (q : K) := map_ratCast (algebraMap ℚ K) q
      rw [h1, h2]
      exact map_ratCast rh q }

lemma SubfieldWrap.val_apply {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) (x : SubfieldWrap K F) :
    SubfieldWrap.val F x = x.toVal.1 := rfl

lemma SubfieldWrap.val_injective {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : Function.Injective (SubfieldWrap.val F) := by
  intro x y hxy
  cases x; cases y
  exact congrArg SubfieldWrap.mk (Subtype.ext hxy)

noncomputable def SubfieldWrap.inclusion {K : Type} [Field K] [Algebra ℚ K]
    {F₁ F₂ : IntermediateField ℚ K} (h : F₁ ≤ F₂) :
    SubfieldWrap K F₁ →ₐ[ℚ] SubfieldWrap K F₂ :=
  let rh : SubfieldWrap K F₁ →+* SubfieldWrap K F₂ :=
    ((SubfieldWrap.toRingEquiv F₂).symm.toRingHom.comp
      (Subfield.inclusion (show F₁.toSubfield ≤ F₂.toSubfield from h))).comp
      (SubfieldWrap.toRingEquiv F₁).toRingHom
  { toRingHom := rh
    commutes' := fun q => by
      change rh (algebraMap ℚ (SubfieldWrap K F₁) q) = algebraMap ℚ (SubfieldWrap K F₂) q
      have h1 : algebraMap ℚ (SubfieldWrap K F₁) q = (q : SubfieldWrap K F₁) :=
        map_ratCast (algebraMap ℚ (SubfieldWrap K F₁)) q
      have h2 : algebraMap ℚ (SubfieldWrap K F₂) q = (q : SubfieldWrap K F₂) :=
        map_ratCast (algebraMap ℚ (SubfieldWrap K F₂)) q
      rw [h1, h2]
      exact map_ratCast rh q }

lemma SubfieldWrap.inclusion_val {K : Type} [Field K] [Algebra ℚ K]
    {F₁ F₂ : IntermediateField ℚ K} (h : F₁ ≤ F₂) (x : SubfieldWrap K F₁) :
    SubfieldWrap.val F₂ (SubfieldWrap.inclusion h x) = SubfieldWrap.val F₁ x := rfl

lemma SubfieldWrap.finiteDimensional {K : Type} [Field K] [Algebra ℚ K]
    {F : IntermediateField ℚ K} (hF : FiniteDimensional ℚ F) :
    FiniteDimensional ℚ (SubfieldWrap K F) := by
  have hsm : ∀ (q : ℚ) (y : ↥F),
      (@SMul.smul ℚ ↥F F.module'.toSMul q y) = (q : ↥F) * y := by
    intro q y
    apply Subtype.ext
    have hL : (F.toSubfield.subtype (@SMul.smul ℚ ↥F F.module'.toSMul q y)) =
        algebraMap ℚ K q * y.1 := by
      change q • y.1 = algebraMap ℚ K q * y.1
      exact Algebra.smul_def q y.1
    have hR : F.toSubfield.subtype ((q : ↥F) * y) = (q : K) * y.1 := by
      rw [map_mul, map_ratCast]
      rfl
    have hqK : algebraMap ℚ K q = (q : K) := map_ratCast (algebraMap ℚ K) q
    change F.toSubfield.subtype (@SMul.smul ℚ ↥F F.module'.toSMul q y) =
      F.toSubfield.subtype ((q : ↥F) * y)
    rw [hL, hR, hqK]
  let e : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
      (SubfieldWrap K F) ↥F _ _ _ F.module' :=
    { toFun := SubfieldWrap.toRingEquiv F
      invFun := (SubfieldWrap.toRingEquiv F).symm
      left_inv := (SubfieldWrap.toRingEquiv F).left_inv
      right_inv := (SubfieldWrap.toRingEquiv F).right_inv
      map_add' := map_add (SubfieldWrap.toRingEquiv F)
      map_smul' := fun q x => by
        simp only [RingHom.id_apply]
        have h1 : algebraMap ℚ (SubfieldWrap K F) q = (q : SubfieldWrap K F) :=
          map_ratCast (algebraMap ℚ (SubfieldWrap K F)) q
        rw [Algebra.smul_def, h1, map_mul, map_ratCast, ← hsm]
        rfl }
  exact @Module.Finite.equiv ℚ ↥F (SubfieldWrap K F) _ _ F.module' _ _ hF e.symm

/-- Every idempotent in `K ⊗[ℚ] B` (for any characteristic-0 field `K` and `ℚ`-algebra `B`)
comes from `SubfieldWrap K F ⊗[ℚ] B` for a finite-dimensional `F : IntermediateField ℚ K`. -/
lemma exists_finite_subalg_of_idem {K B : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] {e : TensorProduct ℚ K B} (he : IsIdempotentElem e) :
    ∃ (F : IntermediateField ℚ K), FiniteDimensional ℚ (SubfieldWrap K F) ∧
      ∃ e₀ : TensorProduct ℚ (SubfieldWrap K F) B, IsIdempotentElem e₀ ∧
        Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) e₀ = e := by
  classical
  let E : IntermediateField ℚ K :=
    { carrier := {x : K | IsAlgebraic ℚ x}
      mul_mem' := fun ha hb => IsAlgebraic.mul ha hb
      one_mem' := isAlgebraic_one
      add_mem' := fun ha hb => IsAlgebraic.add ha hb
      zero_mem' := isAlgebraic_zero
      algebraMap_mem' := fun r => isAlgebraic_algebraMap r
      inv_mem' := fun _ hx => hx.inv }
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have hE_int : Algebra.IsIntegral ℚ E :=
    ⟨fun x => by
      have hx : IsAlgebraic ℚ x.1 := x.2
      rcases hx.isIntegral with ⟨p, hpm, hp0⟩
      refine ⟨p, hpm, ?_⟩
      apply E.toSubfield.subtype_injective
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : E.toSubfield.subtype.comp (algebraMap ℚ ↥E) = algebraMap ℚ K := by
        ext q
        change E.toSubfield.subtype (algebraMap ℚ ↥E q) = algebraMap ℚ K q
        have h1 : algebraMap ℚ ↥E q = (q : ↥E) := map_ratCast (algebraMap ℚ ↥E) q
        have h2 : algebraMap ℚ K q = (q : K) := map_ratCast (algebraMap ℚ K) q
        rw [h1, h2, map_ratCast]
      rw [hcomp]
      exact hp0⟩
  have hE_closed : IsRelAlgClosed E K := by
    intro x hx
    have hxQ : IsAlgebraic ℚ x := (isIntegral_trans x hx.isIntegral).isAlgebraic
    exact ⟨⟨x, hxQ⟩, rfl⟩
  let _ : Algebra (SubfieldWrap K E) K := (SubfieldWrap.val E).toRingHom.toAlgebra
  have htowEK : IsScalarTower ℚ (SubfieldWrap K E) K :=
    IsScalarTower.of_algebraMap_eq' (SubfieldWrap.val E).comp_algebraMap.symm
  have hEW_closed : IsRelAlgClosed (SubfieldWrap K E) K := by
    intro x hx
    rcases hx with ⟨Q, hQ0, hQx⟩
    have hxE : IsAlgebraic E x := by
      refine ⟨Q.map (SubfieldWrap.toRingEquiv E).toRingHom, ?_, ?_⟩
      · intro h0
        exact hQ0 (Polynomial.map_injective _ (SubfieldWrap.toRingEquiv E).injective
          (h0.trans (Polynomial.map_zero _).symm))
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hQx
    rcases hE_closed x hxE with ⟨y, hy⟩
    refine ⟨⟨y⟩, ?_⟩
    exact hy
  rcases exists_tensorAssoc_left (F := ℚ) (E := SubfieldWrap K E) (K := K) (B := B) with
    ⟨eAssoc, heAssoc⟩
  have he_assoc : IsIdempotentElem (eAssoc.symm e) := he.map eAssoc.symm
  rcases idem_mem_includeRight_of_isRelAlgClosed hEW_closed he_assoc with ⟨eE, heE_idem, heE_eq⟩
  have heE_map : Algebra.TensorProduct.map (SubfieldWrap.val E) (AlgHom.id ℚ B) eE = e := by
    have h1 := congrArg eAssoc heE_eq
    rw [AlgEquiv.apply_symm_apply, heAssoc] at h1
    exact h1.symm
  have hlift_fin : ∀ z : TensorProduct ℚ (SubfieldWrap K E) B, ∃ S : Finset E,
      ∃ z0 : TensorProduct ℚ
          (SubfieldWrap K (IntermediateField.adjoin ℚ (S.image E.val : Set K))) B,
        Algebra.TensorProduct.map
          (SubfieldWrap.val (IntermediateField.adjoin ℚ (S.image E.val : Set K)))
          (AlgHom.id ℚ B) z0 =
        Algebra.TensorProduct.map (SubfieldWrap.val E) (AlgHom.id ℚ B) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, 0, by rw [map_zero, map_zero]⟩
    | tmul a b =>
      refine ⟨{a.toVal},
        (⟨⟨a.toVal.1, IntermediateField.subset_adjoin ℚ _ (by simp)⟩⟩ : SubfieldWrap K _) ⊗ₜ[ℚ] b,
        ?_⟩
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      rfl
    | add u v hu hv =>
      rcases hu with ⟨Su, u0, hu0⟩
      rcases hv with ⟨Sv, v0, hv0⟩
      let S := Su ∪ Sv
      let Fu := IntermediateField.adjoin ℚ (Su.image E.val : Set K)
      let Fv := IntermediateField.adjoin ℚ (Sv.image E.val : Set K)
      let FS := IntermediateField.adjoin ℚ (S.image E.val : Set K)
      have hle_u : Fu ≤ FS :=
        IntermediateField.adjoin_le_iff.mpr (fun w hw => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨a, ha, rfl⟩
          exact IntermediateField.subset_adjoin ℚ _
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_union_left Sv ha, rfl⟩)))
      have hle_v : Fv ≤ FS :=
        IntermediateField.adjoin_le_iff.mpr (fun w hw => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨a, ha, rfl⟩
          exact IntermediateField.subset_adjoin ℚ _
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_union_right Su ha, rfl⟩)))
      refine ⟨S, Algebra.TensorProduct.map (SubfieldWrap.inclusion hle_u) (AlgHom.id ℚ B) u0 +
        Algebra.TensorProduct.map (SubfieldWrap.inclusion hle_v) (AlgHom.id ℚ B) v0, ?_⟩
      rw [map_add, map_add, ← hu0, ← hv0]
      have hcu : ∀ z, Algebra.TensorProduct.map (SubfieldWrap.val FS) (AlgHom.id ℚ B)
          (Algebra.TensorProduct.map (SubfieldWrap.inclusion hle_u) (AlgHom.id ℚ B) z) =
          Algebra.TensorProduct.map (SubfieldWrap.val Fu) (AlgHom.id ℚ B) z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, SubfieldWrap.inclusion_val, AlgHom.id_apply]
        | add p q hp hq => simp [map_add, hp, hq]
      have hcv : ∀ z, Algebra.TensorProduct.map (SubfieldWrap.val FS) (AlgHom.id ℚ B)
          (Algebra.TensorProduct.map (SubfieldWrap.inclusion hle_v) (AlgHom.id ℚ B) z) =
          Algebra.TensorProduct.map (SubfieldWrap.val Fv) (AlgHom.id ℚ B) z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, SubfieldWrap.inclusion_val, AlgHom.id_apply]
        | add p q hp hq => simp [map_add, hp, hq]
      rw [hcu u0, hcv v0]
  rcases hlift_fin eE with ⟨S, e₀, he₀_map⟩
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S.image E.val : Set K)
  have hF_fin : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      exact a.2.isIntegral)
  have hFW_fin : FiniteDimensional ℚ (SubfieldWrap K F) :=
    SubfieldWrap.finiteDimensional hF_fin
  have he₀_eq : Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) e₀ = e :=
    he₀_map.trans heE_map
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B)) := by
    have hflat := Module.Flat.rTensor_preserves_injective_linearMap (R := ℚ) (M := B)
      (SubfieldWrap.val F).toLinearMap (SubfieldWrap.val_injective F)
    have heq : (Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) :
        TensorProduct ℚ (SubfieldWrap K F) B → TensorProduct ℚ K B) =
        LinearMap.rTensor B (SubfieldWrap.val F).toLinearMap := by
      funext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    rw [heq]
    exact hflat
  have he₀_idem : IsIdempotentElem e₀ := by
    apply hinj
    rw [map_mul, he₀_eq]
    exact he
  exact ⟨F, hFW_fin, e₀, he₀_idem, he₀_eq⟩

end OMA.M2

namespace OMA.M3

open PrimeSpectrum

/-- Trace of an idempotent linear endomorphism on a finite-dimensional vector space over a field
is the dimension of its range. -/
lemma trace_idempotent_of_field {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (P : V →ₗ[L] V) (hP : P.comp P = P) :
    LinearMap.trace L V P = (Module.finrank L (LinearMap.range P) : L) := by
  classical
  have hcompl : IsCompl (LinearMap.ker P) (LinearMap.range P) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hker hrange
      rcases hrange with ⟨y, rfl⟩
      have h1 : P (P y) = 0 := hker
      have h2 : P (P y) = P y := LinearMap.congr_fun hP y
      exact h2.symm.trans h1
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro v
      refine ⟨v - P v, P v, ?_, ⟨v, rfl⟩, sub_add_cancel v (P v)⟩
      have hPv : P (P v) = P v := LinearMap.congr_fun hP v
      rw [LinearMap.mem_ker, map_sub, hPv, sub_self]
  let e : (LinearMap.ker P × LinearMap.range P) ≃ₗ[L] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker P) (LinearMap.range P) hcompl
  let Q : (LinearMap.ker P × LinearMap.range P) →ₗ[L] (LinearMap.ker P × LinearMap.range P) :=
    (e.symm.toLinearMap.comp P).comp e.toLinearMap
  have hQ_eq : ∀ (k : LinearMap.ker P) (r : LinearMap.range P), Q (k, r) = (0, r) := by
    intro k r
    apply e.injective
    have h1 : e (Q (k, r)) = P (e (k, r)) := by simp [Q]
    rw [h1]
    have h2 : e (k, r) = k.1 + r.1 := rfl
    have h3 : e (0, r) = (0 : V) + r.1 := rfl
    rw [h2, h3, map_add, zero_add]
    have hk : P k.1 = 0 := k.2
    rcases r.2 with ⟨y, hy⟩
    have hr : P r.1 = r.1 := by rw [← hy]; exact LinearMap.congr_fun hP y
    rw [hk, hr, zero_add]
  have htr : LinearMap.trace L V P = LinearMap.trace L (LinearMap.ker P × LinearMap.range P) Q := by
    have hconj : e.conj Q = P := by ext v; simp [LinearEquiv.conj_apply, Q]
    calc LinearMap.trace L V P = LinearMap.trace L V (e.conj Q) := by rw [hconj]
      _ = LinearMap.trace L (LinearMap.ker P × LinearMap.range P) Q := LinearMap.trace_conj' Q e
  rw [htr]
  let b1 := Module.finBasis L (LinearMap.ker P)
  let b2 := Module.finBasis L (LinearMap.range P)
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace L b Q, Matrix.trace]
  simp only [Fintype.sum_sum_type, Matrix.diag_apply]
  have hleft : ∀ i, (LinearMap.toMatrix b b Q) (Sum.inl i) (Sum.inl i) = 0 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inl i) = (b1 i, 0) := by simp [b, Module.Basis.prod_apply]
    rw [hb, hQ_eq (b1 i) 0]
    have hz : ((0 : LinearMap.ker P), (0 : LinearMap.range P)) = 0 := rfl
    rw [hz, map_zero]
    rfl
  have hright : ∀ j, (LinearMap.toMatrix b b Q) (Sum.inr j) (Sum.inr j) = 1 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inr j) = (0, b2 j) := by simp [b, Module.Basis.prod_apply]
    rw [hb, hQ_eq 0 (b2 j)]
    have : (0, b2 j) = b (Sum.inr j) := hb.symm
    rw [this, b.repr_self, Finsupp.single_eq_same]
  simp [hleft, hright]

/-- Trace of multiplication by `e ∈ F ⊗[ℚ] B` as a `B`-linear endomorphism of `B ⊗[ℚ] F`. -/
noncomputable def traceOverB (F B : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] (e : TensorProduct ℚ F B) : B :=
  let e' : TensorProduct ℚ B F := Algebra.TensorProduct.comm ℚ F B e
  LinearMap.trace B (TensorProduct ℚ B F) (Algebra.lmul B (TensorProduct ℚ B F) e')

/-- Base-change compatibility of `traceOverB` along any `ℚ`-algebra homomorphism
`ψ : B →ₐ[ℚ] B'`. -/
lemma traceOverB_map {F B B' : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
    (ψ : B →ₐ[ℚ] B') (e : TensorProduct ℚ F B) :
    traceOverB F B' (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ e) =
      ψ (traceOverB F B e) := by
  classical
  let bF := Module.finBasis ℚ F
  let bB : Module.Basis (Fin (Module.finrank ℚ F)) B (TensorProduct ℚ B F) :=
    bF.baseChange B
  let bB' : Module.Basis (Fin (Module.finrank ℚ F)) B' (TensorProduct ℚ B' F) :=
    bF.baseChange B'
  dsimp only [traceOverB]
  rw [LinearMap.trace_eq_matrix_trace B bB, LinearMap.trace_eq_matrix_trace B' bB']
  rw [Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  let Φ : TensorProduct ℚ B F →ₐ[ℚ] TensorProduct ℚ B' F :=
    Algebra.TensorProduct.map ψ (AlgHom.id ℚ F)
  have hcomm : Algebra.TensorProduct.comm ℚ F B' (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ e) =
      Φ (Algebra.TensorProduct.comm ℚ F B e) := by
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Φ]
    | add x y hx hy => simp [hx, hy]
  rw [hcomm]
  have hΦ_basis : ∀ j, Φ (bB j) = bB' j := by
    intro j
    simp [Φ, bB, bB', Module.Basis.baseChange_apply]
  have hΦ_repr : ∀ (z : TensorProduct ℚ B F) (j : Fin (Module.finrank ℚ F)),
      bB'.repr (Φ z) j = ψ (bB.repr z j) := by
    intro z j
    conv_lhs => rw [← bB.sum_repr z]
    rw [map_sum]
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ k, Φ (bB.repr z k • bB k) = ψ (bB.repr z k) • bB' k := by
      intro k
      have hsmul : (bB.repr z k) • bB k = (bB.repr z k) ⊗ₜ[ℚ] (bF k) := by
        simp [bB, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
      have hsmul' : ψ (bB.repr z k) • bB' k = ψ (bB.repr z k) ⊗ₜ[ℚ] (bF k) := by
        simp [bB', Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
      rw [hsmul, hsmul']
      simp [Φ]
    simp only [hterm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp
  have hmul : Algebra.lmul B' (TensorProduct ℚ B' F) (Φ (Algebra.TensorProduct.comm ℚ F B e))
      (bB' i) = Φ (Algebra.lmul B (TensorProduct ℚ B F) (Algebra.TensorProduct.comm ℚ F B e)
        (bB i)) := by
    rw [← hΦ_basis i]
    change Φ (Algebra.TensorProduct.comm ℚ F B e) * Φ (bB i) =
      Φ (Algebra.TensorProduct.comm ℚ F B e * bB i)
    exact (map_mul Φ _ _).symm
  rw [hmul, hΦ_repr]

/-- `traceOverB` of `1 ⊗ₜ b` is `[F : ℚ] * b`. -/
lemma traceOverB_one_tmul (F B : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] (b : B) :
    traceOverB F B (1 ⊗ₜ[ℚ] b) = (Module.finrank ℚ F : B) * b := by
  classical
  let bF := Module.finBasis ℚ F
  let bB : Module.Basis (Fin (Module.finrank ℚ F)) B (TensorProduct ℚ B F) :=
    bF.baseChange B
  dsimp only [traceOverB]
  rw [LinearMap.trace_eq_matrix_trace B bB, Matrix.trace]
  have hcomm : Algebra.TensorProduct.comm ℚ F B ((1 : F) ⊗ₜ[ℚ] b) = b ⊗ₜ[ℚ] (1 : F) := rfl
  rw [hcomm]
  have hdiag : ∀ i : Fin (Module.finrank ℚ F),
      (LinearMap.toMatrix bB bB (Algebra.lmul B (TensorProduct ℚ B F) (b ⊗ₜ[ℚ] (1 : F)))) i i =
        b := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hact : Algebra.lmul B (TensorProduct ℚ B F) (b ⊗ₜ[ℚ] (1 : F)) (bB i) = b • bB i := by
      have hbB : bB i = (1 : B) ⊗ₜ[ℚ] bF i := by simp [bB, Module.Basis.baseChange_apply]
      rw [hbB]
      change (b ⊗ₜ[ℚ] (1 : F)) * ((1 : B) ⊗ₜ[ℚ] bF i) = b • ((1 : B) ⊗ₜ[ℚ] bF i)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hact, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bB.repr_self,
      Finsupp.single_eq_same, mul_one]
  simp only [Matrix.diag_apply]
  have hsum : (∑ i : Fin (Module.finrank ℚ F),
      (LinearMap.toMatrix bB bB (Algebra.lmul B (TensorProduct ℚ B F) (b ⊗ₜ[ℚ] (1 : F)))) i i) =
      (Module.finrank ℚ F : B) * b := by
    rw [Finset.sum_congr rfl fun i _ => hdiag i]
    simp
  exact hsum

/-- Tower multiplicativity of `traceOverB` for a finite tower `ℚ ⊆ F₁ ⊆ F₂`. -/
lemma traceOverB_tower {F₁ F₂ B : Type*} [Field F₁] [Algebra ℚ F₁] [FiniteDimensional ℚ F₁]
    [Field F₂] [Algebra ℚ F₂] [FiniteDimensional ℚ F₂]
    [Algebra F₁ F₂] [IsScalarTower ℚ F₁ F₂]
    [CommRing B] [Algebra ℚ B] (e : TensorProduct ℚ F₁ B) :
    traceOverB F₂ B (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ F₁ F₂)
      (AlgHom.id ℚ B) e) =
      (Module.finrank F₁ F₂ : B) * traceOverB F₁ B e := by
  classical
  have : FiniteDimensional F₁ F₂ := Module.Finite.of_restrictScalars_finite ℚ F₁ F₂
  let b1 := Module.finBasis ℚ F₁
  let b2 := Module.finBasis F₁ F₂
  let b12 : Module.Basis (Fin (Module.finrank F₁ F₂) × Fin (Module.finrank ℚ F₁)) ℚ F₂ :=
    b1.smulTower' b2
  let bB1 := b1.baseChange B
  let bB2 := b12.baseChange B
  let ι : F₁ →ₐ[ℚ] F₂ := IsScalarTower.toAlgHom ℚ F₁ F₂
  let Ψ : TensorProduct ℚ B F₁ →ₐ[ℚ] TensorProduct ℚ B F₂ :=
    Algebra.TensorProduct.map (AlgHom.id ℚ B) ι
  dsimp only [traceOverB]
  rw [LinearMap.trace_eq_matrix_trace B bB2, LinearMap.trace_eq_matrix_trace B bB1,
    Matrix.trace, Matrix.trace]
  have hcomm : Algebra.TensorProduct.comm ℚ F₂ B (Algebra.TensorProduct.map ι (AlgHom.id ℚ B) e) =
      Ψ (Algebra.TensorProduct.comm ℚ F₁ B e) := by
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Ψ]
    | add x y hx hy => simp [hx, hy]
  rw [hcomm]
  set e1 : TensorProduct ℚ B F₁ := Algebra.TensorProduct.comm ℚ F₁ B e
  have hdiag : ∀ (j : Fin (Module.finrank F₁ F₂)) (i : Fin (Module.finrank ℚ F₁)),
      (LinearMap.toMatrix bB2 bB2 (Algebra.lmul B (TensorProduct ℚ B F₂) (Ψ e1))) (j, i) (j, i) =
        (LinearMap.toMatrix bB1 bB1 (Algebra.lmul B (TensorProduct ℚ B F₁) e1)) i i := by
    intro j i
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hdecomp : Algebra.lmul B (TensorProduct ℚ B F₂) (Ψ e1) (bB2 (j, i)) =
        ∑ k : Fin (Module.finrank ℚ F₁),
          bB1.repr (Algebra.lmul B (TensorProduct ℚ B F₁) e1 (bB1 i)) k • bB2 (j, k) := by
      have hmul_b2 : ∀ z : TensorProduct ℚ B F₁,
          Ψ z * ((1 : B) ⊗ₜ[ℚ] b2 j) =
            ∑ k : Fin (Module.finrank ℚ F₁), bB1.repr z k • bB2 (j, k) := by
        intro z
        conv_lhs => rw [← bB1.sum_repr z]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hz1 : bB1.repr z k • bB1 k = bB1.repr z k ⊗ₜ[ℚ] b1 k := by
          simp [bB1, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
        have hz2 : bB1.repr z k • bB2 (j, k) = bB1.repr z k ⊗ₜ[ℚ] (b1 k • b2 j) := by
          simp [bB2, b12, Module.Basis.baseChange_apply, Module.Basis.smulTower'_apply,
            TensorProduct.smul_tmul']
        rw [hz1, hz2]
        change (bB1.repr z k ⊗ₜ[ℚ] (algebraMap F₁ F₂ (b1 k))) * ((1 : B) ⊗ₜ[ℚ] b2 j) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.smul_def]
      have hstart : bB2 (j, i) = Ψ (bB1 i) * ((1 : B) ⊗ₜ[ℚ] b2 j) := by
        simp only [bB2, bB1, b12, Ψ, Module.Basis.baseChange_apply, Module.Basis.smulTower'_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one]
        change (1 : B) ⊗ₜ[ℚ] (b1 i • b2 j) = (1 : B) ⊗ₜ[ℚ] (algebraMap F₁ F₂ (b1 i) * b2 j)
        rw [← Algebra.smul_def]
      change Ψ e1 * bB2 (j, i) = _
      rw [hstart, ← mul_assoc, ← map_mul Ψ]
      exact hmul_b2 (e1 * bB1 i)
    rw [hdecomp, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, bB2.repr_self, Finsupp.single_apply, Prod.mk.injEq,
      true_and]
    simp
  simp only [Matrix.diag_apply]
  have hsum : (∑ p : Fin (Module.finrank F₁ F₂) × Fin (Module.finrank ℚ F₁),
      (LinearMap.toMatrix bB2 bB2 (Algebra.lmul B (TensorProduct ℚ B F₂) (Ψ e1))) p p) =
      (Module.finrank F₁ F₂ : B) * ∑ i : Fin (Module.finrank ℚ F₁),
      (LinearMap.toMatrix bB1 bB1 (Algebra.lmul B (TensorProduct ℚ B F₁) e1)) i i := by
    rw [Fintype.sum_prod_type]
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hsum

/-- The unique rational-valued fiber average of an idempotent `e ∈ F ⊗[ℚ] B` on
`PrimeSpectrum B`. -/
lemma existsUnique_trace_mem_prime {F B : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] {e : TensorProduct ℚ F B} (he : IsIdempotentElem e)
    (Q : PrimeSpectrum B) :
    ∃! r : Fin (Module.finrank ℚ F + 1),
      traceOverB F B e - (r.1 : B) ∈ Q.asIdeal := by
  classical
  let d := Module.finrank ℚ F
  let L := FractionRing (B ⧸ Q.asIdeal)
  let ψ : B →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ B L
  have hker : ∀ b : B, ψ b = 0 ↔ b ∈ Q.asIdeal := by
    intro b
    change algebraMap (B ⧸ Q.asIdeal) L (Ideal.Quotient.mk Q.asIdeal b) = 0 ↔ b ∈ Q.asIdeal
    have hinj : Function.Injective (algebraMap (B ⧸ Q.asIdeal) L) :=
      IsFractionRing.injective (B ⧸ Q.asIdeal) L
    rw [← map_zero (algebraMap (B ⧸ Q.asIdeal) L), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let eL : TensorProduct ℚ F L := Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ e
  have heL : IsIdempotentElem eL := he.map (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ)
  let eL' : TensorProduct ℚ L F := Algebra.TensorProduct.comm ℚ F L eL
  have heL' : IsIdempotentElem eL' := heL.map (Algebra.TensorProduct.comm ℚ F L)
  let P : TensorProduct ℚ L F →ₗ[L] TensorProduct ℚ L F :=
    Algebra.lmul L (TensorProduct ℚ L F) eL'
  have hP : P.comp P = P := by
    refine LinearMap.ext fun x => ?_
    change eL' * (eL' * x) = eL' * x
    rw [← mul_assoc]
    have : eL' * eL' = eL' := heL'
    rw [this]
  have : FiniteDimensional L (TensorProduct ℚ L F) :=
    Module.Finite.of_basis ((Module.finBasis ℚ F).baseChange L)
  have htrL : ψ (traceOverB F B e) = (Module.finrank L (LinearMap.range P) : L) := by
    rw [← traceOverB_map ψ e]
    exact trace_idempotent_of_field P hP
  have hle : Module.finrank L (LinearMap.range P) ≤ d := by
    have h1 := Submodule.finrank_le (LinearMap.range P)
    have h2 : Module.finrank L (TensorProduct ℚ L F) = d := by
      simp [d, Module.finrank_eq_card_basis ((Module.finBasis ℚ F).baseChange L)]
    omega
  refine ⟨⟨Module.finrank L (LinearMap.range P), Nat.lt_succ_of_le hle⟩, ?_, ?_⟩
  · dsimp only
    rw [← hker, map_sub, htrL, map_natCast, sub_self]
  · intro r hr
    rw [← hker, map_sub, htrL, map_natCast, sub_eq_zero] at hr
    have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    have hnat : (r.1 : ℕ) = Module.finrank L (LinearMap.range P) :=
      Nat.cast_injective hr.symm
    exact Fin.ext hnat

private lemma avgIdem_isLocallyConstant (F B : Type*) [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] [CommRing B] [Algebra ℚ B]
    (e : TensorProduct ℚ F B) (he : IsIdempotentElem e) :
    IsLocallyConstant (fun Q : PrimeSpectrum B =>
      (((existsUnique_trace_mem_prime he Q).choose : Fin (Module.finrank ℚ F + 1)).1 : ℂ) /
        (Module.finrank ℚ F : ℂ)) := by
  classical
  let d := Module.finrank ℚ F
  let Z : Fin (d + 1) → Set (PrimeSpectrum B) :=
    fun r => zeroLocus {traceOverB F B e - (r.1 : B)}
  have hZ_closed : ∀ r, IsClosed (Z r) := fun r => isClosed_zeroLocus _
  have hZ_mem : ∀ (Q : PrimeSpectrum B) (r : Fin (d + 1)),
      Q ∈ Z r ↔ (existsUnique_trace_mem_prime he Q).choose = r := by
    intro Q r
    have hspec := (existsUnique_trace_mem_prime he Q).choose_spec
    constructor
    · intro hQ
      have hm : traceOverB F B e - (r.1 : B) ∈ Q.asIdeal := by
        simpa [Z, mem_zeroLocus, Set.singleton_subset_iff] using hQ
      exact (hspec.2 r hm).symm
    · intro hr
      rw [← hr]
      simpa [Z, mem_zeroLocus, Set.singleton_subset_iff] using hspec.1
  have hZ_open : ∀ r, IsOpen (Z r) := by
    intro r
    have hcompl : Z r = (⋃ r' ∈ {r' : Fin (d + 1) | r' ≠ r}, Z r')ᶜ := by
      ext Q
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
        not_and]
      rw [hZ_mem Q r]
      constructor
      · intro h r' hr' hQ'
        rw [hZ_mem Q r'] at hQ'
        exact hr' (hQ'.symm.trans h)
      · intro h
        by_contra hne
        exact h _ hne ((hZ_mem Q _).mpr rfl)
    rw [hcompl]
    exact ((Set.toFinite _).isClosed_biUnion (fun r' _ => hZ_closed r')).isOpen_compl
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro z
  have hfib : (fun Q : PrimeSpectrum B =>
      (((existsUnique_trace_mem_prime he Q).choose : Fin (d + 1)).1 : ℂ) / (d : ℂ)) ⁻¹' {z} =
      ⋃ (r : Fin (d + 1)) (_ : (r.1 : ℂ) / (d : ℂ) = z), Z r := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      exact ⟨_, hz, (hZ_mem Q _).mpr rfl⟩
    · rintro ⟨r, hr, hQ⟩
      rw [(hZ_mem Q r).mp hQ]
      exact hr
  rw [hfib]
  exact isOpen_iUnion fun r => isOpen_iUnion fun _ => hZ_open r

/-- Locally constant normalized trace average `avgIdem F B e : LocallyConstant (PrimeSpectrum B) ℂ`
for an idempotent `e ∈ F ⊗[ℚ] B`. -/
noncomputable def avgIdem (F B : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] (e : TensorProduct ℚ F B) (he : IsIdempotentElem e) :
    LocallyConstant (PrimeSpectrum B) ℂ :=
  ⟨fun Q =>
    (((existsUnique_trace_mem_prime he Q).choose : Fin (Module.finrank ℚ F + 1)).1 : ℂ) /
      (Module.finrank ℚ F : ℂ),
    avgIdem_isLocallyConstant F B e he⟩

lemma avgIdem_apply_eq {F B : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] {e : TensorProduct ℚ F B} (he : IsIdempotentElem e)
    (Q : PrimeSpectrum B) (r : ℕ) (hr : r ≤ Module.finrank ℚ F)
    (hmem : traceOverB F B e - (r : B) ∈ Q.asIdeal) :
    avgIdem F B e he Q = (r : ℂ) / (Module.finrank ℚ F : ℂ) := by
  have hu := (existsUnique_trace_mem_prime he Q).choose_spec.2 ⟨r, Nat.lt_succ_of_le hr⟩ hmem
  change (((existsUnique_trace_mem_prime he Q).choose).1 : ℂ) / (Module.finrank ℚ F : ℂ) = _
  rw [← hu]

lemma avgIdem_comap {F B B' : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
    (ψ : B →ₐ[ℚ] B') {e : TensorProduct ℚ F B} (he : IsIdempotentElem e) :
    avgIdem F B' (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ e)
      (he.map (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ)) =
      LocallyConstant.comap ⟨PrimeSpectrum.comap ψ.toRingHom, PrimeSpectrum.continuous_comap _⟩
        (avgIdem F B e he) := by
  ext Q
  let P : PrimeSpectrum B := PrimeSpectrum.comap ψ.toRingHom Q
  let r := (existsUnique_trace_mem_prime he P).choose
  have hmemP : traceOverB F B e - (r.1 : B) ∈ P.asIdeal :=
    (existsUnique_trace_mem_prime he P).choose_spec.1
  have hmemQ : traceOverB F B' (Algebra.TensorProduct.map (AlgHom.id ℚ F) ψ e) - (r.1 : B') ∈
      Q.asIdeal := by
    rw [traceOverB_map ψ e]
    have : ψ (traceOverB F B e - (r.1 : B)) ∈ Q.asIdeal := hmemP
    simpa [map_sub, map_natCast] using this
  rw [avgIdem_apply_eq (he.map _) Q r.1 (Nat.lt_succ_iff.mp r.2) hmemQ]
  rfl

lemma avgIdem_tower {F₁ F₂ B : Type*} [Field F₁] [Algebra ℚ F₁] [FiniteDimensional ℚ F₁]
    [Field F₂] [Algebra ℚ F₂] [FiniteDimensional ℚ F₂]
    [Algebra F₁ F₂] [IsScalarTower ℚ F₁ F₂]
    [CommRing B] [Algebra ℚ B] {e : TensorProduct ℚ F₁ B} (he : IsIdempotentElem e) :
    avgIdem F₂ B (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ F₁ F₂) (AlgHom.id ℚ B) e)
      (he.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ F₁ F₂) (AlgHom.id ℚ B))) =
      avgIdem F₁ B e he := by
  have : FiniteDimensional F₁ F₂ := Module.Finite.of_restrictScalars_finite ℚ F₁ F₂
  have hd : Module.finrank ℚ F₂ = Module.finrank ℚ F₁ * Module.finrank F₁ F₂ :=
    (Module.finrank_mul_finrank ℚ F₁ F₂).symm
  have hm_pos : 0 < Module.finrank F₁ F₂ := Module.finrank_pos
  have hd1_pos : 0 < Module.finrank ℚ F₁ := Module.finrank_pos
  ext Q
  let r := (existsUnique_trace_mem_prime he Q).choose
  have hr_le : r.1 ≤ Module.finrank ℚ F₁ := Nat.lt_succ_iff.mp r.2
  have hmem1 : traceOverB F₁ B e - (r.1 : B) ∈ Q.asIdeal :=
    (existsUnique_trace_mem_prime he Q).choose_spec.1
  have hmem2 : traceOverB F₂ B (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ F₁ F₂)
      (AlgHom.id ℚ B) e) - ((Module.finrank F₁ F₂ * r.1 : ℕ) : B) ∈ Q.asIdeal := by
    rw [traceOverB_tower e, Nat.cast_mul, ← mul_sub]
    exact Q.asIdeal.mul_mem_left _ hmem1
  have hle2 : Module.finrank F₁ F₂ * r.1 ≤ Module.finrank ℚ F₂ := by
    rw [hd, mul_comm (Module.finrank F₁ F₂)]; exact Nat.mul_le_mul_right _ hr_le
  rw [avgIdem_apply_eq (he.map _) Q (Module.finrank F₁ F₂ * r.1) hle2 hmem2]
  change ((Module.finrank F₁ F₂ * r.1 : ℕ) : ℂ) / (Module.finrank ℚ F₂ : ℂ) =
    (r.1 : ℂ) / (Module.finrank ℚ F₁ : ℂ)
  rw [hd, Nat.cast_mul, Nat.cast_mul]
  have hm0 : (Module.finrank F₁ F₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hd10 : (Module.finrank ℚ F₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd1_pos)
  field_simp [hm0, hd10]

lemma avgIdem_add_of_mul_eq_zero {F B : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] {e₁ e₂ : TensorProduct ℚ F B}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hmul : e₁ * e₂ = 0) :
    avgIdem F B (e₁ + e₂) (by
      change (e₁ + e₂) * (e₁ + e₂) = e₁ + e₂
      have a : e₁ * e₁ = e₁ := h₁
      have b : e₂ * e₂ = e₂ := h₂
      calc (e₁ + e₂) * (e₁ + e₂) = e₁ * e₁ + 2 * (e₁ * e₂) + e₂ * e₂ := by ring
        _ = e₁ + e₂ := by rw [a, b, hmul]; ring) =
      avgIdem F B e₁ h₁ + avgIdem F B e₂ h₂ := by
  ext Q
  let r₁ := (existsUnique_trace_mem_prime h₁ Q).choose
  let r₂ := (existsUnique_trace_mem_prime h₂ Q).choose
  have hm1 : traceOverB F B e₁ - (r₁.1 : B) ∈ Q.asIdeal :=
    (existsUnique_trace_mem_prime h₁ Q).choose_spec.1
  have hm2 : traceOverB F B e₂ - (r₂.1 : B) ∈ Q.asIdeal :=
    (existsUnique_trace_mem_prime h₂ Q).choose_spec.1
  have htr_add : traceOverB F B (e₁ + e₂) = traceOverB F B e₁ + traceOverB F B e₂ := by
    simp [traceOverB, map_add]
  have hmem12 : traceOverB F B (e₁ + e₂) - ((r₁.1 + r₂.1 : ℕ) : B) ∈ Q.asIdeal := by
    rw [htr_add, Nat.cast_add]
    have : traceOverB F B e₁ + traceOverB F B e₂ - ((r₁.1 : B) + (r₂.1 : B)) =
        (traceOverB F B e₁ - (r₁.1 : B)) + (traceOverB F B e₂ - (r₂.1 : B)) := by ring
    rw [this]
    exact Q.asIdeal.add_mem hm1 hm2
  have h12 : IsIdempotentElem (e₁ + e₂) := by
    change (e₁ + e₂) * (e₁ + e₂) = e₁ + e₂
    have a : e₁ * e₁ = e₁ := h₁
    have b : e₂ * e₂ = e₂ := h₂
    calc (e₁ + e₂) * (e₁ + e₂) = e₁ * e₁ + 2 * (e₁ * e₂) + e₂ * e₂ := by ring
      _ = e₁ + e₂ := by rw [a, b, hmul]; ring
  let r₁₂ := (existsUnique_trace_mem_prime h12 Q).choose
  have hm12' : traceOverB F B (e₁ + e₂) - (r₁₂.1 : B) ∈ Q.asIdeal :=
    (existsUnique_trace_mem_prime h12 Q).choose_spec.1
  have hdiff : ((r₁.1 + r₂.1 : ℕ) : B) - (r₁₂.1 : B) ∈ Q.asIdeal := by
    have : ((r₁.1 + r₂.1 : ℕ) : B) - (r₁₂.1 : B) =
        (traceOverB F B (e₁ + e₂) - (r₁₂.1 : B)) -
          (traceOverB F B (e₁ + e₂) - ((r₁.1 + r₂.1 : ℕ) : B)) := by ring
    rw [this]
    exact Q.asIdeal.sub_mem hm12' hmem12
  have heq : r₁.1 + r₂.1 = r₁₂.1 := by
    by_contra hne
    have hq : ((r₁.1 + r₂.1 : ℕ) : ℚ) - (r₁₂.1 : ℚ) ≠ 0 := by
      intro h; exact hne (Nat.cast_injective (sub_eq_zero.mp h))
    have hu : IsUnit (((r₁.1 + r₂.1 : ℕ) : B) - (r₁₂.1 : B)) := by
      have : ((r₁.1 + r₂.1 : ℕ) : B) - (r₁₂.1 : B) =
          algebraMap ℚ B (((r₁.1 + r₂.1 : ℕ) : ℚ) - (r₁₂.1 : ℚ)) := by
        simp [map_sub, map_natCast]
      rw [this]
      exact (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ B)
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hdiff hu)
  have hle : r₁.1 + r₂.1 ≤ Module.finrank ℚ F := by
    rw [heq]; exact Nat.lt_succ_iff.mp r₁₂.2
  rw [avgIdem_apply_eq h12 Q (r₁.1 + r₂.1) hle hmem12]
  change ((r₁.1 + r₂.1 : ℕ) : ℂ) / (Module.finrank ℚ F : ℂ) =
    (r₁.1 : ℂ) / (Module.finrank ℚ F : ℂ) + (r₂.1 : ℂ) / (Module.finrank ℚ F : ℂ)
  rw [Nat.cast_add, add_div]

lemma avgIdem_one_tmul_apply {F B : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing B] [Algebra ℚ B] {eB : B} (heB : IsIdempotentElem eB)
    (he1 : IsIdempotentElem ((1 : F) ⊗ₜ[ℚ] eB)) (Q : PrimeSpectrum B)
    [Decidable (eB ∈ Q.asIdeal)] :
    avgIdem F B ((1 : F) ⊗ₜ[ℚ] eB) he1 Q = if eB ∈ Q.asIdeal then 0 else 1 := by
  have hd_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hd0 : (Module.finrank ℚ F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  by_cases hQ : eB ∈ Q.asIdeal
  · have hmem : traceOverB F B ((1 : F) ⊗ₜ[ℚ] eB) - ((0 : ℕ) : B) ∈ Q.asIdeal := by
      rw [traceOverB_one_tmul, Nat.cast_zero, sub_zero]
      exact Q.asIdeal.mul_mem_left _ hQ
    rw [avgIdem_apply_eq he1 Q 0 (Nat.zero_le _) hmem]
    simp [hQ]
  · have h1e : 1 - eB ∈ Q.asIdeal := by
      have hmul : eB * (1 - eB) = 0 := by
        have : eB * eB = eB := heB; linear_combination -this
      exact (Q.isPrime.mem_or_mem (hmul ▸ Q.asIdeal.zero_mem)).resolve_left hQ
    have hmem : traceOverB F B ((1 : F) ⊗ₜ[ℚ] eB) - ((Module.finrank ℚ F : ℕ) : B) ∈ Q.asIdeal := by
      rw [traceOverB_one_tmul]
      have : (Module.finrank ℚ F : B) * eB - (Module.finrank ℚ F : B) =
          -(Module.finrank ℚ F : B) * (1 - eB) := by ring
      rw [this]
      exact Q.asIdeal.mul_mem_left _ h1e
    rw [avgIdem_apply_eq he1 Q (Module.finrank ℚ F) le_rfl hmem, div_self hd0]
    simp [hQ]

end OMA.M3

namespace OMA.M3Cech

open OMA.S_mo_277134

/-! ### Part A: `comapRingHom` and simplicial identity `d ∘ d = 0` -/

noncomputable def comapRingHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    LocallyConstant (PrimeSpectrum R) ℂ →ₗ[ℂ] LocallyConstant (PrimeSpectrum S) ℂ :=
  { toFun := LocallyConstant.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma comapRingHom_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (g : LocallyConstant (PrimeSpectrum R) ℂ) :
    comapRingHom (ψ.comp φ) g = comapRingHom ψ (comapRingHom φ g) := rfl

lemma comapRingHom_id {R : Type} [CommRing R] (g : LocallyConstant (PrimeSpectrum R) ℂ) :
    comapRingHom (RingHom.id R) g = g := rfl

lemma comapRingHom_const {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (z : ℂ) :
    comapRingHom φ (LocallyConstant.const _ z) = LocallyConstant.const _ z := rfl

lemma comapRingHom_eq {R S : Type} [CommRing R] [CommRing S] {φ ψ : R →+* S}
    (h : ∀ x, φ x = ψ x) (g : LocallyConstant (PrimeSpectrum R) ℂ) :
    comapRingHom φ g = comapRingHom ψ g := by
  have heq : φ = ψ := RingHom.ext h
  rw [heq]

lemma cechDiff_eq_comapRingHom (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (n : ℕ)
    (c : CechCochain A R n) (f : Fin (n + 2) → I) :
    cechDiff A R n c f =
      ∑ j : Fin (n + 2),
        ((-1 : ℂ) ^ (j : ℕ)) • comapRingHom (faceHom A R f j).toRingHom (c (omitIdx f j)) := rfl

lemma comap_cast_eq {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ}
    {g₁ g₂ : Fin (n + 1) → I} (h : g₁ = g₂) (c : CechCochain A R n)
    {T : Type} [CommRing T] (φ₁ : IterTensor A R g₁ →+* T) (φ₂ : IterTensor A R g₂ →+* T)
    (hφ : ∀ x, φ₁ x = φ₂ (h ▸ x)) :
    comapRingHom φ₁ (c g₁) = comapRingHom φ₂ (c g₂) := by
  subst h
  exact comapRingHom_eq hφ (c g₁)

lemma omitIdx_eq_succAbove {I : Type} :
    ∀ {n : ℕ} (f : Fin (n + 2) → I) (j : Fin (n + 2)) (k : Fin (n + 1)),
      omitIdx f j k = f (j.succAbove k)
  | 0, f, j, k => by
    fin_cases j <;> fin_cases k <;> rfl
  | _ + 1, f, j, k => by
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro k'
        change omitIdx (fun i => f i.succ) j' k' = f (j'.succ.succAbove k'.succ)
        rw [omitIdx_eq_succAbove]
        congr 1
        apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega

lemma omitIdx_comp {I J : Type} (ι : J → I) :
    ∀ {n : ℕ} (f : Fin (n + 2) → J) (j : Fin (n + 2)),
      omitIdx (fun i => ι (f i)) j = fun i => ι (omitIdx f j i) := by
  intro n f j
  funext k
  rw [omitIdx_eq_succAbove, omitIdx_eq_succAbove]

lemma strictMono_omitIdx {I : Type} [LinearOrder I] {n : ℕ} {f : Fin (n + 2) → I}
    (hf : StrictMono f) (j : Fin (n + 2)) : StrictMono (omitIdx f j) := by
  intro a b hab
  rw [omitIdx_eq_succAbove, omitIdx_eq_succAbove]
  exact hf (j.strictMono_succAbove hab)

lemma omitIdx_comm {I : Type} :
    ∀ {n : ℕ} (f : Fin (n + 3) → I) (a b : Fin (n + 2)), a ≤ b →
      omitIdx (omitIdx f b.succ) a = omitIdx (omitIdx f a.castSucc) b := by
  intro n f a b hab
  funext k
  rw [omitIdx_eq_succAbove, omitIdx_eq_succAbove, omitIdx_eq_succAbove, omitIdx_eq_succAbove]
  congr 1
  apply Fin.ext
  have hab' : (a : ℕ) ≤ (b : ℕ) := hab
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega

lemma omitIdx_cons_zero {I : Type} {n : ℕ} (a : I) (g : Fin (n + 1) → I) :
    omitIdx (Fin.cons a g) 0 = g := by
  cases n with
  | zero => funext k; fin_cases k; rfl
  | succ _ => rfl

lemma omitIdx_cons_succ {I : Type} {n : ℕ} (a : I) (f : Fin (n + 2) → I) (j : Fin (n + 2)) :
    omitIdx (Fin.cons a f) j.succ = Fin.cons a (omitIdx f j) := rfl

/-- Explicit cast along an index-tuple equality on `IterTensor`. -/
def castIter {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {k : ℕ} {g₁ g₂ : Fin (k + 1) → I}
    (h : g₁ = g₂) (x : IterTensor A R g₁) : IterTensor A R g₂ := h ▸ x

lemma castIter_zero {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {k : ℕ} {g₁ g₂ : Fin (k + 1) → I}
    (h : g₁ = g₂) : castIter R h (0 : IterTensor A R g₁) = 0 := by
  subst h; rfl

lemma castIter_add {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {k : ℕ} {g₁ g₂ : Fin (k + 1) → I}
    (h : g₁ = g₂) (u v : IterTensor A R g₁) :
    castIter R h (u + v) = castIter R h u + castIter R h v := by
  subst h; rfl

lemma castIter_tmul {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {k : ℕ} {g₁ g₂ : Fin (k + 2) → I}
    (h : g₁ = g₂) (h0 : g₁ 0 = g₂ 0)
    (hs : (fun m : Fin (k + 1) => g₁ m.succ) = (fun m : Fin (k + 1) => g₂ m.succ))
    (r : R (g₁ 0)) (y : IterTensor A R (fun m : Fin (k + 1) => g₁ m.succ)) :
    castIter R h (r ⊗ₜ[A] y) = ((h0 ▸ r : R (g₂ 0)) ⊗ₜ[A] castIter R hs y : IterTensor A R g₂) := by
  subst h; rfl

lemma faceHom_comp_faceHom {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] :
    ∀ {n : ℕ} (f : Fin (n + 3) → I) (a b : Fin (n + 2)) (hab : a ≤ b)
      (x : IterTensor A R (omitIdx (omitIdx f b.succ) a)),
      faceHom A R f b.succ (faceHom A R (omitIdx f b.succ) a x) =
      faceHom A R f a.castSucc
        (faceHom A R (omitIdx f a.castSucc) b (omitIdx_comm f a b hab ▸ x))
  | 0, f, a, b, hab, x => by
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · exfalso; exact not_le_of_gt (by decide : (0 : Fin 2) < 1) hab
    · rfl
  | n + 1, f, a, b, hab, x => by
    revert hab x
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · intro _ x; rfl
      · intro b' _ x
        exact Algebra.TensorProduct.map_tmul (AlgHom.id A (R (f 0)))
          (faceHom A R (fun k => f k.succ) b'.succ) 1 x
    · intro a'
      refine Fin.cases ?_ ?_ b
      · intro hab _; exfalso; exact not_le_of_gt (Fin.succ_pos a') hab
      · intro b' hab x
        have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        change faceHom A R f b'.succ.succ (faceHom A R (omitIdx f b'.succ.succ) a'.succ x) =
          faceHom A R f a'.succ.castSucc (faceHom A R (omitIdx f a'.succ.castSucc) b'.succ
            (castIter R (omitIdx_comm f a'.succ b'.succ hab) x))
        let fL : TensorProduct A (R (f 0))
            (IterTensor A R (omitIdx (omitIdx (fun k => f k.succ) b'.succ) a')) →ₐ[A]
            IterTensor A R f :=
          (faceHom A R f b'.succ.succ).comp (faceHom A R (omitIdx f b'.succ.succ) a'.succ)
        let fR : TensorProduct A (R (f 0))
            (IterTensor A R (omitIdx (omitIdx (fun k => f k.succ) a'.castSucc) b')) →ₐ[A]
            IterTensor A R f :=
          (faceHom A R f a'.succ.castSucc).comp (faceHom A R (omitIdx f a'.succ.castSucc) b'.succ)
        change fL x = fR (castIter R (omitIdx_comm f a'.succ b'.succ hab) x)
        have hstep : ∀ z : TensorProduct A (R (f 0))
            (IterTensor A R (omitIdx (omitIdx (fun k => f k.succ) b'.succ) a')),
            fL z = fR (castIter R (omitIdx_comm f a'.succ b'.succ hab) z) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero =>
            exact (map_zero fL).trans ((congrArg fR (castIter_zero R _)).trans (map_zero fR)).symm
          | tmul r y =>
            have hct := castIter_tmul R (omitIdx_comm f a'.succ b'.succ hab) rfl
              (omitIdx_comm (fun k => f k.succ) a' b' hab') r y
            have hL1 : fL (r ⊗ₜ[A] y) = r ⊗ₜ[A] faceHom A R (fun k => f k.succ) b'.succ
                (faceHom A R (omitIdx (fun k => f k.succ) b'.succ) a' y) := by
              change (Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
                (faceHom A R (fun k => f k.succ) b'.succ))
                ((Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
                  (faceHom A R (omitIdx (fun k => f k.succ) b'.succ) a')) (r ⊗ₜ[A] y)) = _
              rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
              rfl
            have hR1 : ∀ y', fR (r ⊗ₜ[A] y') = r ⊗ₜ[A] faceHom A R (fun k => f k.succ) a'.castSucc
                (faceHom A R (omitIdx (fun k => f k.succ) a'.castSucc) b' y') := fun y' => by
              change (Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
                (faceHom A R (fun k => f k.succ) a'.castSucc))
                ((Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
                  (faceHom A R (omitIdx (fun k => f k.succ) a'.castSucc) b')) (r ⊗ₜ[A] y')) = _
              rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
              rfl
            have hR2 : fR (castIter R (omitIdx_comm f a'.succ b'.succ hab) (r ⊗ₜ[A] y)) =
                r ⊗ₜ[A] faceHom A R (fun k => f k.succ) a'.castSucc
                  (faceHom A R (omitIdx (fun k => f k.succ) a'.castSucc) b'
                    (castIter R (omitIdx_comm (fun k => f k.succ) a' b' hab') y)) :=
              (congrArg fR hct).trans (hR1 _)
            exact hL1.trans ((congrArg (r ⊗ₜ[A] ·)
              (faceHom_comp_faceHom R (fun k => f k.succ) a' b' hab' y)).trans hR2.symm)
          | add u v hu hv =>
            have hca := castIter_add R (omitIdx_comm f a'.succ b'.succ hab) u v
            exact (map_add fL u v).trans
              ((congrArg₂ (· + ·) hu hv).trans ((map_add fR _ _).symm.trans (congrArg fR hca.symm)))
        exact hstep x

/-- Generic simplicial cancellation `∑ j, ∑ i, (-1)^(j+i) T(j, i) = 0` whenever
`T(b.succ, a) = T(a.castSucc, b)` for all `a ≤ b`. -/
lemma sum_simplicial_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (T : Fin (n + 3) → Fin (n + 2) → M)
    (hT : ∀ (a b : Fin (n + 2)), a ≤ b → T b.succ a = T a.castSucc b) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
      ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ)) • T j i = 0 := by
  classical
  let s : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  rw [← Fintype.sum_prod_type']
  let sLt : Finset (Fin (n + 3) × Fin (n + 2)) := s.filter (fun p => p.2.castSucc < p.1)
  let sGe : Finset (Fin (n + 3) × Fin (n + 2)) := s.filter (fun p => ¬ p.2.castSucc < p.1)
  have hsplit : ∑ p : Fin (n + 3) × Fin (n + 2),
      ((-1 : ℂ) ^ (p.1 : ℕ) * (-1 : ℂ) ^ (p.2 : ℕ)) • T p.1 p.2 =
      (∑ p ∈ sLt, ((-1 : ℂ) ^ (p.1 : ℕ) * (-1 : ℂ) ^ (p.2 : ℕ)) • T p.1 p.2) +
      (∑ p ∈ sGe, ((-1 : ℂ) ^ (p.1 : ℕ) * (-1 : ℂ) ^ (p.2 : ℕ)) • T p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not s (fun p => p.2.castSucc < p.1) _).symm
  rw [hsplit]
  have hbij : ∑ p ∈ sLt, ((-1 : ℂ) ^ (p.1 : ℕ) * (-1 : ℂ) ^ (p.2 : ℕ)) • T p.1 p.2 =
      -(∑ p ∈ sGe, ((-1 : ℂ) ^ (p.1 : ℕ) * (-1 : ℂ) ^ (p.2 : ℕ)) • T p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp =>
        ((p.2.castSucc : Fin (n + 3)),
         (p.1.pred (by
            have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
            intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt))))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hlt'
      have h1 : (p.2 : ℕ) < (p.1 : ℕ) := hlt
      have h2 : (p.1 : ℕ) - 1 < (p.2 : ℕ) := by
        simpa [Fin.lt_def, Fin.val_pred] using hlt'
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
      have h2 : p₁.1 = p₂.1 := by
        have hp := congrArg Prod.snd heq
        have hp1 : p₁.1 ≠ 0 := by
          intro h0; have := (Finset.mem_filter.mp hp₁).2; rw [h0] at this
          exact not_lt_of_ge (Fin.zero_le _) this
        have hp2 : p₂.1 ≠ 0 := by
          intro h0; have := (Finset.mem_filter.mp hp₂).2; rw [h0] at this
          exact not_lt_of_ge (Fin.zero_le _) this
        have := congrArg Fin.succ hp
        rwa [Fin.succ_pred p₁.1 hp1, Fin.succ_pred p₂.1 hp2] at this
      exact Prod.ext h2 h1
    · intro q hq
      have hge : q.1 ≤ q.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hq).2
      have hq1_lt : (q.1 : ℕ) < n + 2 := lt_of_le_of_lt hge q.2.2
      let a : Fin (n + 2) := ⟨q.1.1, hq1_lt⟩
      refine ⟨(q.2.succ, a), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (a : ℕ) < (q.2 : ℕ) + 1
        have : (a : ℕ) ≤ (q.2 : ℕ) := hge
        omega
      · ext
        · rfl
        · simp [Fin.pred_succ]
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      have hp0 : p.1 ≠ 0 := by
        intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
      let b : Fin (n + 2) := p.1.pred hp0
      have hb : b.succ = p.1 := Fin.succ_pred p.1 hp0
      have hab : p.2 ≤ b := by
        change (p.2 : ℕ) ≤ (p.1 : ℕ) - 1
        have : (p.2 : ℕ) < (p.1 : ℕ) := hlt
        omega
      have hTeq : T p.1 p.2 = T p.2.castSucc b := by rw [← hb]; exact hT p.2 b hab
      rw [hTeq, ← neg_smul]
      congr 1
      have hval : (p.1 : ℕ) = (b : ℕ) + 1 := by rw [← hb, Fin.val_succ]
      rw [hval, pow_succ]
      change (-1 : ℂ) ^ (b : ℕ) * (-1) * (-1 : ℂ) ^ (p.2 : ℕ) =
        -((-1 : ℂ) ^ (p.2 : ℕ) * (-1 : ℂ) ^ (b : ℕ))
      ring
  rw [hbij, neg_add_cancel]

/-- `d^{n+1} ∘ d^n = 0` for the Čech complex of any family of `A`-algebras. -/
lemma cechDiff_comp_cechDiff (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (n : ℕ) (c : CechCochain A R n) :
    cechDiff A R (n + 1) (cechDiff A R n c) = 0 := by
  funext f
  change ∑ j : Fin (n + 3), ((-1 : ℂ) ^ (j : ℕ)) •
      comapRingHom (faceHom A R f j).toRingHom
        (∑ i : Fin (n + 2), ((-1 : ℂ) ^ (i : ℕ)) •
          comapRingHom (faceHom A R (omitIdx f j) i).toRingHom (c (omitIdx (omitIdx f j) i))) = 0
  have h1 : ∀ j : Fin (n + 3),
      ((-1 : ℂ) ^ (j : ℕ)) • comapRingHom (faceHom A R f j).toRingHom
        (∑ i : Fin (n + 2), ((-1 : ℂ) ^ (i : ℕ)) •
          comapRingHom (faceHom A R (omitIdx f j) i).toRingHom (c (omitIdx (omitIdx f j) i))) =
      ∑ i : Fin (n + 2), ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ)) •
        comapRingHom ((faceHom A R f j).toRingHom.comp (faceHom A R (omitIdx f j) i).toRingHom)
          (c (omitIdx (omitIdx f j) i)) := by
    intro j
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, comapRingHom_comp]
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  refine sum_simplicial_zero (fun j i =>
    comapRingHom ((faceHom A R f j).toRingHom.comp (faceHom A R (omitIdx f j) i).toRingHom)
      (c (omitIdx (omitIdx f j) i))) ?_
  intro a b hab
  exact comap_cast_eq R (omitIdx_comm f a b hab) c _ _ (faceHom_comp_faceHom R f a b hab)

/-! ### Part B: Abstract averaging operator & Čech cohomology of char-0 fields -/

structure AvgOps where
  avgOp : ∀ (K : Type) [Field K] [Algebra ℚ K] (B : Type) [CommRing B] [Algebra ℚ B],
    LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ →ₗ[ℂ]
      LocallyConstant (PrimeSpectrum B) ℂ
  avgOp_includeRight : ∀ (K : Type) [Field K] [Algebra ℚ K] (B : Type) [CommRing B] [Algebra ℚ B]
      (g : LocallyConstant (PrimeSpectrum B) ℂ),
    avgOp K B (comapRingHom
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := B)).toRingHom g) = g
  avgOp_natural : ∀ (K : Type) [Field K] [Algebra ℚ K] (B B' : Type) [CommRing B] [Algebra ℚ B]
      [CommRing B'] [Algebra ℚ B'] (ψ : B →ₐ[ℚ] B')
      (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ),
    avgOp K B' (comapRingHom (Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ).toRingHom f) =
      comapRingHom ψ.toRingHom (avgOp K B f)

lemma primeSpectrum_nonempty_of_fields {K₁ K₂ : Type} [Field K₁] [Algebra ℚ K₁]
    [Field K₂] [Algebra ℚ K₂] : Nonempty (PrimeSpectrum (TensorProduct ℚ K₁ K₂)) := by
  have hnontriv : Nontrivial (TensorProduct ℚ K₁ K₂) := by
    let b1 := Module.Basis.ofVectorSpace ℚ K₁
    let b2 := b1.baseChange K₂
    have h1 : (1 : K₁) ≠ 0 := one_ne_zero
    let v : TensorProduct ℚ K₂ K₁ := (1 : K₂) ⊗ₜ[ℚ] (1 : K₁)
    have hv : v ≠ 0 := by
      intro h0
      have hrepr := congrArg b2.repr h0
      rw [map_zero] at hrepr
      have h10 : b1.repr (1 : K₁) = 0 := by
        ext i
        have hi := congrArg (fun f => f i) hrepr
        have hsum : v = ∑ j ∈ (b1.repr 1).support, (algebraMap ℚ K₂ ((b1.repr 1) j)) • b2 j := by
          have h1eq : (1 : K₁) = ∑ j ∈ (b1.repr 1).support, (b1.repr 1) j • b1 j := by
            conv_lhs => rw [← b1.linearCombination_repr 1]
            rw [Finsupp.linearCombination_apply, Finsupp.sum]
          dsimp [v]
          conv_lhs => rw [h1eq]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one,
            Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hi
        by_cases hmem : i ∈ (b1.repr 1).support
        · rw [Finset.sum_eq_single i] at hi
          · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b2.repr_self,
              Finsupp.single_eq_same, mul_one, Finsupp.coe_zero, Pi.zero_apply] at hi
            exact (algebraMap ℚ K₂).injective (hi.trans (map_zero _).symm)
          · intro j _ hji; simp [b2.repr_self, hji]
          · intro h; exact (h hmem).elim
        · exact Finsupp.notMem_support_iff.mp hmem
      exact h1 (b1.repr.injective (h10.trans (map_zero _).symm))
    exact ⟨⟨0, (Algebra.TensorProduct.comm ℚ K₂ K₁) v, fun h =>
      hv ((Algebra.TensorProduct.comm ℚ K₂ K₁).injective (h.symm.trans (map_zero _).symm))⟩⟩
  exact Ideal.exists_maximal (TensorProduct ℚ K₁ K₂) |>.elim fun M hM => ⟨⟨M, hM.isPrime⟩⟩

lemma locallyConstant_field_eq_const {K : Type} [Field K]
    (g : LocallyConstant (PrimeSpectrum K) ℂ) :
    g = LocallyConstant.const _ (g ⟨⊥, Ideal.isPrime_bot⟩) := by
  ext P
  have hP : P = ⟨⊥, Ideal.isPrime_bot⟩ :=
    PrimeSpectrum.ext (Ideal.eq_bot_of_prime P.asIdeal)
  rw [hP]
  rfl

lemma field_const_eq_of_d0_zero {I : Type} (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (c : CechCochain ℚ K 0) (i j : I) (h0 : cechDiff ℚ K 0 c ![i, j] = 0) :
    c (fun _ => j) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K j)) =
      c (fun _ => i) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K i)) := by
  rcases primeSpectrum_nonempty_of_fields (K₁ := K i) (K₂ := K j) with ⟨P0⟩
  let P : PrimeSpectrum (IterTensor ℚ K ![i, j]) := P0
  have hP := congrArg (fun g : LocallyConstant (PrimeSpectrum (IterTensor ℚ K ![i, j])) ℂ => g P) h0
  rw [cechDiff_eq_comapRingHom, Fin.sum_univ_two] at hP
  change (((-1 : ℂ) ^ (0 : ℕ)) • comapRingHom (faceHom ℚ K ![i, j] 0).toRingHom
        (c (omitIdx ![i, j] 0))) P +
      (((-1 : ℂ) ^ (1 : ℕ)) • comapRingHom (faceHom ℚ K ![i, j] 1).toRingHom
        (c (omitIdx ![i, j] 1))) P = 0 at hP
  have h1 : (((-1 : ℂ) ^ (0 : ℕ)) • comapRingHom (faceHom ℚ K ![i, j] 0).toRingHom
      (c (omitIdx ![i, j] 0))) P =
      c (fun _ => j) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K j)) := by
    have hc := locallyConstant_field_eq_const (K := K j) (c (omitIdx ![i, j] 0))
    change (1 : ℂ) * c (omitIdx ![i, j] 0) _ = _
    rw [one_mul, hc]
    rfl
  have h2 : (((-1 : ℂ) ^ (1 : ℕ)) • comapRingHom (faceHom ℚ K ![i, j] 1).toRingHom
      (c (omitIdx ![i, j] 1))) P =
      -(c (fun _ => i) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K i))) := by
    have hc := locallyConstant_field_eq_const (K := K i) (c (omitIdx ![i, j] 1))
    rw [pow_one]
    change (-1 : ℂ) * c (omitIdx ![i, j] 1) _ = _
    rw [hc]
    change (-1 : ℂ) * c (fun _ => i) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K i)) = _
    ring
  rw [h1, h2] at hP
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hP)

/-- Full ordered Čech cohomology of any nonempty family of char-0 fields is trivial. -/
lemma hasTrivialCechCohomology_fields (ops : AvgOps) {I : Type} [Nonempty I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] :
    HasTrivialCechCohomology ℚ K := by
  refine ⟨cechDiff_comp_cechDiff ℚ K, ?_, ?_⟩
  · intro c
    constructor
    · intro h0
      obtain ⟨a₀⟩ := ‹Nonempty I›
      refine ⟨c (fun _ => a₀) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K a₀)), fun f => ?_⟩
      have hf : f = (fun _ => f 0) := by funext k; fin_cases k; rfl
      rw [hf]
      have hconst := locallyConstant_field_eq_const (K := K (f 0)) (c (fun _ => f 0))
      have heq := field_const_eq_of_d0_zero K c a₀ (f 0)
        (by have := congrFun h0 ![a₀, f 0]; exact this)
      change c (fun _ => f 0) = LocallyConstant.const (PrimeSpectrum (K (f 0)))
        (c (fun _ => a₀) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K a₀)))
      exact hconst.trans (congrArg (LocallyConstant.const (PrimeSpectrum (K (f 0)))) heq)
    · rintro ⟨z, hz⟩
      funext f
      rw [cechDiff_eq_comapRingHom, Fin.sum_univ_two, hz, hz, comapRingHom_const,
        comapRingHom_const]
      ext P
      simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, LocallyConstant.coe_const, Function.const_apply, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, LocallyConstant.coe_zero, Pi.zero_apply]
      ring
  · intro n c hc
    obtain ⟨a₀⟩ := ‹Nonempty I›
    let b : CechCochain ℚ K n := fun g =>
      ops.avgOp (K a₀) (IterTensor ℚ K g) (c (Fin.cons a₀ g))
    refine ⟨b, ?_⟩
    funext f
    have h0 : cechDiff ℚ K (n + 1) c (Fin.cons a₀ f) = 0 := by
      have := congrFun hc (Fin.cons a₀ f); exact this
    let φ : LocallyConstant (PrimeSpectrum (IterTensor ℚ K (Fin.cons a₀ f))) ℂ →ₗ[ℂ]
        LocallyConstant (PrimeSpectrum (IterTensor ℚ K f)) ℂ :=
      ops.avgOp (K a₀) (IterTensor ℚ K f)
    have havg : φ (cechDiff ℚ K (n + 1) c (Fin.cons a₀ f)) = 0 := by
      rw [h0, map_zero]
    rw [cechDiff_eq_comapRingHom, Fin.sum_univ_succ, map_add] at havg
    have hterm0 : φ (((-1 : ℂ) ^ (0 : ℕ)) • comapRingHom (faceHom ℚ K (Fin.cons a₀ f) 0).toRingHom
        (c (omitIdx (Fin.cons a₀ f) 0))) = c f := by
      rw [pow_zero, one_smul]
      exact ops.avgOp_includeRight (K a₀) (IterTensor ℚ K f) (c f)
    have htail : φ (∑ j : Fin (n + 2), ((-1 : ℂ) ^ ((j.succ : Fin (n + 3)) : ℕ)) •
        comapRingHom (faceHom ℚ K (Fin.cons a₀ f) j.succ).toRingHom
          (c (omitIdx (Fin.cons a₀ f) j.succ))) = -(cechDiff ℚ K n b f) := by
      rw [cechDiff_eq_comapRingHom, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Fin.val_succ, pow_succ, mul_comm _ (-1 : ℂ), ← neg_eq_neg_one_mul, neg_smul]
      congr 1
      change ((-1 : ℂ) ^ (j : ℕ)) • ops.avgOp (K a₀) (IterTensor ℚ K f)
          (comapRingHom (Algebra.TensorProduct.map (AlgHom.id ℚ (K a₀)) (faceHom ℚ K f j)).toRingHom
            (c (Fin.cons a₀ (omitIdx f j)))) =
          ((-1 : ℂ) ^ (j : ℕ)) • comapRingHom (faceHom ℚ K f j).toRingHom
            (ops.avgOp (K a₀) (IterTensor ℚ K (omitIdx f j)) (c (Fin.cons a₀ (omitIdx f j))))
      exact congrArg (((-1 : ℂ) ^ (j : ℕ)) • ·)
        (ops.avgOp_natural (K a₀) _ _ (faceHom ℚ K f j) (c (Fin.cons a₀ (omitIdx f j))))
    rw [Fin.val_zero, hterm0, htail] at havg
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact havg)).symm

/-! ### Part C: Parameterized Čech complex & Strictly-increasing Čech cohomology -/

abbrev IterTensorY {I : Type} (K : I → Type) [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] {n : ℕ} (f : Fin (n + 1) → I) : Type :=
  TensorProduct ℚ Y (IterTensor ℚ K f)

noncomputable def faceHomY {I : Type} (K : I → Type) [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] {n : ℕ} (f : Fin (n + 2) → I) (j : Fin (n + 2)) :
    IterTensorY K Y (omitIdx f j) →ₐ[ℚ] IterTensorY K Y f :=
  Algebra.TensorProduct.map (AlgHom.id ℚ Y) (faceHom ℚ K f j)

abbrev CechCochainY {I : Type} (K : I → Type) [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] (n : ℕ) : Type :=
  ∀ f : Fin (n + 1) → I, LocallyConstant (PrimeSpectrum (IterTensorY K Y f)) ℂ

noncomputable def cechDiffY {I : Type} (K : I → Type) [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] (n : ℕ)
    (c : CechCochainY K Y n) : CechCochainY K Y (n + 1) :=
  fun f =>
    ∑ j : Fin (n + 2),
      ((-1 : ℂ) ^ (j : ℕ)) •
        comapRingHom (faceHomY K Y f j).toRingHom (c (omitIdx f j))

lemma cechDiffY_comp_cechDiffY {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    (n : ℕ) (c : CechCochainY K Y n) :
    cechDiffY K Y (n + 1) (cechDiffY K Y n c) = 0 := by
  funext f
  change ∑ j : Fin (n + 3), ((-1 : ℂ) ^ (j : ℕ)) •
      comapRingHom (faceHomY K Y f j).toRingHom
        (∑ i : Fin (n + 2), ((-1 : ℂ) ^ (i : ℕ)) •
          comapRingHom (faceHomY K Y (omitIdx f j) i).toRingHom (c (omitIdx (omitIdx f j) i))) = 0
  have h1 : ∀ j : Fin (n + 3),
      ((-1 : ℂ) ^ (j : ℕ)) • comapRingHom (faceHomY K Y f j).toRingHom
        (∑ i : Fin (n + 2), ((-1 : ℂ) ^ (i : ℕ)) •
          comapRingHom (faceHomY K Y (omitIdx f j) i).toRingHom (c (omitIdx (omitIdx f j) i))) =
      ∑ i : Fin (n + 2), ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ)) •
        comapRingHom ((faceHomY K Y f j).toRingHom.comp (faceHomY K Y (omitIdx f j) i).toRingHom)
          (c (omitIdx (omitIdx f j) i)) := by
    intro j
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, comapRingHom_comp]
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  refine sum_simplicial_zero (fun j i =>
    comapRingHom ((faceHomY K Y f j).toRingHom.comp (faceHomY K Y (omitIdx f j) i).toRingHom)
      (c (omitIdx (omitIdx f j) i))) ?_
  intro a b hab
  have hcast : ∀ {g₁ g₂ : Fin (n + 1) → I} (h : g₁ = g₂)
      (φ₁ : IterTensorY K Y g₁ →+* IterTensorY K Y f)
      (φ₂ : IterTensorY K Y g₂ →+* IterTensorY K Y f)
      (_ : ∀ z, φ₁ z = φ₂ (h ▸ z)),
      comapRingHom φ₁ (c g₁) = comapRingHom φ₂ (c g₂) := by
    rintro _ _ rfl φ₁ φ₂ hφ
    exact comapRingHom_eq hφ (c _)
  refine hcast (omitIdx_comm f a b hab) _ _ fun z => ?_
  have hface := faceHom_comp_faceHom (A := ℚ) K f a b hab
  have hstep : ∀ {g₁ g₂ : Fin (n + 1) → I} (h : g₁ = g₂)
      (ψ₁ : IterTensor ℚ K g₁ →ₐ[ℚ] IterTensor ℚ K f)
      (ψ₂ : IterTensor ℚ K g₂ →ₐ[ℚ] IterTensor ℚ K f)
      (_ : ∀ x, ψ₁ x = ψ₂ (h ▸ x)) (w : TensorProduct ℚ Y (IterTensor ℚ K g₁)),
      Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ₁ w =
      Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ₂ (h ▸ w) := by
    rintro _ _ rfl ψ₁ ψ₂ hψ w
    have : ψ₁ = ψ₂ := AlgHom.ext hψ
    rw [this]
  have h1 : ∀ w, (faceHomY K Y f b.succ) ((faceHomY K Y (omitIdx f b.succ) a) w) =
      Algebra.TensorProduct.map (AlgHom.id ℚ Y)
        ((faceHom ℚ K f b.succ).comp (faceHom ℚ K (omitIdx f b.succ) a)) w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y x =>
      change (Algebra.TensorProduct.map (AlgHom.id ℚ Y) (faceHom ℚ K f b.succ))
        ((Algebra.TensorProduct.map (AlgHom.id ℚ Y)
          (faceHom ℚ K (omitIdx f b.succ) a)) (y ⊗ₜ[ℚ] x)) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul]
      rfl
    | add u v hu hv => simp [map_add, hu, hv]
  have h2 : ∀ w, (faceHomY K Y f a.castSucc) ((faceHomY K Y (omitIdx f a.castSucc) b) w) =
      Algebra.TensorProduct.map (AlgHom.id ℚ Y)
        ((faceHom ℚ K f a.castSucc).comp (faceHom ℚ K (omitIdx f a.castSucc) b)) w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y x =>
      change (Algebra.TensorProduct.map (AlgHom.id ℚ Y) (faceHom ℚ K f a.castSucc))
        ((Algebra.TensorProduct.map (AlgHom.id ℚ Y)
          (faceHom ℚ K (omitIdx f a.castSucc) b)) (y ⊗ₜ[ℚ] x)) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul]
      rfl
    | add u v hu hv => simp [map_add, hu, hv]
  change (faceHomY K Y f b.succ) ((faceHomY K Y (omitIdx f b.succ) a) z) =
    (faceHomY K Y f a.castSucc)
      ((faceHomY K Y (omitIdx f a.castSucc) b) (omitIdx_comm f a b hab ▸ z))
  rw [h1 z, h2]
  exact hstep (omitIdx_comm f a b hab) _ _ hface z

/-- `K ⊗ (Y ⊗ B) ≃ₐ[ℚ] Y ⊗ (K ⊗ B)`. -/
noncomputable def leftCommAlg (Y K B : Type) [CommRing Y] [Algebra ℚ Y]
    [CommRing K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B] :
    TensorProduct ℚ K (TensorProduct ℚ Y B) ≃ₐ[ℚ] TensorProduct ℚ Y (TensorProduct ℚ K B) :=
  ((Algebra.TensorProduct.assoc ℚ ℚ ℚ K Y B).symm.trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm ℚ K Y)
      (AlgEquiv.refl : B ≃ₐ[ℚ] B))).trans
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y K B)

/-- Averaging out the middle factor `K` from `Y ⊗ (K ⊗ B) → Y ⊗ B`. -/
noncomputable def avgLeft (ops : AvgOps) (Y K B : Type) [CommRing Y] [Algebra ℚ Y]
    [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B] :
    LocallyConstant (PrimeSpectrum (TensorProduct ℚ Y (TensorProduct ℚ K B))) ℂ →ₗ[ℂ]
      LocallyConstant (PrimeSpectrum (TensorProduct ℚ Y B)) ℂ :=
  (ops.avgOp K (TensorProduct ℚ Y B)).comp (comapRingHom (leftCommAlg Y K B).symm.toRingHom)

lemma avgLeft_includeRight (ops : AvgOps) (Y K B : Type) [CommRing Y] [Algebra ℚ Y]
    [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B]
    (g : LocallyConstant (PrimeSpectrum (TensorProduct ℚ Y B)) ℂ) :
    avgLeft ops Y K B (comapRingHom (Algebra.TensorProduct.map (AlgHom.id ℚ Y)
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := B))).toRingHom g) = g := by
  dsimp only [avgLeft, LinearMap.comp_apply]
  rw [← comapRingHom_comp]
  have hcomp : ∀ x, ((leftCommAlg Y K B).symm.toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ Y)
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := B))).toRingHom) x =
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := K)
        (B := TensorProduct ℚ Y B)).toRingHom x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y b =>
      change (leftCommAlg Y K B).symm (y ⊗ₜ[ℚ] ((1 : K) ⊗ₜ[ℚ] b)) = (1 : K) ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] b)
      simp [leftCommAlg]
    | add u v hu hv =>
      simp only [RingHom.comp_apply, map_add] at hu hv ⊢
      rw [hu, hv]
  rw [comapRingHom_eq hcomp]
  exact ops.avgOp_includeRight K (TensorProduct ℚ Y B) g

lemma avgLeft_natural (ops : AvgOps) (Y K B B' : Type) [CommRing Y] [Algebra ℚ Y]
    [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
    (ψ : B →ₐ[ℚ] B')
    (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ Y (TensorProduct ℚ K B))) ℂ) :
    avgLeft ops Y K B' (comapRingHom (Algebra.TensorProduct.map (AlgHom.id ℚ Y)
      (Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ)).toRingHom f) =
    comapRingHom (Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ).toRingHom
      (avgLeft ops Y K B f) := by
  dsimp only [avgLeft, LinearMap.comp_apply]
  rw [← comapRingHom_comp]
  have hcomp : ∀ x, ((leftCommAlg Y K B').symm.toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ Y)
        (Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ)).toRingHom) x =
      ((Algebra.TensorProduct.map (AlgHom.id ℚ K)
        (Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ)).toRingHom.comp
        (leftCommAlg Y K B).symm.toRingHom) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul k b =>
        change (leftCommAlg Y K B').symm (y ⊗ₜ[ℚ] (k ⊗ₜ[ℚ] ψ b)) =
          (Algebra.TensorProduct.map (AlgHom.id ℚ K)
            (Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ))
            ((leftCommAlg Y K B).symm (y ⊗ₜ[ℚ] (k ⊗ₜ[ℚ] b)))
        simp [leftCommAlg]
      | add z1 z2 hz1 hz2 =>
        simp only [RingHom.comp_apply, TensorProduct.tmul_add, map_add] at hz1 hz2 ⊢
        rw [hz1, hz2]
    | add u v hu hv =>
      simp only [RingHom.comp_apply, map_add] at hu hv ⊢
      rw [hu, hv]
  rw [comapRingHom_eq hcomp, comapRingHom_comp]
  exact ops.avgOp_natural K (TensorProduct ℚ Y B) (TensorProduct ℚ Y B')
    (Algebra.TensorProduct.map (AlgHom.id ℚ Y) ψ) _

/-- Averaging out the right factor `K` from `Z ⊗ K → Z`. -/
noncomputable def avgRight (ops : AvgOps) (Z K : Type) [CommRing Z] [Algebra ℚ Z]
    [Field K] [Algebra ℚ K] :
    LocallyConstant (PrimeSpectrum (TensorProduct ℚ Z K)) ℂ →ₗ[ℂ]
      LocallyConstant (PrimeSpectrum Z) ℂ :=
  (ops.avgOp K Z).comp (comapRingHom (Algebra.TensorProduct.comm ℚ Z K).toRingHom)

lemma avgRight_includeLeft (ops : AvgOps) (Z K : Type) [CommRing Z] [Algebra ℚ Z]
    [Field K] [Algebra ℚ K] (g : LocallyConstant (PrimeSpectrum Z) ℂ) :
    avgRight ops Z K (comapRingHom
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := Z) (B := K)).toRingHom g) = g := by
  dsimp only [avgRight, LinearMap.comp_apply]
  rw [← comapRingHom_comp]
  have hcomp : ∀ z, ((Algebra.TensorProduct.comm ℚ Z K).toRingHom.comp
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := Z) (B := K)).toRingHom) z =
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := Z)).toRingHom z :=
    fun _ => rfl
  rw [comapRingHom_eq hcomp]
  exact ops.avgOp_includeRight K Z g

lemma avgRight_natural (ops : AvgOps) (Z Z' K : Type) [CommRing Z] [Algebra ℚ Z]
    [CommRing Z'] [Algebra ℚ Z'] [Field K] [Algebra ℚ K] (ψ : Z →ₐ[ℚ] Z')
    (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ Z K)) ℂ) :
    avgRight ops Z' K (comapRingHom (Algebra.TensorProduct.map ψ (AlgHom.id ℚ K)).toRingHom f) =
      comapRingHom ψ.toRingHom (avgRight ops Z K f) := by
  dsimp only [avgRight, LinearMap.comp_apply]
  rw [← comapRingHom_comp]
  have hcomp : ∀ x, ((Algebra.TensorProduct.comm ℚ Z' K).toRingHom.comp
      (Algebra.TensorProduct.map ψ (AlgHom.id ℚ K)).toRingHom) x =
      ((Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ).toRingHom.comp
        (Algebra.TensorProduct.comm ℚ Z K).toRingHom) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z k => simp
    | add u v hu hv =>
      simp only [RingHom.comp_apply, map_add] at hu hv ⊢
      rw [hu, hv]
  rw [comapRingHom_eq hcomp, comapRingHom_comp]
  exact ops.avgOp_natural K Z Z' ψ _

/-- `Y ⊗ (A ⊗ (B ⊗ C)) ≃ₐ[ℚ] (Y ⊗ (A ⊗ B)) ⊗ C`. -/
noncomputable def tripleAssoc (Y A B C : Type) [CommRing Y] [Algebra ℚ Y]
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing C] [Algebra ℚ C] :
    TensorProduct ℚ Y (TensorProduct ℚ A (TensorProduct ℚ B C)) ≃ₐ[ℚ]
      TensorProduct ℚ (TensorProduct ℚ Y (TensorProduct ℚ A B)) C :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : Y ≃ₐ[ℚ] Y)
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ A B C).symm).trans
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (TensorProduct ℚ A B) C).symm

lemma tripleAssoc_tmul {Y A B C : Type} [CommRing Y] [Algebra ℚ Y]
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing C] [Algebra ℚ C]
    (y : Y) (a : A) (b : B) (c : C) :
    tripleAssoc Y A B C (y ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c))) = (y ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b)) ⊗ₜ[ℚ] c := by
  simp [tripleAssoc]

/-- Pullback isomorphism of iterated tensor products along an index map `ι : J → I`. -/
noncomputable def iterTensorPullback (A : Type) [CommRing A] {I J : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (ι : J → I) :
    ∀ {k : ℕ} (g : Fin (k + 1) → J),
      IterTensor A R (fun i => ι (g i)) ≃ₐ[A] IterTensor A (fun j => R (ι j)) g
  | 0, _ => AlgEquiv.refl
  | _ + 1, g =>
      Algebra.TensorProduct.congr (AlgEquiv.refl : R (ι (g 0)) ≃ₐ[A] R (ι (g 0)))
        (iterTensorPullback A R ι (fun i => g i.succ))

lemma iterTensorPullback_faceHom (A : Type) [CommRing A] {I J : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (ι : J → I) :
    ∀ {k : ℕ} (f : Fin (k + 2) → J) (j : Fin (k + 2))
      (x : IterTensor A R (omitIdx (fun i => ι (f i)) j)),
      iterTensorPullback A R ι f (faceHom A R (fun i => ι (f i)) j x) =
      faceHom A (fun j => R (ι j)) f j
        (iterTensorPullback A R ι (omitIdx f j) (castIter R (omitIdx_comp ι f j) x))
  | 0, f, j, x => by
    fin_cases j <;> rfl
  | k + 1, f, j, x => by
    revert x
    refine Fin.cases ?_ ?_ j
    · intro x
      have hx : castIter R (omitIdx_comp ι f 0) x = x := rfl
      rw [hx]
      exact Algebra.TensorProduct.map_tmul
        ((AlgEquiv.refl : R (ι (f 0)) ≃ₐ[A] R (ι (f 0))).toAlgHom)
        (iterTensorPullback A R ι (fun i => f i.succ)).toAlgHom 1 x
    · intro j' x
      let fL : TensorProduct A (R (ι (f 0)))
          (IterTensor A R (omitIdx (fun i => ι (f i.succ)) j')) →ₐ[A]
          IterTensor A (fun j => R (ι j)) f :=
        (iterTensorPullback A R ι f).toAlgHom.comp (faceHom A R (fun i => ι (f i)) j'.succ)
      let fR : TensorProduct A (R (ι (f 0)))
          (IterTensor A R (fun i => ι (omitIdx (fun m => f m.succ) j' i))) →ₐ[A]
          IterTensor A (fun j => R (ι j)) f :=
        (faceHom A (fun j => R (ι j)) f j'.succ).comp
          (iterTensorPullback A R ι (omitIdx f j'.succ)).toAlgHom
      change fL x = fR (castIter R (omitIdx_comp ι f j'.succ) x)
      have hstep : ∀ z : TensorProduct A (R (ι (f 0)))
          (IterTensor A R (omitIdx (fun i => ι (f i.succ)) j')),
          fL z = fR (castIter R (omitIdx_comp ι f j'.succ) z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero =>
          exact (map_zero fL).trans ((congrArg fR (castIter_zero R _)).trans (map_zero fR)).symm
        | tmul r y =>
          have hct := castIter_tmul R (omitIdx_comp ι f j'.succ) rfl
            (omitIdx_comp ι (fun i => f i.succ) j') r y
          have hL1 : fL (r ⊗ₜ[A] y) = r ⊗ₜ[A] iterTensorPullback A R ι (fun i => f i.succ)
              (faceHom A R (fun i => ι (f i.succ)) j' y) := by
            change (Algebra.TensorProduct.congr (AlgEquiv.refl : R (ι (f 0)) ≃ₐ[A] R (ι (f 0)))
              (iterTensorPullback A R ι (fun i => f i.succ)))
              ((Algebra.TensorProduct.map (AlgHom.id A (R (ι (f 0))))
                (faceHom A R (fun i => ι (f i.succ)) j')) (r ⊗ₜ[A] y)) = _
            rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.congr_apply,
              Algebra.TensorProduct.map_tmul]
            rfl
          have hR1 : ∀ y', fR (r ⊗ₜ[A] y') =
              r ⊗ₜ[A] faceHom A (fun j => R (ι j)) (fun i => f i.succ) j'
              (iterTensorPullback A R ι (omitIdx (fun i => f i.succ) j') y') := fun y' => by
            change (Algebra.TensorProduct.map (AlgHom.id A (R (ι (f 0))))
              (faceHom A (fun j => R (ι j)) (fun i => f i.succ) j'))
              ((Algebra.TensorProduct.congr (AlgEquiv.refl : R (ι (f 0)) ≃ₐ[A] R (ι (f 0)))
                (iterTensorPullback A R ι (omitIdx (fun i => f i.succ) j'))) (r ⊗ₜ[A] y')) = _
            rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
              Algebra.TensorProduct.map_tmul]
            rfl
          have hR2 : fR (castIter R (omitIdx_comp ι f j'.succ) (r ⊗ₜ[A] y)) =
              r ⊗ₜ[A] faceHom A (fun j => R (ι j)) (fun i => f i.succ) j'
                (iterTensorPullback A R ι (omitIdx (fun i => f i.succ) j')
                  (castIter R (omitIdx_comp ι (fun i => f i.succ) j') y)) :=
            (congrArg fR hct).trans (hR1 _)
          exact hL1.trans ((congrArg (r ⊗ₜ[A] ·)
            (iterTensorPullback_faceHom A R ι (fun i => f i.succ) j' y)).trans hR2.symm)
        | add u v hu hv =>
          have hca := castIter_add R (omitIdx_comp ι f j'.succ) u v
          exact (map_add fL u v).trans
            ((congrArg₂ (· + ·) hu hv).trans ((map_add fR _ _).symm.trans (congrArg fR hca.symm)))
      exact hstep x

private lemma faceHom_three_two {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (a b c : I) (ka : K a) (kb : K b) :
    faceHom ℚ K ![a, b, c] 2 (ka ⊗ₜ[ℚ] kb) = ka ⊗ₜ[ℚ] (kb ⊗ₜ[ℚ] (1 : K c)) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ (K a))
    (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := K b) (B := K c)))
    (ka ⊗ₜ[ℚ] kb) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

private lemma faceHom_three_one {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (a b c : I) (ka : K a) (kc : K c) :
    faceHom ℚ K ![a, b, c] 1 (ka ⊗ₜ[ℚ] kc) = ka ⊗ₜ[ℚ] ((1 : K b) ⊗ₜ[ℚ] kc) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ (K a))
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := K b) (B := K c)))
    (ka ⊗ₜ[ℚ] kc) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

private lemma castIterY_zero {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    {k : ℕ} {g₁ g₂ : Fin (k + 1) → I} (h : g₁ = g₂) :
    (h ▸ (0 : IterTensorY K Y g₁) : IterTensorY K Y g₂) = 0 := by
  subst h; rfl

private lemma castIterY_add {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    {k : ℕ} {g₁ g₂ : Fin (k + 1) → I} (h : g₁ = g₂) (u v : IterTensorY K Y g₁) :
    (h ▸ (u + v) : IterTensorY K Y g₂) = (h ▸ u) + (h ▸ v) := by
  subst h; rfl

private lemma castIterY_two_tmul {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    {g₁ g₂ : Fin 2 → I} (h : g₁ = g₂) (h0 : g₁ 0 = g₂ 0) (h1 : g₁ 1 = g₂ 1)
    (y0 : Y) (a : K (g₁ 0)) (b : K (g₁ 1)) :
    (h ▸ (y0 ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b) : IterTensorY K Y g₁) : IterTensorY K Y g₂) =
      (y0 ⊗ₜ[ℚ] ((h0 ▸ a : K (g₂ 0)) ⊗ₜ[ℚ] (h1 ▸ b : K (g₂ 1))) : IterTensorY K Y g₂) := by
  subst h; rfl

private lemma castIterY_symm_cancel {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    {k : ℕ} {g₁ g₂ : Fin (k + 1) → I} (h : g₁ = g₂) (x : IterTensorY K Y g₂) :
    (h ▸ ((h.symm ▸ x : IterTensorY K Y g₁)) : IterTensorY K Y g₂) = x := by
  subst h; rfl

private lemma castIterY_eq_of_heq {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    {k : ℕ} {g₁ g₂ : Fin (k + 1) → I} (h : g₁ = g₂)
    (u : IterTensorY K Y g₁) (v : IterTensorY K Y g₂) (heq : HEq u v) :
    (h ▸ u : IterTensorY K Y g₂) = v := by
  subst h; exact eq_of_heq heq

private noncomputable def eTripleY {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y] (a b c : I) :
    IterTensorY K Y ![a, b, c] ≃ₐ[ℚ] TensorProduct ℚ (IterTensorY K Y ![a, b]) (K c) :=
  tripleAssoc Y (K a) (K b) (K c)

private lemma tripleAssoc_faceHomY_two {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y] (a b c : I)
    (ho2 : omitIdx ![a, b, c] 2 = ![a, b]) (w : IterTensorY K Y ![a, b]) :
    eTripleY K Y a b c (faceHomY K Y ![a, b, c] 2 (ho2.symm ▸ w)) =
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
        (A := IterTensorY K Y ![a, b]) (B := K c)) w := by
  have hL : ∀ u : IterTensorY K Y ![a, b],
      eTripleY K Y a b c (faceHomY K Y ![a, b, c] 2 (ho2.symm ▸ u)) =
        u ⊗ₜ[ℚ] (1 : K c) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [castIterY_zero K Y ho2.symm, map_zero, map_zero, TensorProduct.zero_tmul]
    | tmul y0 z0 =>
      induction z0 using TensorProduct.induction_on with
      | zero =>
        have htz : (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, b]) : IterTensorY K Y ![a, b]) = 0 :=
          TensorProduct.tmul_zero (IterTensor ℚ K ![a, b]) y0
        change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 2
            (ho2.symm ▸ (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, b]) : IterTensorY K Y ![a, b]))) =
          (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, b]) : IterTensorY K Y ![a, b]) ⊗ₜ[ℚ] (1 : K c)
        rw [htz, castIterY_zero K Y ho2.symm, map_zero, map_zero, TensorProduct.zero_tmul]
      | tmul ka kb =>
        let ka' : K (![a, b] 0) := ka
        let kb' : K (![a, b] 1) := kb
        change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 2
            (ho2.symm ▸ (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kb') : IterTensorY K Y ![a, b]))) =
          (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kb') : IterTensorY K Y ![a, b]) ⊗ₜ[ℚ] (1 : K c)
        rw [castIterY_two_tmul K Y ho2.symm rfl rfl y0 ka' kb']
        let ka'' : K (omitIdx ![a, b, c] 2 0) := ka'
        let kb'' : IterTensor ℚ K (fun k => omitIdx ![a, b, c] 2 k.succ) := kb'
        let z'' : IterTensor ℚ K (omitIdx ![a, b, c] 2) := ka'' ⊗ₜ[ℚ] kb''
        change eTripleY K Y a b c
          ((Algebra.TensorProduct.map (AlgHom.id ℚ Y) (faceHom ℚ K ![a, b, c] 2))
            (y0 ⊗ₜ[ℚ] z'')) =
          (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kb')) ⊗ₜ[ℚ] (1 : K c)
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        have hf2 : faceHom ℚ K ![a, b, c] 2 z'' =
            ka' ⊗ₜ[ℚ] (kb' ⊗ₜ[ℚ] (1 : K c)) := faceHom_three_two K a b c ka' kb'
        rw [hf2]
        exact tripleAssoc_tmul y0 ka' kb' 1
      | add z1 z2 hz1 hz2 =>
        have hta : (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, b]) + z2) : IterTensorY K Y ![a, b]) =
            (y0 ⊗ₜ[ℚ] (z1 : IterTensor ℚ K ![a, b]) : IterTensorY K Y ![a, b]) +
            (y0 ⊗ₜ[ℚ] (z2 : IterTensor ℚ K ![a, b]) : IterTensorY K Y ![a, b]) :=
          TensorProduct.tmul_add y0 z1 z2
        change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 2
            (ho2.symm ▸ (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, b]) + z2) :
              IterTensorY K Y ![a, b]))) =
          (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, b]) + z2) : IterTensorY K Y ![a, b]) ⊗ₜ[ℚ] (1 : K c)
        rw [hta, castIterY_add K Y ho2.symm, map_add, map_add, TensorProduct.add_tmul, hz1, hz2]
    | add u1 u2 hu1 hu2 =>
      rw [castIterY_add K Y ho2.symm, map_add, map_add, TensorProduct.add_tmul, hu1, hu2]
  exact hL w

private lemma tripleAssoc_faceHomY_one {I : Type} (K : I → Type) [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y] (a b c : I)
    (ho1 : omitIdx ![a, b, c] 1 = ![a, c]) (w : IterTensorY K Y ![a, c]) :
    eTripleY K Y a b c (faceHomY K Y ![a, b, c] 1 (ho1.symm ▸ w)) =
      (Algebra.TensorProduct.map (faceHomY K Y ![a, b] 1) (AlgHom.id ℚ (K c)))
        ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a) (K c)).symm w) := by
  let Z := TensorProduct ℚ Y (K a)
  let ψ : Z →ₐ[ℚ] IterTensorY K Y ![a, b] := faceHomY K Y ![a, b] 1
  let gR : IterTensorY K Y ![a, c] →ₐ[ℚ] TensorProduct ℚ (IterTensorY K Y ![a, b]) (K c) :=
    (Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K c))).comp
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a) (K c)).symm.toAlgHom
  change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 1 (ho1.symm ▸ w)) = gR w
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [castIterY_zero K Y ho1.symm, map_zero, map_zero, map_zero]
  | tmul y0 z0 =>
    induction z0 using TensorProduct.induction_on with
    | zero =>
      have htz : (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, c]) : IterTensorY K Y ![a, c]) = 0 :=
        TensorProduct.tmul_zero (IterTensor ℚ K ![a, c]) y0
      change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 1
          (ho1.symm ▸ (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, c]) : IterTensorY K Y ![a, c]))) =
        gR (y0 ⊗ₜ[ℚ] (0 : IterTensor ℚ K ![a, c]) : IterTensorY K Y ![a, c])
      rw [htz, castIterY_zero K Y ho1.symm, map_zero, map_zero, map_zero]
    | tmul ka kc =>
      let ka' : K (![a, c] 0) := ka
      let kc' : K (![a, c] 1) := kc
      change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 1
          (ho1.symm ▸ (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kc') : IterTensorY K Y ![a, c]))) =
        gR (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kc'))
      rw [castIterY_two_tmul K Y ho1.symm rfl rfl y0 ka' kc']
      let ka'' : K (omitIdx ![a, b, c] 1 0) := ka'
      let kc'' : IterTensor ℚ K (fun k => omitIdx ![a, b, c] 1 k.succ) := kc'
      let z'' : IterTensor ℚ K (omitIdx ![a, b, c] 1) := ka'' ⊗ₜ[ℚ] kc''
      change eTripleY K Y a b c
        ((Algebra.TensorProduct.map (AlgHom.id ℚ Y) (faceHom ℚ K ![a, b, c] 1))
          (y0 ⊗ₜ[ℚ] z'')) =
        (Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K c)))
          ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a) (K c)).symm (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] kc')))
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hf1 : faceHom ℚ K ![a, b, c] 1 z'' =
          ka' ⊗ₜ[ℚ] ((1 : K b) ⊗ₜ[ℚ] kc') := faceHom_three_one K a b c ka' kc'
      rw [hf1]
      have htr : eTripleY K Y a b c (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] ((1 : K b) ⊗ₜ[ℚ] kc'))) =
          (y0 ⊗ₜ[ℚ] (ka' ⊗ₜ[ℚ] (1 : K b))) ⊗ₜ[ℚ] kc' := tripleAssoc_tmul y0 ka' 1 kc'
      refine htr.trans ?_
      let ka0 : K a := ka'
      let kc0 : K c := kc'
      change (y0 ⊗ₜ[ℚ] (ka0 ⊗ₜ[ℚ] (1 : K b))) ⊗ₜ[ℚ] kc0 =
        (Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K c)))
          ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a) (K c)).symm (y0 ⊗ₜ[ℚ] (ka0 ⊗ₜ[ℚ] kc0)))
      rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change (y0 ⊗ₜ[ℚ] (ka0 ⊗ₜ[ℚ] (1 : K b))) ⊗ₜ[ℚ] kc0 =
        ((Algebra.TensorProduct.map (AlgHom.id ℚ Y)
          (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := K a) (B := K b)))
          (y0 ⊗ₜ[ℚ] ka0)) ⊗ₜ[ℚ] kc0
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    | add z1 z2 hz1 hz2 =>
      have hta : (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, c]) + z2) : IterTensorY K Y ![a, c]) =
          (y0 ⊗ₜ[ℚ] (z1 : IterTensor ℚ K ![a, c]) : IterTensorY K Y ![a, c]) +
          (y0 ⊗ₜ[ℚ] (z2 : IterTensor ℚ K ![a, c]) : IterTensorY K Y ![a, c]) :=
        TensorProduct.tmul_add y0 z1 z2
      change eTripleY K Y a b c (faceHomY K Y ![a, b, c] 1
          (ho1.symm ▸ (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, c]) + z2) : IterTensorY K Y ![a, c]))) =
        gR (y0 ⊗ₜ[ℚ] ((z1 : IterTensor ℚ K ![a, c]) + z2) : IterTensorY K Y ![a, c])
      rw [hta, castIterY_add K Y ho1.symm, map_add, map_add, map_add, hz1, hz2]
  | add u1 u2 hu1 hu2 =>
    rw [castIterY_add K Y ho1.symm, map_add, map_add, map_add, hu1, hu2]

/-- Averaging along the minimum index `a₀` reduces any strict `(n + 1)`-cocycle to one that
vanishes on all strictly-increasing tuples starting above `a₀`. -/
private lemma strict_reduce_min (ops : AvgOps) {I : Type} [LinearOrder I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] (a₀ : I) (n : ℕ)
    (c : CechCochainY K Y (n + 1))
    (hc : ∀ f, StrictMono f → cechDiffY K Y (n + 1) c f = 0) :
    ∃ b₁ : CechCochainY K Y n,
      (∀ f, StrictMono f → cechDiffY K Y (n + 1) (fun g => c g - cechDiffY K Y n b₁ g) f = 0) ∧
      (∀ f : Fin (n + 2) → I, StrictMono f → a₀ < f 0 → c f - cechDiffY K Y n b₁ f = 0) := by
  classical
  let b₁ : CechCochainY K Y n := fun g =>
    if a₀ < g 0 then avgLeft ops Y (K a₀) (IterTensor ℚ K g) (c (Fin.cons a₀ g)) else 0
  refine ⟨b₁, ?_, ?_⟩
  · intro f hf
    have hsub : cechDiffY K Y (n + 1) (fun g => c g - cechDiffY K Y n b₁ g) f =
        cechDiffY K Y (n + 1) c f - cechDiffY K Y (n + 1) (cechDiffY K Y n b₁) f := by
      dsimp only [cechDiffY]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, smul_sub]
    rw [hsub, hc f hf, cechDiffY_comp_cechDiffY, Pi.zero_apply, sub_zero]
  · intro f hf hgt
    have hcons_sm : StrictMono (Fin.cons a₀ f) := by
      intro u v huv
      revert huv
      refine Fin.cases ?_ ?_ u
      · refine Fin.cases ?_ ?_ v
        · intro huv; exact (lt_irrefl _ huv).elim
        · intro v' _; exact lt_of_lt_of_le hgt (hf.monotone (Fin.zero_le v'))
      · intro u'
        refine Fin.cases ?_ ?_ v
        · intro huv; exact (not_lt_of_ge (Fin.zero_le _) huv).elim
        · intro v' huv; exact hf (Fin.succ_lt_succ_iff.mp huv)
    have h0 : cechDiffY K Y (n + 1) c (Fin.cons a₀ f) = 0 := hc (Fin.cons a₀ f) hcons_sm
    let φ : LocallyConstant (PrimeSpectrum (IterTensorY K Y (Fin.cons a₀ f))) ℂ →ₗ[ℂ]
        LocallyConstant (PrimeSpectrum (IterTensorY K Y f)) ℂ :=
      avgLeft ops Y (K a₀) (IterTensor ℚ K f)
    have havg : φ (cechDiffY K Y (n + 1) c (Fin.cons a₀ f)) = 0 := by
      rw [h0, map_zero]
    dsimp only [cechDiffY] at havg
    rw [Fin.sum_univ_succ, map_add] at havg
    have hterm0 : φ (((-1 : ℂ) ^ (0 : ℕ)) •
        comapRingHom (faceHomY K Y (Fin.cons a₀ f) 0).toRingHom
          (c (omitIdx (Fin.cons a₀ f) 0))) = c f := by
      rw [pow_zero, one_smul]
      exact avgLeft_includeRight ops Y (K a₀) (IterTensor ℚ K f) (c f)
    have htail : φ (∑ j : Fin (n + 2), ((-1 : ℂ) ^ ((j.succ : Fin (n + 3)) : ℕ)) •
        comapRingHom (faceHomY K Y (Fin.cons a₀ f) j.succ).toRingHom
          (c (omitIdx (Fin.cons a₀ f) j.succ))) = -(cechDiffY K Y n b₁ f) := by
      dsimp only [cechDiffY]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Fin.val_succ, pow_succ, mul_comm _ (-1 : ℂ), ← neg_eq_neg_one_mul, neg_smul]
      congr 1
      have hgt_j : a₀ < omitIdx f j 0 := by
        rw [omitIdx_eq_succAbove]
        exact lt_of_lt_of_le hgt (hf.monotone (Fin.zero_le _))
      dsimp only [b₁]
      rw [if_pos hgt_j]
      congr 1
      exact avgLeft_natural ops Y (K a₀) (IterTensor ℚ K (omitIdx f j))
        (IterTensor ℚ K f) (faceHom ℚ K f j) (c (Fin.cons a₀ (omitIdx f j)))
    rw [Fin.val_zero, hterm0, htail] at havg
    rw [sub_eq_add_neg]
    exact havg

/-- Base case (`n = 0`) of inductive exactness of the strictly-increasing parameterized Čech
complex. -/
private lemma strict_exactY_zero (ops : AvgOps) {I : Type} [LinearOrder I] [WellFoundedLT I]
    [NoMaxOrder I] [Nonempty I] (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y] (c : CechCochainY K Y 1)
    (hc : ∀ f, StrictMono f → cechDiffY K Y 1 c f = 0) :
    ∃ b : CechCochainY K Y 0, ∀ f, StrictMono f → cechDiffY K Y 0 b f = c f := by
    classical
    let a₀ : I := WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty
    have ha₀ : ∀ i : I, a₀ ≤ i := fun i =>
      not_lt.mp (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ i))
    rcases strict_reduce_min ops K Y a₀ 0 c hc with ⟨b₁, hc'_cocycle, hc'_zero_gt⟩
    let c' : CechCochainY K Y 1 := fun f => c f - cechDiffY K Y 0 b₁ f
    -- Now `c' f = 0` for all `StrictMono f` with `a₀ < f 0`.
    let Z := TensorProduct ℚ Y (K a₀)
    let ePair : ∀ x : I, IterTensorY K Y ![a₀, x] ≃ₐ[ℚ] TensorProduct ℚ Z (K x) := fun x =>
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a₀) (K x)).symm
    let hVal : ∀ x : I, LocallyConstant (PrimeSpectrum Z) ℂ := fun x =>
      avgRight ops Z (K x) (comapRingHom (ePair x).toRingHom (c' ![a₀, x]))
    have hpair_eq : ∀ (x y : I), a₀ < x → x < y →
        c' ![a₀, x] = comapRingHom (faceHomY K Y ![a₀, x] 1).toRingHom (hVal y) := by
      intro x y hax hxy
      have hsm : StrictMono ![a₀, x, y] := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact (lt_irrefl _ huv).elim |
          exact (not_lt_of_ge (by decide) huv).elim | exact hax | exact hxy | exact lt_trans hax hxy
      have h0 : cechDiffY K Y 1 c' ![a₀, x, y] = 0 := hc'_cocycle ![a₀, x, y] hsm
      have hxy_sm : StrictMono ![x, y] := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact (lt_irrefl _ huv).elim |
          exact (not_lt_of_ge (by decide) huv).elim | exact hxy
      have hc'xy : c' (omitIdx ![a₀, x, y] 0) = 0 := by
        have heq : omitIdx ![a₀, x, y] 0 = ![x, y] := by funext k; fin_cases k <;> rfl
        rw [heq]; exact hc'_zero_gt ![x, y] hxy_sm hax
      have h2eq : comapRingHom (faceHomY K Y ![a₀, x, y] 2).toRingHom (c' (omitIdx ![a₀, x, y] 2)) =
          comapRingHom (faceHomY K Y ![a₀, x, y] 1).toRingHom (c' (omitIdx ![a₀, x, y] 1)) := by
        dsimp only [cechDiffY] at h0
        rw [Fin.sum_univ_three, hc'xy, map_zero, smul_zero, zero_add] at h0
        simp only [Fin.val_one, pow_one, Fin.val_two, show (-1 : ℂ) ^ 2 = 1 by norm_num,
          one_smul, neg_one_smul] at h0
        exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans ((add_comm _ _).trans h0))
      have ho2 : omitIdx ![a₀, x, y] 2 = ![a₀, x] := by funext k; fin_cases k <;> rfl
      have ho1 : omitIdx ![a₀, x, y] 1 = ![a₀, y] := by funext k; fin_cases k <;> rfl
      let eTriple : IterTensorY K Y ![a₀, x, y] ≃ₐ[ℚ]
          TensorProduct ℚ (IterTensorY K Y ![a₀, x]) (K y) :=
        eTripleY K Y a₀ x y
      have havg_eq := congrArg (fun g => avgRight ops (IterTensorY K Y ![a₀, x]) (K y)
        (comapRingHom eTriple.toRingHom g)) h2eq
      -- LHS reduces to `c' ![a₀, x]` via `avgRight_includeLeft`
      have hLHS : avgRight ops (IterTensorY K Y ![a₀, x]) (K y)
          (comapRingHom eTriple.toRingHom
            (comapRingHom (faceHomY K Y ![a₀, x, y] 2).toRingHom (c' (omitIdx ![a₀, x, y] 2)))) =
          c' ![a₀, x] := by
        rw [← comapRingHom_comp]
        have hstepL : ∀ {g : Fin 2 → I} (hg : g = ![a₀, x])
            (φ : IterTensorY K Y g →+* TensorProduct ℚ (IterTensorY K Y ![a₀, x]) (K y))
            (_ : ∀ w : IterTensorY K Y ![a₀, x],
              φ (hg.symm ▸ w) = (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
                (A := IterTensorY K Y ![a₀, x]) (B := K y)).toRingHom w),
            comapRingHom φ (c' g) = comapRingHom (Algebra.TensorProduct.includeLeft (R := ℚ)
              (S := ℚ) (A := IterTensorY K Y ![a₀, x]) (B := K y)).toRingHom (c' ![a₀, x]) := by
          rintro _ rfl φ hφ
          exact comapRingHom_eq hφ (c' ![a₀, x])
        have hcompL : comapRingHom (eTriple.toRingHom.comp (faceHomY K Y ![a₀, x, y] 2).toRingHom)
            (c' (omitIdx ![a₀, x, y] 2)) =
            comapRingHom (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
              (A := IterTensorY K Y ![a₀, x]) (B := K y)).toRingHom (c' ![a₀, x]) :=
          hstepL ho2 _ fun w => tripleAssoc_faceHomY_two K Y a₀ x y ho2 w
        rw [hcompL]
        exact avgRight_includeLeft ops (IterTensorY K Y ![a₀, x]) (K y) (c' ![a₀, x])
      -- RHS reduces to `comapRingHom (faceHomY K Y ![a₀, x] 1) (hVal y)` via `avgRight_natural`
      have hRHS : avgRight ops (IterTensorY K Y ![a₀, x]) (K y)
          (comapRingHom eTriple.toRingHom
            (comapRingHom (faceHomY K Y ![a₀, x, y] 1).toRingHom (c' (omitIdx ![a₀, x, y] 1)))) =
          comapRingHom (faceHomY K Y ![a₀, x] 1).toRingHom (hVal y) := by
        rw [← comapRingHom_comp]
        let ψ : Z →ₐ[ℚ] IterTensorY K Y ![a₀, x] := faceHomY K Y ![a₀, x] 1
        have hstepR : ∀ {g : Fin 2 → I} (hg : g = ![a₀, y])
            (φ : IterTensorY K Y g →+* TensorProduct ℚ (IterTensorY K Y ![a₀, x]) (K y))
            (_ : ∀ w : IterTensorY K Y ![a₀, y],
              φ (hg.symm ▸ w) = ((Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K y))).toRingHom.comp
                (ePair y).toRingHom) w),
            comapRingHom φ (c' g) =
              comapRingHom ((Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K y))).toRingHom.comp
              (ePair y).toRingHom) (c' ![a₀, y]) := by
          rintro _ rfl φ hφ
          exact comapRingHom_eq hφ (c' ![a₀, y])
        have hcompR : comapRingHom (eTriple.toRingHom.comp (faceHomY K Y ![a₀, x, y] 1).toRingHom)
            (c' (omitIdx ![a₀, x, y] 1)) =
            comapRingHom ((Algebra.TensorProduct.map ψ (AlgHom.id ℚ (K y))).toRingHom.comp
              (ePair y).toRingHom) (c' ![a₀, y]) :=
          hstepR ho1 _ fun w => tripleAssoc_faceHomY_one K Y a₀ x y ho1 w
        rw [hcompR, comapRingHom_comp]
        exact avgRight_natural ops Z (IterTensorY K Y ![a₀, x]) (K y) ψ _
      rw [hLHS, hRHS] at havg_eq
      exact havg_eq
    have hh_const : ∀ x y : I, a₀ < x → x < y → hVal x = hVal y := by
      intro x y hax hxy
      dsimp only [hVal]
      rw [hpair_eq x y hax hxy]
      let f1 : Z →+* IterTensorY K Y ![a₀, x] := (faceHomY K Y ![a₀, x] 1).toRingHom
      change avgRight ops Z (K x) (comapRingHom (ePair x).toRingHom (comapRingHom f1 (hVal y))) =
        hVal y
      rw [← comapRingHom_comp]
      have hcomp : ∀ w, ((ePair x).toRingHom.comp f1) w =
          (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := Z)
            (B := K x)).toRingHom w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y0 ka =>
          change (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a₀) (K x)).symm
            (y0 ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] (1 : K x))) = (y0 ⊗ₜ[ℚ] ka) ⊗ₜ[ℚ] (1 : K x)
          simp only [Algebra.TensorProduct.assoc_symm_tmul]
        | add u v hu hv =>
          simp only [RingHom.comp_apply, map_add] at hu hv ⊢
          rw [hu, hv]
      rw [comapRingHom_eq hcomp]
      exact avgRight_includeLeft ops Z (K x) (hVal y)
    rcases exists_gt a₀ with ⟨x₀, hx₀⟩
    have hc'_eq_x0 : ∀ x : I, a₀ < x →
        c' ![a₀, x] = comapRingHom (faceHomY K Y ![a₀, x] 1).toRingHom (hVal x₀) := by
      intro x hax
      rcases exists_gt (max x₀ x) with ⟨y, hy⟩
      have hx0y : x₀ < y := lt_of_le_of_lt (le_max_left _ _) hy
      have hxy : x < y := lt_of_le_of_lt (le_max_right _ _) hy
      rw [hpair_eq x y hax hxy, ← hh_const x₀ y hx₀ hx0y]
    let mkB2_0 : ∀ (g : Fin 1 → I), g 0 = a₀ →
        LocallyConstant (PrimeSpectrum (IterTensorY K Y g)) ℂ := fun g h =>
      -((funext (Fin.cases h.symm (fun i => i.elim0)) : (fun _ : Fin 1 => a₀) = g) ▸
        (hVal x₀ : LocallyConstant (PrimeSpectrum (IterTensorY K Y (fun _ : Fin 1 => a₀))) ℂ))
    let b₂ : CechCochainY K Y 0 := fun g =>
      if h : g 0 = a₀ then mkB2_0 g h else 0
    refine ⟨fun g => b₁ g + b₂ g, ?_⟩
    intro f hf
    have hadd : cechDiffY K Y 0 (fun g => b₁ g + b₂ g) f =
        cechDiffY K Y 0 b₁ f + cechDiffY K Y 0 b₂ f := by
      dsimp only [cechDiffY]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, smul_add]
    rw [hadd]
    have hb2_eq : cechDiffY K Y 0 b₂ f = c' f := by
      rcases eq_or_lt_of_le (ha₀ (f 0)) with heq0 | hgt0
      · have hf_eq : f = ![a₀, f 1] := by
          funext k; fin_cases k
          · exact heq0.symm
          · rfl
        have hgt1 : a₀ < f 1 := lt_of_eq_of_lt heq0 (hf (by decide : (0 : Fin 2) < 1))
        rw [hf_eq]
        dsimp only [cechDiffY]
        rw [Fin.sum_univ_two]
        have hb2_0 : b₂ (omitIdx ![a₀, f 1] 0) = 0 := by
          dsimp only [b₂]; exact dif_neg (ne_of_gt hgt1)
        rw [hb2_0, map_zero, smul_zero]
        refine (zero_add _).trans ?_
        simp only [Fin.val_one, pow_one, neg_one_smul]
        let hx0' : LocallyConstant
            (PrimeSpectrum (IterTensorY K Y (omitIdx ![a₀, f 1] 1))) ℂ := hVal x₀
        have hb2_1 : b₂ (omitIdx ![a₀, f 1] 1) = -hx0' := by
          dsimp only [b₂, mkB2_0]
          exact dif_pos (rfl : omitIdx ![a₀, f 1] 1 0 = a₀)
        rw [hb2_1, map_neg, neg_neg]
        exact (hc'_eq_x0 (f 1) hgt1).symm
      · have hgt1 : a₀ < f 1 := lt_trans hgt0 (hf (by decide : (0 : Fin 2) < 1))
        dsimp only [cechDiffY]
        rw [Fin.sum_univ_two]
        have hb2_0 : b₂ (omitIdx f 0) = 0 := by dsimp only [b₂]; exact dif_neg (ne_of_gt hgt1)
        have hb2_1 : b₂ (omitIdx f 1) = 0 := by dsimp only [b₂]; exact dif_neg (ne_of_gt hgt0)
        rw [hb2_0, hb2_1, map_zero, map_zero, smul_zero, smul_zero, add_zero]
        exact (hc'_zero_gt f hf hgt0).symm
    rw [hb2_eq]
    dsimp only [c']
    abel

/-- Reassociation isomorphism `IterTensorY K Y (a₀ :: g) ≃ₐ[ℚ] IterTensorY K' (Y ⊗ K a₀) g`
for restricting to indices strictly above `a₀`. -/
private noncomputable def assocYAbove {I : Type} [LinearOrder I] (K : I → Type)
    [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    (a₀ : I) {k : ℕ} (g : Fin (k + 1) → {i : I // a₀ < i}) :
    IterTensorY K Y (Fin.cons a₀ (fun i => (g i).1)) ≃ₐ[ℚ]
      IterTensorY (fun i : {i : I // a₀ < i} => K i.1) (TensorProduct ℚ Y (K a₀)) g :=
  (Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a₀) (IterTensor ℚ K (fun i => (g i).1))).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : TensorProduct ℚ Y (K a₀) ≃ₐ[ℚ] _)
      (iterTensorPullback ℚ K (Subtype.val : {i : I // a₀ < i} → I) g))

private lemma assocYAbove_omit {I : Type} [LinearOrder I] (a₀ : I) {k : ℕ}
    (f : Fin (k + 2) → {i : I // a₀ < i}) (j : Fin (k + 2)) :
    omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ =
      Fin.cons a₀ (fun i => (omitIdx f j i).1) := by
  rw [omitIdx_cons_succ]
  exact congrArg (fun g : Fin (k + 1) → I => Fin.cons (α := fun _ => I) a₀ g)
    (omitIdx_comp (Subtype.val : {i : I // a₀ < i} → I) f j)

private lemma assocYAbove_nat {I : Type} [LinearOrder I] (K : I → Type)
    [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    (a₀ : I) {k : ℕ} (f : Fin (k + 2) → {i : I // a₀ < i}) (j : Fin (k + 2))
    (z : IterTensorY K Y (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ)) :
    assocYAbove K Y a₀ f (faceHomY K Y (Fin.cons a₀ (fun i => (f i).1)) j.succ z) =
    faceHomY (fun i : {i : I // a₀ < i} => K i.1) (TensorProduct ℚ Y (K a₀)) f j
      (assocYAbove K Y a₀ (omitIdx f j) (assocYAbove_omit a₀ f j ▸ z)) := by
  let I' := {i : I // a₀ < i}
  let K' : I' → Type := fun i => K i.1
  let Y' := TensorProduct ℚ Y (K a₀)
  let fL : IterTensorY K Y (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ) →ₐ[ℚ]
      IterTensorY K' Y' f :=
    (assocYAbove K Y a₀ f).toAlgHom.comp (faceHomY K Y (Fin.cons a₀ (fun i => (f i).1)) j.succ)
  let fR : IterTensorY K Y (Fin.cons a₀ (fun i => (omitIdx f j i).1)) →ₐ[ℚ]
      IterTensorY K' Y' f :=
    (faceHomY K' Y' f j).comp (assocYAbove K Y a₀ (omitIdx f j)).toAlgHom
  have hcastY_zero := castIterY_zero K Y (assocYAbove_omit a₀ f j)
  have hcastY_add := castIterY_add K Y (assocYAbove_omit a₀ f j)
  have hcastY_tmul : ∀ (y : Y) (ka : K a₀) (x : IterTensor ℚ K (omitIdx (fun i => (f i).1) j)),
      (assocYAbove_omit a₀ f j ▸ (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] x) :
        IterTensorY K Y (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ))) =
      (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] castIter K (omitIdx_comp (Subtype.val : I' → I) f j) x) :
        IterTensorY K Y (Fin.cons a₀ (fun i => (omitIdx f j i).1))) := by
    have haux : ∀ {g₁ g₂ : Fin (k + 1) → I} (hg : g₁ = g₂)
        (hc : Fin.cons (α := fun _ => I) a₀ g₁ = Fin.cons (α := fun _ => I) a₀ g₂)
        (y : Y) (ka : K a₀) (x : IterTensor ℚ K g₁),
        (hc ▸ (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] x) : IterTensorY K Y (Fin.cons (α := fun _ => I) a₀ g₁))) =
        (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] castIter K hg x) :
          IterTensorY K Y (Fin.cons (α := fun _ => I) a₀ g₂)) := by
      rintro _ _ rfl _ y ka x; rfl
    exact haux (omitIdx_comp (Subtype.val : I' → I) f j) (assocYAbove_omit a₀ f j)
  change fL z = fR (assocYAbove_omit a₀ f j ▸ z)
  have hstep : ∀ w : TensorProduct ℚ Y (TensorProduct ℚ (K a₀)
      (IterTensor ℚ K (omitIdx (fun i => (f i).1) j))),
      fL w = fR (assocYAbove_omit a₀ f j ▸
        (w : IterTensorY K Y (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ))) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero =>
      exact (map_zero fL).trans ((congrArg fR hcastY_zero).trans (map_zero fR)).symm
    | tmul y u =>
      induction u using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact (map_zero fL).trans ((congrArg fR hcastY_zero).trans (map_zero fR)).symm
      | tmul ka x =>
        let t : IterTensorY K Y (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ) :=
          y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] x)
        change fL t = fR (assocYAbove_omit a₀ f j ▸ t)
        rw [show assocYAbove_omit a₀ f j ▸ t =
          (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] castIter K (omitIdx_comp (Subtype.val : I' → I) f j) x) :
            IterTensorY K Y (Fin.cons a₀ (fun i => (omitIdx f j i).1))) from hcastY_tmul y ka x]
        have hL1 : fL t =
            (y ⊗ₜ[ℚ] ka) ⊗ₜ[ℚ] iterTensorPullback ℚ K Subtype.val f
              (faceHom ℚ K (fun i => (f i).1) j x) := by
          change (Algebra.TensorProduct.congr (AlgEquiv.refl : Y' ≃ₐ[ℚ] Y')
            (iterTensorPullback ℚ K Subtype.val f))
            ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a₀) _).symm
              (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] faceHom ℚ K (fun i => (f i).1) j x))) = _
          simp [Algebra.TensorProduct.map_tmul]
        have hR1 : ∀ x' : IterTensor ℚ K (fun i => (omitIdx f j i).1),
            fR (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] x') :
              IterTensorY K Y (Fin.cons a₀ (fun i => (omitIdx f j i).1))) =
            (y ⊗ₜ[ℚ] ka) ⊗ₜ[ℚ] faceHom ℚ K' f j
              (iterTensorPullback ℚ K Subtype.val (omitIdx f j) x') := fun x' => by
          change (Algebra.TensorProduct.map (AlgHom.id ℚ Y') (faceHom ℚ K' f j))
            ((Algebra.TensorProduct.congr (AlgEquiv.refl : Y' ≃ₐ[ℚ] Y')
              (iterTensorPullback ℚ K Subtype.val (omitIdx f j)))
              ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Y (K a₀) _).symm
                (y ⊗ₜ[ℚ] (ka ⊗ₜ[ℚ] x')))) = _
          simp
        exact (hL1.trans (congrArg ((y ⊗ₜ[ℚ] ka) ⊗ₜ[ℚ] ·)
          (iterTensorPullback_faceHom ℚ K Subtype.val f j x))).trans
          (hR1 (castIter K (omitIdx_comp (Subtype.val : I' → I) f j) x)).symm
      | add u1 u2 hu1 hu2 =>
        rw [TensorProduct.tmul_add]
        have hca := hcastY_add (y ⊗ₜ[ℚ] u1) (y ⊗ₜ[ℚ] u2)
        exact (map_add fL (y ⊗ₜ[ℚ] u1) (y ⊗ₜ[ℚ] u2)).trans
          ((congrArg₂ (· + ·) hu1 hu2).trans ((map_add fR _ _).symm.trans (congrArg fR hca.symm)))
    | add w1 w2 hw1 hw2 =>
      have hca := hcastY_add w1 w2
      exact (map_add fL w1 w2).trans
        ((congrArg₂ (· + ·) hw1 hw2).trans ((map_add fR _ _).symm.trans (congrArg fR hca.symm)))
  exact hstep z

private lemma assocYAbove_comap {I : Type} [LinearOrder I] (K : I → Type)
    [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] (Y : Type) [CommRing Y] [Algebra ℚ Y]
    (a₀ : I) {k : ℕ} (f : Fin (k + 2) → {i : I // a₀ < i}) (j : Fin (k + 2))
    (c0 : CechCochainY K Y (k + 1)) :
    comapRingHom (faceHomY (fun i : {i : I // a₀ < i} => K i.1)
      (TensorProduct ℚ Y (K a₀)) f j).toRingHom
      (comapRingHom (assocYAbove K Y a₀ (omitIdx f j)).toRingHom
        (c0 (Fin.cons a₀ (fun i => (omitIdx f j i).1)))) =
    comapRingHom (assocYAbove K Y a₀ f).toRingHom
      (comapRingHom (faceHomY K Y (Fin.cons a₀ (fun i => (f i).1)) j.succ).toRingHom
        (c0 (omitIdx (Fin.cons a₀ (fun i => (f i).1)) j.succ))) := by
  let I' := {i : I // a₀ < i}
  let K' : I' → Type := fun i => K i.1
  let Y' := TensorProduct ℚ Y (K a₀)
  rw [← comapRingHom_comp, ← comapRingHom_comp]
  have hcast : ∀ {g₁ g₂ : Fin (k + 2) → I} (h : g₁ = g₂)
      (φ₁ : IterTensorY K Y g₁ →+* IterTensorY K' Y' f)
      (φ₂ : IterTensorY K Y g₂ →+* IterTensorY K' Y' f)
      (_ : ∀ z, φ₁ z = φ₂ (h ▸ z)),
      comapRingHom φ₂ (c0 g₂) = comapRingHom φ₁ (c0 g₁) := by
    rintro _ _ rfl φ₁ φ₂ hφ
    exact (comapRingHom_eq hφ (c0 _)).symm
  exact hcast (assocYAbove_omit a₀ f j) _ _ (assocYAbove_nat K Y a₀ f j)

/-- Inductive step (`n = m + 1`) of exactness of the strictly-increasing parameterized Čech
complex. -/
private lemma strict_exactY_succ (ops : AvgOps) (m : ℕ)
    (ih : ∀ {I : Type} [LinearOrder I] [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
      (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
      (Y : Type) [CommRing Y] [Algebra ℚ Y]
      (c : CechCochainY K Y (m + 1)),
      (∀ f, StrictMono f → cechDiffY K Y (m + 1) c f = 0) →
      ∃ b : CechCochainY K Y m, ∀ f, StrictMono f → cechDiffY K Y m b f = c f)
    {I : Type} [LinearOrder I] [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (Y : Type) [CommRing Y] [Algebra ℚ Y]
    (c : CechCochainY K Y (m + 2))
    (hc : ∀ f, StrictMono f → cechDiffY K Y (m + 2) c f = 0) :
    ∃ b : CechCochainY K Y (m + 1), ∀ f, StrictMono f → cechDiffY K Y (m + 1) b f = c f := by
    classical
    let a₀ : I := WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty
    have ha₀ : ∀ i : I, a₀ ≤ i := fun i =>
      not_lt.mp (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ i))
    rcases strict_reduce_min ops K Y a₀ (m + 1) c hc with ⟨b₁, hc'_cocycle, hc'_zero_gt⟩
    let c' : CechCochainY K Y (m + 2) := fun f => c f - cechDiffY K Y (m + 1) b₁ f
    -- Restrict to `I' = {i : I // a₀ < i}` with parameter `Y' = Y ⊗ K a₀`
    let I' := {i : I // a₀ < i}
    have hI'_wf : WellFoundedLT I' := ⟨InvImage.wf Subtype.val wellFounded_lt⟩
    have hI'_nonempty : Nonempty I' :=
      (exists_gt a₀).elim fun x hx => ⟨⟨x, hx⟩⟩
    have hI'_nomax : NoMaxOrder I' :=
      ⟨fun ⟨x, hx⟩ => (exists_gt x).elim fun y hy => ⟨⟨y, lt_trans hx hy⟩, hy⟩⟩
    let K' : I' → Type := fun i => K i.1
    let Y' := TensorProduct ℚ Y (K a₀)
    let assocY : ∀ {k : ℕ} (g : Fin (k + 1) → I'),
        IterTensorY K Y (Fin.cons a₀ (fun i => (g i).1)) ≃ₐ[ℚ] IterTensorY K' Y' g :=
      fun g => assocYAbove K Y a₀ g
    have hcomp_omit := @assocYAbove_omit I _ a₀
    have hassoc_nat := @assocYAbove_nat I _ K _ _ Y _ _ a₀
    have hassoc_comap := @assocYAbove_comap I _ K _ _ Y _ _ a₀
    let cSub : CechCochainY K' Y' (m + 1) := fun g =>
      comapRingHom (assocY g).toRingHom (c' (Fin.cons a₀ (fun i => (g i).1)))
    have hcSub_cocycle : ∀ f, StrictMono f → cechDiffY K' Y' (m + 1) cSub f = 0 := by
      intro f hf
      have hf_val : StrictMono (fun i => (f i).1) := fun u v huv => hf huv
      have hcons_sm : StrictMono (Fin.cons a₀ (fun i => (f i).1)) := by
        intro u v huv
        revert huv
        refine Fin.cases ?_ ?_ u
        · refine Fin.cases ?_ ?_ v
          · intro huv; exact (lt_irrefl _ huv).elim
          · intro v' _; exact (f v').2
        · intro u'
          refine Fin.cases ?_ ?_ v
          · intro huv; exact (not_lt_of_ge (Fin.zero_le _) huv).elim
          · intro v' huv; exact hf (Fin.succ_lt_succ_iff.mp huv)
      have h0 : comapRingHom (assocY f).toRingHom
          (cechDiffY K Y (m + 2) c' (Fin.cons a₀ (fun i => (f i).1))) = 0 := by
        rw [hc'_cocycle (Fin.cons a₀ (fun i => (f i).1)) hcons_sm, map_zero]
      dsimp only [cechDiffY] at h0
      rw [Fin.sum_univ_succ, map_add] at h0
      have hterm0 : c' (omitIdx (Fin.cons a₀ (fun i => (f i).1)) 0) = 0 :=
        hc'_zero_gt (fun i => (f i).1) hf_val (f 0).2
      rw [hterm0, map_zero, smul_zero, map_zero, zero_add, map_sum] at h0
      have hneg : -(cechDiffY K' Y' (m + 1) cSub f) = 0 := by
        dsimp only [cechDiffY]
        rw [← h0, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Fin.val_succ, pow_succ, mul_comm _ (-1 : ℂ), ← neg_eq_neg_one_mul, neg_smul]
        congr 1
        dsimp only [cSub]
        congr 1
        exact hassoc_comap f j c'
      exact neg_eq_zero.mp hneg
    rcases ih K' Y' cSub hcSub_cocycle with ⟨bSub, hbSub⟩
    let mkB2 : ∀ (g : Fin (m + 2) → I),
        (g 0 = a₀ ∧ ∀ k : Fin (m + 1), a₀ < g k.succ) →
          LocallyConstant (PrimeSpectrum (IterTensorY K Y g)) ℂ := fun g h =>
      -((funext (Fin.cases h.1.symm (fun _ => rfl)) :
          Fin.cons a₀ (fun k : Fin (m + 1) => g k.succ) = g) ▸
        comapRingHom (assocY (fun k : Fin (m + 1) => (⟨g k.succ, h.2 k⟩ : I'))).symm.toRingHom
          (bSub (fun k : Fin (m + 1) => (⟨g k.succ, h.2 k⟩ : I'))))
    let b₂ : CechCochainY K Y (m + 1) := fun g =>
      if h : g 0 = a₀ ∧ ∀ k : Fin (m + 1), a₀ < g k.succ then mkB2 g h else 0
    refine ⟨fun g => b₁ g + b₂ g, ?_⟩
    intro f hf
    have hadd : cechDiffY K Y (m + 1) (fun g => b₁ g + b₂ g) f =
        cechDiffY K Y (m + 1) b₁ f + cechDiffY K Y (m + 1) b₂ f := by
      dsimp only [cechDiffY]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, smul_add]
    rw [hadd]
    have hb2_eq : cechDiffY K Y (m + 1) b₂ f = c' f := by
      rcases eq_or_lt_of_le (ha₀ (f 0)) with heq0 | hgt0
      · let f' : Fin (m + 2) → I' := fun k =>
          ⟨f k.succ, lt_of_eq_of_lt heq0 (hf (Fin.succ_pos k))⟩
        have hf_eq : Fin.cons a₀ (fun k => (f' k).1) = f := by
          funext i
          refine Fin.cases heq0 (fun _ => rfl) i
        have hf'_sm : StrictMono f' := fun u v huv => hf (Fin.succ_lt_succ_iff.mpr huv)
        rw [← hf_eq]
        dsimp only [cechDiffY]
        rw [Fin.sum_univ_succ]
        have hb2_0 : b₂ (omitIdx (Fin.cons a₀ (fun k => (f' k).1)) 0) = 0 := by
          dsimp only [b₂]
          exact dif_neg (fun h => ne_of_gt (f' 0).2 h.1)
        rw [hb2_0, map_zero, smul_zero, zero_add]
        have hsum_eq : ∑ j : Fin (m + 2),
            ((-1 : ℂ) ^ ((j.succ : Fin (m + 3)) : ℕ)) •
              comapRingHom (faceHomY K Y (Fin.cons a₀ (fun k => (f' k).1)) j.succ).toRingHom
                (b₂ (omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ)) =
            comapRingHom (assocY f').symm.toRingHom (cechDiffY K' Y' m bSub f') := by
          dsimp only [cechDiffY]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Fin.val_succ, pow_succ, mul_comm _ (-1 : ℂ), ← neg_eq_neg_one_mul, neg_smul]
          have hcond : (omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ) 0 = a₀ ∧
              ∀ k : Fin (m + 1),
                a₀ < (omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ) k.succ := by
            refine ⟨rfl, fun k => ?_⟩
            have := congrFun (hcomp_omit f' j) k.succ
            rw [this]
            exact (omitIdx f' j k).2
          have hb2_j : b₂ (omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ) =
              -((hcomp_omit f' j).symm ▸
                comapRingHom (assocY (omitIdx f' j)).symm.toRingHom (bSub (omitIdx f' j))) := by
            dsimp only [b₂, mkB2]
            rw [dif_pos hcond]
            have hg'_eq : (fun k : Fin (m + 1) =>
                (⟨(omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ) k.succ, hcond.2 k⟩ : I')) =
                omitIdx f' j := by
              funext k
              apply Subtype.ext
              exact congrFun (hcomp_omit f' j) k.succ
            have haux : ∀ (g₁ g₂ : Fin (m + 1) → I') (_ : g₁ = g₂)
                (h1 : Fin.cons a₀ (fun k => (g₁ k).1) =
                  omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ)
                (h2 : Fin.cons a₀ (fun k => (g₂ k).1) =
                  omitIdx (Fin.cons a₀ (fun k => (f' k).1)) j.succ),
                -(h1 ▸ comapRingHom (assocY g₁).symm.toRingHom (bSub g₁)) =
                  -(h2 ▸ comapRingHom (assocY g₂).symm.toRingHom (bSub g₂)) := by
              rintro _ _ rfl _ _; rfl
            exact haux _ _ hg'_eq (funext (Fin.cases hcond.1.symm (fun _ => rfl)))
              (hcomp_omit f' j).symm
          rw [hb2_j, map_neg, smul_neg, neg_neg]
          congr 1
          have hcast_symm : ∀ {g₁ g₂ : Fin (m + 2) → I} (h : g₁ = g₂)
              (φ₁ : IterTensorY K Y g₁ →+* IterTensorY K Y (Fin.cons a₀ (fun k => (f' k).1)))
              (φ₂ : IterTensorY K' Y' (omitIdx f' j) →+* IterTensorY K Y g₂)
              (φ₃ : IterTensorY K' Y' (omitIdx f' j) →+*
                IterTensorY K Y (Fin.cons a₀ (fun k => (f' k).1)))
              (_ : ∀ x, φ₁ (h.symm ▸ φ₂ x) = φ₃ x)
              (d0 : LocallyConstant (PrimeSpectrum (IterTensorY K' Y' (omitIdx f' j))) ℂ),
              comapRingHom φ₁ (h.symm ▸ comapRingHom φ₂ d0) = comapRingHom φ₃ d0 := by
            rintro _ _ rfl φ₁ φ₂ φ₃ hφ d0
            rw [← comapRingHom_comp]
            exact comapRingHom_eq hφ d0
          rw [← comapRingHom_comp]
          refine hcast_symm (hcomp_omit f' j) _ _ _ (fun x => ?_) (bSub (omitIdx f' j))
          apply (assocY f').injective
          have hnat := hassoc_nat f' j ((hcomp_omit f' j).symm ▸ (assocY (omitIdx f' j)).symm x)
          have hcancel := castIterY_symm_cancel K Y (hcomp_omit f' j)
            ((assocY (omitIdx f' j)).symm x)
          rw [hcancel, AlgEquiv.apply_symm_apply] at hnat
          exact hnat.trans ((assocY f').apply_symm_apply _).symm
        rw [hsum_eq, hbSub f' hf'_sm]
        dsimp only [cSub]
        rw [← comapRingHom_comp]
        have hid : ∀ x, ((assocY f').symm.toRingHom.comp (assocY f').toRingHom) x =
            RingHom.id _ x := fun x => (assocY f').symm_apply_apply x
        rw [comapRingHom_eq hid, comapRingHom_id]
      · dsimp only [cechDiffY]
        have hzero : ∀ j : Fin (m + 3), b₂ (omitIdx f j) = 0 := by
          intro j
          dsimp only [b₂]
          refine dif_neg (fun h => ?_)
          have hgt_j : a₀ < omitIdx f j 0 := by
            rw [omitIdx_eq_succAbove]
            exact lt_of_lt_of_le hgt0 (hf.monotone (Fin.zero_le _))
          exact ne_of_gt hgt_j h.1
        simp only [hzero, map_zero, smul_zero, Finset.sum_const_zero]
        exact (hc'_zero_gt f hf hgt0).symm
    rw [hb2_eq]
    dsimp only [c']
    abel

/-- Inductive exactness of the strictly-increasing parameterized Čech complex over any
well-ordered linear order without maximum element. -/
lemma strict_exactY (ops : AvgOps) :
    ∀ (n : ℕ) {I : Type} [LinearOrder I] [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
      (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
      (Y : Type) [CommRing Y] [Algebra ℚ Y]
      (c : CechCochainY K Y (n + 1)),
      (∀ f, StrictMono f → cechDiffY K Y (n + 1) c f = 0) →
      ∃ b : CechCochainY K Y n, ∀ f, StrictMono f → cechDiffY K Y n b f = c f
  | 0, _, _, _, _, _, K, _, _, Y, _, _, c, hc => strict_exactY_zero ops K Y c hc
  | m + 1, _, _, _, _, _, K, _, _, Y, _, _, c, hc =>
      strict_exactY_succ ops m (strict_exactY ops m) K Y c hc

/-- Strictly-increasing Čech cohomology of any well-ordered no-max-order family of char-0 fields
is trivial. -/
lemma hasTrivialStrictCechCohomology_fields (ops : AvgOps) {I : Type} [LinearOrder I]
    [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] :
    HasTrivialStrictCechCohomology ℚ K := by
  constructor
  · intro c
    constructor
    · intro h0
      obtain ⟨a₀⟩ := ‹Nonempty I›
      refine ⟨c (fun _ => a₀) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K a₀)), fun f => ?_⟩
      have hf : f = (fun _ => f 0) := by funext k; fin_cases k; rfl
      rw [hf]
      have hconst := locallyConstant_field_eq_const (K := K (f 0)) (c (fun _ => f 0))
      rcases exists_gt (max a₀ (f 0)) with ⟨y, hy⟩
      have ha0y : StrictMono ![a₀, y] := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact (lt_irrefl _ huv).elim |
          exact (not_lt_of_ge (by decide) huv).elim | exact lt_of_le_of_lt (le_max_left _ _) hy
      have hfy : StrictMono ![f 0, y] := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact (lt_irrefl _ huv).elim |
          exact (not_lt_of_ge (by decide) huv).elim | exact lt_of_le_of_lt (le_max_right _ _) hy
      have h1 := field_const_eq_of_d0_zero K c a₀ y (h0 ![a₀, y] ha0y)
      have h2 := field_const_eq_of_d0_zero K c (f 0) y (h0 ![f 0, y] hfy)
      change c (fun _ => f 0) = LocallyConstant.const (PrimeSpectrum (K (f 0)))
        (c (fun _ => a₀) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (K a₀)))
      exact hconst.trans (congrArg (LocallyConstant.const (PrimeSpectrum (K (f 0))))
        (h2.symm.trans h1))
    · rintro ⟨z, hz⟩ f _
      rw [cechDiff_eq_comapRingHom, Fin.sum_univ_two, hz, hz, comapRingHom_const,
        comapRingHom_const]
      ext P
      simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, LocallyConstant.coe_const, Function.const_apply, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, LocallyConstant.coe_zero, Pi.zero_apply]
      ring
  · intro n c hc
    let eLid : ∀ {k : ℕ} (f : Fin (k + 1) → I),
        IterTensorY K ℚ f ≃ₐ[ℚ] IterTensor ℚ K f := fun f =>
      Algebra.TensorProduct.lid ℚ (IterTensor ℚ K f)
    have hlid_nat : ∀ {k : ℕ} (f : Fin (k + 2) → I) (j : Fin (k + 2)) (z),
        ((eLid f).toRingHom.comp (faceHomY K ℚ f j).toRingHom) z =
        ((faceHom ℚ K f j).toRingHom.comp (eLid (omitIdx f j)).toRingHom) z := by
      intro k f j z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul q x =>
        change (eLid f) (q ⊗ₜ[ℚ] faceHom ℚ K f j x) =
          faceHom ℚ K f j ((eLid (omitIdx f j)) (q ⊗ₜ[ℚ] x))
        simp [eLid, map_smul]
      | add u v hu hv =>
        simp only [RingHom.comp_apply, map_add] at hu hv ⊢
        rw [hu, hv]
    let cY : CechCochainY K ℚ (n + 1) := fun f =>
      comapRingHom (eLid f).symm.toRingHom (c f)
    have hcY : ∀ f, StrictMono f → cechDiffY K ℚ (n + 1) cY f = 0 := by
      intro f hf
      have h1 : cechDiffY K ℚ (n + 1) cY f =
          comapRingHom (eLid f).symm.toRingHom (cechDiff ℚ K (n + 1) c f) := by
        rw [cechDiff_eq_comapRingHom]
        dsimp only [cechDiffY, cY]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← comapRingHom_comp, ← comapRingHom_comp]
        congr 1
      rw [h1, hc f hf, map_zero]
    rcases strict_exactY ops n K ℚ cY hcY with ⟨bY, hbY⟩
    refine ⟨fun g => comapRingHom (eLid g).toRingHom (bY g), fun f hf => ?_⟩
    have h1 : cechDiff ℚ K n (fun g => comapRingHom (eLid g).toRingHom (bY g)) f =
        comapRingHom (eLid f).toRingHom (cechDiffY K ℚ n bY f) := by
      rw [cechDiff_eq_comapRingHom]
      dsimp only [cechDiffY]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← comapRingHom_comp, ← comapRingHom_comp]
      congr 1
      exact comapRingHom_eq (fun z => (hlid_nat f j z).symm) _
    rw [h1, hbY f hf]
    dsimp only [cY]
    rw [← comapRingHom_comp]
    have hid : ∀ x, ((eLid f).toRingHom.comp (eLid f).symm.toRingHom) x = RingHom.id _ x :=
      fun x => (eLid f).apply_symm_apply x
    rw [comapRingHom_eq hid, comapRingHom_id]

/-! ### Part D: Transport of Čech cohomology along comap-bijective ring maps -/

lemma transport_cechCohomology {A A' : Type} [CommRing A] [CommRing A'] {I : Type}
    (R : I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
    (R' : I → Type) [∀ i, CommRing (R' i)] [∀ i, Algebra A' (R' i)]
    (φ : ∀ {n : ℕ} (f : Fin (n + 1) → I), IterTensor A R f →+* IterTensor A' R' f)
    (hface : ∀ {n : ℕ} (f : Fin (n + 2) → I) (j : Fin (n + 2)),
      (φ f).comp (faceHom A R f j).toRingHom =
      (faceHom A' R' f j).toRingHom.comp (φ (omitIdx f j)))
    (hbij : ∀ {n : ℕ} (f : Fin (n + 1) → I),
      Function.Bijective (comapRingHom (φ f)))
    (htriv : HasTrivialCechCohomology A' R') :
    HasTrivialCechCohomology A R := by
  have hcomm : ∀ {n : ℕ} (c : CechCochain A R n) (f : Fin (n + 2) → I),
      comapRingHom (φ f) (cechDiff A R n c f) =
      cechDiff A' R' n (fun g => comapRingHom (φ g) (c g)) f := by
    intro n c f
    rw [cechDiff_eq_comapRingHom, cechDiff_eq_comapRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← comapRingHom_comp, ← comapRingHom_comp, hface f j]
  refine ⟨cechDiff_comp_cechDiff A R, ?_, ?_⟩
  · intro c
    constructor
    · intro h0
      have h0' : cechDiff A' R' 0 (fun g => comapRingHom (φ g) (c g)) = 0 := by
        funext f
        have hf0 : cechDiff A R 0 c f = 0 := congrFun h0 f
        rw [← hcomm c f, hf0, map_zero]
        rfl
      rcases (htriv.2.1 _).mp h0' with ⟨z, hz⟩
      refine ⟨z, fun f => (hbij f).1 ?_⟩
      rw [hz f, comapRingHom_const]
    · rintro ⟨z, hz⟩
      funext f
      rw [cechDiff_eq_comapRingHom, Fin.sum_univ_two, hz, hz, comapRingHom_const,
        comapRingHom_const]
      ext P
      simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, LocallyConstant.coe_const, Function.const_apply, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, LocallyConstant.coe_zero, Pi.zero_apply]
      ring
  · intro n c hc
    have hc' : cechDiff A' R' (n + 1) (fun g => comapRingHom (φ g) (c g)) = 0 := by
      funext f
      have hf0 : cechDiff A R (n + 1) c f = 0 := congrFun hc f
      rw [← hcomm c f, hf0, map_zero]
      rfl
    rcases htriv.2.2 n _ hc' with ⟨b', hb'⟩
    have hex : ∀ g : Fin (n + 1) → I, ∃ x, comapRingHom (φ g) x = b' g :=
      fun g => (hbij g).2 (b' g)
    choose b hb using hex
    refine ⟨b, ?_⟩
    funext f
    apply (hbij f).1
    rw [hcomm b f]
    have hfun : (fun g => comapRingHom (φ g) (b g)) = b' := funext hb
    rw [hfun, hb']

lemma transport_strictCechCohomology {A A' : Type} [CommRing A] [CommRing A']
    {I : Type} [LinearOrder I]
    (R : I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
    (R' : I → Type) [∀ i, CommRing (R' i)] [∀ i, Algebra A' (R' i)]
    (φ : ∀ {n : ℕ} (f : Fin (n + 1) → I), IterTensor A R f →+* IterTensor A' R' f)
    (hface : ∀ {n : ℕ} (f : Fin (n + 2) → I) (j : Fin (n + 2)),
      (φ f).comp (faceHom A R f j).toRingHom =
      (faceHom A' R' f j).toRingHom.comp (φ (omitIdx f j)))
    (hbij : ∀ {n : ℕ} (f : Fin (n + 1) → I),
      Function.Bijective (comapRingHom (φ f)))
    (htriv : HasTrivialStrictCechCohomology A' R') :
    HasTrivialStrictCechCohomology A R := by
  have hcomm : ∀ {n : ℕ} (c : CechCochain A R n) (f : Fin (n + 2) → I),
      comapRingHom (φ f) (cechDiff A R n c f) =
      cechDiff A' R' n (fun g => comapRingHom (φ g) (c g)) f := by
    intro n c f
    rw [cechDiff_eq_comapRingHom, cechDiff_eq_comapRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← comapRingHom_comp, ← comapRingHom_comp, hface f j]
  constructor
  · intro c
    constructor
    · intro h0
      have h0' : ∀ f, StrictMono f →
          cechDiff A' R' 0 (fun g => comapRingHom (φ g) (c g)) f = 0 := fun f hf => by
        rw [← hcomm c f, h0 f hf, map_zero]
      rcases (htriv.1 _).mp h0' with ⟨z, hz⟩
      refine ⟨z, fun f => (hbij f).1 ?_⟩
      rw [hz f, comapRingHom_const]
    · rintro ⟨z, hz⟩ f _
      rw [cechDiff_eq_comapRingHom, Fin.sum_univ_two, hz, hz, comapRingHom_const,
        comapRingHom_const]
      ext P
      simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, LocallyConstant.coe_const, Function.const_apply, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, LocallyConstant.coe_zero, Pi.zero_apply]
      ring
  · intro n c hc
    have hc' : ∀ f, StrictMono f →
        cechDiff A' R' (n + 1) (fun g => comapRingHom (φ g) (c g)) f = 0 := fun f hf => by
      rw [← hcomm c f, hc f hf, map_zero]
    rcases htriv.2 n _ hc' with ⟨b', hb'⟩
    have hex : ∀ g : Fin (n + 1) → I, ∃ x, comapRingHom (φ g) x = b' g :=
      fun g => (hbij g).2 (b' g)
    choose b hb using hex
    refine ⟨b, fun f hf => (hbij f).1 ?_⟩
    rw [hcomm b f]
    have hfun : (fun g => comapRingHom (φ g) (b g)) = b' := funext hb
    rw [hfun, hb' f hf]

end OMA.M3Cech

namespace OMA.GlueA

open PrimeSpectrum OMA.M1 OMA.M2 OMA.M3 OMA.M3Cech

private lemma subfieldWrap_linearEquiv_mem {K : Type} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) :
    Nonempty (@LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
      (SubfieldWrap K F) ↥F _ _ _ F.module') := by
  have hsm : ∀ (q : ℚ) (y : ↥F),
      (@SMul.smul ℚ ↥F F.module'.toSMul q y) = (q : ↥F) * y := by
    intro q y
    apply Subtype.ext
    have hL : (F.toSubfield.subtype (@SMul.smul ℚ ↥F F.module'.toSMul q y)) =
        algebraMap ℚ K q * y.1 := by
      change q • y.1 = algebraMap ℚ K q * y.1
      exact Algebra.smul_def q y.1
    have hR : F.toSubfield.subtype ((q : ↥F) * y) = (q : K) * y.1 := by
      rw [map_mul, map_ratCast]
      rfl
    have hqK : algebraMap ℚ K q = (q : K) := map_ratCast (algebraMap ℚ K) q
    change F.toSubfield.subtype (@SMul.smul ℚ ↥F F.module'.toSMul q y) =
      F.toSubfield.subtype ((q : ↥F) * y)
    rw [hL, hR, hqK]
  exact ⟨{
    toFun := SubfieldWrap.toRingEquiv F
    invFun := (SubfieldWrap.toRingEquiv F).symm
    left_inv := (SubfieldWrap.toRingEquiv F).left_inv
    right_inv := (SubfieldWrap.toRingEquiv F).right_inv
    map_add' := map_add (SubfieldWrap.toRingEquiv F)
    map_smul' := fun q x => by
      simp only [RingHom.id_apply]
      have h1 : algebraMap ℚ (SubfieldWrap K F) q = (q : SubfieldWrap K F) :=
        map_ratCast (algebraMap ℚ (SubfieldWrap K F)) q
      rw [Algebra.smul_def, h1, map_mul, map_ratCast, ← hsm]
      rfl }⟩

lemma subfieldWrap_finiteDimensional_sup {K : Type} [Field K] [Algebra ℚ K]
    (F₁ F₂ : IntermediateField ℚ K)
    [h₁ : FiniteDimensional ℚ (SubfieldWrap K F₁)]
    [h₂ : FiniteDimensional ℚ (SubfieldWrap K F₂)] :
    FiniteDimensional ℚ (SubfieldWrap K (F₁ ⊔ F₂)) := by
  rcases subfieldWrap_linearEquiv_mem F₁ with ⟨e₁⟩
  rcases subfieldWrap_linearEquiv_mem F₂ with ⟨e₂⟩
  have hF₁ : @FiniteDimensional ℚ ↥F₁ _ _ F₁.module' :=
    @Module.Finite.equiv ℚ (SubfieldWrap K F₁) ↥F₁ _ _ _ _ F₁.module' h₁ e₁
  have hF₂ : @FiniteDimensional ℚ ↥F₂ _ _ F₂.module' :=
    @Module.Finite.equiv ℚ (SubfieldWrap K F₂) ↥F₂ _ _ _ _ F₂.module' h₂ e₂
  have hsup : FiniteDimensional ℚ ↥(F₁ ⊔ F₂) :=
    @IntermediateField.finiteDimensional_sup ℚ K _ _ _ F₁ F₂ hF₁ hF₂
  exact SubfieldWrap.finiteDimensional hsup

lemma subfieldWrap_finiteDimensional_bot {K : Type} [Field K] [Algebra ℚ K] :
    FiniteDimensional ℚ (SubfieldWrap K (⊥ : IntermediateField ℚ K)) := by
  have hspan : Submodule.span ℚ
      ({(1 : SubfieldWrap K (⊥ : IntermediateField ℚ K))} : Set _) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases IntermediateField.mem_bot.mp x.toVal.2 with ⟨q, hq⟩
    have hx : x = q • (1 : SubfieldWrap K (⊥ : IntermediateField ℚ K)) := by
      apply SubfieldWrap.val_injective
      rw [map_smul, map_one, Algebra.smul_def, mul_one, SubfieldWrap.val_apply, hq]
    rw [hx]
    exact Submodule.smul_mem _ q (Submodule.subset_span rfl)
  exact Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_singleton _))

private lemma map_subfieldWrap_val_injective {K B : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] (F : IntermediateField ℚ K) :
    Function.Injective (Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B)) := by
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (R := ℚ) (M := B)
    (SubfieldWrap.val F).toLinearMap (SubfieldWrap.val_injective F)
  intro x y hxy
  apply hinj
  have hfun : ∀ z : TensorProduct ℚ (SubfieldWrap K F) B,
      LinearMap.rTensor B (SubfieldWrap.val F).toLinearMap z =
      Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul]
      rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  rw [hfun x, hfun y, hxy]

private lemma map_subfieldWrap_comp {K B : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] {F₁ F₂ : IntermediateField ℚ K} (h : F₁ ≤ F₂)
    (z : TensorProduct ℚ (SubfieldWrap K F₁) B) :
    Algebra.TensorProduct.map (SubfieldWrap.val F₂) (AlgHom.id ℚ B)
      (Algebra.TensorProduct.map (SubfieldWrap.inclusion h) (AlgHom.id ℚ B) z) =
    Algebra.TensorProduct.map (SubfieldWrap.val F₁) (AlgHom.id ℚ B) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, SubfieldWrap.inclusion_val, AlgHom.id_apply]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- Canonical averaging of an idempotent `e ∈ K ⊗[ℚ] B` for any char-0 field `K`. -/
noncomputable def avgIdemK (K B : Type) [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] (e : TensorProduct ℚ K B) (he : IsIdempotentElem e) :
    LocallyConstant (PrimeSpectrum B) ℂ :=
  let h := exists_finite_subalg_of_idem (K := K) (B := B) he
  let F := h.choose
  letI : FiniteDimensional ℚ (SubfieldWrap K F) := h.choose_spec.1
  let e₀ := h.choose_spec.2.choose
  let he₀ := h.choose_spec.2.choose_spec.1
  avgIdem (SubfieldWrap K F) B e₀ he₀

lemma avgIdemK_eq {K B : Type} [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B]
    (F : IntermediateField ℚ K) [FiniteDimensional ℚ (SubfieldWrap K F)]
    {e : TensorProduct ℚ K B} (he : IsIdempotentElem e)
    {e₀ : TensorProduct ℚ (SubfieldWrap K F) B} (he₀ : IsIdempotentElem e₀)
    (hmap : Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) e₀ = e) :
    avgIdemK K B e he = avgIdem (SubfieldWrap K F) B e₀ he₀ := by
  let h := exists_finite_subalg_of_idem (K := K) (B := B) he
  let F₁ := h.choose
  have hF₁ : FiniteDimensional ℚ (SubfieldWrap K F₁) := h.choose_spec.1
  let e₁ := h.choose_spec.2.choose
  have he₁ : IsIdempotentElem e₁ := h.choose_spec.2.choose_spec.1
  have hmap₁ : Algebra.TensorProduct.map (SubfieldWrap.val F₁) (AlgHom.id ℚ B) e₁ = e :=
    h.choose_spec.2.choose_spec.2
  change avgIdem (SubfieldWrap K F₁) B e₁ he₁ = avgIdem (SubfieldWrap K F) B e₀ he₀
  let F₃ := F₁ ⊔ F
  have hF₃ : FiniteDimensional ℚ (SubfieldWrap K F₃) :=
    @subfieldWrap_finiteDimensional_sup K _ _ F₁ F hF₁ ‹_›
  let e₁' : TensorProduct ℚ (SubfieldWrap K F₃) B :=
    Algebra.TensorProduct.map (SubfieldWrap.inclusion le_sup_left) (AlgHom.id ℚ B) e₁
  let e₀' : TensorProduct ℚ (SubfieldWrap K F₃) B :=
    Algebra.TensorProduct.map (SubfieldWrap.inclusion le_sup_right) (AlgHom.id ℚ B) e₀
  have h1 : avgIdem (SubfieldWrap K F₁) B e₁ he₁ =
      avgIdem (SubfieldWrap K F₃) B e₁' (he₁.map _) := by
    let _ : Algebra (SubfieldWrap K F₁) (SubfieldWrap K F₃) :=
      (SubfieldWrap.inclusion le_sup_left).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ (SubfieldWrap K F₁) (SubfieldWrap K F₃) :=
      IsScalarTower.of_algebraMap_eq' (SubfieldWrap.inclusion le_sup_left).comp_algebraMap.symm
    have htow := avgIdem_tower (F₁ := SubfieldWrap K F₁) (F₂ := SubfieldWrap K F₃) (B := B) he₁
    have hinc : IsScalarTower.toAlgHom ℚ (SubfieldWrap K F₁) (SubfieldWrap K F₃) =
        SubfieldWrap.inclusion le_sup_left := AlgHom.ext fun _ => rfl
    simpa only [hinc] using htow.symm
  have h2 : avgIdem (SubfieldWrap K F) B e₀ he₀ =
      avgIdem (SubfieldWrap K F₃) B e₀' (he₀.map _) := by
    let _ : Algebra (SubfieldWrap K F) (SubfieldWrap K F₃) :=
      (SubfieldWrap.inclusion le_sup_right).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ (SubfieldWrap K F) (SubfieldWrap K F₃) :=
      IsScalarTower.of_algebraMap_eq' (SubfieldWrap.inclusion le_sup_right).comp_algebraMap.symm
    have htow := avgIdem_tower (F₁ := SubfieldWrap K F) (F₂ := SubfieldWrap K F₃) (B := B) he₀
    have hinc : IsScalarTower.toAlgHom ℚ (SubfieldWrap K F) (SubfieldWrap K F₃) =
        SubfieldWrap.inclusion le_sup_right := AlgHom.ext fun _ => rfl
    simpa only [hinc] using htow.symm
  have heq' : e₁' = e₀' := by
    apply map_subfieldWrap_val_injective F₃
    rw [map_subfieldWrap_comp le_sup_left, map_subfieldWrap_comp le_sup_right, hmap₁, hmap]
  rw [h1, h2]
  congr 1

lemma avgIdemK_add_of_mul_eq_zero {K B : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] {e₁ e₂ : TensorProduct ℚ K B}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hmul : e₁ * e₂ = 0) :
    avgIdemK K B (e₁ + e₂) (isIdempotentElem_add_of_mul_eq_zero h₁ h₂ hmul) =
      avgIdemK K B e₁ h₁ + avgIdemK K B e₂ h₂ := by
  rcases exists_finite_subalg_of_idem (K := K) (B := B) h₁ with ⟨F₁, hF₁, a₁, ha₁, hmap₁⟩
  rcases exists_finite_subalg_of_idem (K := K) (B := B) h₂ with ⟨F₂, hF₂, a₂, ha₂, hmap₂⟩
  let F₃ := F₁ ⊔ F₂
  have hF₃ : FiniteDimensional ℚ (SubfieldWrap K F₃) :=
    @subfieldWrap_finiteDimensional_sup K _ _ F₁ F₂ hF₁ hF₂
  let b₁ : TensorProduct ℚ (SubfieldWrap K F₃) B :=
    Algebra.TensorProduct.map (SubfieldWrap.inclusion le_sup_left) (AlgHom.id ℚ B) a₁
  let b₂ : TensorProduct ℚ (SubfieldWrap K F₃) B :=
    Algebra.TensorProduct.map (SubfieldWrap.inclusion le_sup_right) (AlgHom.id ℚ B) a₂
  have hb₁ : IsIdempotentElem b₁ := ha₁.map _
  have hb₂ : IsIdempotentElem b₂ := ha₂.map _
  have hm₁ : Algebra.TensorProduct.map (SubfieldWrap.val F₃) (AlgHom.id ℚ B) b₁ = e₁ := by
    rw [map_subfieldWrap_comp le_sup_left, hmap₁]
  have hm₂ : Algebra.TensorProduct.map (SubfieldWrap.val F₃) (AlgHom.id ℚ B) b₂ = e₂ := by
    rw [map_subfieldWrap_comp le_sup_right, hmap₂]
  have hbmul : b₁ * b₂ = 0 := by
    apply map_subfieldWrap_val_injective F₃
    rw [map_mul, map_zero, hm₁, hm₂, hmul]
  have hm12 : Algebra.TensorProduct.map (SubfieldWrap.val F₃) (AlgHom.id ℚ B) (b₁ + b₂) =
      e₁ + e₂ := by rw [map_add, hm₁, hm₂]
  rw [avgIdemK_eq F₃ (isIdempotentElem_add_of_mul_eq_zero h₁ h₂ hmul)
        (isIdempotentElem_add_of_mul_eq_zero hb₁ hb₂ hbmul) hm12,
      avgIdemK_eq F₃ h₁ hb₁ hm₁, avgIdemK_eq F₃ h₂ hb₂ hm₂]
  exact avgIdem_add_of_mul_eq_zero hb₁ hb₂ hbmul

lemma avgIdemK_comap {K B B' : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
    (ψ : B →ₐ[ℚ] B') {e : TensorProduct ℚ K B} (he : IsIdempotentElem e) :
    avgIdemK K B' (Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ e) (he.map _) =
      comapRingHom ψ.toRingHom (avgIdemK K B e he) := by
  rcases exists_finite_subalg_of_idem (K := K) (B := B) he with ⟨F, hF, e₀, he₀, hmap⟩
  let e₀' : TensorProduct ℚ (SubfieldWrap K F) B' :=
    Algebra.TensorProduct.map (AlgHom.id ℚ (SubfieldWrap K F)) ψ e₀
  have hcomm : ∀ z : TensorProduct ℚ (SubfieldWrap K F) B,
      Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B')
        (Algebra.TensorProduct.map (AlgHom.id ℚ (SubfieldWrap K F)) ψ z) =
      Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ
        (Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, AlgHom.id_apply, AlgHom.id_apply, AlgHom.id_apply]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  have hmap' : Algebra.TensorProduct.map (SubfieldWrap.val F) (AlgHom.id ℚ B') e₀' =
      Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ e := by
    rw [← hmap]
    exact hcomm e₀
  rw [avgIdemK_eq F (he.map _) (he₀.map _) hmap', avgIdemK_eq F he he₀ hmap]
  exact avgIdem_comap ψ he₀

lemma avgIdemK_one_tmul {K B : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] {eB : B} (heB : IsIdempotentElem eB)
    (he1 : IsIdempotentElem ((1 : K) ⊗ₜ[ℚ] eB)) :
    avgIdemK K B ((1 : K) ⊗ₜ[ℚ] eB) he1 = indicatorIdem eB heB := by
  have hbot : FiniteDimensional ℚ (SubfieldWrap K (⊥ : IntermediateField ℚ K)) :=
    subfieldWrap_finiteDimensional_bot
  let e₀ : TensorProduct ℚ (SubfieldWrap K (⊥ : IntermediateField ℚ K)) B :=
    (1 : SubfieldWrap K ⊥) ⊗ₜ[ℚ] eB
  have he₀ : IsIdempotentElem e₀ :=
    heB.map (Algebra.TensorProduct.includeRight (R := ℚ) (A := SubfieldWrap K ⊥) (B := B))
  have hmap : Algebra.TensorProduct.map (SubfieldWrap.val ⊥) (AlgHom.id ℚ B) e₀ =
      (1 : K) ⊗ₜ[ℚ] eB := by
    dsimp only [e₀]
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [avgIdemK_eq ⊥ he1 he₀ hmap]
  ext Q
  classical
  rw [avgIdem_one_tmul_apply heB he₀ Q, indicatorIdem_apply]

lemma avgIdemK_zero {K B : Type} [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B] :
    avgIdemK K B (0 : TensorProduct ℚ K B) IsIdempotentElem.zero = 0 := by
  have he1 : IsIdempotentElem ((1 : K) ⊗ₜ[ℚ] (0 : B)) := by
    rw [TensorProduct.tmul_zero]; exact IsIdempotentElem.zero
  have h1 := avgIdemK_one_tmul (K := K) (B := B) IsIdempotentElem.zero he1
  rw [indicatorIdem_zero] at h1
  rw [← h1]
  congr 1
  exact (TensorProduct.tmul_zero B (1 : K)).symm

lemma isIdempotentElem_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (e : ι → R) (he : ∀ i ∈ s, IsIdempotentElem (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    IsIdempotentElem (∑ i ∈ s, e i) := by
  classical
  change (∑ i ∈ s, e i) * (∑ i ∈ s, e i) = ∑ i ∈ s, e i
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · exact he i hi
  · intro j hj hji; exact horth i hi j hj hji.symm
  · intro h; exact (h hi).elim

lemma avgIdemK_finset_sum {K B ι : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B] (s : Finset ι) (e : ι → TensorProduct ℚ K B)
    (he : ∀ i, IsIdempotentElem (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0)
    (hsum : IsIdempotentElem (∑ i ∈ s, e i)) :
    avgIdemK K B (∑ i ∈ s, e i) hsum = ∑ i ∈ s, avgIdemK K B (e i) (he i) := by
  classical
  revert horth hsum
  induction s using Finset.induction with
  | empty =>
    intro _ _
    simp only [Finset.sum_empty]
    exact avgIdemK_zero
  | insert a t hat ih =>
    intro horth hsum
    have horth_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → e i * e j = 0 :=
      fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ht_idem : IsIdempotentElem (∑ i ∈ t, e i) :=
      isIdempotentElem_finset_sum t e (fun i _ => he i) horth_t
    have hmul : e a * (∑ i ∈ t, e i) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      exact horth a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun h => hat (h ▸ hj))
    have hadd_eq : ∑ i ∈ insert a t, e i = e a + ∑ i ∈ t, e i := Finset.sum_insert hat
    have hsum' : IsIdempotentElem (e a + ∑ i ∈ t, e i) := hadd_eq ▸ hsum
    have h1 : avgIdemK K B (∑ i ∈ insert a t, e i) hsum =
        avgIdemK K B (e a + ∑ i ∈ t, e i)
          (isIdempotentElem_add_of_mul_eq_zero (he a) ht_idem hmul) := by
      congr 1
    rw [h1, avgIdemK_add_of_mul_eq_zero (he a) ht_idem hmul, ih horth_t ht_idem,
      Finset.sum_insert hat]

/-- Underlying function of the canonical averaging linear map `avgOp`. -/
noncomputable def avgOpFun (K B : Type) [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B]
    (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ) :
    LocallyConstant (PrimeSpectrum B) ℂ :=
  let h := exists_idem_partition f
  ∑ c ∈ h.choose, c • avgIdemK K B (h.choose_spec.choose c) (h.choose_spec.choose_spec.choose c)

lemma avgOpFun_eq_of_partition {K B ι : Type} [Field K] [Algebra ℚ K]
    [CommRing B] [Algebra ℚ B]
    (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ)
    (s : Finset ι) (a : ι → ℂ) (e : ι → TensorProduct ℚ K B)
    (he : ∀ i, IsIdempotentElem (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0)
    (hsum : ∑ i ∈ s, e i = 1)
    (hf : f = ∑ i ∈ s, a i • indicatorIdem (e i) (he i)) :
    avgOpFun K B f = ∑ i ∈ s, a i • avgIdemK K B (e i) (he i) := by
  classical
  let h := exists_idem_partition f
  let t : Finset ℂ := h.choose
  let p : ℂ → TensorProduct ℚ K B := h.choose_spec.choose
  let hp : ∀ c, IsIdempotentElem (p c) := h.choose_spec.choose_spec.choose
  have hp_orth : ∀ c₁ ∈ t, ∀ c₂ ∈ t, c₁ ≠ c₂ → p c₁ * p c₂ = 0 :=
    h.choose_spec.choose_spec.choose_spec.1
  have hp_sum : ∑ c ∈ t, p c = 1 := h.choose_spec.choose_spec.choose_spec.2.1
  have hp_fib : ∀ c ∈ t, (f ⁻¹' {c} : Set (PrimeSpectrum (TensorProduct ℚ K B))) =
      (basicOpen (p c) : Set _) := h.choose_spec.choose_spec.choose_spec.2.2.1
  change ∑ c ∈ t, c • avgIdemK K B (p c) (hp c) = ∑ i ∈ s, a i • avgIdemK K B (e i) (he i)
  have hval_e : ∀ i ∈ s, ∀ P : PrimeSpectrum (TensorProduct ℚ K B),
      e i ∉ P.asIdeal → f P = a i := by
    intro i hi P hP
    rw [hf, locallyConstant_finset_sum_apply, Finset.sum_eq_single i]
    · change a i * indicatorIdem (e i) (he i) P = a i
      rw [indicatorIdem_apply]
      simp [hP]
    · intro j hj hji
      change a j * indicatorIdem (e j) (he j) P = 0
      rw [indicatorIdem_apply]
      have hmem : e j ∈ P.asIdeal := by
        have hmul0 : e i * e j ∈ P.asIdeal := by
          rw [horth i hi j hj hji.symm]; exact P.asIdeal.zero_mem
        exact (P.isPrime.mem_or_mem hmul0).resolve_left hP
      simp [hmem]
    · intro hni; exact (hni hi).elim
  have hprod_zero : ∀ c ∈ t, ∀ i ∈ s, c ≠ a i → p c * e i = 0 := by
    intro c hc i hi hne
    apply basicOpen_idem_inj ((hp c).mul (he i)) IsIdempotentElem.zero
    apply TopologicalSpace.Opens.ext
    ext P
    simp only [basicOpen_zero, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false,
      SetLike.mem_coe, mem_basicOpen, not_not]
    by_contra hnot
    have hpc : p c ∉ P.asIdeal := fun hm => hnot (P.asIdeal.mul_mem_right _ hm)
    have hei : e i ∉ P.asIdeal := fun hm => hnot (P.asIdeal.mul_mem_left _ hm)
    have hf1 : f P = c := by
      have : P ∈ (basicOpen (p c) : Set _) := hpc
      rw [← hp_fib c hc] at this
      exact this
    have hf2 : f P = a i := hval_e i hi P hei
    exact hne (hf1.symm.trans hf2)
  have hpc_split : ∀ c ∈ t, avgIdemK K B (p c) (hp c) =
      ∑ i ∈ s, avgIdemK K B (p c * e i) ((hp c).mul (he i)) := by
    intro c _
    have hpe : p c = ∑ i ∈ s, p c * e i := by
      rw [← Finset.mul_sum, hsum, mul_one]
    have hpe_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (p c * e i) * (p c * e j) = 0 := by
      intro i hi j hj hij
      calc (p c * e i) * (p c * e j) = (p c * p c) * (e i * e j) := by ring
        _ = (p c * p c) * 0 := by rw [horth i hi j hj hij]
        _ = 0 := mul_zero _
    have h1 : avgIdemK K B (p c) (hp c) = avgIdemK K B (∑ i ∈ s, p c * e i) (hpe ▸ hp c) := by
      congr 1
    rw [h1]
    exact avgIdemK_finset_sum s (fun i => p c * e i) (fun i => (hp c).mul (he i)) hpe_orth _
  have hei_split : ∀ i ∈ s, avgIdemK K B (e i) (he i) =
      ∑ c ∈ t, avgIdemK K B (p c * e i) ((hp c).mul (he i)) := by
    intro i _
    have hep : e i = ∑ c ∈ t, p c * e i := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    have hep_orth : ∀ c₁ ∈ t, ∀ c₂ ∈ t, c₁ ≠ c₂ → (p c₁ * e i) * (p c₂ * e i) = 0 := by
      intro c₁ hc₁ c₂ hc₂ hne
      calc (p c₁ * e i) * (p c₂ * e i) = (p c₁ * p c₂) * (e i * e i) := by ring
        _ = 0 * (e i * e i) := by rw [hp_orth c₁ hc₁ c₂ hc₂ hne]
        _ = 0 := zero_mul _
    have h1 : avgIdemK K B (e i) (he i) = avgIdemK K B (∑ c ∈ t, p c * e i) (hep ▸ he i) := by
      congr 1
    rw [h1]
    exact avgIdemK_finset_sum t (fun c => p c * e i) (fun c => (hp c).mul (he i)) hep_orth _
  calc ∑ c ∈ t, c • avgIdemK K B (p c) (hp c)
      = ∑ c ∈ t, c • (∑ i ∈ s, avgIdemK K B (p c * e i) ((hp c).mul (he i))) :=
        Finset.sum_congr rfl fun c hc => by rw [hpc_split c hc]
    _ = ∑ c ∈ t, ∑ i ∈ s, c • avgIdemK K B (p c * e i) ((hp c).mul (he i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.smul_sum
    _ = ∑ c ∈ t, ∑ i ∈ s, a i • avgIdemK K B (p c * e i) ((hp c).mul (he i)) := by
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun i hi => ?_
        by_cases hca : c = a i
        · rw [hca]
        · have hz : p c * e i = 0 := hprod_zero c hc i hi hca
          have havg0 : avgIdemK K B (p c * e i) ((hp c).mul (he i)) = 0 := by
            have h2 : avgIdemK K B (p c * e i) ((hp c).mul (he i)) =
                avgIdemK K B 0 IsIdempotentElem.zero := by congr 1
            rw [h2, avgIdemK_zero]
          rw [havg0, smul_zero, smul_zero]
    _ = ∑ i ∈ s, ∑ c ∈ t, a i • avgIdemK K B (p c * e i) ((hp c).mul (he i)) := Finset.sum_comm
    _ = ∑ i ∈ s, a i • (∑ c ∈ t, avgIdemK K B (p c * e i) ((hp c).mul (he i))) :=
        Finset.sum_congr rfl fun _ _ => Finset.smul_sum.symm
    _ = ∑ i ∈ s, a i • avgIdemK K B (e i) (he i) :=
        Finset.sum_congr rfl fun i hi => by rw [hei_split i hi]

private lemma avgOpFun_add {K B : Type} [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B]
    (f g : LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ) :
    avgOpFun K B (f + g) = avgOpFun K B f + avgOpFun K B g := by
  classical
  rcases exists_idem_partition f with ⟨s, e, he, horth_e, hsum_e, _, hfe⟩
  rcases exists_idem_partition g with ⟨t, q, hq, horth_q, hsum_q, _, hgq⟩
  let u : ℂ × ℂ → TensorProduct ℚ K B := fun p => e p.1 * q p.2
  have hu : ∀ p, IsIdempotentElem (u p) := fun p => (he p.1).mul (hq p.2)
  have hu_orth : ∀ p₁ ∈ s ×ˢ t, ∀ p₂ ∈ s ×ˢ t, p₁ ≠ p₂ → u p₁ * u p₂ = 0 := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_product.mp hp₁ with ⟨h1s, h1t⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2s, h2t⟩
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h2 => hne (Prod.ext h1 h2)
      calc u p₁ * u p₂ = (e p₁.1 * e p₂.1) * (q p₁.2 * q p₂.2) := by dsimp [u]; ring
        _ = (e p₁.1 * e p₂.1) * 0 := by rw [horth_q p₁.2 h1t p₂.2 h2t h2]
        _ = 0 := mul_zero _
    · calc u p₁ * u p₂ = (e p₁.1 * e p₂.1) * (q p₁.2 * q p₂.2) := by dsimp [u]; ring
        _ = 0 * (q p₁.2 * q p₂.2) := by rw [horth_e p₁.1 h1s p₂.1 h2s h1]
        _ = 0 := zero_mul _
  have hu_sum : ∑ p ∈ s ×ˢ t, u p = 1 := by
    rw [Finset.sum_product]
    change ∑ c ∈ s, ∑ d ∈ t, e c * q d = 1
    rw [← Finset.sum_mul_sum, hsum_e, hsum_q, one_mul]
  have hfg : f + g = ∑ p ∈ s ×ˢ t, (p.1 + p.2) • indicatorIdem (u p) (hu p) := by
    ext P
    change f P + g P = (∑ p ∈ s ×ˢ t, (p.1 + p.2) • indicatorIdem (u p) (hu p)) P
    rw [locallyConstant_finset_sum_apply, Finset.sum_product, hfe, hgq,
      locallyConstant_finset_sum_apply, locallyConstant_finset_sum_apply]
    have hmul_ind : ∀ c d, indicatorIdem (e c * q d) ((he c).mul (hq d)) P =
        indicatorIdem (e c) (he c) P * indicatorIdem (q d) (hq d) P := by
      intro c d
      rw [indicatorIdem_apply, indicatorIdem_apply, indicatorIdem_apply]
      by_cases h1 : e c ∈ P.asIdeal
      · simp [h1, P.asIdeal.mul_mem_right _ h1]
      · by_cases h2 : q d ∈ P.asIdeal
        · simp [h1, h2, P.asIdeal.mul_mem_left _ h2]
        · have h12 : e c * q d ∉ P.asIdeal := fun hm =>
            (P.isPrime.mem_or_mem hm).elim h1 h2
          simp [h1, h2, h12]
    have hsum_ind_e : ∑ c ∈ s, indicatorIdem (e c) (he c) P = 1 := by
      have h1 : (∑ c ∈ s, indicatorIdem (e c) (he c)) = indicatorIdem (∑ c ∈ s, e c)
          (hsum_e ▸ IsIdempotentElem.one) := by
        ext Q
        rw [locallyConstant_finset_sum_apply]
        have hind : ∀ (r : Finset ℂ),
            (∀ x ∈ r, ∀ y ∈ r, x ≠ y → e x * e y = 0) →
            ∀ (hr : IsIdempotentElem (∑ x ∈ r, e x)),
            indicatorIdem (∑ x ∈ r, e x) hr Q = ∑ x ∈ r, indicatorIdem (e x) (he x) Q := by
          intro r
          induction r using Finset.induction with
          | empty =>
            intro _ _
            simp only [Finset.sum_empty]
            change indicatorIdem 0 IsIdempotentElem.zero Q = 0
            rw [indicatorIdem_zero]; rfl
          | insert x r' hxr' ihr =>
            intro hr_orth hr
            have hr'_orth : ∀ a ∈ r', ∀ b ∈ r', a ≠ b → e a * e b = 0 :=
              fun a ha b hb hab => hr_orth a (Finset.mem_insert_of_mem ha) b
                (Finset.mem_insert_of_mem hb) hab
            have hr'_idem : IsIdempotentElem (∑ a ∈ r', e a) :=
              isIdempotentElem_finset_sum r' e (fun a _ => he a) hr'_orth
            have hmul0 : e x * (∑ a ∈ r', e a) = 0 := by
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun b hb =>
                hr_orth x (Finset.mem_insert_self x r') b (Finset.mem_insert_of_mem hb)
                  (fun h => hxr' (h ▸ hb))
            have hins : ∑ a ∈ insert x r', e a = e x + ∑ a ∈ r', e a := Finset.sum_insert hxr'
            have hstep : indicatorIdem (∑ a ∈ insert x r', e a) hr =
                indicatorIdem (e x + ∑ a ∈ r', e a)
                  (isIdempotentElem_add_of_mul_eq_zero (he x) hr'_idem hmul0) := by
              congr 1
            rw [hstep, indicatorIdem_add_of_mul_eq_zero (he x) hr'_idem hmul0]
            change indicatorIdem (e x) (he x) Q + indicatorIdem (∑ a ∈ r', e a) hr'_idem Q = _
            rw [ihr hr'_orth hr'_idem, Finset.sum_insert hxr']
        exact (hind s horth_e _).symm
      have h2 := congrArg (fun k : LocallyConstant _ ℂ => k P) h1
      rw [locallyConstant_finset_sum_apply] at h2
      rw [h2]
      have h3 : indicatorIdem (∑ c ∈ s, e c) (hsum_e ▸ IsIdempotentElem.one) =
          indicatorIdem 1 IsIdempotentElem.one := by congr 1
      rw [h3, indicatorIdem_one]; rfl
    have hsum_ind_q : ∑ d ∈ t, indicatorIdem (q d) (hq d) P = 1 := by
      have hind : ∀ (r : Finset ℂ),
          (∀ x ∈ r, ∀ y ∈ r, x ≠ y → q x * q y = 0) →
          ∀ (hr : IsIdempotentElem (∑ x ∈ r, q x)),
          indicatorIdem (∑ x ∈ r, q x) hr P = ∑ x ∈ r, indicatorIdem (q x) (hq x) P := by
        intro r
        induction r using Finset.induction with
        | empty =>
          intro _ _
          simp only [Finset.sum_empty]
          change indicatorIdem 0 IsIdempotentElem.zero P = 0
          rw [indicatorIdem_zero]; rfl
        | insert x r' hxr' ihr =>
          intro hr_orth hr
          have hr'_orth : ∀ a ∈ r', ∀ b ∈ r', a ≠ b → q a * q b = 0 :=
            fun a ha b hb hab => hr_orth a (Finset.mem_insert_of_mem ha) b
              (Finset.mem_insert_of_mem hb) hab
          have hr'_idem : IsIdempotentElem (∑ a ∈ r', q a) :=
            isIdempotentElem_finset_sum r' q (fun a _ => hq a) hr'_orth
          have hmul0 : q x * (∑ a ∈ r', q a) = 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun b hb =>
              hr_orth x (Finset.mem_insert_self x r') b (Finset.mem_insert_of_mem hb)
                (fun h => hxr' (h ▸ hb))
          have hins : ∑ a ∈ insert x r', q a = q x + ∑ a ∈ r', q a := Finset.sum_insert hxr'
          have hstep : indicatorIdem (∑ a ∈ insert x r', q a) hr =
              indicatorIdem (q x + ∑ a ∈ r', q a)
                (isIdempotentElem_add_of_mul_eq_zero (hq x) hr'_idem hmul0) := by
            congr 1
          rw [hstep, indicatorIdem_add_of_mul_eq_zero (hq x) hr'_idem hmul0]
          change indicatorIdem (q x) (hq x) P + indicatorIdem (∑ a ∈ r', q a) hr'_idem P = _
          rw [ihr hr'_orth hr'_idem, Finset.sum_insert hxr']
      have h1 := (hind t horth_q (hsum_q ▸ IsIdempotentElem.one)).symm
      rw [h1]
      have h3 : indicatorIdem (∑ d ∈ t, q d) (hsum_q ▸ IsIdempotentElem.one) =
          indicatorIdem 1 IsIdempotentElem.one := by congr 1
      rw [h3, indicatorIdem_one]; rfl
    have hRHS : ∑ c ∈ s, ∑ d ∈ t, ((c + d) • indicatorIdem (u (c, d)) (hu (c, d))) P =
        (∑ c ∈ s, c * indicatorIdem (e c) (he c) P) * (∑ d ∈ t, indicatorIdem (q d) (hq d) P) +
        (∑ c ∈ s, indicatorIdem (e c) (he c) P) * (∑ d ∈ t, d * indicatorIdem (q d) (hq d) P) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (c + d) * indicatorIdem (e c * q d) ((he c).mul (hq d)) P = _
      rw [hmul_ind c d]
      ring
    rw [hRHS, hsum_ind_e, hsum_ind_q, mul_one, one_mul]
    rfl
  rw [avgOpFun_eq_of_partition (f + g) (s ×ˢ t) (fun p => p.1 + p.2) u hu hu_orth hu_sum hfg,
      avgOpFun_eq_of_partition f s id e he horth_e hsum_e hfe,
      avgOpFun_eq_of_partition g t id q hq horth_q hsum_q hgq,
      Finset.sum_product]
  have he_split : ∀ c ∈ s, avgIdemK K B (e c) (he c) =
      ∑ d ∈ t, avgIdemK K B (u (c, d)) (hu (c, d)) := by
    intro c _
    have h1 : e c = ∑ d ∈ t, e c * q d := by rw [← Finset.mul_sum, hsum_q, mul_one]
    have ho : ∀ d₁ ∈ t, ∀ d₂ ∈ t, d₁ ≠ d₂ → (e c * q d₁) * (e c * q d₂) = 0 := by
      intro d₁ hd₁ d₂ hd₂ hne
      calc (e c * q d₁) * (e c * q d₂) = (e c * e c) * (q d₁ * q d₂) := by ring
        _ = (e c * e c) * 0 := by rw [horth_q d₁ hd₁ d₂ hd₂ hne]
        _ = 0 := mul_zero _
    have h2 : avgIdemK K B (e c) (he c) = avgIdemK K B (∑ d ∈ t, e c * q d) (h1 ▸ he c) := by
      congr 1
    rw [h2]
    exact avgIdemK_finset_sum t (fun d => e c * q d) (fun d => (he c).mul (hq d)) ho _
  have hq_split : ∀ d ∈ t, avgIdemK K B (q d) (hq d) =
      ∑ c ∈ s, avgIdemK K B (u (c, d)) (hu (c, d)) := by
    intro d _
    have h1 : q d = ∑ c ∈ s, e c * q d := by rw [← Finset.sum_mul, hsum_e, one_mul]
    have ho : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → (e c₁ * q d) * (e c₂ * q d) = 0 := by
      intro c₁ hc₁ c₂ hc₂ hne
      calc (e c₁ * q d) * (e c₂ * q d) = (e c₁ * e c₂) * (q d * q d) := by ring
        _ = 0 * (q d * q d) := by rw [horth_e c₁ hc₁ c₂ hc₂ hne]
        _ = 0 := zero_mul _
    have h2 : avgIdemK K B (q d) (hq d) = avgIdemK K B (∑ c ∈ s, e c * q d) (h1 ▸ hq d) := by
      congr 1
    rw [h2]
    exact avgIdemK_finset_sum s (fun c => e c * q d) (fun c => (he c).mul (hq d)) ho _
  calc ∑ c ∈ s, ∑ d ∈ t, (c + d) • avgIdemK K B (u (c, d)) (hu (c, d))
      = ∑ c ∈ s, (∑ d ∈ t, c • avgIdemK K B (u (c, d)) (hu (c, d)) +
          ∑ d ∈ t, d • avgIdemK K B (u (c, d)) (hu (c, d))) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => add_smul c d _
    _ = (∑ c ∈ s, ∑ d ∈ t, c • avgIdemK K B (u (c, d)) (hu (c, d))) +
        (∑ c ∈ s, ∑ d ∈ t, d • avgIdemK K B (u (c, d)) (hu (c, d))) := Finset.sum_add_distrib
    _ = (∑ c ∈ s, c • (∑ d ∈ t, avgIdemK K B (u (c, d)) (hu (c, d)))) +
        (∑ d ∈ t, d • (∑ c ∈ s, avgIdemK K B (u (c, d)) (hu (c, d)))) := by
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum.symm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum.symm
    _ = (∑ c ∈ s, c • avgIdemK K B (e c) (he c)) + (∑ d ∈ t, d • avgIdemK K B (q d) (hq d)) := by
        congr 1
        · exact Finset.sum_congr rfl fun c hc => by rw [he_split c hc]
        · exact Finset.sum_congr rfl fun d hd => by rw [hq_split d hd]

private lemma avgOpFun_smul {K B : Type} [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B]
    (z : ℂ) (f : LocallyConstant (PrimeSpectrum (TensorProduct ℚ K B)) ℂ) :
    avgOpFun K B (z • f) = z • avgOpFun K B f := by
  classical
  rcases exists_idem_partition f with ⟨s, e, he, horth, hsum, _, hfe⟩
  have hzf : z • f = ∑ c ∈ s, (z * c) • indicatorIdem (e c) (he c) := by
    rw [hfe, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
  rw [avgOpFun_eq_of_partition (z • f) s (fun c => z * c) e he horth hsum hzf,
      avgOpFun_eq_of_partition f s id e he horth hsum hfe, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]; rfl

/-- The canonical averaging operator `AvgOps` on all characteristic-0 fields and `ℚ`-algebras. -/
noncomputable def canonicalAvgOps : AvgOps where
  avgOp K _ _ B _ _ :=
    { toFun := avgOpFun K B
      map_add' := avgOpFun_add
      map_smul' := avgOpFun_smul }
  avgOp_includeRight K _ _ B _ _ g := by
    classical
    rcases exists_idem_partition g with ⟨s, eB, heB, horth, hsum, _, hge⟩
    let inc := Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := B)
    have hcomap : comapRingHom inc.toRingHom g =
        ∑ c ∈ s, c • indicatorIdem (inc (eB c)) ((heB c).map inc) := by
      rw [hge, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul]
      congr 1
    have horth' : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → inc (eB c₁) * inc (eB c₂) = 0 := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [← map_mul, horth c₁ hc₁ c₂ hc₂ hne, map_zero]
    have hsum' : ∑ c ∈ s, inc (eB c) = 1 := by
      rw [← map_sum, hsum, map_one]
    change avgOpFun K B (comapRingHom inc.toRingHom g) = g
    rw [avgOpFun_eq_of_partition _ s id (fun c => inc (eB c)) (fun c => (heB c).map inc)
          horth' hsum' hcomap, hge]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    exact avgIdemK_one_tmul (heB c) ((heB c).map inc)
  avgOp_natural K _ _ B B' _ _ _ _ ψ f := by
    classical
    rcases exists_idem_partition f with ⟨s, e, he, horth, hsum, _, hfe⟩
    let Φ := Algebra.TensorProduct.map (AlgHom.id ℚ K) ψ
    have hcomap : comapRingHom Φ.toRingHom f =
        ∑ c ∈ s, c • indicatorIdem (Φ (e c)) ((he c).map Φ) := by
      rw [hfe, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul]
      congr 1
    have horth' : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → Φ (e c₁) * Φ (e c₂) = 0 := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [← map_mul, horth c₁ hc₁ c₂ hc₂ hne, map_zero]
    have hsum' : ∑ c ∈ s, Φ (e c) = 1 := by
      rw [← map_sum, hsum, map_one]
    change avgOpFun K B' (comapRingHom Φ.toRingHom f) =
      comapRingHom ψ.toRingHom (avgOpFun K B f)
    rw [avgOpFun_eq_of_partition _ s id (fun c => Φ (e c)) (fun c => (he c).map Φ)
          horth' hsum' hcomap,
        avgOpFun_eq_of_partition f s id e he horth hsum hfe, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    congr 1
    exact avgIdemK_comap ψ (he c)

end OMA.GlueA

namespace OMA.M4

open Polynomial
open scoped Polynomial

/-- Every `x : ℚ_[p]` can be cleared into `ℤ_[p]` by multiplying by a power of `p`. -/
lemma padic_pow_mul_mem_padicInt (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ m : ℕ, ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1 := by
  have hp2 : (2 : ℕ) ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rcases exists_nat_gt ‖x‖ with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
  have hpow : (N : ℝ) ≤ (p : ℝ) ^ N := by
    have hnat : N ≤ p ^ N := le_trans (le_of_lt (Nat.lt_two_pow_self (n := N)))
      (Nat.pow_le_pow_left hp2 N)
    exact_mod_cast hnat
  have hle : ‖x‖ ≤ (p : ℝ) ^ N := le_trans (le_of_lt hN) hpow
  have hpN_pos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos hp_pos N
  rw [inv_mul_le_iff₀ hpN_pos, mul_one]
  exact hle

/-- Every `α : ℤ_[p]` is congruent modulo `p^M` to some integer `c : ℤ`. -/
lemma exists_int_approx_padicInt (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (M : ℕ) :
    ∃ (c : ℤ) (γ : ℤ_[p]), α - (c : ℤ_[p]) = (p : ℤ_[p]) ^ M * γ := by
  let z : ZMod (p ^ M) := PadicInt.toZModPow M α
  have : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  let c : ℤ := (z.val : ℕ)
  have hker : α - (c : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow M) := by
    rw [RingHom.mem_ker, map_sub]
    change z - PadicInt.toZModPow M ((z.val : ℕ) : ℤ_[p]) = 0
    rw [map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  rcases hker with ⟨γ, hγ⟩
  exact ⟨c, γ, hγ⟩

/-- Any matrix over `ℤ_[p]` of the form `1 + p • X` is invertible over `ℤ_[p]`. -/
lemma isUnit_matrix_one_add_p_smul (p : ℕ) [Fact p.Prime] {D : ℕ}
    (X : Matrix (Fin D) (Fin D) ℤ_[p]) :
    IsUnit ((1 : Matrix (Fin D) (Fin D) ℤ_[p]) + (p : ℤ_[p]) • X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  let W : Matrix (Fin D) (Fin D) ℤ_[p] := 1 + (p : ℤ_[p]) • X
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hW_mod : W.map PadicInt.toZMod = 1 := by
    ext i j
    simp [W, Matrix.one_apply, hp0]
  have hdet_mod : PadicInt.toZMod W.det = 1 := by
    rw [RingHom.map_det]
    change (W.map PadicInt.toZMod).det = 1
    rw [hW_mod, Matrix.det_one]
  by_contra hnu
  have hmem : W.det ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact hnu
  rw [RingHom.mem_ker, hdet_mod] at hmem
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  exact one_ne_zero hmem

/-- Distinct primes `q ≠ p` are units in `ℤ_[p]`. -/
lemma isUnit_prime_in_padicInt {p q : ℕ} [Fact p.Prime] (hq : Nat.Prime q) (hne : q ≠ p) :
    IsUnit (q : ℤ_[p]) := by
  by_contra hnu
  have hmem : (q : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact hnu
  rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hmem
  rcases (hq.eq_one_or_self_of_dvd p hmem) with h1 | h2
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hne h2.symm

/-- For any two `ℚ`-modules `M, N`, the canonical map `M ⊗[ℤ] N → M ⊗[ℚ] N` is injective. -/
lemma tensor_int_to_rat_injective (M N : Type*) [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] :
    Function.Injective (TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ℚ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun z n => by
              change m ⊗ₜ[ℚ] (z • n) = z • (m ⊗ₜ[ℚ] n)
              rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul,
                Int.cast_smul_eq_zsmul ℚ] }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun z m => by
          ext n
          change (z • m) ⊗ₜ[ℚ] n = z • (m ⊗ₜ[ℚ] n)
          rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul',
            Int.cast_smul_eq_zsmul ℚ] } : TensorProduct ℤ M N →ₗ[ℤ] TensorProduct ℚ M N) := by
  let fwd : TensorProduct ℤ M N →ₗ[ℤ] TensorProduct ℚ M N :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ℚ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun z n => by
              change m ⊗ₜ[ℚ] (z • n) = z • (m ⊗ₜ[ℚ] n)
              rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul,
                Int.cast_smul_eq_zsmul ℚ] }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun z m => by
          ext n
          change (z • m) ⊗ₜ[ℚ] n = z • (m ⊗ₜ[ℚ] n)
          rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul',
            Int.cast_smul_eq_zsmul ℚ] }
  have hsmul_bal : ∀ (q : ℚ) (m : M) (n : N), (q • m) ⊗ₜ[ℤ] n = m ⊗ₜ[ℤ] (q • n) := by
    intro q m n
    let a : ℤ := q.num
    let b : ℤ := (q.den : ℤ)
    have hb : (b : ℚ) ≠ 0 := by dsimp [b]; exact_mod_cast q.den_nz
    have hq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
    have hbm : (b : ℚ) • (q • m) = a • m := by
      rw [smul_smul, hq, mul_div_cancel₀ _ hb, Int.cast_smul_eq_zsmul]
    have hbn : (b : ℚ) • ((b : ℚ)⁻¹ • n) = n := by
      rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
    have hqn : a • ((b : ℚ)⁻¹ • n) = q • n := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, hq, div_eq_mul_inv]
    calc (q • m) ⊗ₜ[ℤ] n
        = (q • m) ⊗ₜ[ℤ] (b • ((b : ℚ)⁻¹ • n)) := by
            rw [← Int.cast_smul_eq_zsmul ℚ, hbn]
      _ = (b • (q • m)) ⊗ₜ[ℤ] ((b : ℚ)⁻¹ • n) := (TensorProduct.smul_tmul b (q • m) _).symm
      _ = (a • m) ⊗ₜ[ℤ] ((b : ℚ)⁻¹ • n) := by rw [← Int.cast_smul_eq_zsmul ℚ, hbm]
      _ = m ⊗ₜ[ℤ] (a • ((b : ℚ)⁻¹ • n)) := TensorProduct.smul_tmul a m _
      _ = m ⊗ₜ[ℤ] (q • n) := by rw [hqn]
  let sm : ℚ → TensorProduct ℤ M N →ₗ[ℤ] TensorProduct ℤ M N :=
    fun q => LinearMap.rTensor N ((LinearMap.lsmul ℚ M q).restrictScalars ℤ)
  let _ : Module ℚ (TensorProduct ℤ M N) :=
    { smul := fun q x => sm q x
      one_smul := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => exact map_zero (sm 1)
        | tmul m n =>
          change ((1 : ℚ) • m) ⊗ₜ[ℤ] n = m ⊗ₜ[ℤ] n
          rw [one_smul]
        | add u v hu hv =>
          exact (map_add (sm 1) u v).trans (congrArg₂ (· + ·) hu hv)
      mul_smul := fun q₁ q₂ x => by
        induction x using TensorProduct.induction_on with
        | zero =>
          change sm (q₁ * q₂) 0 = sm q₁ (sm q₂ 0)
          rw [map_zero, map_zero, map_zero]
        | tmul m n =>
          change ((q₁ * q₂) • m) ⊗ₜ[ℤ] n = (q₁ • (q₂ • m)) ⊗ₜ[ℤ] n
          rw [mul_smul]
        | add u v hu hv =>
          change sm (q₁ * q₂) (u + v) = sm q₁ (sm q₂ (u + v))
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv
      smul_zero := fun q => map_zero (sm q)
      smul_add := fun q x y => map_add (sm q) x y
      add_smul := fun q₁ q₂ x => by
        induction x using TensorProduct.induction_on with
        | zero =>
          change sm (q₁ + q₂) 0 = sm q₁ 0 + sm q₂ 0
          rw [map_zero, map_zero, map_zero, add_zero]
        | tmul m n =>
          change ((q₁ + q₂) • m) ⊗ₜ[ℤ] n = (q₁ • m) ⊗ₜ[ℤ] n + (q₂ • m) ⊗ₜ[ℤ] n
          rw [add_smul, TensorProduct.add_tmul]
        | add u v hu hv =>
          change sm (q₁ + q₂) (u + v) = sm q₁ (u + v) + sm q₂ (u + v)
          rw [map_add, map_add, map_add]
          have hadd : sm (q₁ + q₂) u + sm (q₁ + q₂) v =
              (sm q₁ u + sm q₂ u) + (sm q₁ v + sm q₂ v) := congrArg₂ (· + ·) hu hv
          rw [hadd]
          abel
      zero_smul := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => exact map_zero (sm 0)
        | tmul m n =>
          change ((0 : ℚ) • m) ⊗ₜ[ℤ] n = 0
          rw [zero_smul, TensorProduct.zero_tmul]
        | add u v hu hv =>
          change sm 0 (u + v) = 0
          rw [map_add]
          exact (congrArg₂ (· + ·) hu hv).trans (add_zero 0) }
  let bwd : TensorProduct ℚ M N →ₗ[ℚ] TensorProduct ℤ M N :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ℤ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun q n => (hsmul_bal q m n).symm }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun q m => by ext n; rfl }
  have hinv : ∀ x : TensorProduct ℤ M N, bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rfl
    | add u v hu hv => simp [map_add, hu, hv]
  exact Function.LeftInverse.injective hinv

/-- Subring `A = {k ∈ K | ‖ιK k‖ ≤ 1}` of a finite-dimensional subfield `K →ₐ[ℚ] ℚ_[p]`. -/
noncomputable def padicIntSubring {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p]) : Subring K :=
  { carrier := {k : K | ‖ιK k‖ ≤ 1}
    mul_mem' := fun {a b} ha hb => by
      change ‖ιK (a * b)‖ ≤ 1
      rw [map_mul, norm_mul]
      exact mul_le_one₀ ha (norm_nonneg _) hb
    one_mem' := by change ‖ιK 1‖ ≤ 1; rw [map_one, norm_one]
    add_mem' := fun {a b} ha hb => by
      change ‖ιK (a + b)‖ ≤ 1
      rw [map_add]
      exact le_trans (Padic.nonarchimedean (ιK a) (ιK b)) (max_le ha hb)
    zero_mem' := by change ‖ιK 0‖ ≤ 1; rw [map_zero, norm_zero]; norm_num
    neg_mem' := fun {a} ha => by change ‖ιK (-a)‖ ≤ 1; rw [map_neg, norm_neg]; exact ha }

/-- Embedding `A = padicIntSubring ιK →ₐ[ℤ] ℤ_[p]`. -/
noncomputable def padicIntSubringToZp {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p]) : padicIntSubring ιK →ₐ[ℤ] ℤ_[p] :=
  { toFun := fun a => ⟨ιK a.1, a.2⟩
    map_one' := Subtype.ext (map_one ιK)
    map_mul' := fun a b => Subtype.ext (map_mul ιK a.1 b.1)
    map_zero' := Subtype.ext (map_zero ιK)
    map_add' := fun a b => Subtype.ext (map_add ιK a.1 b.1)
    commutes' := fun z => Subtype.ext (map_intCast ιK z) }

/-- Canonical map `A ⊗[ℤ] ℤ_[p] →ₐ[ℤ] K ⊗[ℚ] ℚ_[p]`. -/
noncomputable def subringTensorToQ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p]) :
    TensorProduct ℤ (padicIntSubring ιK) ℤ_[p] →ₐ[ℤ] TensorProduct ℚ K ℚ_[p] :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := K) (B := ℚ_[p])).restrictScalars
      ℤ).comp
      { toRingHom := (padicIntSubring ιK).subtype
        commutes' := fun z => map_intCast (padicIntSubring ιK).subtype z })
    (((Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := ℚ_[p])).restrictScalars ℤ).comp
      (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]))
    (fun _ _ => Commute.all _ _)

/-- Multiplication map `K ⊗[ℚ] ℚ_[p] →ₐ[ℚ] ℚ_[p]`. -/
noncomputable def mulMapQ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p]) : TensorProduct ℚ K ℚ_[p] →ₐ[ℚ] ℚ_[p] :=
  Algebra.TensorProduct.lift ιK (AlgHom.id ℚ ℚ_[p]) (fun _ _ => Commute.all _ _)

/-- Cayley–Hamilton step on `AdjoinRoot g`: if `g ∈ ℚ_[p][X]` is monic with `g.natDegree ≥ 1`
and `g.eval αP ≠ 0` for `αP ∈ ℤ_[p]`, then there exist `M : ℕ`, `c : ℤ`, `γZ : ℤ_[p]`, and
coefficients `a : Fin g.natDegree → ℤ_[p]` such that `αP - c = p ^ M * γZ` and
`p * (-∑ k, a k • γR ^ (D - k)) = 1` in `AdjoinRoot g` where `γR = (X - c) / p ^ M`. -/
private lemma exists_p_inv_mod_g {p : ℕ} [Fact p.Prime] {g : ℚ_[p][X]} (hg_mon : g.Monic)
    (_hD_pos : 0 < g.natDegree) {αZ : ℤ_[p]} (hg_eval_ne : g.eval (αZ : ℚ_[p]) ≠ 0) :
    ∃ (M : ℕ) (c : ℤ) (γZ : ℤ_[p]) (a : Fin g.natDegree → ℤ_[p]),
      αZ - (c : ℤ_[p]) = (p : ℤ_[p]) ^ M * γZ ∧
      let R' := AdjoinRoot g
      let γR : R' := (AdjoinRoot.root g - algebraMap ℚ_[p] R' (c : ℚ_[p])) *
        algebraMap ℚ_[p] R' (((p : ℚ_[p]) ^ M)⁻¹)
      (p : ℚ_[p]) • (-(∑ k : Fin g.natDegree,
        (algebraMap ℤ_[p] ℚ_[p] (a k)) • γR ^ (g.natDegree - k.1))) = 1 := by
  classical
  let αP : ℚ_[p] := (αZ : ℚ_[p])
  let D := g.natDegree
  set eg : ℚ_[p] := g.eval αP
  rcases Polynomial.dvd_iff_isRoot.mpr (by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_self] :
    (g - C eg).IsRoot αP) with ⟨q_bez, hq_bez⟩
  set u : ℚ_[p][X] := -C eg⁻¹ * q_bez with hu_def
  set v : ℚ_[p][X] := C eg⁻¹ with hv_def
  have hbez : u * (X - C αP) + v * g = 1 := by
    have h1 : g = C eg + (X - C αP) * q_bez := eq_add_of_sub_eq' hq_bez
    have hinv : C eg⁻¹ * C eg = (1 : ℚ_[p][X]) := by
      rw [← map_mul, inv_mul_cancel₀ hg_eval_ne, map_one]
    calc u * (X - C αP) + v * g
        = -C eg⁻¹ * q_bez * (X - C αP) + C eg⁻¹ * (C eg + (X - C αP) * q_bez) := by
            rw [hu_def, hv_def]; conv_lhs => rw [h1]
      _ = C eg⁻¹ * C eg := by ring
      _ = 1 := hinv
  let R' := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_mon.ne_zero
  let b : Module.Basis (Fin D) ℚ_[p] R' :=
    pb.basis.reindex (finCongr (AdjoinRoot.powerBasis_dim hg_mon.ne_zero))
  let L : R' →ₐ[ℚ_[p]] Matrix (Fin D) (Fin D) ℚ_[p] :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℚ_[p] R')
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hlmul : Algebra.lmul ℚ_[p] R' r = 0 := (LinearMap.toMatrixAlgEquiv b).injective
      (hr.trans (map_zero _).symm)
    have h1 := LinearMap.congr_fun hlmul 1
    simpa using h1
  let xR : R' := AdjoinRoot.root g
  let uR : R' := AdjoinRoot.mk g u
  have hxR_inv : (xR - algebraMap ℚ_[p] R' αP) * uR = 1 := by
    have h1 := congrArg (AdjoinRoot.mk g) hbez
    rw [map_add, map_mul (AdjoinRoot.mk g) u, map_mul (AdjoinRoot.mk g) v, map_one, map_sub,
      AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C, mul_comm] at h1
    exact h1
  let U : Matrix (Fin D) (Fin D) ℚ_[p] := L uR
  have hM_exists : ∀ idx : Fin D × Fin D, ∃ m : ℕ, ‖(p : ℚ_[p]) ^ m * U idx.1 idx.2‖ ≤ 1 :=
    fun idx => padic_pow_mul_mem_padicInt p (U idx.1 idx.2)
  choose m_of hm_of using hM_exists
  let M0 : ℕ := Finset.univ.sup m_of
  let M : ℕ := M0 + 1
  have hU_le : ∀ i j : Fin D, ‖(p : ℚ_[p]) ^ M0 * U i j‖ ≤ 1 := by
    intro i j
    have hle : m_of (i, j) ≤ M0 := Finset.le_sup (Finset.mem_univ (i, j))
    have hsplit : (p : ℚ_[p]) ^ M0 * U i j =
        (p : ℚ_[p]) ^ (M0 - m_of (i, j)) * ((p : ℚ_[p]) ^ (m_of (i, j)) * U i j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, norm_mul, norm_pow, Padic.norm_p]
    have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      exact_mod_cast (Fact.out : p.Prime).one_le)
    exact mul_le_one₀ (pow_le_one₀ (by positivity) hp1) (norm_nonneg _) (hm_of (i, j))
  let U₀ : Matrix (Fin D) (Fin D) ℤ_[p] := fun i j => ⟨(p : ℚ_[p]) ^ M0 * U i j, hU_le i j⟩
  have hU₀_map : U₀.map (algebraMap ℤ_[p] ℚ_[p]) = ((p : ℚ_[p]) ^ M0) • U := by
    ext i j; rfl
  rcases exists_int_approx_padicInt p αZ M with ⟨c, γZ, hαc⟩
  have hαc_Q : αP - (c : ℚ_[p]) = (p : ℚ_[p]) ^ M * (γZ : ℚ_[p]) := by
    have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hαc
    simpa [αP, map_sub, map_mul, map_pow, map_intCast, map_natCast] using this
  have hpM_Q : (p : ℚ_[p]) ^ M ≠ 0 :=
    pow_ne_zero M (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let W : Matrix (Fin D) (Fin D) ℤ_[p] := 1 + (p : ℤ_[p]) • (γZ • U₀)
  rcases isUnit_matrix_one_add_p_smul p (γZ • U₀) with ⟨Wu, hWu⟩
  let W_inv : Matrix (Fin D) (Fin D) ℤ_[p] := (↑Wu⁻¹ : Matrix (Fin D) (Fin D) ℤ_[p])
  have hW_mul : W * W_inv = 1 := by dsimp only [W, W_inv]; rw [← hWu]; exact Wu.mul_inv
  let N₀ : Matrix (Fin D) (Fin D) ℤ_[p] := W_inv * U₀
  let γR : R' := (xR - algebraMap ℚ_[p] R' (c : ℚ_[p])) * algebraMap ℚ_[p] R' (((p : ℚ_[p]) ^ M)⁻¹)
  let N₀Q : Matrix (Fin D) (Fin D) ℚ_[p] := N₀.map (algebraMap ℤ_[p] ℚ_[p])
  let WQ : Matrix (Fin D) (Fin D) ℚ_[p] := W.map (algebraMap ℤ_[p] ℚ_[p])
  let W_invQ : Matrix (Fin D) (Fin D) ℚ_[p] := W_inv.map (algebraMap ℤ_[p] ℚ_[p])
  have hWQ_eq : WQ = 1 + (αP - (c : ℚ_[p])) • U := by
    ext i j
    dsimp only [WQ, W]
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_natCast,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : algebraMap ℤ_[p] ℚ_[p] (if i = j then (1 : ℤ_[p]) else 0) =
        if i = j then (1 : ℚ_[p]) else 0 := by split_ifs <;> simp
    have h2 : algebraMap ℤ_[p] ℚ_[p] (U₀ i j) = (p : ℚ_[p]) ^ M0 * U i j := rfl
    rw [h1, h2, hαc_Q]
    change (if i = j then (1 : ℚ_[p]) else 0) +
        (p : ℚ_[p]) * ((γZ : ℚ_[p]) * ((p : ℚ_[p]) ^ M0 * U i j)) =
      (if i = j then (1 : ℚ_[p]) else 0) + (p : ℚ_[p]) ^ (M0 + 1) * (γZ : ℚ_[p]) * U i j
    rw [pow_succ']
    ring
  have hL_γR : L γR = (((p : ℚ_[p]) ^ M)⁻¹) • (L (xR - algebraMap ℚ_[p] R' αP) * WQ) := by
    have hsplit : xR - algebraMap ℚ_[p] R' (c : ℚ_[p]) =
        (xR - algebraMap ℚ_[p] R' αP) * (1 + (αP - (c : ℚ_[p])) • uR) := by
      rw [mul_add, mul_one, mul_smul_comm, hxR_inv, Algebra.smul_def, mul_one, map_sub]
      ring
    dsimp only [γR]
    rw [hsplit, map_mul, map_mul, map_add, map_one, map_smul, AlgHom.commutes, ← hWQ_eq,
      Algebra.algebraMap_eq_smul_one (((p : ℚ_[p]) ^ M)⁻¹), mul_smul_comm, mul_one]
  have hL_inv : L γR * ((p : ℚ_[p]) • N₀Q) = 1 := by
    have hN₀Q : (p : ℚ_[p]) • N₀Q = W_invQ * (((p : ℚ_[p]) ^ M) • U) := by
      dsimp only [N₀Q, N₀, W_invQ]
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hU₀_map, ← Matrix.mul_smul, smul_smul, ← pow_succ']
    have hW_inv_mul : WQ * W_invQ = 1 := by
      dsimp only [WQ, W_invQ]
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hW_mul, map_one]
    have hxU : L (xR - algebraMap ℚ_[p] R' αP) * U = 1 := by
      dsimp only [U]; rw [← map_mul, hxR_inv, map_one]
    rw [hL_γR, hN₀Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hpM_Q, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc WQ, hW_inv_mul,
      Matrix.one_mul, hxU]
  have hL_inv_comm : ((p : ℚ_[p]) • N₀Q) * L γR = 1 := mul_eq_one_comm.mp hL_inv
  have hN₀_comm : Commute (L γR) N₀Q := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h1 : (p : ℚ_[p]) • (L γR * N₀Q) = 1 := by rw [← Matrix.mul_smul, hL_inv]
    have h2 : (p : ℚ_[p]) • (N₀Q * L γR) = 1 := by rw [← Matrix.smul_mul, hL_inv_comm]
    exact smul_right_injective _ hp0 (h1.trans h2.symm)
  let P : ℤ_[p][X] := N₀.charpoly
  have hP_mon : P.Monic := Matrix.charpoly_monic N₀
  have hP_deg : P.natDegree = D := by
    dsimp only [P]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hCH_Q : ∑ k ∈ Finset.range (D + 1),
      (algebraMap ℤ_[p] ℚ_[p] (P.coeff k)) • N₀Q ^ k = 0 := by
    have hmap := congrArg (RingHom.mapMatrix (algebraMap ℤ_[p] ℚ_[p]))
      (Matrix.aeval_self_charpoly N₀)
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hP_deg, map_sum] at hmap
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans hmap
    have hpow : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (N₀ ^ k) = N₀Q ^ k := map_pow _ N₀ k
    have hscal : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix
        (algebraMap ℤ_[p] (Matrix (Fin D) (Fin D) ℤ_[p]) (P.coeff k)) =
        algebraMap ℚ_[p] (Matrix (Fin D) (Fin D) ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] (P.coeff k)) := by
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp
    change (algebraMap ℤ_[p] ℚ_[p]).mapMatrix
        (algebraMap ℤ_[p] (Matrix (Fin D) (Fin D) ℤ_[p]) (P.coeff k) * N₀ ^ k) = _
    rw [map_mul, hscal, hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  set pQ : ℚ_[p] := (p : ℚ_[p])
  set Lγ : Matrix (Fin D) (Fin D) ℚ_[p] := L γR
  have hCH_scaled : (1 : Matrix (Fin D) (Fin D) ℚ_[p]) +
      pQ • L (∑ k : Fin D,
        (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1)) •
          γR ^ (D - k.1)) = 0 := by
    have h0 : ((pQ ^ D) • Lγ ^ D) *
        (∑ k ∈ Finset.range (D + 1), (algebraMap ℤ_[p] ℚ_[p] (P.coeff k)) • N₀Q ^ k) = 0 := by
      rw [hCH_Q, Matrix.mul_zero]
    rw [Matrix.mul_sum, Finset.sum_range_succ] at h0
    have htop : ((pQ ^ D) • Lγ ^ D) *
        ((algebraMap ℤ_[p] ℚ_[p] (P.coeff D)) • N₀Q ^ D) = 1 := by
      have hPD : P.coeff D = 1 := by rw [← hP_deg]; exact hP_mon.coeff_natDegree
      rw [hPD, map_one, one_smul, Matrix.smul_mul, ← Matrix.mul_smul, ← _root_.smul_pow,
        ← (hN₀_comm.smul_right pQ).mul_pow, hL_inv, one_pow]
    have hlow : ∑ k ∈ Finset.range D,
        ((pQ ^ D) • Lγ ^ D) * ((algebraMap ℤ_[p] ℚ_[p] (P.coeff k)) • N₀Q ^ k) =
        pQ • L (∑ k : Fin D,
          (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1)) •
            γR ^ (D - k.1)) := by
      rw [← Fin.sum_univ_eq_sum_range, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkD : k.1 < D := k.2
      have hpow_p : pQ ^ D = pQ * pQ ^ (D - 1 - k.1) * pQ ^ k.1 := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hpow_L : Lγ ^ D * (pQ • N₀Q) ^ k.1 = Lγ ^ (D - k.1) := by
        have hsplit : Lγ ^ D = Lγ ^ (D - k.1) * Lγ ^ k.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkD)]
        rw [hsplit, Matrix.mul_assoc, ← (hN₀_comm.smul_right pQ).mul_pow, hL_inv, one_pow,
          Matrix.mul_one]
      have hcoeff_eq : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1) =
          pQ ^ (D - 1 - k.1) * algebraMap ℤ_[p] ℚ_[p] (P.coeff k.1) := by
        rw [map_mul, map_pow, map_natCast]
      rw [map_smul, map_pow, smul_smul, hcoeff_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hscal_eq : pQ ^ D * algebraMap ℤ_[p] ℚ_[p] (P.coeff k.1) =
          (pQ * (pQ ^ (D - 1 - k.1) * algebraMap ℤ_[p] ℚ_[p] (P.coeff k.1))) * pQ ^ k.1 := by
        rw [hpow_p]; ring
      rw [hscal_eq, ← smul_smul, ← Matrix.mul_smul, ← _root_.smul_pow, hpow_L]
    rw [htop, hlow, add_comm] at h0
    exact h0
  refine ⟨M, c, γZ, fun k => (p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1, hαc, ?_⟩
  dsimp only
  have hL0 : L ((1 : R') + pQ • ∑ k : Fin D,
      (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1)) •
        γR ^ (D - k.1)) = 0 := by
    rw [map_add, map_one, map_smul]
    exact hCH_scaled
  have hR0 : (1 : R') + pQ • ∑ k : Fin D,
      (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (D - 1 - k.1) * P.coeff k.1)) • γR ^ (D - k.1) = 0 :=
    hL_inj (hL0.trans (map_zero L).symm)
  rw [smul_neg]
  exact eq_of_sub_eq_zero (by linear_combination -hR0)

/-- Core `n = 1` Cayley–Hamilton lemma: for any finite-dimensional subfield `ιK : K →ₐ[ℚ] ℚ_[p]`,
the kernel of `mulMapQ ιK : K ⊗[ℚ] ℚ_[p] → ℚ_[p]` is contained in the image of
`A ⊗[ℤ] ℤ_[p] → K ⊗[ℚ] ℚ_[p]` where `A = padicIntSubring ιK`. -/
lemma ker_mulMapQ_subset_range {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (ιK : K →ₐ[ℚ] ℚ_[p]) :
    ∀ z : TensorProduct ℚ K ℚ_[p], mulMapQ ιK z = 0 →
      z ∈ Set.range (subringTensorToQ ιK) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rcases Field.exists_primitive_element ℚ K with ⟨α₀, hα₀⟩
  rcases padic_pow_mul_mem_padicInt p (ιK α₀) with ⟨r₀, hr₀⟩
  let α : K := (p : K) ^ r₀ * α₀
  have hα_mem : α ∈ padicIntSubring ιK := by
    change ‖ιK ((p : K) ^ r₀ * α₀)‖ ≤ 1
    rw [map_mul, map_pow, map_natCast]
    exact hr₀
  have hα_gen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_simple_le_iff]
    have hα₀_eq : α₀ = algebraMap ℚ K (((p : ℚ) ^ r₀)⁻¹) * α := by
      dsimp [α]
      rw [← mul_assoc, map_inv₀, map_pow, map_natCast, inv_mul_cancel₀
        (pow_ne_zero r₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)), one_mul]
    rw [hα₀_eq]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self ℚ α)
  have hint : IsIntegral ℚ α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  let f : ℚ[X] := minpoly ℚ α
  have hf_mon : f.Monic := minpoly.monic hint
  have hf_irr : Irreducible f := minpoly.irreducible hint
  let αP : ℚ_[p] := ιK α
  let fP : ℚ_[p][X] := f.map (algebraMap ℚ ℚ_[p])
  have hfP_mon : fP.Monic := hf_mon.map (algebraMap ℚ ℚ_[p])
  have hroot : fP.IsRoot αP := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 := congrArg ιK (minpoly.aeval ℚ α)
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
    exact h1
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨g, hfg⟩
  have hg_mon : g.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C αP)
    (hfg ▸ hfP_mon)
  have hsurj_aeval : Function.Surjective (Polynomial.aeval (R := ℚ) α) := by
    let S : Subalgebra ℚ K := (Polynomial.aeval (R := ℚ) α).range
    have hinv : ∀ y ∈ S, y⁻¹ ∈ S := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0; rw [inv_zero]; exact S.zero_mem
      · have : FiniteDimensional ℚ S :=
          Submodule.finiteDimensional_of_le (le_top : S.toSubmodule ≤ ⊤)
        let m : S →ₗ[ℚ] S :=
          { toFun := fun z => ⟨y * z.1, S.mul_mem hy z.2⟩
            map_add' := fun z1 z2 => Subtype.ext (mul_add y z1.1 z2.1)
            map_smul' := fun c z => Subtype.ext (by simp [Algebra.smul_def]; ring) }
        have hm_surj : Function.Surjective m := LinearMap.injective_iff_surjective.mp
          (fun z1 z2 hz => Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hz)))
        rcases hm_surj ⟨1, S.one_mem⟩ with ⟨z, hz⟩
        rw [← eq_inv_of_mul_eq_one_right (congrArg Subtype.val hz)]
        exact z.2
    let KF : IntermediateField ℚ K := { S with inv_mem' := hinv }
    have hle : IntermediateField.adjoin ℚ ({α} : Set K) ≤ KF :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨X, Polynomial.aeval_X α⟩
    intro x; exact hle (by rw [hα_gen]; trivial)
  have hker_aeval : RingHom.ker (Polynomial.aeval (R := ℚ) α) = Ideal.span {f} := by
    ext h
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact (minpoly.dvd_iff (A := ℚ) (x := α)).symm
  let eK : (ℚ[X] ⧸ Ideal.span {f}) ≃ₐ[ℚ] K :=
    (Ideal.quotientEquivAlgOfEq ℚ hker_aeval.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj_aeval)
  have heK_X : eK (Ideal.Quotient.mk (Ideal.span {f}) X) = α := by
    change Polynomial.aeval (R := ℚ) α X = α
    exact Polynomial.aeval_X α
  let qfP : ℚ_[p][X] →ₐ[ℚ_[p]] ℚ_[p][X] ⧸ Ideal.span {fP} :=
    Ideal.Quotient.mkₐ ℚ_[p] (Ideal.span {fP})
  let _ : Algebra ℚ_[p] (TensorProduct ℚ K ℚ_[p]) :=
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := ℚ_[p])).toRingHom.toAlgebra
  have htowP : IsScalarTower ℚ ℚ_[p] (TensorProduct ℚ K ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := ℚ_[p]) (A := TensorProduct ℚ K ℚ_[p]) (by
      ext q
      change (algebraMap ℚ K q) ⊗ₜ[ℚ] (1 : ℚ_[p]) = (1 : K) ⊗ₜ[ℚ] (algebraMap ℚ ℚ_[p] q)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  let invPoly : ℚ_[p][X] →ₐ[ℚ_[p]] TensorProduct ℚ K ℚ_[p] :=
    Polynomial.aeval (α ⊗ₜ[ℚ] (1 : ℚ_[p]))
  have hinvPoly_fP : invPoly fP = 0 := by
    dsimp [invPoly, fP]
    rw [Polynomial.aeval_map_algebraMap]
    have hcomp : Polynomial.aeval (R := ℚ) (α ⊗ₜ[ℚ] (1 : ℚ_[p])) f =
        (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := K) (B := ℚ_[p]))
          (Polynomial.aeval (R := ℚ) α f) := by
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    rw [hcomp, minpoly.aeval ℚ α, map_zero]
  let ψf : (ℚ_[p][X] ⧸ Ideal.span {fP}) →ₐ[ℚ_[p]] TensorProduct ℚ K ℚ_[p] :=
    Ideal.Quotient.liftₐ (Ideal.span {fP}) invPoly (fun h hh => by
      rw [Ideal.mem_span_singleton] at hh
      rcases hh with ⟨c, rfl⟩
      rw [map_mul, hinvPoly_fP, zero_mul])
  let rightLift : (ℚ[X] ⧸ Ideal.span {f}) →ₐ[ℚ] ℚ_[p][X] ⧸ Ideal.span {fP} :=
    Ideal.Quotient.liftₐ (Ideal.span {f})
      ((qfP.restrictScalars ℚ).comp (Polynomial.mapAlgHom (Algebra.ofId ℚ ℚ_[p])))
      (fun h hh => by
        rw [Ideal.mem_span_singleton] at hh
        rcases hh with ⟨c, rfl⟩
        rw [map_mul]
        have hp0 : Ideal.Quotient.mk (Ideal.span {fP}) fP = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        change Ideal.Quotient.mk (Ideal.span {fP}) fP * _ = 0
        rw [hp0, zero_mul])
  let rightHom : K →ₐ[ℚ] ℚ_[p][X] ⧸ Ideal.span {fP} := rightLift.comp eK.symm.toAlgHom
  let ψf_inv : TensorProduct ℚ K ℚ_[p] →ₐ[ℚ] ℚ_[p][X] ⧸ Ideal.span {fP} :=
    Algebra.TensorProduct.lift rightHom
      ((Algebra.ofId ℚ_[p] (ℚ_[p][X] ⧸ Ideal.span {fP})).restrictScalars ℚ)
      (fun _ _ => Commute.all _ _)
  have hψf_inv_α : ψf_inv (α ⊗ₜ[ℚ] (1 : ℚ_[p])) = qfP X := by
    dsimp only [ψf_inv]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    dsimp only [rightHom]
    have heK_symm : eK.symm α = Ideal.Quotient.mk (Ideal.span {f}) X :=
      eK.symm_apply_eq.mpr heK_X.symm
    change rightLift (eK.symm α) = qfP X
    rw [heK_symm]
    change qfP (X.map (algebraMap ℚ ℚ_[p])) = qfP X
    simp
  have hψ_left : ∀ x, ψf (ψf_inv x) = x := by
    intro x
    have hcomp : (ψf.restrictScalars ℚ).comp ψf_inv = AlgHom.id ℚ (TensorProduct ℚ K ℚ_[p]) := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext_of_adjoin_eq_top (s := {α}) (by
          rw [eq_top_iff]
          intro k _
          rcases hsurj_aeval k with ⟨p, rfl⟩
          exact Polynomial.aeval_mem_adjoin_singleton ℚ α)
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        change ψf (ψf_inv (α ⊗ₜ[ℚ] (1 : ℚ_[p]))) = α ⊗ₜ[ℚ] (1 : ℚ_[p])
        rw [hψf_inv_α]
        change invPoly X = α ⊗ₜ[ℚ] (1 : ℚ_[p])
        simp [invPoly]
      · ext xP
        change ψf (ψf_inv ((1 : K) ⊗ₜ[ℚ] xP)) = (1 : K) ⊗ₜ[ℚ] xP
        dsimp only [ψf_inv]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change ψf (algebraMap ℚ_[p] _ xP) = (1 : K) ⊗ₜ[ℚ] xP
        rw [AlgHom.commutes]
        rfl
    exact AlgHom.congr_fun hcomp x
  have hψ_mulMap : ∀ h : ℚ_[p][X], mulMapQ ιK (ψf (qfP h)) = h.eval αP := by
    intro h
    change mulMapQ ιK (invPoly h) = h.eval αP
    dsimp only [invPoly]
    let mP : TensorProduct ℚ K ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] :=
      { toRingHom := (mulMapQ ιK).toRingHom
        commutes' := fun xP => by
          change mulMapQ ιK ((1 : K) ⊗ₜ[ℚ] xP) = xP
          dsimp only [mulMapQ]
          rw [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul] }
    have hmP_α : mP (α ⊗ₜ[ℚ] (1 : ℚ_[p])) = αP := by
      change mulMapQ ιK (α ⊗ₜ[ℚ] (1 : ℚ_[p])) = αP
      dsimp only [mulMapQ]
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, mul_one]
    have hcomp : mP (Polynomial.aeval (α ⊗ₜ[ℚ] (1 : ℚ_[p])) h) = Polynomial.aeval αP h := by
      rw [← Polynomial.aeval_algHom_apply mP, hmP_α]
    change mP (Polynomial.aeval (α ⊗ₜ[ℚ] (1 : ℚ_[p])) h) = h.eval αP
    rw [hcomp, Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  by_cases hD0 : g.natDegree = 0
  · intro z hz
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hD0
    have hfP_eq : fP = X - C αP := by rw [hfg, hg1, mul_one]
    rcases Ideal.Quotient.mk_surjective (ψf_inv z) with ⟨h, hh⟩
    have hz_eq : z = ψf (qfP h) := by rw [← hψ_left z, ← hh]; rfl
    have heval0 : h.eval αP = 0 := by rw [← hψ_mulMap h, ← hz_eq, hz]
    have hdvd : fP ∣ h := by rw [hfP_eq]; exact Polynomial.dvd_iff_isRoot.mpr heval0
    have hqf0 : qfP h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    exact ⟨0, by rw [map_zero, hz_eq, hqf0, map_zero]⟩
  have hD_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hD0
  have hg_eval_ne : g.eval αP ≠ 0 := by
    have hsep : fP.Separable := (hf_irr.separable).map
    intro hg0
    have hdvd_f : (X - C αP) ∣ fP := ⟨g, hfg⟩
    have hdvd_df : (X - C αP) ∣ Polynomial.derivative fP := by
      rw [hfg, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
      exact dvd_add (Polynomial.dvd_iff_isRoot.mpr hg0) (dvd_mul_right _ _)
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
      (IsCoprime.isUnit_of_dvd' hsep hdvd_f hdvd_df)
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    exact one_ne_zero hdeg0
  let αZ : ℤ_[p] := ⟨αP, hα_mem⟩
  rcases exists_p_inv_mod_g hg_mon hD_pos (αZ := αZ) hg_eval_ne with
    ⟨M, c, γZ, a, hαc, hinv_R⟩
  have hαc_Q : αP - (c : ℚ_[p]) = (p : ℚ_[p]) ^ M * (γZ : ℚ_[p]) := by
    have h1 := congrArg (algebraMap ℤ_[p] ℚ_[p]) hαc
    rw [map_sub, map_mul, map_pow, map_intCast, map_natCast] at h1
    exact h1
  let γK : K := (α - (c : K)) / (p : K) ^ M
  have hpM_Q : (p : ℚ_[p]) ^ M ≠ 0 :=
    pow_ne_zero M (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hγK_ι : ιK γK = (γZ : ℚ_[p]) := by
    dsimp only [γK]
    rw [map_div₀, map_sub, map_intCast, map_pow, map_natCast, hαc_Q, mul_div_cancel_left₀ _ hpM_Q]
  have hγK_mem : γK ∈ padicIntSubring ιK := by
    change ‖ιK γK‖ ≤ 1
    rw [hγK_ι]
    exact γZ.2
  let R' := AdjoinRoot g
  let qg : ℚ_[p][X] →ₐ[ℚ_[p]] R' := { toRingHom := AdjoinRoot.mk g, commutes' := AdjoinRoot.mk_C }
  let qgLift : (ℚ_[p][X] ⧸ Ideal.span {fP}) →ₐ[ℚ_[p]] R' :=
    Ideal.Quotient.liftₐ (Ideal.span {fP}) qg (fun h hh => by
      rw [Ideal.mem_span_singleton] at hh
      rcases hh with ⟨q1, rfl⟩
      rw [map_mul, hfg, map_mul]
      have hg0 : qg g = 0 := AdjoinRoot.mk_self
      rw [hg0, mul_zero, zero_mul])
  let φR : TensorProduct ℚ K ℚ_[p] →ₐ[ℚ_[p]] R' :=
    qgLift.comp
      { toRingHom := ψf_inv.toRingHom
        commutes' := fun xP => by
          change ψf_inv ((1 : K) ⊗ₜ[ℚ] xP) = algebraMap ℚ_[p] _ xP
          dsimp only [ψf_inv]
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          rfl }
  have hφR_α : φR (α ⊗ₜ[ℚ] (1 : ℚ_[p])) = AdjoinRoot.root g := by
    change qgLift (ψf_inv (α ⊗ₜ[ℚ] (1 : ℚ_[p]))) = _
    rw [hψf_inv_α]
    exact AdjoinRoot.mk_X
  let γR : R' := (AdjoinRoot.root g - algebraMap ℚ_[p] R' (c : ℚ_[p])) *
    algebraMap ℚ_[p] R' (((p : ℚ_[p]) ^ M)⁻¹)
  have hφR_comm : ∀ xP : ℚ_[p], φR ((1 : K) ⊗ₜ[ℚ] xP) = algebraMap ℚ_[p] R' xP :=
    fun xP => φR.commutes xP
  have hφR_γ : φR (γK ⊗ₜ[ℚ] (1 : ℚ_[p])) = γR := by
    have hγ_tmul : γK ⊗ₜ[ℚ] (1 : ℚ_[p]) =
        (α ⊗ₜ[ℚ] (1 : ℚ_[p]) - (1 : K) ⊗ₜ[ℚ] (c : ℚ_[p])) *
          ((1 : K) ⊗ₜ[ℚ] (((p : ℚ_[p]) ^ M)⁻¹)) := by
      dsimp only [γK]
      rw [div_eq_mul_inv, sub_mul, TensorProduct.sub_tmul, sub_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, one_mul]
      have h1 : ((c : K) * ((p : K) ^ M)⁻¹) ⊗ₜ[ℚ] (1 : ℚ_[p]) =
          (1 : K) ⊗ₜ[ℚ] ((c : ℚ_[p]) * ((p : ℚ_[p]) ^ M)⁻¹) := by
        have hq : (c : K) * ((p : K) ^ M)⁻¹ = algebraMap ℚ K ((c : ℚ) * ((p : ℚ) ^ M)⁻¹) := by
          simp
        have hq' : (c : ℚ_[p]) * ((p : ℚ_[p]) ^ M)⁻¹ =
            algebraMap ℚ ℚ_[p] ((c : ℚ) * ((p : ℚ) ^ M)⁻¹) := by
          simp
        rw [hq, hq', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      have h2 : (α * ((p : K) ^ M)⁻¹) ⊗ₜ[ℚ] (1 : ℚ_[p]) =
          α ⊗ₜ[ℚ] (((p : ℚ_[p]) ^ M)⁻¹) := by
        have hq : ((p : K) ^ M)⁻¹ = algebraMap ℚ K (((p : ℚ) ^ M)⁻¹) := by simp
        have hq' : ((p : ℚ_[p]) ^ M)⁻¹ = algebraMap ℚ ℚ_[p] (((p : ℚ) ^ M)⁻¹) := by simp
        rw [hq, hq', mul_comm α, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [h1, h2]
    rw [hγ_tmul, map_mul, map_sub, hφR_α, hφR_comm, hφR_comm]
  let tZ : TensorProduct ℤ (padicIntSubring ιK) ℤ_[p] :=
    -(∑ k : Fin g.natDegree,
      ((⟨γK, hγK_mem⟩ : padicIntSubring ιK) ^ (g.natDegree - k.1)) ⊗ₜ[ℤ] (a k))
  have hφR_tZ : (p : ℚ_[p]) • φR (subringTensorToQ ιK tZ) = 1 := by
    have hsum_eq : φR (subringTensorToQ ιK tZ) =
        -(∑ k : Fin g.natDegree, (algebraMap ℤ_[p] ℚ_[p] (a k)) • γR ^ (g.natDegree - k.1)) := by
      dsimp only [tZ]
      rw [map_neg, map_neg, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have htmul : subringTensorToQ ιK
          (((⟨γK, hγK_mem⟩ : padicIntSubring ιK) ^ (g.natDegree - k.1)) ⊗ₜ[ℤ] (a k)) =
          (γK ⊗ₜ[ℚ] (1 : ℚ_[p])) ^ (g.natDegree - k.1) *
            ((1 : K) ⊗ₜ[ℚ] (algebraMap ℤ_[p] ℚ_[p] (a k))) := by
        dsimp only [subringTensorToQ]
        rw [Algebra.TensorProduct.lift_tmul]
        have hpow := map_pow (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := K)
          (B := ℚ_[p])) γK (g.natDegree - k.1)
        change ((γK ^ (g.natDegree - k.1)) ⊗ₜ[ℚ] (1 : ℚ_[p])) *
          ((1 : K) ⊗ₜ[ℚ] (algebraMap ℤ_[p] ℚ_[p] (a k))) = _
        exact congrArg (· * _) hpow
      rw [htmul, map_mul, map_pow, hφR_γ, mul_comm, hφR_comm, ← Algebra.smul_def]
    rw [hsum_eq]
    exact hinv_R
  let w0 : TensorProduct ℚ K ℚ_[p] := (p : ℚ_[p]) • subringTensorToQ ιK tZ - 1
  have hφR_w0 : φR w0 = 0 := by
    dsimp [w0]; rw [map_sub, map_smul, map_one, hφR_tZ, sub_self]
  intro z hz
  have hw0z : w0 * z = 0 := by
    rcases Ideal.Quotient.mk_surjective (ψf_inv w0) with ⟨hw, hhw⟩
    rcases Ideal.Quotient.mk_surjective (ψf_inv z) with ⟨hzP, hhzP⟩
    have hw_eq : w0 = ψf (qfP hw) := by rw [← hψ_left w0, ← hhw]; rfl
    have hz_eq : z = ψf (qfP hzP) := by rw [← hψ_left z, ← hhzP]; rfl
    have hdvd_g : g ∣ hw := by
      have hqg : qg hw = 0 := by
        have h1 : φR w0 = qg hw := by
          change qgLift (ψf_inv w0) = qg hw
          rw [← hhw]; rfl
        rw [← h1, hφR_w0]
      exact AdjoinRoot.mk_eq_zero.mp hqg
    have hdvd_X : (X - C αP) ∣ hzP := by
      apply Polynomial.dvd_iff_isRoot.mpr
      rw [Polynomial.IsRoot, ← hψ_mulMap hzP, ← hz_eq, hz]
    have hdvd_fP : fP ∣ hw * hzP := by
      rw [hfg, mul_comm (X - C αP) g]
      exact mul_dvd_mul hdvd_g hdvd_X
    have hqf0 : qfP (hw * hzP) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_fP)
    rw [hw_eq, hz_eq, ← map_mul, ← map_mul, hqf0, map_zero]
  have hstep : subringTensorToQ ιK tZ * ((p : ℚ_[p]) • z) = z := by
    have : w0 * z = subringTensorToQ ιK tZ * ((p : ℚ_[p]) • z) - z := by
      dsimp [w0]; rw [sub_mul, one_mul, smul_mul_assoc, mul_smul_comm]
    exact sub_eq_zero.mp (this.symm.trans hw0z)
  have hpow_step : ∀ m : ℕ, (subringTensorToQ ιK tZ) ^ m * ((p : ℚ_[p]) ^ m • z) = z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, mul_smul, mul_assoc, mul_smul_comm ((p : ℚ_[p]) ^ m), hstep, ih]
  have hclear : ∀ y : TensorProduct ℚ K ℚ_[p],
      ∃ (m : ℕ) (yZ : TensorProduct ℤ (padicIntSubring ιK) ℤ_[p]),
        subringTensorToQ ιK yZ = (p : ℚ_[p]) ^ m • y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul k x =>
      rcases padic_pow_mul_mem_padicInt p (ιK k) with ⟨m1, hm1⟩
      rcases padic_pow_mul_mem_padicInt p x with ⟨m2, hm2⟩
      have hk_mem : (p : K) ^ m1 * k ∈ padicIntSubring ιK := by
        change ‖ιK ((p : K) ^ m1 * k)‖ ≤ 1
        rw [map_mul, map_pow, map_natCast]
        exact hm1
      let aZ : padicIntSubring ιK := ⟨(p : K) ^ m1 * k, hk_mem⟩
      let xZ : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m2 * x, hm2⟩
      refine ⟨m1 + m2, aZ ⊗ₜ[ℤ] xZ, ?_⟩
      dsimp only [subringTensorToQ]
      rw [Algebra.TensorProduct.lift_tmul]
      change (((p : K) ^ m1 * k) ⊗ₜ[ℚ] (1 : ℚ_[p])) *
          ((1 : K) ⊗ₜ[ℚ] ((p : ℚ_[p]) ^ m2 * x)) = (p : ℚ_[p]) ^ (m1 + m2) • (k ⊗ₜ[ℚ] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 : (p : K) ^ m1 * k = ((p : ℚ) ^ m1) • k := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [h1, TensorProduct.smul_tmul, Algebra.smul_def, map_pow, map_natCast]
      change k ⊗ₜ[ℚ] (((p : ℚ_[p]) ^ m1) * ((p : ℚ_[p]) ^ m2 * x)) =
        ((1 : K) ⊗ₜ[ℚ] ((p : ℚ_[p]) ^ (m1 + m2))) * (k ⊗ₜ[ℚ] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_add, mul_assoc]
    | add u v hu hv =>
      rcases hu with ⟨mu, uZ, huZ⟩
      rcases hv with ⟨mv, vZ, hvZ⟩
      refine ⟨mu + mv,
        ((1 : padicIntSubring ιK) ⊗ₜ[ℤ] ((p : ℤ_[p]) ^ mv)) * uZ +
        ((1 : padicIntSubring ιK) ⊗ₜ[ℤ] ((p : ℤ_[p]) ^ mu)) * vZ, ?_⟩
      rw [map_add, map_mul, map_mul, huZ, hvZ]
      have hpm : ∀ n : ℕ, subringTensorToQ ιK ((1 : padicIntSubring ιK) ⊗ₜ[ℤ] ((p : ℤ_[p]) ^ n)) =
          (1 : K) ⊗ₜ[ℚ] ((p : ℚ_[p]) ^ n) := fun n => by
        dsimp only [subringTensorToQ]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change (1 : K) ⊗ₜ[ℚ] (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n)) = _
        rw [map_pow, map_natCast]
      rw [hpm mv, hpm mu, smul_add]
      have hsmul : ∀ (n : ℕ) (w : TensorProduct ℚ K ℚ_[p]),
          ((1 : K) ⊗ₜ[ℚ] ((p : ℚ_[p]) ^ n)) * w = (p : ℚ_[p]) ^ n • w := fun _ _ => rfl
      rw [hsmul, hsmul, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm mv mu]
  rcases hclear z with ⟨m, zZ, hzZ⟩
  refine ⟨tZ ^ m * zZ, ?_⟩
  rw [map_mul, map_pow, hzZ, hpow_step m]

end OMA.M4

namespace OMA.GlueB

open PrimeSpectrum OMA.S_mo_277134 OMA.M1 OMA.M2 OMA.M3Cech OMA.GlueA OMA.M4

/-- The `p`-adic field family `{ℚ_p}` indexed by `PrimeIdx`. -/
def specQRingP (p : PrimeIdx) : Type := Padic p.1

noncomputable instance specQRingPField (p : PrimeIdx) : Field (specQRingP p) :=
  inferInstanceAs (Field (Padic p.1))

noncomputable instance specQRingPAlgebraQ (p : PrimeIdx) : Algebra ℚ (specQRingP p) :=
  inferInstanceAs (Algebra ℚ (Padic p.1))

/-- The place family `{ℝ} ∪ {ℚ_p}` equipped with `Field` instances (avoiding a `CommRing`
diamond with `specQRingCommRing`). -/
def specQRingF (v : PlaceIdx) : Type := specQRing v

noncomputable instance specQRingFField : ∀ v : PlaceIdx, Field (specQRingF v)
  | none => inferInstanceAs (Field ℝ)
  | some p => inferInstanceAs (Field (Padic p.1))

noncomputable instance specQRingFAlgebra : ∀ v : PlaceIdx, Algebra ℚ (specQRingF v)
  | none => inferInstanceAs (Algebra ℚ ℝ)
  | some p => inferInstanceAs (Algebra ℚ (Padic p.1))

private lemma hasTrivialCech_congr {I : Type} (R : I → Type)
    (cr₁ cr₂ : ∀ i, CommRing (R i))
    (alg₁ : ∀ i, @Algebra ℚ (R i) _ (cr₁ i).toSemiring)
    (alg₂ : ∀ i, @Algebra ℚ (R i) _ (cr₂ i).toSemiring)
    (hcr : ∀ i, cr₁ i = cr₂ i) (halg : ∀ i, HEq (alg₁ i) (alg₂ i)) :
    @HasTrivialCechCohomology ℚ _ I R cr₁ alg₁ →
    @HasTrivialCechCohomology ℚ _ I R cr₂ alg₂ := by
  have h1 : cr₁ = cr₂ := funext hcr
  subst h1
  have h2 : alg₁ = alg₂ := funext fun i => eq_of_heq (halg i)
  subst h2
  exact id

private lemma hasTrivialStrictCech_congr {I : Type} [LinearOrder I] (R : I → Type)
    (cr₁ cr₂ : ∀ i, CommRing (R i))
    (alg₁ : ∀ i, @Algebra ℚ (R i) _ (cr₁ i).toSemiring)
    (alg₂ : ∀ i, @Algebra ℚ (R i) _ (cr₂ i).toSemiring)
    (hcr : ∀ i, cr₁ i = cr₂ i) (halg : ∀ i, HEq (alg₁ i) (alg₂ i)) :
    @HasTrivialStrictCechCohomology ℚ _ I _ R cr₁ alg₁ →
    @HasTrivialStrictCechCohomology ℚ _ I _ R cr₂ alg₂ := by
  have h1 : cr₁ = cr₂ := funext hcr
  subst h1
  have h2 : alg₁ = alg₂ := funext fun i => eq_of_heq (halg i)
  subst h2
  exact id

/-! ### Order instances for `PrimeIdx` and `PlaceIdx` -/

instance primeIdxNonempty : Nonempty PrimeIdx := ⟨⟨2, Nat.prime_two⟩⟩

instance primeIdxNoMaxOrder : NoMaxOrder PrimeIdx :=
  ⟨fun p => by
    rcases Nat.exists_infinite_primes (p.1 + 1) with ⟨q, hq_ge, hq_prime⟩
    exact ⟨⟨q, hq_prime⟩, Nat.lt_of_succ_le hq_ge⟩⟩

instance placeIdxNonempty : Nonempty PlaceIdx := ⟨⊥⟩

instance placeIdxNoMaxOrder : NoMaxOrder PlaceIdx :=
  ⟨fun v => match v with
    | none => ⟨(⟨2, Nat.prime_two⟩ : PrimeIdx), WithBot.bot_lt_coe _⟩
    | some p => by
        rcases exists_gt p with ⟨q, hq⟩
        exact ⟨some q, WithBot.coe_lt_coe.mpr hq⟩⟩

/-! ### Polymorphic `IterTensor` and `iterChain` helpers (avoiding `ℤ`-algebra diamonds) -/

/-- Lift a `RingHom` to a `ℤ`-algebra hom for ANY `Algebra ℤ` instances on domain/codomain. -/
def intAlgHom {R S : Type} [CommRing R] [Algebra ℤ R] [CommRing S] [Algebra ℤ S]
    (φ : R →+* S) : R →ₐ[ℤ] S where
  toRingHom := φ
  commutes' n := by
    change φ (algebraMap ℤ R n) = algebraMap ℤ S n
    have h1 : algebraMap ℤ R n = (n : R) := map_intCast (algebraMap ℤ R) n
    have h2 : algebraMap ℤ S n = (n : S) := map_intCast (algebraMap ℤ S) n
    rw [h1, h2]
    exact map_intCast φ n

noncomputable def zpToQp (p : PrimeIdx) : specZRing p →+* specQRingP p :=
  algebraMap ℤ_[p.1] ℚ_[p.1]

private lemma algebra_int_eq {R : Type} [CommRing R] (a₁ a₂ : Algebra ℤ R) : a₁ = a₂ := by
  have hmap : @algebraMap ℤ R _ _ a₁ = @algebraMap ℤ R _ _ a₂ := by
    ext n
    have h1 : @algebraMap ℤ R _ _ a₁ n = (n : R) := map_intCast (@algebraMap ℤ R _ _ a₁) n
    have h2 : @algebraMap ℤ R _ _ a₂ n = (n : R) := map_intCast (@algebraMap ℤ R _ _ a₂) n
    exact h1.trans h2.symm
  exact Algebra.algebra_ext a₁ a₂ fun r => RingHom.congr_fun hmap r

noncomputable def iterTmul {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    (r : R (f 0)) (b : IterTensor A R (fun k => f k.succ)) : IterTensor A R f :=
  r ⊗ₜ[A] b

noncomputable def iterLift {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    {S : Type} [CommRing S] [Algebra A S]
    (fL : R (f 0) →ₐ[A] S) (fR : IterTensor A R (fun k => f k.succ) →ₐ[A] S) :
    IterTensor A R f →ₐ[A] S :=
  Algebra.TensorProduct.lift fL fR (fun _ _ => Commute.all _ _)

lemma iterLift_tmul {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    {S : Type} [CommRing S] [Algebra A S]
    (fL : R (f 0) →ₐ[A] S) (fR : IterTensor A R (fun k => f k.succ) →ₐ[A] S)
    (r : R (f 0)) (b : IterTensor A R (fun k => f k.succ)) :
    iterLift R f fL fR (iterTmul R f r b) = fL r * fR b :=
  Algebra.TensorProduct.lift_tmul fL fR (fun _ _ => Commute.all _ _) r b

lemma iter_induction {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    {P : IterTensor A R f → Prop}
    (h0 : P 0) (htmul : ∀ r b, P (iterTmul R f r b))
    (hadd : ∀ u v, P u → P v → P (u + v)) (x : IterTensor A R f) : P x :=
  TensorProduct.induction_on x h0 htmul hadd

lemma faceHom_zero_succ {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 3) → I)
    (b : IterTensor A R (fun k => f k.succ)) :
    faceHom A R f 0 b = iterTmul R f 1 b := rfl

lemma faceHom_succ_tmul {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 3) → I)
    (j' : Fin (n + 2)) (r : R (f 0)) (b : IterTensor A R (omitIdx (fun k => f k.succ) j')) :
    faceHom A R f j'.succ (iterTmul R (omitIdx f j'.succ) r b) =
      iterTmul R f r (faceHom A R (fun k => f k.succ) j' b) := by
  change (Algebra.TensorProduct.map (AlgHom.id A (R (f 0)))
    (faceHom A R (fun k => f k.succ) j')) (r ⊗ₜ[A] b) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

/-- Polymorphic chain `R₁ ⊗[A] ⋯ ⊗[A] R₁ ⊗[A] R₀` (`m` copies of `R₁` and one `R₀`). -/
noncomputable def iterChainAlg (A : Type) [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] : ℕ → CommAlg A
  | 0 => ⟨R₀, inferInstance, inferInstance⟩
  | m + 1 =>
      let B := iterChainAlg A R₀ R₁ m
      letI : CommRing B.carrier := B.commRing
      letI : Algebra A B.carrier := B.algebra
      ⟨TensorProduct A R₁ B.carrier,
        Algebra.TensorProduct.instCommRing, Algebra.TensorProduct.instAlgebra⟩

abbrev iterChain (A : Type) [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ) : Type :=
  (iterChainAlg A R₀ R₁ m).carrier

noncomputable def chainTmul {A : Type} [CommRing A] {R₀ R₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    (r : R₁) (b : iterChain A R₀ R₁ m) : iterChain A R₀ R₁ (m + 1) :=
  r ⊗ₜ[A] b

noncomputable def chainLift {A : Type} [CommRing A] {R₀ R₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    {S : Type} [CommRing S] [Algebra A S]
    (fL : R₁ →ₐ[A] S) (fR : iterChain A R₀ R₁ m →ₐ[A] S) :
    iterChain A R₀ R₁ (m + 1) →ₐ[A] S :=
  Algebra.TensorProduct.lift fL fR (fun _ _ => Commute.all _ _)

lemma chainLift_tmul {A : Type} [CommRing A] {R₀ R₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    {S : Type} [CommRing S] [Algebra A S]
    (fL : R₁ →ₐ[A] S) (fR : iterChain A R₀ R₁ m →ₐ[A] S)
    (r : R₁) (b : iterChain A R₀ R₁ m) :
    chainLift m fL fR (chainTmul m r b) = fL r * fR b :=
  Algebra.TensorProduct.lift_tmul fL fR (fun _ _ => Commute.all _ _) r b

lemma chain_induction {A : Type} [CommRing A] {R₀ R₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    {P : iterChain A R₀ R₁ (m + 1) → Prop}
    (h0 : P 0) (htmul : ∀ r b, P (chainTmul m r b))
    (hadd : ∀ u v, P u → P v → P (u + v)) (x : iterChain A R₀ R₁ (m + 1)) : P x :=
  TensorProduct.induction_on x h0 htmul hadd

noncomputable def chainMap {A : Type} [CommRing A] {R₀ R₁ S₀ S₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁]
    [CommRing S₀] [Algebra A S₀] [CommRing S₁] [Algebra A S₁]
    (f₀ : R₀ →ₐ[A] S₀) (f₁ : R₁ →ₐ[A] S₁) :
    ∀ m : ℕ, iterChain A R₀ R₁ m →ₐ[A] iterChain A S₀ S₁ m
  | 0 => f₀
  | m + 1 => Algebra.TensorProduct.map f₁ (chainMap f₀ f₁ m)

lemma chainMap_tmul {A : Type} [CommRing A] {R₀ R₁ S₀ S₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁]
    [CommRing S₀] [Algebra A S₀] [CommRing S₁] [Algebra A S₁]
    (f₀ : R₀ →ₐ[A] S₀) (f₁ : R₁ →ₐ[A] S₁) (m : ℕ)
    (r : R₁) (b : iterChain A R₀ R₁ m) :
    chainMap f₀ f₁ (m + 1) (chainTmul m r b) = chainTmul m (f₁ r) (chainMap f₀ f₁ m b) :=
  Algebra.TensorProduct.map_tmul f₁ (chainMap f₀ f₁ m) r b

noncomputable def chainInclRight {A : Type} [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ) :
    iterChain A R₀ R₁ m →ₐ[A] iterChain A R₀ R₁ (m + 1) :=
  Algebra.TensorProduct.includeRight

lemma chainInclRight_apply {A : Type} [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    (b : iterChain A R₀ R₁ m) :
    chainInclRight R₀ R₁ m b = chainTmul m 1 b := rfl

noncomputable def chainInclLeft {A : Type} [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ) :
    R₁ →ₐ[A] iterChain A R₀ R₁ (m + 1) :=
  Algebra.TensorProduct.includeLeft

noncomputable def tensorLift {A R S T : Type} [CommRing A]
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
    (f : R →ₐ[A] T) (g : S →ₐ[A] T) : TensorProduct A R S →ₐ[A] T :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

lemma tensorLift_tmul {A R S T : Type} [CommRing A]
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
    (f : R →ₐ[A] T) (g : S →ₐ[A] T) (r : R) (s : S) :
    tensorLift f g (r ⊗ₜ[A] s) = f r * g s :=
  Algebra.TensorProduct.lift_tmul f g (fun _ _ => Commute.all _ _) r s

lemma chainInclLeft_apply {A : Type} [CommRing A] (R₀ R₁ : Type)
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ) (r : R₁) :
    chainInclLeft (A := A) R₀ R₁ m r = chainTmul (A := A) (R₀ := R₀) m r 1 := rfl

lemma chainTmul_mul_chainTmul {A : Type} [CommRing A] {R₀ R₁ : Type}
    [CommRing R₀] [Algebra A R₀] [CommRing R₁] [Algebra A R₁] (m : ℕ)
    (r₁ r₂ : R₁) (b₁ b₂ : iterChain A R₀ R₁ m) :
    chainTmul m r₁ b₁ * chainTmul m r₂ b₂ = chainTmul m (r₁ * r₂) (b₁ * b₂) := by
  change (r₁ ⊗ₜ[A] b₁) * (r₂ ⊗ₜ[A] b₂) = (r₁ * r₂) ⊗ₜ[A] (b₁ * b₂)
  exact Algebra.TensorProduct.tmul_mul_tmul r₁ r₂ b₁ b₂

lemma iterTmul_mul_iterTmul {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    (r₁ r₂ : R (f 0)) (b₁ b₂ : IterTensor A R (fun k => f k.succ)) :
    iterTmul R f r₁ b₁ * iterTmul R f r₂ b₂ = iterTmul R f (r₁ * r₂) (b₁ * b₂) := by
  change (r₁ ⊗ₜ[A] b₁) * (r₂ ⊗ₜ[A] b₂) = (r₁ * r₂) ⊗ₜ[A] (b₁ * b₂)
  exact Algebra.TensorProduct.tmul_mul_tmul r₁ r₂ b₁ b₂

/-! ### Canonical map `toQHom : IterTensor ℤ specZRing f →+* IterTensor ℚ specQRingP f` -/

noncomputable def toQHom : ∀ {n : ℕ} (f : Fin (n + 1) → PrimeIdx),
    IterTensor ℤ specZRing f →+* IterTensor ℚ specQRingP f
  | 0, f => zpToQp (f 0)
  | _ + 1, f =>
      letI : Algebra ℤ (IterTensor ℚ specQRingP f) := Ring.toIntAlgebra _
      let incL : specQRingP (f 0) →ₐ[ℚ] IterTensor ℚ specQRingP f :=
        Algebra.TensorProduct.includeLeft
      let incR : IterTensor ℚ specQRingP (fun k => f k.succ) →ₐ[ℚ] IterTensor ℚ specQRingP f :=
        Algebra.TensorProduct.includeRight
      let fL : specZRing (f 0) →ₐ[ℤ] IterTensor ℚ specQRingP f :=
        intAlgHom (incL.toRingHom.comp (zpToQp (f 0)))
      let fR : IterTensor ℤ specZRing (fun k => f k.succ) →ₐ[ℤ] IterTensor ℚ specQRingP f :=
        intAlgHom (incR.toRingHom.comp (toQHom (fun k => f k.succ)))
      (iterLift specZRing f fL fR).toRingHom

lemma toQHom_tmul {n : ℕ} (f : Fin (n + 2) → PrimeIdx) (r : specZRing (f 0))
    (b : IterTensor ℤ specZRing (fun k => f k.succ)) :
    toQHom f (iterTmul specZRing f r b) =
      iterTmul specQRingP f (zpToQp (f 0) r) (toQHom (fun k => f k.succ) b) := by
  dsimp only [toQHom]
  change iterLift specZRing f _ _ (iterTmul specZRing f r b) = _
  rw [iterLift_tmul]
  change iterTmul specQRingP f (zpToQp (f 0) r) 1 *
      iterTmul specQRingP f 1 (toQHom (fun k => f k.succ) b) = _
  rw [iterTmul_mul_iterTmul, mul_one, one_mul]

lemma toQHom_faceHom : ∀ {n : ℕ} (f : Fin (n + 2) → PrimeIdx) (j : Fin (n + 2)),
    (toQHom f).comp (faceHom ℤ specZRing f j).toRingHom =
      (faceHom ℚ specQRingP f j).toRingHom.comp (toQHom (omitIdx f j))
  | 0, f, j => by
    fin_cases j
    · apply RingHom.ext
      intro x
      let x' : IterTensor ℤ specZRing (fun k => f k.succ) := x
      change toQHom f (iterTmul specZRing f 1 x') =
        iterTmul specQRingP f 1 (toQHom (fun k => f k.succ) x')
      rw [toQHom_tmul, map_one]
    · apply RingHom.ext
      intro x
      let x' : specZRing (f 0) := x
      change toQHom f (iterTmul specZRing f x' 1) = iterTmul specQRingP f (zpToQp (f 0) x') 1
      rw [toQHom_tmul, map_one]
  | n + 1, f, j => by
    refine Fin.cases ?_ ?_ j
    · apply RingHom.ext
      intro x
      let x' : IterTensor ℤ specZRing (fun k => f k.succ) := x
      change toQHom f (faceHom ℤ specZRing f 0 x') =
        faceHom ℚ specQRingP f 0 (toQHom (fun k => f k.succ) x')
      rw [faceHom_zero_succ, faceHom_zero_succ, toQHom_tmul, map_one]
    · intro j'
      apply RingHom.ext
      intro z
      refine iter_induction specZRing (omitIdx f j'.succ)
        (P := fun w => toQHom f (faceHom ℤ specZRing f j'.succ w) =
          faceHom ℚ specQRingP f j'.succ (toQHom (omitIdx f j'.succ) w)) ?_ ?_ ?_ z
      · rw [map_zero, map_zero, map_zero, map_zero]
      · intro r y
        let r' : specZRing (f 0) := r
        let y' : IterTensor ℤ specZRing (omitIdx (fun k => f k.succ) j') := y
        change toQHom f (faceHom ℤ specZRing f j'.succ
            (iterTmul specZRing (omitIdx f j'.succ) r' y')) =
          faceHom ℚ specQRingP f j'.succ (toQHom (omitIdx f j'.succ)
            (iterTmul specZRing (omitIdx f j'.succ) r' y'))
        rw [faceHom_succ_tmul, toQHom_tmul, toQHom_tmul]
        change iterTmul specQRingP f (zpToQp (f 0) r')
            (toQHom (fun k => f k.succ) (faceHom ℤ specZRing (fun k => f k.succ) j' y')) =
          faceHom ℚ specQRingP f j'.succ
            (iterTmul specQRingP (omitIdx f j'.succ) (zpToQp (f 0) r')
              (toQHom (omitIdx (fun k => f k.succ) j') y'))
        rw [faceHom_succ_tmul]
        have ih := RingHom.congr_fun (toQHom_faceHom (fun k => f k.succ) j') y'
        exact congrArg (iterTmul specQRingP f _) ih
      · intro u v hu hv
        rw [map_add, map_add, map_add, map_add, hu, hv]

private lemma int_tensor_lift_injective {R S B₁ B₂ : Type}
    [CommRing R] [CommRing S] [CommRing B₁] [CommRing B₂]
    (aB₁ : Algebra ℤ B₁)
    [Algebra ℚ S] [Algebra ℚ B₂]
    [Module.Flat ℤ R]
    (j : R →+* S) (hj : Function.Injective j)
    (g : B₁ →+* B₂) (hg : Function.Injective g) :
    letI : Algebra ℤ B₁ := aB₁
    letI : Algebra ℤ (TensorProduct ℚ S B₂) := Ring.toIntAlgebra _
    Function.Injective
      (Algebra.TensorProduct.lift
        (intAlgHom ((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := S)
          (B := B₂)).toRingHom.comp j))
        (intAlgHom ((Algebra.TensorProduct.includeRight (R := ℚ) (A := S)
          (B := B₂)).toRingHom.comp g))
        (fun _ _ => Commute.all _ _) :
        @TensorProduct ℤ _ R B₁ _ _ Algebra.toModule aB₁.toModule →ₐ[ℤ] TensorProduct ℚ S B₂) := by
  have haB : aB₁ = Ring.toIntAlgebra B₁ := algebra_int_eq aB₁ _
  subst haB
  have hflat_B2 : Module.Flat ℤ B₂ := Module.Flat.trans ℤ ℚ B₂
  let gZ : B₁ →ₗ[ℤ] B₂ := (RingHom.toIntAlgHom g).toLinearMap
  let jZ : R →ₗ[ℤ] S := (RingHom.toIntAlgHom j).toLinearMap
  let φ₁ : TensorProduct ℤ R B₁ →ₗ[ℤ] TensorProduct ℤ R B₂ := LinearMap.lTensor R gZ
  let φ₂ : TensorProduct ℤ R B₂ →ₗ[ℤ] TensorProduct ℤ S B₂ := LinearMap.rTensor B₂ jZ
  let φ₃ : TensorProduct ℤ S B₂ →ₗ[ℤ] TensorProduct ℚ S B₂ :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => a ⊗ₜ[ℚ] b
            map_add' := fun b₁ b₂ => TensorProduct.tmul_add a b₁ b₂
            map_smul' := fun z b => by
              simp only [RingHom.id_apply, ← TensorProduct.tmul_smul] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => TensorProduct.add_tmul a₁ a₂ b
        map_smul' := fun z a => LinearMap.ext fun b => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
            ← TensorProduct.smul_tmul'] }
  have hφ₁ : Function.Injective φ₁ := Module.Flat.lTensor_preserves_injective_linearMap gZ hg
  have hφ₂ : Function.Injective φ₂ := Module.Flat.rTensor_preserves_injective_linearMap jZ hj
  have hφ₃ : Function.Injective φ₃ := tensor_int_to_rat_injective S B₂
  let L : TensorProduct ℤ R B₁ →ₐ[ℤ] TensorProduct ℚ S B₂ :=
    Algebra.TensorProduct.lift
      (intAlgHom ((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := S)
        (B := B₂)).toRingHom.comp j))
      (intAlgHom ((Algebra.TensorProduct.includeRight (R := ℚ) (A := S)
        (B := B₂)).toRingHom.comp g))
      (fun _ _ => Commute.all _ _)
  have hcomp : ∀ z : TensorProduct ℤ R B₁, L z = φ₃ (φ₂ (φ₁ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r b =>
      dsimp only [L]
      rw [Algebra.TensorProduct.lift_tmul]
      change (j r ⊗ₜ[ℚ] (1 : B₂)) * ((1 : S) ⊗ₜ[ℚ] g b) = j r ⊗ₜ[ℚ] g b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  intro x y hxy
  apply hφ₁
  apply hφ₂
  apply hφ₃
  rw [← hcomp x, ← hcomp y]
  exact hxy

lemma toQHom_injective : ∀ {n : ℕ} (f : Fin (n + 1) → PrimeIdx), Function.Injective (toQHom f)
  | 0, f => Subtype.val_injective
  | _ + 1, f => by
    have : Module.Flat ℤ (specZRing (f 0)) := inferInstanceAs (Module.Flat ℤ ℤ_[(f 0).1])
    exact int_tensor_lift_injective
      (commAlgAlgebra (iterTensorAlg ℤ specZRing (fun k => f k.succ)))
      (zpToQp (f 0)) Subtype.val_injective
      (toQHom (fun k => f k.succ)) (toQHom_injective (fun k => f k.succ))

/-! ### Case A: Distinct primes ⇒ `toQHom f` is surjective -/

noncomputable def inclFactor (A : Type) [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] :
    ∀ {n : ℕ} (f : Fin (n + 1) → I) (k : Fin (n + 1)), R (f k) →ₐ[A] IterTensor A R f
  | 0, f, k => Fin.cases (AlgHom.id A (R (f 0))) (fun i => i.elim0) k
  | _ + 1, f, k =>
      Fin.cases
        (Algebra.TensorProduct.includeLeft : R (f 0) →ₐ[A] IterTensor A R f)
        (fun k' =>
          (Algebra.TensorProduct.includeRight :
            IterTensor A R (fun m => f m.succ) →ₐ[A] IterTensor A R f).comp
            (inclFactor A R (fun m => f m.succ) k'))
        k

lemma inclFactor_zero {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I) (x : R (f 0)) :
    inclFactor A R f 0 x = iterTmul R f x 1 := rfl

lemma inclFactor_succ {A : Type} [CommRing A] {I : Type} (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {n : ℕ} (f : Fin (n + 2) → I)
    (k' : Fin (n + 1)) (x : R (f k'.succ)) :
    inclFactor A R f k'.succ x = iterTmul R f 1 (inclFactor A R (fun m => f m.succ) k' x) := rfl

lemma toQHom_inclFactor : ∀ {n : ℕ} (f : Fin (n + 1) → PrimeIdx) (k : Fin (n + 1))
    (x : specZRing (f k)),
    toQHom f (inclFactor ℤ specZRing f k x) =
      inclFactor ℚ specQRingP f k (zpToQp (f k) x)
  | 0, f, k, x => by
    fin_cases k; rfl
  | _ + 1, f, k, x => by
    revert x
    refine Fin.cases ?_ ?_ k
    · intro x
      rw [inclFactor_zero, inclFactor_zero, toQHom_tmul, map_one]
    · intro k' x
      rw [inclFactor_succ, inclFactor_succ, toQHom_tmul, map_one,
        toQHom_inclFactor (fun m => f m.succ) k' x]

lemma subring_eq_top_of_inclFactor : ∀ {n : ℕ} (f : Fin (n + 1) → PrimeIdx)
    (S : Subring (IterTensor ℚ specQRingP f)),
    (∀ (k : Fin (n + 1)) (x : specQRingP (f k)), inclFactor ℚ specQRingP f k x ∈ S) →
    S = ⊤
  | 0, f, S, hS => by
    rw [eq_top_iff]
    intro x _
    exact hS 0 x
  | _ + 1, f, S, hS => by
    rw [eq_top_iff]
    intro z _
    let incR : IterTensor ℚ specQRingP (fun m => f m.succ) →ₐ[ℚ] IterTensor ℚ specQRingP f :=
      Algebra.TensorProduct.includeRight
    have hR : S.comap incR.toRingHom = ⊤ :=
      subring_eq_top_of_inclFactor (fun m => f m.succ) (S.comap incR.toRingHom)
        (fun k' x => hS k'.succ x)
    refine iter_induction specQRingP f S.zero_mem ?_ (fun _ _ => S.add_mem) z
    intro a b
    have ha : iterTmul specQRingP f a 1 ∈ S := hS 0 a
    have hb : iterTmul specQRingP f 1 b ∈ S := by
      have : b ∈ S.comap incR.toRingHom := by rw [hR]; trivial
      exact this
    have hmul : iterTmul specQRingP f a b =
        iterTmul specQRingP f a 1 * iterTmul specQRingP f 1 b := by
      rw [iterTmul_mul_iterTmul, mul_one, one_mul]
    rw [hmul]
    exact S.mul_mem ha hb

lemma toQHom_surjective_of_ne {n : ℕ} (f : Fin (n + 1) → PrimeIdx)
    (hne : ∃ i j : Fin (n + 1), f i ≠ f j) : Function.Surjective (toQHom f) := by
  rw [← RingHom.range_eq_top]
  refine subring_eq_top_of_inclFactor f (toQHom f).range fun k x => ?_
  rcases hne with ⟨i, j, hij⟩
  have hex : ∃ k' : Fin (n + 1), f k' ≠ f k := by
    by_cases h : f i = f k
    · exact ⟨j, fun hjk => hij (h.trans hjk.symm)⟩
    · exact ⟨i, h⟩
  rcases hex with ⟨k', hk'⟩
  have hpne : (f k).1 ≠ (f k').1 := fun h => hk' (Subtype.ext h.symm)
  have hu : IsUnit (((f k).1 : ℕ) : ℤ_[(f k').1]) :=
    isUnit_prime_in_padicInt (p := (f k').1) (q := (f k).1) (f k).2 hpne
  rcases hu with ⟨u, hu_eq⟩
  let uinv : specZRing (f k') := (↑(u⁻¹ : ℤ_[(f k').1]ˣ) : ℤ_[(f k').1])
  let invZ : IterTensor ℤ specZRing f := inclFactor ℤ specZRing f k' uinv
  have hinv_mul : toQHom f invZ * (((f k).1 : ℕ) : IterTensor ℚ specQRingP f) = 1 := by
    have hZ : invZ * (((f k).1 : ℕ) : IterTensor ℤ specZRing f) = 1 := by
      have h1 : (((f k).1 : ℕ) : IterTensor ℤ specZRing f) =
          inclFactor ℤ specZRing f k' ((((f k).1 : ℕ) : specZRing (f k'))) :=
        (map_natCast (inclFactor ℤ specZRing f k') (f k).1).symm
      rw [h1]
      dsimp only [invZ]
      rw [← map_mul]
      have hmul1 : uinv * (((f k).1 : ℕ) : specZRing (f k')) = 1 := by
        change (↑(u⁻¹ : ℤ_[(f k').1]ˣ) : ℤ_[(f k').1]) * (((f k).1 : ℕ) : ℤ_[(f k').1]) = 1
        rw [← hu_eq, Units.inv_mul]
      rw [hmul1, map_one]
    have hQ := congrArg (toQHom f) hZ
    rw [map_mul, map_natCast, map_one] at hQ
    exact hQ
  let xQ : ℚ_[(f k).1] := x
  rcases padic_pow_mul_mem_padicInt (f k).1 xQ with ⟨m, hm⟩
  let yZ : specZRing (f k) := (⟨((f k).1 : ℚ_[(f k).1]) ^ m * xQ, hm⟩ : ℤ_[(f k).1])
  refine ⟨invZ ^ m * inclFactor ℤ specZRing f k yZ, ?_⟩
  rw [map_mul, map_pow, toQHom_inclFactor f k yZ]
  have hyQ : zpToQp (f k) yZ = ((f k).1 : specQRingP (f k)) ^ m * x := rfl
  rw [hyQ, map_mul, map_pow, map_natCast]
  calc (toQHom f invZ) ^ m * ((((f k).1 : ℕ) : IterTensor ℚ specQRingP f) ^ m *
        inclFactor ℚ specQRingP f k x)
      = (toQHom f invZ * (((f k).1 : ℕ) : IterTensor ℚ specQRingP f)) ^ m *
        inclFactor ℚ specQRingP f k x := by rw [mul_pow, mul_assoc]
    _ = 1 ^ m * inclFactor ℚ specQRingP f k x := by rw [hinv_mul]
    _ = inclFactor ℚ specQRingP f k x := by rw [one_pow, one_mul]

/-! ### Case B: Constant prime `f = fun _ => p` ⇒ every idempotent lies in `range (toQHom f)` -/

abbrev iterTQ (p : PrimeIdx) (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) : Type :=
  iterChain ℚ ℚ_[p.1] K m

abbrev iterTZ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) (m : ℕ) : Type :=
  iterChain ℤ ℤ_[p.1] (padicIntSubring ιK) m

noncomputable def iterTQMap (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) :
    ∀ m : ℕ, iterTQ p K m →ₐ[ℚ] IterTensor ℚ specQRingP (fun _ : Fin (m + 1) => p)
  | 0 => AlgHom.id ℚ ℚ_[p.1]
  | m + 1 => Algebra.TensorProduct.map ιK (iterTQMap p ιK m)

lemma iterTQMap_tmul (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) (m : ℕ) (k : K) (b : iterTQ p K m) :
    iterTQMap p ιK (m + 1) (chainTmul m k b) =
      iterTmul specQRingP (fun _ : Fin (m + 2) => p) (ιK k) (iterTQMap p ιK m b) :=
  Algebra.TensorProduct.map_tmul ιK (iterTQMap p ιK m) k b

noncomputable def iterTQMapSub (p : PrimeIdx) {K₁ K₂ : Type} [Field K₁] [Algebra ℚ K₁]
    [Field K₂] [Algebra ℚ K₂] (φ : K₁ →ₐ[ℚ] K₂) (m : ℕ) :
    iterTQ p K₁ m →ₐ[ℚ] iterTQ p K₂ m :=
  chainMap (AlgHom.id ℚ ℚ_[p.1]) φ m

lemma iterTQMap_comp_sub (p : PrimeIdx) {K₁ K₂ : Type} [Field K₁] [Algebra ℚ K₁]
    [Field K₂] [Algebra ℚ K₂] (φ : K₁ →ₐ[ℚ] K₂) (ι₂ : K₂ →ₐ[ℚ] ℚ_[p.1]) :
    ∀ (m : ℕ) (x : iterTQ p K₁ m),
      iterTQMap p ι₂ m (iterTQMapSub p φ m x) = iterTQMap p (ι₂.comp φ) m x
  | 0, _ => rfl
  | m + 1, x => by
    refine chain_induction m
      (P := fun w => iterTQMap p ι₂ (m + 1) (iterTQMapSub p φ (m + 1) w) =
        iterTQMap p (ι₂.comp φ) (m + 1) w) ?_ ?_ ?_ x
    · rw [map_zero, map_zero, map_zero]
    · intro a b
      dsimp only [iterTQMapSub]
      rw [chainMap_tmul, iterTQMap_tmul, iterTQMap_tmul]
      exact congrArg (iterTmul specQRingP (fun _ : Fin (m + 2) => p) ((ι₂ (φ a) : ℚ_[p.1])))
        (iterTQMap_comp_sub p φ ι₂ m b)
    · intro u v hu hv
      rw [map_add, map_add, map_add, hu, hv]

private lemma exists_finite_subalg_iterTQ (p : PrimeIdx) :
    ∀ (m : ℕ) (C : Type) [CommRing C] [Algebra ℚ C]
      (e : TensorProduct ℚ C (IterTensor ℚ specQRingP (fun _ : Fin (m + 1) => p))),
      IsIdempotentElem e →
      ∃ (F : IntermediateField ℚ ℚ_[p.1]),
        FiniteDimensional ℚ (SubfieldWrap ℚ_[p.1] F) ∧
        ∃ e₀ : TensorProduct ℚ C (iterTQ p (SubfieldWrap ℚ_[p.1] F) m),
          IsIdempotentElem e₀ ∧
          Algebra.TensorProduct.map (AlgHom.id ℚ C) (iterTQMap p (SubfieldWrap.val F) m) e₀ = e
  | 0, C, _, _, e, he => by
    refine ⟨⊥, subfieldWrap_finiteDimensional_bot, e, he, ?_⟩
    have hid : ∀ w : TensorProduct ℚ C ℚ_[p.1],
        (Algebra.TensorProduct.map (AlgHom.id ℚ C) (AlgHom.id ℚ ℚ_[p.1])) w = w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c x => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply]
      | add u v hu hv => rw [map_add, hu, hv]
    exact hid e
  | m + 1, C, _, _, e, he => by
    let B := IterTensor ℚ specQRingP (fun _ : Fin (m + 1) => p)
    let eComm : TensorProduct ℚ ℚ_[p.1] (TensorProduct ℚ C B) ≃ₐ[ℚ]
        TensorProduct ℚ C (IterTensor ℚ specQRingP (fun _ : Fin (m + 2) => p)) :=
      leftCommAlg C ℚ_[p.1] B
    have he1 : IsIdempotentElem (eComm.symm e) := he.map eComm.symm
    rcases exists_finite_subalg_of_idem (K := ℚ_[p.1]) (B := TensorProduct ℚ C B) he1 with
      ⟨F₁, hF₁, a₁, ha₁, hmap₁⟩
    let eToLeft : TensorProduct ℚ (SubfieldWrap ℚ_[p.1] F₁) (TensorProduct ℚ C B) ≃ₐ[ℚ]
        TensorProduct ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁)) B :=
      (leftCommAlg C (SubfieldWrap ℚ_[p.1] F₁) B).trans
        (Algebra.TensorProduct.assoc ℚ ℚ ℚ C (SubfieldWrap ℚ_[p.1] F₁) B).symm
    have ha1' : IsIdempotentElem (eToLeft a₁) := ha₁.map eToLeft
    rcases exists_finite_subalg_iterTQ p m (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁))
        (eToLeft a₁) ha1' with ⟨F₂, hF₂, a₂, ha₂, hmap₂⟩
    let F := F₁ ⊔ F₂
    have hF : FiniteDimensional ℚ (SubfieldWrap ℚ_[p.1] F) :=
      @subfieldWrap_finiteDimensional_sup ℚ_[p.1] _ _ F₁ F₂ hF₁ hF₂
    let inc1 : SubfieldWrap ℚ_[p.1] F₁ →ₐ[ℚ] SubfieldWrap ℚ_[p.1] F :=
      SubfieldWrap.inclusion (le_sup_left : F₁ ≤ F)
    let inc2 : SubfieldWrap ℚ_[p.1] F₂ →ₐ[ℚ] SubfieldWrap ℚ_[p.1] F :=
      SubfieldWrap.inclusion (le_sup_right : F₂ ≤ F)
    let liftMap : TensorProduct ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁))
        (iterTQ p (SubfieldWrap ℚ_[p.1] F₂) m) →ₐ[ℚ]
        TensorProduct ℚ C (iterTQ p (SubfieldWrap ℚ_[p.1] F) (m + 1)) :=
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ C (SubfieldWrap ℚ_[p.1] F)
        (iterTQ p (SubfieldWrap ℚ_[p.1] F) m)).toAlgHom.comp
        (Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (AlgHom.id ℚ C) inc1)
          (iterTQMapSub p inc2 m))
    refine ⟨F, hF, liftMap a₂, ha₂.map liftMap, ?_⟩
    let lhsMap : TensorProduct ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁))
        (iterTQ p (SubfieldWrap ℚ_[p.1] F₂) m) →ₐ[ℚ]
        TensorProduct ℚ C (IterTensor ℚ specQRingP (fun _ : Fin (m + 2) => p)) :=
      (Algebra.TensorProduct.map (AlgHom.id ℚ C) (iterTQMap p (SubfieldWrap.val F) (m + 1))).comp
        liftMap
    let rhsMap : TensorProduct ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁))
        (iterTQ p (SubfieldWrap ℚ_[p.1] F₂) m) →ₐ[ℚ]
        TensorProduct ℚ C (IterTensor ℚ specQRingP (fun _ : Fin (m + 2) => p)) :=
      eComm.toAlgHom.comp
        ((Algebra.TensorProduct.map (SubfieldWrap.val F₁) (AlgHom.id ℚ (TensorProduct ℚ C B))).comp
          (eToLeft.symm.toAlgHom.comp
            (Algebra.TensorProduct.map
              (AlgHom.id ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁)))
              (iterTQMap p (SubfieldWrap.val F₂) m))))
    have hcheck : ∀ w, lhsMap w = rhsMap w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul u y =>
        induction u using TensorProduct.induction_on with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
        | tmul c x =>
          have hL : lhsMap ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y) =
              c ⊗ₜ[ℚ] iterTmul specQRingP (fun _ : Fin (m + 2) => p)
                (SubfieldWrap.val F₁ x) (iterTQMap p (SubfieldWrap.val F₂) m y) := by
            change (Algebra.TensorProduct.map (AlgHom.id ℚ C)
              (iterTQMap p (SubfieldWrap.val F) (m + 1))) (liftMap ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y)) = _
            have h1 : liftMap ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y) =
                c ⊗ₜ[ℚ] chainTmul m (inc1 x) (iterTQMapSub p inc2 m y) := by
              change (Algebra.TensorProduct.assoc ℚ ℚ ℚ C (SubfieldWrap ℚ_[p.1] F)
                  (iterTQ p (SubfieldWrap ℚ_[p.1] F) m))
                ((Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id ℚ C) inc1)
                  (iterTQMapSub p inc2 m)) ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y)) = _
              rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
                AlgHom.id_apply, Algebra.TensorProduct.assoc_tmul]
              rfl
            rw [h1, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, iterTQMap_tmul,
              iterTQMap_comp_sub]
            have hval2 : (SubfieldWrap.val F).comp inc2 = SubfieldWrap.val F₂ :=
              AlgHom.ext fun _ => rfl
            rw [hval2]
            rfl
          have hR : rhsMap ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] y) =
              c ⊗ₜ[ℚ] iterTmul specQRingP (fun _ : Fin (m + 2) => p)
                (SubfieldWrap.val F₁ x) (iterTQMap p (SubfieldWrap.val F₂) m y) := by
            dsimp only [rhsMap]
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
            have h1 : eToLeft.symm ((c ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] iterTQMap p (SubfieldWrap.val F₂) m y) =
                x ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] iterTQMap p (SubfieldWrap.val F₂) m y) := by
              simp [eToLeft, leftCommAlg]
            rw [h1, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
            change leftCommAlg C ℚ_[p.1] B
              (SubfieldWrap.val F₁ x ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] iterTQMap p (SubfieldWrap.val F₂) m y)) =
              c ⊗ₜ[ℚ] (SubfieldWrap.val F₁ x ⊗ₜ[ℚ] iterTQMap p (SubfieldWrap.val F₂) m y)
            dsimp only [leftCommAlg]
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
              Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
            simp
          rw [hL, hR]
        | add u1 u2 hu1 hu2 => rw [TensorProduct.add_tmul, map_add, map_add, hu1, hu2]
      | add w1 w2 hw1 hw2 => rw [map_add, map_add, hw1, hw2]
    change lhsMap a₂ = e
    rw [hcheck a₂]
    change eComm (Algebra.TensorProduct.map (SubfieldWrap.val F₁)
      (AlgHom.id ℚ (TensorProduct ℚ C B))
      (eToLeft.symm (Algebra.TensorProduct.map
        (AlgHom.id ℚ (TensorProduct ℚ C (SubfieldWrap ℚ_[p.1] F₁)))
        (iterTQMap p (SubfieldWrap.val F₂) m) a₂))) = e
    rw [hmap₂, AlgEquiv.symm_apply_apply, hmap₁, AlgEquiv.apply_symm_apply]

noncomputable def iterToQ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) : ∀ m : ℕ, iterTZ p ιK m →+* iterTQ p K m
  | 0 => algebraMap ℤ_[p.1] ℚ_[p.1]
  | m + 1 =>
      letI : Algebra ℤ (iterTQ p K (m + 1)) := Ring.toIntAlgebra _
      let fL : padicIntSubring ιK →ₐ[ℤ] iterTQ p K (m + 1) :=
        intAlgHom ((chainInclLeft ℚ_[p.1] K m).toRingHom.comp (padicIntSubring ιK).subtype)
      let fR : iterTZ p ιK m →ₐ[ℤ] iterTQ p K (m + 1) :=
        intAlgHom ((chainInclRight ℚ_[p.1] K m).toRingHom.comp (iterToQ p ιK m))
      (chainLift m fL fR).toRingHom

lemma iterToQ_tmul (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) (m : ℕ) (a : padicIntSubring ιK) (b : iterTZ p ιK m) :
    iterToQ p ιK (m + 1) (chainTmul m a b) = chainTmul m (a.1 : K) (iterToQ p ιK m b) := by
  dsimp only [iterToQ]
  change chainLift m _ _ (chainTmul m a b) = _
  rw [chainLift_tmul]
  change chainTmul m a.1 1 * chainTmul m 1 (iterToQ p ιK m b) = _
  rw [chainTmul_mul_chainTmul, mul_one, one_mul]

noncomputable def iterToZ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) :
    ∀ m : ℕ, iterTZ p ιK m →+* IterTensor ℤ specZRing (fun _ : Fin (m + 1) => p)
  | 0 => RingHom.id ℤ_[p.1]
  | m + 1 =>
      let incL : specZRing p →ₐ[ℤ] IterTensor ℤ specZRing (fun _ : Fin (m + 2) => p) :=
        Algebra.TensorProduct.includeLeft
      let incR : IterTensor ℤ specZRing (fun _ : Fin (m + 1) => p) →ₐ[ℤ]
          IterTensor ℤ specZRing (fun _ : Fin (m + 2) => p) :=
        Algebra.TensorProduct.includeRight
      let fL : padicIntSubring ιK →ₐ[ℤ] IterTensor ℤ specZRing (fun _ : Fin (m + 2) => p) :=
        intAlgHom (incL.toRingHom.comp (padicIntSubringToZp ιK).toRingHom)
      let fR : iterTZ p ιK m →ₐ[ℤ] IterTensor ℤ specZRing (fun _ : Fin (m + 2) => p) :=
        intAlgHom (incR.toRingHom.comp (iterToZ p ιK m))
      (chainLift m fL fR).toRingHom

lemma iterToZ_tmul (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) (m : ℕ) (a : padicIntSubring ιK) (b : iterTZ p ιK m) :
    iterToZ p ιK (m + 1) (chainTmul m a b) =
      iterTmul specZRing (fun _ : Fin (m + 2) => p) (padicIntSubringToZp ιK a)
        (iterToZ p ιK m b) := by
  dsimp only [iterToZ]
  change chainLift m _ _ (chainTmul m a b) = _
  rw [chainLift_tmul]
  let aZp : specZRing p := padicIntSubringToZp ιK a
  change iterTmul specZRing (fun _ : Fin (m + 2) => p) aZp 1 *
      iterTmul specZRing (fun _ : Fin (m + 2) => p) 1 (iterToZ p ιK m b) =
    iterTmul specZRing (fun _ : Fin (m + 2) => p) aZp (iterToZ p ιK m b)
  rw [iterTmul_mul_iterTmul, mul_one, one_mul]

lemma toQHom_iterToZ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) :
    ∀ (m : ℕ) (z : iterTZ p ιK m),
      toQHom (fun _ : Fin (m + 1) => p) (iterToZ p ιK m z) =
        iterTQMap p ιK m (iterToQ p ιK m z)
  | 0, _ => rfl
  | m + 1, z => by
    refine chain_induction m
      (P := fun w => toQHom (fun _ : Fin (m + 2) => p) (iterToZ p ιK (m + 1) w) =
        iterTQMap p ιK (m + 1) (iterToQ p ιK (m + 1) w)) ?_ ?_ ?_ z
    · rw [map_zero, map_zero, map_zero, map_zero]
    · intro a b
      rw [iterToZ_tmul]
      let aZp : specZRing p := padicIntSubringToZp ιK a
      change toQHom (fun _ : Fin (m + 2) => p)
          (iterTmul specZRing (fun _ : Fin (m + 2) => p) aZp (iterToZ p ιK m b)) =
        iterTQMap p ιK (m + 1) (iterToQ p ιK (m + 1) (chainTmul m a b))
      rw [toQHom_tmul, iterToQ_tmul, iterTQMap_tmul, toQHom_iterToZ p ιK m b]
      rfl
    · intro u v hu hv
      rw [map_add, map_add, map_add, map_add, hu, hv]

noncomputable def iterMul (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) : ∀ m : ℕ, iterTQ p K m →ₐ[ℚ] ℚ_[p.1]
  | 0 => AlgHom.id ℚ ℚ_[p.1]
  | m + 1 => chainLift m ιK (iterMul p ιK m)

lemma iterMul_tmul (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) (m : ℕ) (k : K) (b : iterTQ p K m) :
    iterMul p ιK (m + 1) (chainTmul m k b) = ιK k * iterMul p ιK m b :=
  chainLift_tmul m ιK (iterMul p ιK m) k b

noncomputable def inclLastQ (p : PrimeIdx) (K : Type) [Field K] [Algebra ℚ K] :
    ∀ m : ℕ, ℚ_[p.1] →ₐ[ℚ] iterTQ p K m
  | 0 => AlgHom.id ℚ ℚ_[p.1]
  | m + 1 => (chainInclRight ℚ_[p.1] K m).comp (inclLastQ p K m)

noncomputable def inclLastZ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) : ∀ m : ℕ, ℤ_[p.1] →ₐ[ℤ] iterTZ p ιK m
  | 0 => AlgHom.id ℤ ℤ_[p.1]
  | m + 1 => (chainInclRight ℤ_[p.1] (padicIntSubring ιK) m).comp (inclLastZ p ιK m)

lemma iterMul_inclLastQ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) : ∀ (m : ℕ) (x : ℚ_[p.1]), iterMul p ιK m (inclLastQ p K m x) = x
  | 0, _ => rfl
  | m + 1, x => by
    change iterMul p ιK (m + 1) (chainTmul m 1 (inclLastQ p K m x)) = x
    rw [iterMul_tmul, map_one, one_mul, iterMul_inclLastQ p ιK m x]

lemma iterToQ_inclLastZ (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] ℚ_[p.1]) : ∀ (m : ℕ) (x : ℤ_[p.1]),
    iterToQ p ιK m (inclLastZ p ιK m x) = inclLastQ p K m (algebraMap ℤ_[p.1] ℚ_[p.1] x)
  | 0, _ => rfl
  | m + 1, x => by
    change iterToQ p ιK (m + 1) (chainTmul m 1 (inclLastZ p ιK m x)) =
      chainTmul m 1 (inclLastQ p K m (algebraMap ℤ_[p.1] ℚ_[p.1] x))
    rw [iterToQ_tmul, iterToQ_inclLastZ p ιK m x]
    rfl

private lemma ker_iterMul_subset_range (p : PrimeIdx) {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (ιK : K →ₐ[ℚ] ℚ_[p.1]) :
    ∀ (m : ℕ) (z : iterTQ p K m), iterMul p ιK m z = 0 → z ∈ Set.range (iterToQ p ιK m)
  | 0, z, hz => ⟨0, by rw [map_zero]; exact hz.symm⟩
  | m + 1, z, hz => by
    classical
    let π : iterTQ p K (m + 1) →ₐ[ℚ] TensorProduct ℚ K ℚ_[p.1] :=
      Algebra.TensorProduct.map (AlgHom.id ℚ K) (iterMul p ιK m)
    have hπ_tmul : ∀ (k : K) (y : iterTQ p K m),
        π (chainTmul m k y) = k ⊗ₜ[ℚ] iterMul p ιK m y := fun k y =>
      Algebra.TensorProduct.map_tmul (AlgHom.id ℚ K) (iterMul p ιK m) k y
    have hmul_π : ∀ w : iterTQ p K (m + 1), mulMapQ ιK (π w) = iterMul p ιK (m + 1) w := fun w => by
      refine chain_induction m (P := fun v => mulMapQ ιK (π v) = iterMul p ιK (m + 1) v) ?_ ?_ ?_ w
      · rw [map_zero, map_zero, map_zero]
      · intro k y
        rw [hπ_tmul, iterMul_tmul]
        dsimp only [mulMapQ]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
      · intro u v hu hv
        rw [map_add, map_add, map_add, hu, hv]
    have hπ0 : mulMapQ ιK (π z) = 0 := (hmul_π z).trans hz
    rcases ker_mulMapQ_subset_range ιK (π z) hπ0 with ⟨wZ, hwZ⟩
    let sectQ : TensorProduct ℚ K ℚ_[p.1] →ₐ[ℚ] iterTQ p K (m + 1) :=
      Algebra.TensorProduct.map (AlgHom.id ℚ K) (inclLastQ p K m)
    have hsectQ_tmul : ∀ (k : K) (x : ℚ_[p.1]),
        sectQ (k ⊗ₜ[ℚ] x) = chainTmul m k (inclLastQ p K m x) := fun k x =>
      Algebra.TensorProduct.map_tmul (AlgHom.id ℚ K) (inclLastQ p K m) k x
    let sectZ : TensorProduct ℤ (padicIntSubring ιK) ℤ_[p.1] →+* iterTZ p ιK (m + 1) :=
      (tensorLift
        (intAlgHom (chainInclLeft ℤ_[p.1] (padicIntSubring ιK) m).toRingHom)
        (intAlgHom ((chainInclRight ℤ_[p.1] (padicIntSubring ιK) m).comp
          (inclLastZ p ιK m)).toRingHom)).toRingHom
    have hsectZ_tmul : ∀ (a : padicIntSubring ιK) (x : ℤ_[p.1]),
        sectZ (a ⊗ₜ[ℤ] x) = chainTmul m a (inclLastZ p ιK m x) := fun a x => by
      dsimp only [sectZ]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorLift_tmul]
      change chainTmul m a 1 * chainTmul m 1 (inclLastZ p ιK m x) = _
      rw [chainTmul_mul_chainTmul, mul_one, one_mul]
    have hπ_sectQ : ∀ y : TensorProduct ℚ K ℚ_[p.1], π (sectQ y) = y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul k x => rw [hsectQ_tmul, hπ_tmul, iterMul_inclLastQ]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    have hsect_comm : ∀ yZ : TensorProduct ℤ (padicIntSubring ιK) ℤ_[p.1],
        iterToQ p ιK (m + 1) (sectZ yZ) = sectQ (subringTensorToQ ιK yZ) := fun yZ => by
      induction yZ using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | tmul a x =>
        have hR : subringTensorToQ ιK (a ⊗ₜ[ℤ] x) = a.1 ⊗ₜ[ℚ] algebraMap ℤ_[p.1] ℚ_[p.1] x := by
          dsimp only [subringTensorToQ]
          rw [Algebra.TensorProduct.lift_tmul]
          change (a.1 ⊗ₜ[ℚ] (1 : ℚ_[p.1])) * ((1 : K) ⊗ₜ[ℚ] algebraMap ℤ_[p.1] ℚ_[p.1] x) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsectZ_tmul, iterToQ_tmul, iterToQ_inclLastZ, hR, hsectQ_tmul]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    let z' : iterTQ p K (m + 1) := z - sectQ (π z)
    have hπz' : π z' = 0 := by
      dsimp only [z']
      rw [map_sub, hπ_sectQ, sub_self]
    let b := Module.finBasis ℚ K
    have hex_r : ∀ i, ∃ r : ℕ, ‖((p.1 : ℚ_[p.1]) ^ r) * ιK (b i)‖ ≤ 1 :=
      fun i => padic_pow_mul_mem_padicInt p.1 (ιK (b i))
    choose r hr using hex_r
    let u : Fin (Module.finrank ℚ K) → ℚˣ := fun i =>
      Units.mk0 ((p.1 : ℚ) ^ (r i)) (pow_ne_zero (r i) (Nat.cast_ne_zero.mpr p.2.ne_zero))
    let b' : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K := b.unitsSMul u
    have hb'_mem : ∀ i, b' i ∈ padicIntSubring ιK := fun i => by
      change ‖ιK (b' i)‖ ≤ 1
      have h1 : b' i = ((p.1 : ℚ) ^ (r i)) • b i := by
        simp [b', u, Module.Basis.unitsSMul_apply]
      rw [h1, map_smul, Algebra.smul_def, map_pow, map_natCast]
      exact hr i
    let eCommM : iterTQ p K (m + 1) ≃ₐ[ℚ] TensorProduct ℚ (iterTQ p K m) K :=
      Algebra.TensorProduct.comm ℚ K (iterTQ p K m)
    let eCommP := Algebra.TensorProduct.comm ℚ K ℚ_[p.1]
    let bM := b'.baseChange (iterTQ p K m)
    let bP := b'.baseChange ℚ_[p.1]
    let y : Fin (Module.finrank ℚ K) → iterTQ p K m := fun i => bM.repr (eCommM z') i
    have hz'_eq : z' = ∑ i, chainTmul m (b' i) (y i) := by
      apply eCommM.injective
      rw [map_sum]
      have hrepr : eCommM z' = ∑ i, y i • bM i := by
        conv_lhs => rw [← bM.sum_repr (eCommM z')]
      rw [hrepr]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : eCommM (chainTmul m (b' i) (y i)) = y i ⊗ₜ[ℚ] b' i := rfl
      have h2 : y i • bM i = y i ⊗ₜ[ℚ] b' i := by
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, h2]
    have hy_ker : ∀ i, iterMul p ιK m (y i) = 0 := by
      have hsumP : (∑ i, iterMul p ιK m (y i) • bP i) = 0 := by
        have h1 : eCommP (π z') = 0 := by rw [hπz', map_zero]
        rw [hz'_eq, map_sum, map_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : eCommP (π (chainTmul m (b' i) (y i))) = iterMul p ιK m (y i) ⊗ₜ[ℚ] b' i := by
          rw [hπ_tmul]; rfl
        have h3 : iterMul p ιK m (y i) • bP i = iterMul p ιK m (y i) ⊗ₜ[ℚ] b' i := by
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h2, h3]
      intro i
      have hrepr := congrArg (fun v => bP.repr v i) hsumP
      rw [map_zero, map_sum, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply] at hrepr
      rw [Finset.sum_eq_single i] at hrepr
      · simpa [bP.repr_self] using hrepr
      · intro j _ hji; simp [bP.repr_self, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hy_lift : ∀ i, ∃ yZ : iterTZ p ιK m, iterToQ p ιK m yZ = y i :=
      fun i => ker_iterMul_subset_range p ιK m (y i) (hy_ker i)
    choose yZ hyZ using hy_lift
    refine ⟨sectZ wZ + ∑ i, chainTmul m (⟨b' i, hb'_mem i⟩ : padicIntSubring ιK) (yZ i), ?_⟩
    rw [map_add, hsect_comm, hwZ, map_sum]
    have hsum_eq : ∑ i, iterToQ p ιK (m + 1)
        (chainTmul m (⟨b' i, hb'_mem i⟩ : padicIntSubring ιK) (yZ i)) = z' := by
      rw [hz'_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iterToQ_tmul, hyZ i]
    rw [hsum_eq]
    dsimp only [z']
    exact add_sub_cancel _ _

lemma toQHom_idem_mem_range_of_const {n : ℕ} (p : PrimeIdx)
    {e : IterTensor ℚ specQRingP (fun _ : Fin (n + 1) => p)} (he : IsIdempotentElem e) :
    e ∈ Set.range (toQHom (fun _ : Fin (n + 1) => p)) := by
  let eLid := Algebra.TensorProduct.lid ℚ (IterTensor ℚ specQRingP (fun _ : Fin (n + 1) => p))
  have he' : IsIdempotentElem (eLid.symm e) := he.map eLid.symm
  rcases exists_finite_subalg_iterTQ p n ℚ (eLid.symm e) he' with ⟨F, hF, a₀, ha₀, hmap₀⟩
  let eLidF := Algebra.TensorProduct.lid ℚ (iterTQ p (SubfieldWrap ℚ_[p.1] F) n)
  let e₀ : iterTQ p (SubfieldWrap ℚ_[p.1] F) n := eLidF a₀
  have he₀ : IsIdempotentElem e₀ := ha₀.map eLidF
  have hmap : iterTQMap p (SubfieldWrap.val F) n e₀ = e := by
    have hcomm : ∀ w : TensorProduct ℚ ℚ (iterTQ p (SubfieldWrap ℚ_[p.1] F) n),
        eLid (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (iterTQMap p (SubfieldWrap.val F) n) w) =
        iterTQMap p (SubfieldWrap.val F) n (eLidF w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul q x =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        simp [eLid, eLidF, map_smul]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    rw [← hcomm a₀, hmap₀, AlgEquiv.apply_symm_apply]
  have hmul_idem : IsIdempotentElem (iterMul p (SubfieldWrap.val F) n e₀) :=
    he₀.map (iterMul p (SubfieldWrap.val F) n)
  have h01 : iterMul p (SubfieldWrap.val F) n e₀ = 0 ∨
      iterMul p (SubfieldWrap.val F) n e₀ = 1 := by
    have hsq : iterMul p (SubfieldWrap.val F) n e₀ *
        (iterMul p (SubfieldWrap.val F) n e₀ - 1) = 0 := by
      have h := hmul_idem
      change iterMul p (SubfieldWrap.val F) n e₀ * iterMul p (SubfieldWrap.val F) n e₀ =
        iterMul p (SubfieldWrap.val F) n e₀ at h
      linear_combination h
    rcases mul_eq_zero.mp hsq with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · rcases ker_iterMul_subset_range p (SubfieldWrap.val F) n e₀ h0 with ⟨zZ, hzZ⟩
    refine ⟨iterToZ p (SubfieldWrap.val F) n zZ, ?_⟩
    rw [toQHom_iterToZ, hzZ, hmap]
  · have hsub0 : iterMul p (SubfieldWrap.val F) n (1 - e₀) = 0 := by
      rw [map_sub, map_one, h1, sub_self]
    rcases ker_iterMul_subset_range p (SubfieldWrap.val F) n (1 - e₀) hsub0 with ⟨zZ, hzZ⟩
    refine ⟨iterToZ p (SubfieldWrap.val F) n (1 - zZ), ?_⟩
    rw [toQHom_iterToZ, map_sub, map_one, hzZ, sub_sub_cancel, hmap]

lemma toQHom_idem_bijective {n : ℕ} (f : Fin (n + 1) → PrimeIdx) :
    Function.Bijective (fun e : {e : IterTensor ℤ specZRing f // IsIdempotentElem e} =>
      (⟨toQHom f e.1, e.2.map (toQHom f)⟩ :
        {e : IterTensor ℚ specQRingP f // IsIdempotentElem e})) := by
  constructor
  · intro e₁ e₂ hEq
    exact Subtype.ext (toQHom_injective f (congrArg Subtype.val hEq))
  · rintro ⟨e, he⟩
    by_cases hne : ∃ i j : Fin (n + 1), f i ≠ f j
    · rcases toQHom_surjective_of_ne f hne e with ⟨x, hx⟩
      have hx_idem : IsIdempotentElem x := by
        apply toQHom_injective f
        rw [map_mul, hx]
        exact he
      exact ⟨⟨x, hx_idem⟩, Subtype.ext hx⟩
    · push Not at hne
      have hf : f = fun _ => f 0 := funext fun k => hne k 0
      have hmem : e ∈ Set.range (toQHom f) := by
        generalize hp : f 0 = p at hf
        subst hf
        exact toQHom_idem_mem_range_of_const p he
      rcases hmem with ⟨x, hx⟩
      have hx_idem : IsIdempotentElem x := by
        apply toQHom_injective f
        rw [map_mul, hx]
        exact he
      exact ⟨⟨x, hx_idem⟩, Subtype.ext hx⟩

lemma toQHom_comap_bijective {n : ℕ} (f : Fin (n + 1) → PrimeIdx) :
    Function.Bijective (comapRingHom (toQHom f)) :=
  locallyConstant_comap_bijective_of_idem_bijective (toQHom f) (toQHom_idem_bijective f)

theorem main_proof :
    HasTrivialCechCohomology ℤ specZRing ∧
    HasTrivialStrictCechCohomology ℤ specZRing ∧
    HasTrivialCechCohomology ℚ specQRing ∧
    HasTrivialStrictCechCohomology ℚ specQRing := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact transport_cechCohomology specZRing specQRingP
      (fun f => toQHom f) (fun f j => toQHom_faceHom f j)
      (fun f => toQHom_comap_bijective f)
      (hasTrivialCechCohomology_fields canonicalAvgOps specQRingP)
  · exact transport_strictCechCohomology specZRing specQRingP
      (fun f => toQHom f) (fun f j => toQHom_faceHom f j)
      (fun f => toQHom_comap_bijective f)
      (hasTrivialStrictCechCohomology_fields canonicalAvgOps specQRingP)
  · exact hasTrivialCech_congr specQRing
      (fun v => (specQRingFField v).toCommRing) specQRingCommRing
      specQRingFAlgebra specQRingAlgebra
      (fun v => by cases v <;> rfl) (fun v => by cases v <;> exact HEq.rfl)
      (hasTrivialCechCohomology_fields canonicalAvgOps specQRingF)
  · exact hasTrivialStrictCech_congr specQRing
      (fun v => (specQRingFField v).toCommRing) specQRingCommRing
      specQRingFAlgebra specQRingAlgebra
      (fun v => by cases v <;> rfl) (fun v => by cases v <;> exact HEq.rfl)
      (hasTrivialStrictCechCohomology_fields canonicalAvgOps specQRingF)

end OMA.GlueB

theorem OMA.solution : type_of% @OMA.S_mo_277134.main :=
  OMA.GlueB.main_proof
