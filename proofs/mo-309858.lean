import OMAStatements.S_mo_309858
import Mathlib

namespace OMA.Proof_mo_309858

private abbrev R : Type := MvPolynomial ℕ ℚ

private lemma not_noetherian_R : ¬ IsNoetherianRing R := by
  intro hnoeth
  let J : ℕ →o Ideal R :=
    { toFun := fun n => Ideal.span (Set.image (MvPolynomial.X : ℕ → R) (Set.Iio n))
      monotone' := fun _ _ h => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h)) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth J
  have heq : J (n + 1) = J n := (hn (n + 1) (Nat.le_succ n)).symm
  have hmem : (MvPolynomial.X n : R) ∈ J n := by
    rw [← heq]
    exact Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  let ev : R →+* ℚ := MvPolynomial.eval (fun k : ℕ => if k = n then (1 : ℚ) else 0)
  have hle_ker : Ideal.span (Set.image (MvPolynomial.X : ℕ → R) (Set.Iio n)) ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, ev, MvPolynomial.eval_X]
    have hne : k ≠ n := ne_of_lt hk
    simp [hne]
  have h0 : ev (MvPolynomial.X n) = 0 := hle_ker hmem
  simp [ev] at h0

private lemma mem_span_X0_iff (f : R) :
    f ∈ Ideal.span ({(MvPolynomial.X 0 : R)} : Set R) ↔ ∀ m ∈ f.support, 0 < m 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ m hm
    have h1 := MvPolynomial.support_mul (MvPolynomial.X (0 : ℕ) : R) g hm
    rw [Finset.mem_add] at h1
    rcases h1 with ⟨a, ha, b, _, rfl⟩
    have ha' : a = Finsupp.single 0 1 := by
      rw [MvPolynomial.support_X] at ha
      exact Finset.mem_singleton.mp ha
    subst ha'
    simp
  · intro hsupp
    let g : R := ∑ m ∈ f.support,
      MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m f)
    refine ⟨g, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [MvPolynomial.as_sum f]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hexp : Finsupp.single (0 : ℕ) (1 : ℕ) + (m - Finsupp.single 0 1) = m := by
      ext k
      change (Finsupp.single (0 : ℕ) (1 : ℕ)) k + (m k - (Finsupp.single (0 : ℕ) (1 : ℕ)) k) = m k
      by_cases hk : 0 = k
      · subst hk
        have hpos : 0 < m 0 := hsupp m hm
        simp [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne (Ne.symm hk)]
    rw [hexp]

private lemma isPrime_span_X0 : (Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)).IsPrime := by
  let ev0 : R →+* R :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun k : ℕ => if k = 0 then (0 : R) else MvPolynomial.X k)
  have hker : RingHom.ker ev0 = Ideal.span ({(MvPolynomial.X 0 : R)} : Set R) := by
    ext f
    rw [RingHom.mem_ker, mem_span_X0_iff]
    have hev_coeff : ∀ m : ℕ →₀ ℕ,
        MvPolynomial.coeff m (ev0 f) = if m 0 = 0 then MvPolynomial.coeff m f else 0 := by
      intro m
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ d ∈ f.support,
          MvPolynomial.coeff m (ev0 (MvPolynomial.monomial d (MvPolynomial.coeff d f))) =
            if d = m ∧ m 0 = 0 then MvPolynomial.coeff d f else 0 := by
        intro d _
        rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
        simp_rw [map_pow]
        have hC : ev0 (MvPolynomial.C (MvPolynomial.coeff d f)) =
            MvPolynomial.C (MvPolynomial.coeff d f) := MvPolynomial.eval₂Hom_C _ _ _
        rw [hC]
        by_cases hd0 : d 0 = 0
        · have hprod : d.prod (fun k e => (ev0 (MvPolynomial.X k)) ^ e) =
              MvPolynomial.monomial d (1 : ℚ) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul]
            apply Finset.prod_congr rfl
            intro k hk
            have hk0 : k ≠ 0 := by
              rintro rfl
              exact (Finsupp.mem_support_iff.mp hk) hd0
            simp [ev0, hk0]
          rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          by_cases hdm : d = m
          · subst hdm
            simp [hd0]
          · simp [hdm]
        · have h0mem : (0 : ℕ) ∈ d.support := Finsupp.mem_support_iff.mpr hd0
          have hprod0 : d.prod (fun k e => (ev0 (MvPolynomial.X k)) ^ e) = 0 := by
            apply Finset.prod_eq_zero h0mem
            simp [ev0, zero_pow hd0]
          rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
          have hnot : ¬ (d = m ∧ m 0 = 0) := by
            rintro ⟨rfl, hm0⟩
            exact hd0 hm0
          simp [hnot]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm0 : m 0 = 0
      · simp only [hm0, and_true, ↓reduceIte]
        by_cases hms : m ∈ f.support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro d _ hdm; simp [hdm]
          · intro h; exact absurd hms h
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hms).symm
          · intro d hd
            have hdm : d ≠ m := fun h => hms (h ▸ hd)
            simp [hdm]
      · simp [hm0]
    constructor
    · intro h0 m hm
      by_contra hle
      have hm0 : m 0 = 0 := Nat.eq_zero_of_not_pos hle
      have hc := hev_coeff m
      rw [h0, MvPolynomial.coeff_zero, if_pos hm0] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
    · intro hpos
      ext m
      rw [hev_coeff m, MvPolynomial.coeff_zero]
      split_ifs with hm0
      · by_contra hne
        have hm : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have := hpos m hm
        omega
      · rfl
  rw [← hker]
  exact RingHom.ker_isPrime ev0

private lemma coeff_X0_mul (g : R) (m : ℕ →₀ ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 1 + m) (MvPolynomial.X (0 : ℕ) * g) =
      MvPolynomial.coeff m g := by
  conv_lhs => rw [MvPolynomial.as_sum g, Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ g.support,
      MvPolynomial.coeff (Finsupp.single 0 1 + m)
        (MvPolynomial.X (0 : ℕ) * MvPolynomial.monomial d (MvPolynomial.coeff d g)) =
      if d = m then MvPolynomial.coeff d g else 0 := by
    intro d _
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    by_cases h : d = m
    · subst h; simp
    · have hne : Finsupp.single (0 : ℕ) (1 : ℕ) + d ≠ Finsupp.single 0 1 + m :=
        fun heq => h (add_left_cancel heq)
      simp [h, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ g.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hdm; simp [hdm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hm).symm
    · intro d hd
      have hdm : d ≠ m := fun h => hm (h ▸ hd)
      simp [hdm]

private lemma prime_lt_span_X0_eq_bot (P : Ideal R) (hP : P.IsPrime)
    (hlt : P < Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)) : P = ⊥ := by
  have hXnot : (MvPolynomial.X 0 : R) ∉ P := by
    intro hmem
    have hle : Ideal.span ({(MvPolynomial.X 0 : R)} : Set R) ≤ P := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hmem
    exact not_le_of_gt hlt hle
  have hzero : ∀ (k : ℕ) (f : R), (∀ m ∈ f.support, m 0 ≤ k) → f ∈ P → f = 0 := by
    intro k
    induction k with
    | zero =>
      intro f hdeg hfP
      have hfI : f ∈ Ideal.span ({(MvPolynomial.X 0 : R)} : Set R) := hlt.le hfP
      have hsupp := (mem_span_X0_iff f).mp hfI
      ext m
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hm : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      have hpos : 0 < m 0 := hsupp m hm
      have hle : m 0 ≤ 0 := hdeg m hm
      omega
    | succ k ih =>
      intro f hdeg hfP
      have hfI : f ∈ Ideal.span ({(MvPolynomial.X 0 : R)} : Set R) := hlt.le hfP
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hfI
      have hgP : g ∈ P := (hP.mem_or_mem hfP).resolve_left hXnot
      have hg_deg : ∀ m ∈ g.support, m 0 ≤ k := by
        intro m hm
        have hne : MvPolynomial.coeff m g ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hm' : Finsupp.single 0 1 + m ∈ (MvPolynomial.X (0 : ℕ) * g).support := by
          rw [MvPolynomial.mem_support_iff, coeff_X0_mul]
          exact hne
        have hle := hdeg _ hm'
        have hval : (Finsupp.single (0 : ℕ) (1 : ℕ) + m) 0 = 1 + m 0 := by simp
        omega
      rw [ih g hg_deg hgP, mul_zero]
  rw [eq_bot_iff]
  intro f hfP
  exact Ideal.mem_bot.mpr (hzero (f.support.sup (fun m => m 0)) f
    (fun m hm => Finset.le_sup (f := fun m : ℕ →₀ ℕ => m 0) hm) hfP)

private lemma height_span_X0_le_one :
    (Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)).height ≤ 1 := by
  let I : Ideal R := Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)
  have hI : I.IsPrime := isPrime_span_X0
  let pI : PrimeSpectrum R := ⟨I, hI⟩
  change pI.asIdeal.height ≤ 1
  rw [PrimeSpectrum.height_eq_orderHeight, Order.height]
  refine iSup_le fun s => iSup_le fun hs => ?_
  by_contra hgt
  push Not at hgt
  have hlen : 2 ≤ s.length := by
    have h1 : (1 : ℕ∞) < (s.length : ℕ∞) := hgt
    exact_mod_cast h1
  let p0 := s.toFun ⟨0, by omega⟩
  let p1 := s.toFun ⟨1, by omega⟩
  have h01 : p0.asIdeal < p1.asIdeal := s.step ⟨0, by omega⟩
  have h1last : p1.asIdeal < I := by
    have hlt_last : p1 < s.last :=
      s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length by
        simp [Fin.lt_def]; omega)
    exact lt_of_lt_of_le hlt_last hs
  have h0last : p0.asIdeal < I := lt_trans h01 h1last
  have hp0 : p0.asIdeal = ⊥ := prime_lt_span_X0_eq_bot p0.asIdeal p0.isPrime h0last
  have hp1 : p1.asIdeal = ⊥ := prime_lt_span_X0_eq_bot p1.asIdeal p1.isPrime h1last
  rw [hp0, hp1] at h01
  exact lt_irrefl _ h01

private lemma map_span_X0_eq_top :
    Ideal.map (algebraMap R (Localization (Submonoid.powers (MvPolynomial.X (0 : ℕ) : R))))
      (Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)) = ⊤ := by
  set S : Submonoid R := Submonoid.powers (MvPolynomial.X (0 : ℕ) : R)
  set f : R →+* Localization S := algebraMap R (Localization S)
  rw [Ideal.eq_top_iff_one]
  have hmem : f (MvPolynomial.X 0) ∈
      Ideal.map f (Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)) :=
    Ideal.mem_map_of_mem f (Ideal.subset_span rfl)
  have hu : IsUnit (f (MvPolynomial.X 0)) :=
    IsLocalization.map_units (Localization S) ⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩
  obtain ⟨u, hu'⟩ := hu
  have h1 : (u⁻¹ : (Localization S)ˣ) * f (MvPolynomial.X 0) = 1 := by
    rw [← hu']
    exact Units.inv_mul u
  rw [← h1]
  exact Ideal.mul_mem_left _ _ hmem

private lemma main_proof : ¬ ∀ (R' : Type) [CommRing R'] [IsDomain R'], ¬ IsNoetherianRing R' →
    ∀ (S : Submonoid R') (I : Ideal R'),
      (Ideal.map (algebraMap R' (Localization S)) I).height ≤ I.height := by
  intro hall
  let S : Submonoid R := Submonoid.powers (MvPolynomial.X (0 : ℕ) : R)
  let I : Ideal R := Ideal.span ({(MvPolynomial.X 0 : R)} : Set R)
  have hle := hall R not_noetherian_R S I
  rw [map_span_X0_eq_top, Ideal.height_top] at hle
  have h1 : (⊤ : ℕ∞) ≤ 1 := le_trans hle height_span_X0_le_one
  exact absurd h1 (by decide)

end OMA.Proof_mo_309858

theorem OMA.solution : type_of% @OMA.S_mo_309858.main :=
  OMA.Proof_mo_309858.main_proof
