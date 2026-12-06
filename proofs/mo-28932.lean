import OMAStatements.S_mo_28932
open OMA.S_mo_28932

lemma OMA.mo28932_scalar_zero {A B : Type*} [BooleanRing A] [BooleanRing B] [Algebra A B]
    (p : PrimeSpectrum A) (a : A) (ha : a ∈ p.asIdeal) :
    residue (B := B) p (algebraMap A B a) = 0 := by
  change Ideal.Quotient.mk _ (algebraMap A B a) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)

lemma OMA.mo28932_scalar_one {A B : Type*} [BooleanRing A] [BooleanRing B] [Algebra A B]
    (p : PrimeSpectrum A) (a : A) (ha : a ∉ p.asIdeal) :
    residue (B := B) p (algebraMap A B a) = 1 := by
  have hz : a * (1 - a) = 0 := by rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
  have hm : 1 - a ∈ p.asIdeal := by
    have hh : a * (1 - a) ∈ p.asIdeal := hz ▸ p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem hh).resolve_left ha
  have he := OMA.mo28932_scalar_zero (B := B) p (1 - a) hm
  rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at he
  exact he.symm

lemma OMA.mo28932_unique {A B : Type*} [BooleanRing A] [BooleanRing B] [Algebra A B]
    {b c : B} (h : ∀ p : PrimeSpectrum A, residue p b = residue p c) : b = c := by
  by_contra hne
  let x := b - c
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hz : x * (1 - x) = 0 := by rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
  let I : Ideal B := Ideal.span {1 - x}
  have hI : I ≠ ⊤ := by
    intro ht
    have hmem : (1 : B) ∈ I := ht ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    apply hx
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * ((1 - x) * k) := congrArg (fun y => x * y) hk
      _ = 0 := by rw [← mul_assoc, hz, zero_mul]
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
  let q : PrimeSpectrum B := ⟨J, hJ.isPrime⟩
  let p := PrimeSpectrum.comap (algebraMap A B) q
  have hmap : p.asIdeal.map (algebraMap A B) ≤ J :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have hzero : residue p x = 0 := by
    change residue p (b - c) = 0
    rw [map_sub, h p, sub_self]
  have hmem : x ∈ J := hmap (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hc : 1 - x ∈ J := hIJ (Ideal.subset_span (Set.mem_singleton _))
  have hone : (1 : B) ∈ J := by simpa using J.add_mem hc hmem
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hone isUnit_one)

theorem OMA.solution : type_of% @OMA.S_mo_28932.main := by
  classical
  intro A B _ _ _ _ s
  constructor
  · rintro ⟨b, hb, _⟩ p
    exact ⟨1, (fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h isUnit_one)), b,
      fun q _ => hb q⟩
  · intro hs
    let P (a : A) := ∃ b : B, ∀ q : PrimeSpectrum A, a ∉ q.asIdeal → residue q b = s q
    let S : Set A := {a | P a}
    have htop : Ideal.span S = ⊤ := by
      by_contra h
      obtain ⟨J, hJ, hSJ⟩ := Ideal.exists_le_maximal (Ideal.span S) h
      let p : PrimeSpectrum A := ⟨J, hJ.isPrime⟩
      obtain ⟨a, ha, b, hb⟩ := hs p
      exact ha (hSJ (Ideal.subset_span (show a ∈ S from ⟨b, hb⟩)))
    have hzero : P 0 := ⟨0, fun q hq => (hq q.asIdeal.zero_mem).elim⟩
    have hadd {a c : A} (ha : P a) (hc : P c) : P (a + c) := by
      obtain ⟨b, hb⟩ := ha
      obtain ⟨d, hd⟩ := hc
      refine ⟨algebraMap A B a * b + (1 - algebraMap A B a) * d, ?_⟩
      intro q hq
      by_cases hqa : a ∈ q.asIdeal
      · have hqc : c ∉ q.asIdeal := fun hc => hq (q.asIdeal.add_mem hqa hc)
        simpa [map_add, map_mul, map_sub, OMA.mo28932_scalar_zero q a hqa] using hd q hqc
      · simpa [map_add, map_mul, map_sub, OMA.mo28932_scalar_one q a hqa] using hb q hqa
    have hmul {a : A} (r : A) (ha : P a) : P (r * a) := by
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, fun q hq => hb q (fun haq => hq (q.asIdeal.mul_mem_left r haq))⟩
    have hmem : (1 : A) ∈ Ideal.span S := by rw [htop]; exact Submodule.mem_top
    have hp : P 1 := by
      refine Submodule.span_induction (p := fun a _ => P a) ?_ hzero ?_ ?_ hmem
      · exact fun a ha => ha
      · exact fun a c _ _ ha hc => hadd ha hc
      · exact fun r a _ ha => hmul r ha
    obtain ⟨b, hb⟩ := hp
    have hb' (q : PrimeSpectrum A) : residue q b = s q :=
      hb q (fun h => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal h isUnit_one))
    exact ⟨b, hb', fun c hc => OMA.mo28932_unique (fun q => (hc q).trans (hb' q).symm)⟩
