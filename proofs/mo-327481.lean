import OMAStatements.S_mo_327481

namespace OMA.S_mo_327481

private abbrev Bits := ZMod 2 × ZMod 2

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem unit_image {A : Type*} [CommRing A] (s : A →+* Bits) (u : Aˣ) :
    s u = 1 := by
  have h (f : A →+* ZMod 2) : f u = 1 := by
    exact (bit_cases (f u)).resolve_left (u.isUnit.map f).ne_zero
  exact Prod.ext (h ((RingHom.fst _ _).comp s)) (h ((RingHom.snd _ _).comp s))

/-- Add a two-torsion element when the two residue coordinates differ. -/
private theorem strict_of_torsion {A : Type*} [CommRing A] (n : ℕ) [Algebra (ZMod n) A]
    (s : A →+* Bits) (hs : Function.Surjective s) (j : ℕ)
    (t : A) (ht : t = 2 ^ j) (ht0 : t ≠ 0) (htt : t + t = 0)
    (hker : ∀ x : A, s x = 0 → x * t = 0) :
    (Units.mulLeftLinearEquiv (ZMod n) A).range <
      Subgroup.centralizer ((Units.mulLeftLinearEquiv (ZMod n) A).range : Set _) := by
  classical
  let d : A →+ ZMod 2 :=
    ((RingHom.fst _ _).comp s).toAddMonoidHom - ((RingHom.snd _ _).comp s).toAddMonoidHom
  have hd (x : A) : d x = (s x).1 - (s x).2 := rfl
  have hd1 : d 1 = 0 := by simp [hd]
  have hdt : d t = 0 := by simp [ht, hd, map_ofNat]
  let b : ZMod 2 →+ A :=
    { toFun := fun z => if z = 0 then 0 else t
      map_zero' := if_pos rfl
      map_add' := by
        intro x y
        rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 from rfl, htt] }
  have hb (z : ZMod 2) : b z = if z = 0 then 0 else t := rfl
  have hdb (z : ZMod 2) : d (b z) = 0 := by
    rw [hb]; split <;> simp [hdt]
  have hbb (z : ZMod 2) : b z + b z = 0 := by
    rw [hb]; split <;> simp [htt]
  let f : A →ₗ[ZMod n] A := (AddMonoidHom.id A + b.comp d).toZModLinearMap n
  have hf (x : A) : f x = x + b (d x) := rfl
  let g := LinearEquiv.ofInvolutive f (by
    intro x
    simp only [hf, map_add, hdb, add_zero, add_assoc, hbb])
  have hg (x : A) : g x = x + b (d x) := hf x
  have hgcen : g ∈ Subgroup.centralizer ((Units.mulLeftLinearEquiv (ZMod n) A).range : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨u, rfl⟩
    have hu := unit_image s u
    have hmul : (u : A) * t = t := by
      have := hker ((u : A) - 1) (by simp [hu])
      rwa [sub_mul, one_mul, sub_eq_zero] at this
    ext x
    change (u : A) * g x = g ((u : A) * x)
    rw [hg, hg, mul_add]
    have hdu : d ((u : A) * x) = d x := by simp [hd, hu]
    rw [hdu, hb]
    split <;> simp [hmul]
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨u, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨v, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · intro h
    obtain ⟨u, hu⟩ := h hgcen
    have he (x : A) : (u : A) * x = g x :=
      DFunLike.congr_fun hu x
    have hu1 : (u : A) = 1 := by simpa [hg, hd1] using he 1
    obtain ⟨x, hx⟩ := hs (1, 0)
    have hdx : d x = 1 := by simp [hd, hx]
    have he' := he x
    rw [hu1, one_mul, hg, hdx, hb, if_neg one_ne_zero] at he'
    exact ht0 (by simpa using he'.symm)

/-- In level `j+1`, the class of `2^j` is nonzero and annihilates the kernel
of reduction modulo 2. -/
private theorem strict_at_level {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (e : Residue R 2 ≃+* Bits) (j : ℕ) :
    cartan R (2 ^ (j + 1)) < Subgroup.centralizer (cartan R (2 ^ (j + 1)) : Set _) := by
  let n := 2 ^ (j + 1)
  let I : Ideal R := Ideal.span {(n : R)}
  let J : Ideal R := Ideal.span {(2 : R)}
  have hn : (n : R) = (2 : R) ^ j * 2 := by simp [n, pow_succ]
  have hIJ : I ≤ J := by
    apply Ideal.span_singleton_le_span_singleton.mpr
    exact ⟨2 ^ j, hn.trans (mul_comm _ _)⟩
  let red : Residue R n →+* Residue R 2 := Ideal.Quotient.factor hIJ
  let s := e.toRingHom.comp red
  have hs : Function.Surjective s := e.surjective.comp (Ideal.Quotient.factor_surjective hIJ)
  let t : Residue R n := 2 ^ j
  have ht : Ideal.Quotient.mk I ((2 : R) ^ j) = t := by simp [t, map_ofNat]
  have ht0 : t ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (Ideal.Quotient.eq_zero_iff_dvd (n : R) ((2 : R) ^ j)).mp (ht.trans hz)
    have h1 : (1 : R) = 2 * a := by
      apply mul_left_cancel₀ (pow_ne_zero j (two_ne_zero : (2 : R) ≠ 0))
      simpa only [mul_one, hn, mul_assoc] using ha
    have hq := congrArg (e.toRingHom.comp (Ideal.Quotient.mk J)) h1
    have hbad : (1 : ZMod 2) = 0 := by
      have htwo : Ideal.Quotient.mk J (2 : R) = 0 := Ideal.Quotient.mk_singleton_self _
      simpa [htwo] using congrArg Prod.fst hq
    exact one_ne_zero hbad
  have h2t : t * 2 = 0 := by
    rw [← ht, ← map_ofNat (Ideal.Quotient.mk I) 2, ← map_mul, ← hn]
    exact Ideal.Quotient.mk_singleton_self _
  refine strict_of_torsion n s hs j t rfl ht0 (by simpa [mul_two] using h2t) ?_
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  have ha0 : Ideal.Quotient.mk J a = 0 := by
    apply e.injective
    change e (Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I a)) = 0 at hx
    rw [Ideal.Quotient.factor_mk] at hx
    simpa only [map_zero] using hx
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd (2 : R) a).mp ha0
  rw [map_mul, map_ofNat]
  calc
    2 * Ideal.Quotient.mk I b * t = t * 2 * Ideal.Quotient.mk I b := by ring
    _ = 0 := by rw [h2t, zero_mul]

end OMA.S_mo_327481

theorem OMA.solution : type_of% @OMA.S_mo_327481.main := by
  intro K _ _ _ _ ⟨e⟩ k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact OMA.S_mo_327481.strict_at_level e j
