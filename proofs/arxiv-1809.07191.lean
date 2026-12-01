import OMAStatements.S_arxiv_1809_07191

open OMA.S_arxiv_1809_07191

private def multipliers (G : AddSubgroup ℚ) : Subring ℚ where
  carrier := {r | ∀ x ∈ G, r * x ∈ G}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact G.add_mem (ha x hx) (hb x hx)
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact G.neg_mem (ha x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)

private lemma inverseOfFactor (G : AddSubgroup ℚ) {d p : ℕ}
    (hd : (d : ℚ)⁻¹ ∈ multipliers G) (hp : p ∣ d) (hd0 : d ≠ 0) :
    (p : ℚ)⁻¹ ∈ multipliers G := by
  obtain ⟨k, hk⟩ := hp
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have heq : (p : ℚ)⁻¹ = (k : ℚ) * (d : ℚ)⁻¹ := by
    have hpq : (p : ℚ) ≠ 0 := by
      intro h
      apply hdq
      simp [hk, h]
    have hc : (d : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
    apply mul_right_cancel₀ hdq
    calc
      _ = (k : ℚ) := by rw [hc, ← mul_assoc, inv_mul_cancel₀ hpq, one_mul]
      _ = _ := by rw [mul_assoc, inv_mul_cancel₀ hdq, mul_one]
  rw [heq]
  exact (multipliers G).mul_mem (natCast_mem (multipliers G) k) hd

private lemma inverseInClosure (G : AddSubgroup ℚ) (d : ℕ)
    (hd : (d : ℚ)⁻¹ ∈ multipliers G) (hd0 : d ≠ 0) :
    (d : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    apply Subring.subset_closure
    refine ⟨p, hp, rfl, fun x hx n => ?_⟩
    simpa only [div_eq_mul_inv, inv_pow, mul_comm x] using
      ((multipliers G).pow_mem hd n) x hx
  | mul a b ha hb =>
    rw [Nat.cast_mul, mul_inv_rev]
    exact (Subring.closure (invertedPrimes G)).mul_mem
      (hb (inverseOfFactor G hd (dvd_mul_left b a) hd0) (right_ne_zero_of_mul hd0))
      (ha (inverseOfFactor G hd (dvd_mul_right a b) hd0) (left_ne_zero_of_mul hd0))

private lemma closureEq (G : AddSubgroup ℚ) :
    Subring.closure (invertedPrimes G) = multipliers G := by
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro r ⟨p, _, rfl, hp⟩ x hx
    simpa only [pow_one, div_eq_mul_inv, mul_comm x] using hp x hx 1
  · intro r hr
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have hd : (r.den : ℚ)⁻¹ ∈ multipliers G := by
      have hcop : IsCoprime r.num (r.den : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
        exact r.reduced
      obtain ⟨a, b, hab⟩ := hcop
      have habq : (a : ℚ) * r.num + (b : ℚ) * r.den = 1 := by exact_mod_cast hab
      have heq : (r.den : ℚ)⁻¹ = (a : ℚ) * r + b := calc
        _ = (a : ℚ) * ((r.num : ℚ) / r.den) + b := by
          apply mul_right_cancel₀ hden
          rw [inv_mul_cancel₀ hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden, habq]
        _ = _ := by rw [r.num_div_den]
      rw [heq]
      exact (multipliers G).add_mem
        ((multipliers G).mul_mem (intCast_mem (multipliers G) a) hr)
        (intCast_mem (multipliers G) b)
    have hinv := inverseInClosure G r.den hd r.den_ne_zero
    have hfrac := (Subring.closure (invertedPrimes G)).mul_mem
      (intCast_mem (Subring.closure (invertedPrimes G)) r.num) hinv
    rwa [← div_eq_mul_inv, r.num_div_den] at hfrac

private def multiply (G : AddSubgroup ℚ) : multipliers G →+* AddMonoid.End G where
  toFun r :=
    { toFun := fun x => ⟨r.val * x.val, r.property x.val x.property⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun x y => Subtype.ext (mul_add r.val x.val y.val) }
  map_one' := AddMonoidHom.ext fun x => Subtype.ext (one_mul x.val)
  map_zero' := AddMonoidHom.ext fun x => Subtype.ext (zero_mul x.val)
  map_add' := fun r s => AddMonoidHom.ext fun x =>
    Subtype.ext (add_mul r.val s.val x.val)
  map_mul' := fun r s => AddMonoidHom.ext fun x =>
    Subtype.ext (mul_assoc r.val s.val x.val)

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  rw [closureEq]
  let e : G := ⟨1, h1⟩
  have hmul := fun (r : multipliers G) (x : G) =>
    show (multiply G r x : ℚ) = r.val * x.val from rfl
  refine ⟨RingEquiv.ofBijective (multiply G) ⟨?_, ?_⟩⟩
  · intro r s h
    apply Subtype.ext
    have hh := congrArg (fun f : AddMonoid.End G => (f e : ℚ)) h
    simpa only [hmul, show e.val = 1 from rfl, mul_one] using hh
  · intro f
    have hf (x : G) : (f x : ℚ) = (f e : ℚ) * x.val := by
      have hd : (x.val.den : ℚ) ≠ 0 := by exact_mod_cast x.val.den_ne_zero
      have hx : (x.val.num : ℚ) = (x.val.den : ℚ) * x.val := by
        have h := (div_eq_iff hd).mp x.val.num_div_den
        simpa only [mul_comm (x.val : ℚ)] using h
      have hrel : (x.val.den : ℤ) • x = x.val.num • e := by
        apply Subtype.ext
        change (x.val.den : ℤ) • x.val = x.val.num • (1 : ℚ)
        simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one] using hx.symm
      have h := congrArg (fun y : G => (f y : ℚ)) hrel
      simp only [map_zsmul, AddSubgroupClass.coe_zsmul, zsmul_eq_mul,
        Int.cast_natCast] at h
      apply mul_left_cancel₀ hd
      rw [h, hx]
      ring
    have hfmem : (f e : ℚ) ∈ multipliers G := by
      intro x hx
      rw [← hf (⟨x, hx⟩ : G)]
      exact (f ⟨x, hx⟩).property
    refine ⟨⟨f e, hfmem⟩, ?_⟩
    apply AddMonoidHom.ext
    intro x
    exact Subtype.ext (hf x).symm
