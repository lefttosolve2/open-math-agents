import OMAStatements.S_mo_360080

open IsLocalization

private theorem reflexive_inverse_unique {T : Type*} [CommRing T] {a x y : T}
    (hx : a * a * x = a) (hx' : a * x * x = x)
    (hy : a * a * y = a) (hy' : a * y * y = y) : x = y := by
  have he : a * x = a * y := by
    calc
      a * x = (a * a * y) * x := by rw [hy]
      _ = (a * a * x) * y := by ring
      _ = a * y := by rw [hx]
  calc
    x = a * x * x := hx'.symm
    _ = a * y * x := by rw [he]
    _ = a * x * y := by ring
    _ = a * y * y := by rw [he]
    _ = y := hy'

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a
  let S := Localization.Away a
  let I : Ideal R := Ideal.span {a}
  let Q := R ⧸ I
  let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk I)
  let j : S × Q := (Away.invSelf a, 0)
  let e : S × Q := (1, 0)
  have hzero : Ideal.Quotient.mk I a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
  have he : f a * j = e := by
    apply Prod.ext
    · exact Away.mul_invSelf a
    · change Ideal.Quotient.mk I a * 0 = 0
      simp
  have ha : f a * f a * j = f a := by
    rw [mul_assoc, he]
    apply Prod.ext
    · change algebraMap R S a * 1 = algebraMap R S a
      simp
    · change Ideal.Quotient.mk I a * 0 = Ideal.Quotient.mk I a
      simp [hzero]
  have hj : f a * j * j = j := by
    rw [he]
    apply Prod.ext <;> simp [e, j]
  refine ⟨?_, ?_⟩
  · intro T _ u v huv
    have hf (r : R) : u (f r) = v (f r) := DFunLike.congr_fun huv r
    have hj' : u j = v j := reflexive_inverse_unique
      (by simpa only [map_mul, hf a] using congrArg u ha)
      (by simpa only [map_mul, hf a] using congrArg u hj)
      (by simpa only [map_mul] using congrArg v ha)
      (by simpa only [map_mul] using congrArg v hj)
    have he' : u e = v e := by rw [← he, map_mul, map_mul, hf, hj']
    ext z
    obtain ⟨r, ⟨_, n, rfl⟩, hr⟩ := exists_mk'_eq (Submonoid.powers a) z.1
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective z.2
    have hrep : z = f r * j ^ n * e + f s * (1 - e) := by
      apply Prod.ext
      · change z.1 = algebraMap R S r * (Away.invSelf a : S) ^ n * 1 +
          algebraMap R S s * (1 - 1)
        rw [mul_one, sub_self, mul_zero, add_zero, ← hr]
        symm
        apply (eq_mk'_iff_mul_eq).mpr
        change algebraMap R S r * (Away.invSelf a : S) ^ n *
          algebraMap R S (a ^ n) = algebraMap R S r
        rw [map_pow, mul_assoc, ← mul_pow, mul_comm (Away.invSelf a : S), Away.mul_invSelf,
          one_pow, mul_one]
      · change z.2 = Ideal.Quotient.mk I r * (0 : Q) ^ n * 0 +
          Ideal.Quotient.mk I s * (1 - 0)
        simpa using hs.symm
    rw [hrep]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hf, hj', he']
  · intro _ _ _ hs
    exact IsLocalRing.not_isLocalRing_of_prod_of_nontrivial S Q (IsLocalRing.of_surjective' f hs)
