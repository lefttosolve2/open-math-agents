import OMAStatements.S_mo_167844

namespace OMA.X_mo_167844

open CategoryTheory

/-- The additively invertible elements of a semiring in which `1` is invertible. -/
def addInv (S : Type) [CommSemiring S] (h1 : ∃ y : S, 1 + y = 0) : Subsemiring S where
  carrier := {x | ∃ y, x + y = 0}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := h1
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by rw [show a + b + (y + z) = (a + y) + (b + z) by ring, hy, hz, add_zero]⟩
  mul_mem' := by
    rintro a b ⟨y, hy⟩ -
    exact ⟨y * b, by rw [← add_mul, hy, zero_mul]⟩

noncomputable def addInvNeg (S : Type) [CommSemiring S] (h1 : ∃ y : S, 1 + y = 0) :
    Neg (addInv S h1) :=
  ⟨fun x => ⟨Classical.choose x.2, by
      refine ⟨x.1, ?_⟩
      rw [add_comm]; exact Classical.choose_spec x.2⟩⟩

noncomputable def addInvRing (S : Type) [CommSemiring S] (h1 : ∃ y : S, 1 + y = 0) :
    CommRing (addInv S h1) :=
  letI := addInvNeg S h1
  { (inferInstance : CommSemiring (addInv S h1)) with
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      apply Subtype.ext
      change Classical.choose x.2 + x.1 = 0
      rw [add_comm]; exact Classical.choose_spec x.2 }

theorem part4 (A B : CommRingCat.{0}) (f : A ⟶ B) (hf : Epi f) :
    Epi ((forget₂ CommRingCat CommSemiRingCat).map f) := by
  constructor
  intro S g h w
  let G : B →+* S := g.hom
  let H : B →+* S := h.hom
  have hw : ∀ a : A, G (f.hom a) = H (f.hom a) := fun a => by
    have := congrArg (fun k => k.hom a) w
    simp only [CommSemiRingCat.hom_comp, RingHom.comp_apply] at this
    exact this
  have h1 : ∃ y : S, 1 + y = 0 := ⟨G (-1 : B), by
    have := G.map_add (1 : B) (-1)
    rw [add_neg_cancel, map_zero, map_one] at this
    exact this.symm⟩
  let _ : CommRing (addInv S h1) := addInvRing S h1
  have memg : ∀ b : B, G b ∈ addInv S h1 := fun b =>
    ⟨G (-b), by rw [← map_add, add_neg_cancel, map_zero]⟩
  have memh : ∀ b : B, H b ∈ addInv S h1 := fun b =>
    ⟨H (-b), by rw [← map_add, add_neg_cancel, map_zero]⟩
  let g' : B →+* addInv S h1 := G.codRestrict (addInv S h1) memg
  let h' : B →+* addInv S h1 := H.codRestrict (addInv S h1) memh
  have key : f ≫ CommRingCat.ofHom g' = f ≫ CommRingCat.ofHom h' := by
    apply CommRingCat.hom_ext
    ext a
    change G (f.hom a) = H (f.hom a)
    exact hw a
  have := hf.left_cancellation _ _ key
  apply CommSemiRingCat.hom_ext
  ext b
  have := congrArg (fun k => ((k.hom b : addInv S h1) : S)) this
  exact this

abbrev R2 := ℚ × ZMod 2

theorem neg_eq {S : Type} [CommSemiring S] (G H : R2 →+* S) (x : R2) (hx : G x = H x) :
    G (-x) = H (-x) := by
  have h1 : H x + H (-x) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
  have h2 : G (-x) + G x = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  calc G (-x) = G (-x) + (H x + H (-x)) := by rw [h1, add_zero]
    _ = (G (-x) + G x) + H (-x) := by rw [hx, add_assoc]
    _ = H (-x) := by rw [h2, zero_add]

theorem int_eq {S : Type} [CommSemiring S] (G H : R2 →+* S) (hn : ∀ n : ℕ, G n = H n)
    (m : ℤ) : G m = H m := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hn n
  · have := neg_eq G H (n : R2) (hn n)
    simpa using this

theorem idem_eq {S : Type} [CommSemiring S] (G H : R2 →+* S) (x a e : R2)
    (hx : G x = H x) (hxa : x * a = e) (hxe : x * e = x) : G e = H e := by
  have k1 : H e = G e * H e := by
    calc H e = H x * H a := by rw [← map_mul, hxa]
      _ = G (x * e) * H a := by rw [hxe, hx]
      _ = G e * (H x * H a) := by rw [map_mul, ← hx]; ring
      _ = G e * H e := by rw [← map_mul, hxa]
  have k2 : G e = H e * G e := by
    calc G e = G x * G a := by rw [← map_mul, hxa]
      _ = H (x * e) * G a := by rw [hxe, hx]
      _ = H e * (G x * G a) := by rw [map_mul, ← hx]; ring
      _ = H e * G e := by rw [← map_mul, hxa]
  rw [k2, mul_comm, ← k1]

theorem compl_eq {S : Type} [CommSemiring S] (G H : R2 →+* S) (e f : R2)
    (he : G e = H e) (hef : e + f = 1) (hmul : e * f = 0) : G f = H f := by
  have k1 : H f = H f * G f := by
    calc H f = H f * (G e + G f) := by rw [← map_add, hef, map_one, mul_one]
      _ = H f * H e + H f * G f := by rw [mul_add, he]
      _ = H f * G f := by rw [← map_mul, mul_comm f e, hmul, map_zero, zero_add]
  have k2 : G f = G f * H f := by
    calc G f = G f * (H e + H f) := by rw [← map_add, hef, map_one, mul_one]
      _ = G f * G e + G f * H f := by rw [mul_add, he]
      _ = G f * H f := by rw [← map_mul, mul_comm f e, hmul, map_zero, zero_add]
  rw [k2, mul_comm, ← k1]

theorem frac_eq {S : Type} [CommSemiring S] (G H : R2 →+* S) (c e n : R2)
    (he : G e = H e) (hn : G n = H n) (hce : c * e = c) (hnc : n * c = e) : G c = H c := by
  calc G c = G c * G e := by rw [← map_mul, hce]
    _ = G c * (H n * H c) := by rw [he, ← map_mul, hnc]
    _ = (G n * G c) * H c := by rw [← hn]; ring
    _ = H e * H c := by rw [← map_mul, hnc, he]
    _ = H c := by rw [← map_mul, mul_comm, hce]

theorem part1 : Epi (CommSemiRingCat.ofHom (Nat.castRingHom (ℚ × ZMod 2))) := by
  constructor
  intro S g h w
  let G : R2 →+* S := g.hom
  let H : R2 →+* S := h.hom
  have hn : ∀ n : ℕ, G n = H n := fun n => by
    have := congrArg (fun k => k.hom n) w
    simp only [CommSemiRingCat.hom_comp, RingHom.comp_apply, CommSemiRingCat.hom_ofHom,
      Nat.coe_castRingHom] at this
    exact this
  have hz := int_eq G H hn
  have he : G (1, 0) = H (1, 0) := by
    apply idem_eq G H ((2 : ℕ) : R2) ((1 : ℚ) / 2, 1) (1, 0) (hn 2)
    · ext
      · simp
      · simp; decide
    · ext
      · simp
      · simp; decide
  have hf : G (0, 1) = H (0, 1) := by
    apply compl_eq G H (1, 0) (0, 1) he
    · ext <;> simp
    · ext <;> simp
  have hc : ∀ d : ℕ, 0 < d → G ((1 : ℚ) / d, 0) = H ((1 : ℚ) / d, 0) := by
    intro d hd
    apply frac_eq G H _ (1, 0) (d : R2) he (hn d)
    · ext <;> simp
    · ext
      · simp; field_simp
      · simp
  apply CommSemiRingCat.hom_ext
  ext ⟨q, b⟩
  have hdec : ((q, b) : R2) = ((q.num : ℤ) : R2) * ((1 : ℚ) / q.den, 0) + ((b.val : ℕ) : R2) * (0, 1) := by
    ext
    · simp
      rw [← div_eq_mul_inv]
      exact (Rat.num_div_den q).symm
    · simp
  change G (q, b) = H (q, b)
  rw [hdec, map_add, map_mul, map_mul, map_add, map_mul, map_mul, hz, hn, hf, hc _ q.den_pos]

end OMA.X_mo_167844

open OMA.X_mo_167844 in
theorem OMA.solution : type_of% @OMA.S_mo_167844.main := by
  refine ⟨part1, ?_, ?_, part4⟩
  · intro hs
    obtain ⟨n, hn⟩ := hs ((1 : ℚ) / 2, 0)
    have := congrArg Prod.fst hn
    simp at this
    have h2 : (n : ℚ) * 2 = 1 := by rw [this]; norm_num
    norm_cast at h2
    omega
  · exact ⟨(1, 0), (0, 1), by simp, by simp, by simp⟩
