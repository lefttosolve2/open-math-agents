import OMAStatements.S_mo_92986

open OMA.S_mo_92986

private def reduction (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (by rw [pow_two]; exact dvd_mul_right p p) _

private theorem inclusion_nat (p n : ℕ) :
    inclusion p (n : ZMod p) = ((p * n : ℕ) : ZMod (p ^ 2)) := by
  rw [← Int.cast_natCast, inclusion, ZMod.lift_coe]
  simp [nsmul_eq_mul, Nat.cast_mul]

private theorem reduction_zero_iff (p : ℕ) [NeZero (p ^ 2)] (hp : 0 < p)
    (x : ZMod (p ^ 2)) : reduction p x = 0 ↔ p • x = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff, pow_two]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Nat.mul_assoc p p k).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hp (by simpa [Nat.mul_assoc] using hk)⟩

private def unitScale {R : Type*} [Ring R] (i : Rˣ) : R ≃+ R where
  toFun x := (i : R) * x
  invFun x := (↑(i⁻¹) : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' := mul_add _

private theorem cokernel_of_surjective {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (q : B →+ C) (hq : Function.Surjective q)
    (hzero : q.comp f = 0) (hker : ∀ x, q x = 0 → ∃ a, f a = x) :
    IsCokernel f q := by
  classical
  refine ⟨hzero, ?_⟩
  intro D _ g hg
  have same_fiber (x y : B) (h : q x = q y) : g x = g y := by
    obtain ⟨a, ha⟩ := hker (x - y) (by simp [h])
    have hz : g (f a) = 0 := DFunLike.congr_fun hg a
    rw [ha, map_sub] at hz
    exact sub_eq_zero.mp hz
  let s (c : C) : B := Classical.choose (hq c)
  have hs (c : C) : q (s c) = c := Classical.choose_spec (hq c)
  let u : C →+ D :=
    { toFun := fun c => g (s c)
      map_zero' := (same_fiber (s 0) 0 (by simp [hs])).trans (map_zero g)
      map_add' := fun x y => by
        rw [← map_add]
        exact same_fiber _ _ (by simp [hs]) }
  have hu (x : B) : u (q x) = g x := same_fiber _ _ (hs (q x))
  refine ⟨u, AddMonoidHom.ext hu, ?_⟩
  intro v hv
  apply AddMonoidHom.ext
  intro c
  obtain ⟨x, rfl⟩ := hq c
  exact (DFunLike.congr_fun hv x).trans (hu x).symm

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have inclusion_zero (a : ZMod p) (h : inclusion p a = 0) : a = 0 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [inclusion_nat, Nat.cast_mul, ← nsmul_eq_mul] at h
    simpa using (reduction_zero_iff p hp.out.pos (n : ZMod (p ^ 2))).mpr h
  have hinj : Function.Injective (inclusion p) := by
    intro a b h
    apply sub_eq_zero.mp (inclusion_zero (a - b) (by simp [h]))
  have projection_apply (i : (ZMod p)ˣ) (x : ZMod (p ^ 2)) :
      projection p i x = (i : ZMod p) * reduction p x := rfl
  refine ⟨hinj, ?_, ?_⟩
  · intro i
    apply cokernel_of_surjective
    · intro y
      obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (↑(i⁻¹) * y : ZMod p)
      refine ⟨(n : ZMod (p ^ 2)), ?_⟩
      rw [projection_apply, map_natCast, hn]
      exact (unitScale i).right_inv y
    · apply AddMonoidHom.ext
      intro a
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [AddMonoidHom.comp_apply, inclusion_nat, projection_apply, map_natCast,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero]
      rfl
    · intro x hx
      have hr : reduction p x = 0 := by
        apply (unitScale i).injective
        change (i : ZMod p) * reduction p x = (i : ZMod p) * 0
        rw [mul_zero, ← projection_apply, hx]
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hr
      obtain ⟨k, rfl⟩ := hr
      exact ⟨(k : ZMod p), inclusion_nat p k⟩
  · intro i j
    constructor
    · refine ⟨unitScale (j * i⁻¹), AddMonoidHom.ext ?_⟩
      intro x
      change (↑(j * i⁻¹) : ZMod p) * projection p i x = projection p j x
      rw [projection_apply i, projection_apply j, Units.val_mul]
      rw [← mul_assoc, Units.inv_mul_cancel_right]
    · constructor
      · rintro ⟨e, he, hproj⟩
        have hfix : e (p • (1 : ZMod (p ^ 2))) = p • (1 : ZMod (p ^ 2)) := by
          have h := DFunLike.congr_fun he (1 : ZMod p)
          change e (inclusion p 1) = inclusion p 1 at h
          have hinc : inclusion p 1 = p • (1 : ZMod (p ^ 2)) := by
            simpa only [Nat.cast_one, Nat.mul_one, nsmul_eq_mul, mul_one] using
              inclusion_nat p 1
          rwa [hinc] at h
        have hann : p • (e 1 - 1) = (0 : ZMod (p ^ 2)) := by
          rw [nsmul_sub, ← map_nsmul e, hfix, sub_self]
        have hred : reduction p (e 1) = 1 := by
          have h := (reduction_zero_iff p hp.out.pos _).mpr hann
          rw [map_sub, sub_eq_zero] at h
          exact h.trans (map_one (reduction p))
        have h := DFunLike.congr_fun hproj (1 : ZMod (p ^ 2))
        change projection p j (e 1) = projection p i 1 at h
        apply Units.ext
        simpa [projection_apply, hred] using h.symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, rfl, by ext x; rfl⟩
