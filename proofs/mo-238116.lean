import OMAStatements.S_mo_238116
import Mathlib

open OMA.S_mo_238116 in
/-- Turn the `∗`-ring data into a genuine `Ring` and verify Kaplansky's formulas (`z` commutes
with `e`, `e*`), the module-isomorphism/equivalence correspondences, Murray–von Neumann
transitivity and the explicit `2 × 2` computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_238116.main := by
  refine ⟨fun R S => ?_, fun R S => ?_, fun R S => ?_, ?_⟩
  · have cancel : ∀ m : R, m = S.add m m → m = S.zero := by
      intro m h
      calc m = S.add S.zero m := (S.zero_add m).symm
        _ = S.add (S.add m (S.neg m)) m := by rw [S.add_neg]
        _ = S.add (S.add (S.neg m) m) m := by rw [S.add_comm m (S.neg m)]
        _ = S.add (S.neg m) (S.add m m) := S.add_assoc _ _ _
        _ = S.add (S.neg m) m := by rw [← h]
        _ = S.add m (S.neg m) := S.add_comm _ _
        _ = S.zero := S.add_neg m
    have hzm : ∀ a, S.mul S.zero a = S.zero := fun a => cancel _ (by
      have := S.right_distrib S.zero S.zero a; rw [S.zero_add] at this; exact this)
    have hmz : ∀ a, S.mul a S.zero = S.zero := fun a => cancel _ (by
      have := S.left_distrib a S.zero S.zero; rw [S.zero_add] at this; exact this)
    let iz : Zero R := ⟨S.zero⟩
    let io : One R := ⟨S.one⟩
    let ia : Add R := ⟨S.add⟩
    let ine : Neg R := ⟨S.neg⟩
    let im : Mul R := ⟨S.mul⟩
    let iR : Ring R :=
      { zero := S.zero, one := S.one, add := S.add, neg := S.neg, mul := S.mul,
        add_assoc := S.add_assoc, zero_add := S.zero_add,
        add_zero := fun a => by
          show S.add a S.zero = a
          rw [S.add_comm]; exact S.zero_add a
        add_comm := S.add_comm,
        neg_add_cancel := fun a => by
          show S.add (S.neg a) a = S.zero
          rw [S.add_comm]; exact S.add_neg a
        mul_assoc := S.mul_assoc, one_mul := S.one_mul, mul_one := S.mul_one,
        left_distrib := S.left_distrib, right_distrib := S.right_distrib,
        zero_mul := hzm, mul_zero := hmz,
        nsmul := nsmulRec, zsmul := zsmulRec,
        sub := fun a b => S.add a (S.neg b) }
    have sA : ∀ a b : R, S.add a b = a + b := fun _ _ => rfl
    have sM : ∀ a b : R, S.mul a b = a * b := fun _ _ => rfl
    have sN : ∀ a : R, S.neg a = -a := fun _ => rfl
    have s0 : S.zero = (0 : R) := rfl
    have s1 : S.one = (1 : R) := rfl
    have stA : ∀ a b : R, S.star (a + b) = S.star a + S.star b := S.star_add
    have stM : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have stI : ∀ a : R, S.star (S.star a) = a := S.star_invol
    have st0 : S.star (0 : R) = 0 := by
      have h := stA 0 0
      rw [add_zero] at h
      calc S.star 0 = S.star 0 + S.star 0 - S.star 0 := (add_sub_cancel_right _ _).symm
        _ = S.star 0 - S.star 0 := by rw [← h]
        _ = 0 := sub_self _
    have stN : ∀ a : R, S.star (-a) = -S.star a := by
      intro a
      have h := stA a (-a)
      rw [add_neg_cancel, st0] at h
      exact (neg_eq_of_add_eq_zero_right h.symm).symm
    have st1 : S.star (1 : R) = 1 := by
      calc S.star 1 = S.star 1 * 1 := (mul_one _).symm
        _ = S.star 1 * S.star (S.star 1) := by rw [stI]
        _ = S.star (S.star 1 * 1) := by rw [stM]
        _ = 1 := by rw [mul_one, stI]
    intro e zinv he hz1 hz2
    dsimp only
    simp only [IsIdemp, IsProj, OMA.S_mo_238116.AlgEquiv, kaplanskyZ, sA, sM, sN, s1] at he hz1 hz2 ⊢
    obtain ⟨f, hfdef⟩ : ∃ f, f = S.star e := ⟨_, rfl⟩
    rw [← hfdef] at hz1 hz2 ⊢
    have hse : S.star e = f := hfdef.symm
    have hsf : S.star f = e := by rw [hfdef, stI]
    have hff : f * f = f := by rw [hfdef, ← stM, he]
    obtain ⟨z, hzdef⟩ : ∃ z, z = 1 + (e + -f) * (f + -e) := ⟨_, rfl⟩
    rw [← hzdef] at hz1 hz2 ⊢
    have he' : ∀ x, x * e * e = x * e := fun x => by rw [mul_assoc, he]
    have hff' : ∀ x, x * f * f = x * f := fun x => by rw [mul_assoc, hff]
    have hez : e * z = e * f * e := by
      rw [hzdef]
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hff, he', hff']
      abel
    have hze : z * e = e * f * e := by
      rw [hzdef]
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hff, he', hff']
      abel
    have hfz : f * z = f * e * f := by
      rw [hzdef]
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hff, he', hff']
      abel
    have hzf : z * f = f * e * f := by
      rw [hzdef]
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hff, he', hff']
      abel
    have hce : e * z = z * e := by rw [hez, hze]
    have hcf : f * z = z * f := by rw [hfz, hzf]
    have hie : zinv * e = e * zinv := by
      calc zinv * e = zinv * e * (z * zinv) := by rw [hz1, mul_one]
        _ = zinv * (e * z) * zinv := by noncomm_ring
        _ = zinv * (z * e) * zinv := by rw [hce]
        _ = (zinv * z) * e * zinv := by noncomm_ring
        _ = e * zinv := by rw [hz2, one_mul]
    have hif : zinv * f = f * zinv := by
      calc zinv * f = zinv * f * (z * zinv) := by rw [hz1, mul_one]
        _ = zinv * (f * z) * zinv := by noncomm_ring
        _ = zinv * (z * f) * zinv := by rw [hcf]
        _ = (zinv * z) * f * zinv := by noncomm_ring
        _ = f * zinv := by rw [hz2, one_mul]
    have hsz : S.star z = z := by
      rw [hzdef]
      simp only [stA, stM, stN, st1, hse, hsf]
    have hszi : S.star zinv = zinv := by
      calc S.star zinv = S.star zinv * (z * zinv) := by rw [hz1, mul_one]
        _ = (S.star zinv * S.star z) * zinv := by rw [hsz]; noncomm_ring
        _ = S.star (z * zinv) * zinv := by rw [stM]
        _ = zinv := by rw [hz1, st1, one_mul]
    obtain ⟨p, hpdef⟩ : ∃ p, p = e * f * zinv := ⟨_, rfl⟩
    rw [← hpdef]
    have hsp : S.star p = p := by
      rw [hpdef, stM, stM, hszi, hse, hsf]
      rw [← mul_assoc, hie, mul_assoc, hif, ← mul_assoc]
    have hpp : p * p = p := by
      rw [hpdef]
      calc e * f * zinv * (e * f * zinv) = e * f * (zinv * e) * f * zinv := by noncomm_ring
        _ = e * f * e * (zinv * f) * zinv := by rw [hie]; noncomm_ring
        _ = e * f * e * f * (zinv * zinv) := by rw [hif]; noncomm_ring
        _ = e * z * f * (zinv * zinv) := by rw [← hez]
        _ = e * f * (z * zinv) * zinv := by rw [mul_assoc e z f, ← hcf]; noncomm_ring
        _ = e * f * zinv := by rw [hz1]; noncomm_ring
    have hep : e * p = p := by rw [hpdef, ← mul_assoc, ← mul_assoc, he]
    have hpe : p * e = e := by
      rw [hpdef]
      calc e * f * zinv * e = e * f * e * zinv := by rw [mul_assoc (e * f), hie]; noncomm_ring
        _ = e * (z * zinv) := by rw [← hez]; noncomm_ring
        _ = e := by rw [hz1, mul_one]
    have hpp' : ∀ x, x * p * p = x * p := fun x => by rw [mul_assoc, hpp]
    have hep' : ∀ x, x * e * p = x * p := fun x => by rw [mul_assoc, hep]
    have hpe' : ∀ x, x * p * e = x * e := fun x => by rw [mul_assoc, hpe]
    refine ⟨hsz, hce, ⟨hsp, hpp⟩, hep, hpe, ⟨p, e, hpe, hep⟩, ?_, ?_, ?_⟩
    · simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hpp, hep, hpe, he', hpp', hep', hpe']
      abel
    · simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hpp, hep, hpe, he', hpp', hep', hpe']
      abel
    · simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, one_mul, mul_one, ← mul_assoc,
        he, hpp, hep, hpe, he', hpp', hep', hpe']
      abel
  · have cancel : ∀ m : R, m = S.add m m → m = S.zero := by
      intro m h
      calc m = S.add S.zero m := (S.zero_add m).symm
        _ = S.add (S.add m (S.neg m)) m := by rw [S.add_neg]
        _ = S.add (S.add (S.neg m) m) m := by rw [S.add_comm m (S.neg m)]
        _ = S.add (S.neg m) (S.add m m) := S.add_assoc _ _ _
        _ = S.add (S.neg m) m := by rw [← h]
        _ = S.add m (S.neg m) := S.add_comm _ _
        _ = S.zero := S.add_neg m
    have hzm : ∀ a, S.mul S.zero a = S.zero := fun a => cancel _ (by
      have := S.right_distrib S.zero S.zero a; rw [S.zero_add] at this; exact this)
    have hmz : ∀ a, S.mul a S.zero = S.zero := fun a => cancel _ (by
      have := S.left_distrib a S.zero S.zero; rw [S.zero_add] at this; exact this)
    let iz : Zero R := ⟨S.zero⟩
    let io : One R := ⟨S.one⟩
    let ia : Add R := ⟨S.add⟩
    let ine : Neg R := ⟨S.neg⟩
    let im : Mul R := ⟨S.mul⟩
    let iR : Ring R :=
      { zero := S.zero, one := S.one, add := S.add, neg := S.neg, mul := S.mul,
        add_assoc := S.add_assoc, zero_add := S.zero_add,
        add_zero := fun a => by
          show S.add a S.zero = a
          rw [S.add_comm]; exact S.zero_add a
        add_comm := S.add_comm,
        neg_add_cancel := fun a => by
          show S.add (S.neg a) a = S.zero
          rw [S.add_comm]; exact S.add_neg a
        mul_assoc := S.mul_assoc, one_mul := S.one_mul, mul_one := S.mul_one,
        left_distrib := S.left_distrib, right_distrib := S.right_distrib,
        zero_mul := hzm, mul_zero := hmz,
        nsmul := nsmulRec, zsmul := zsmulRec,
        sub := fun a b => S.add a (S.neg b) }
    have sA : ∀ a b : R, S.add a b = a + b := fun _ _ => rfl
    have sM : ∀ a b : R, S.mul a b = a * b := fun _ _ => rfl
    have sN : ∀ a : R, S.neg a = -a := fun _ => rfl
    have s0 : S.zero = (0 : R) := rfl
    have s1 : S.one = (1 : R) := rfl
    have stA : ∀ a b : R, S.star (a + b) = S.star a + S.star b := S.star_add
    have stM : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have stI : ∀ a : R, S.star (S.star a) = a := S.star_invol
    have st0 : S.star (0 : R) = 0 := by
      have h := stA 0 0
      rw [add_zero] at h
      calc S.star 0 = S.star 0 + S.star 0 - S.star 0 := (add_sub_cancel_right _ _).symm
        _ = S.star 0 - S.star 0 := by rw [← h]
        _ = 0 := sub_self _
    have stN : ∀ a : R, S.star (-a) = -S.star a := by
      intro a
      have h := stA a (-a)
      rw [add_neg_cancel, st0] at h
      exact (neg_eq_of_add_eq_zero_right h.symm).symm
    have st1 : S.star (1 : R) = 1 := by
      calc S.star 1 = S.star 1 * 1 := (mul_one _).symm
        _ = S.star 1 * S.star (S.star 1) := by rw [stI]
        _ = S.star (S.star 1 * 1) := by rw [stM]
        _ = 1 := by rw [mul_one, stI]
    refine ⟨?_, ?_, ?_⟩
    · intro e f he hf
      simp only [IsIdemp, sM] at he hf
      constructor
      · rintro ⟨φ, ψ, hφf, hψe, hφm, hψm, hψφ, hφψ⟩
        simp only [sM] at hφf hψe hφm hψm hψφ hφψ
        refine ⟨ψ f, φ e, ?_, ?_⟩
        · show ψ f * φ e = e
          rw [← hψm, hφf, hψφ e he]
        · show φ e * ψ f = f
          rw [← hφm, hψe, hφψ f hf]
      · rintro ⟨x, y, hxy, hyx⟩
        simp only [sM] at hxy hyx
        have hX : e * x * f * (f * y * e) = e := by
          calc e * x * f * (f * y * e) = e * x * (f * f) * y * e := by noncomm_ring
            _ = e * x * f * y * e := by rw [hf]
            _ = e * x * (y * x) * y * e := by rw [← hyx]
            _ = e * (x * y) * (x * y) * e := by noncomm_ring
            _ = e := by rw [hxy, he, he, he]
        have hY : f * y * e * (e * x * f) = f := by
          calc f * y * e * (e * x * f) = f * y * (e * e) * x * f := by noncomm_ring
            _ = f * y * e * x * f := by rw [he]
            _ = f * y * (x * y) * x * f := by rw [← hxy]
            _ = f * (y * x) * (y * x) * f := by noncomm_ring
            _ = f := by rw [hyx, hf, hf, hf]
        refine ⟨fun r => f * y * e * r, fun r => e * x * f * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r
          show f * (f * y * e * r) = f * y * e * r
          simp only [← mul_assoc, hf]
        · intro r
          show e * (e * x * f * r) = e * x * f * r
          simp only [← mul_assoc, he]
        · intro r t
          show f * y * e * (r * t) = f * y * e * r * t
          noncomm_ring
        · intro r t
          show e * x * f * (r * t) = e * x * f * r * t
          noncomm_ring
        · intro r hr
          simp only [sM] at hr
          show e * x * f * (f * y * e * r) = r
          calc e * x * f * (f * y * e * r) = (e * x * f * (f * y * e)) * r := by noncomm_ring
            _ = r := by rw [hX, hr]
        · intro r hr
          simp only [sM] at hr
          show f * y * e * (e * x * f * r) = r
          calc f * y * e * (e * x * f * r) = (f * y * e * (e * x * f)) * r := by noncomm_ring
            _ = r := by rw [hY, hr]
    · rintro p q _ _ ⟨v, h1, h2⟩
      exact ⟨S.star v, v, h1, h2⟩
    · intro p q x y b hp hq hxy hyx hpx hxq hbs hpb hbp hbc hbbp
      simp only [IsProj, sM] at hp hq hxy hyx hpx hxq hpb hbp hbc hbbp
      refine ⟨S.star x * b, ?_, ?_⟩
      · show S.star (S.star x * b) * (S.star x * b) = p
        rw [stM, stI, hbs, ← hbbp]
        have hbc2 : b * b * (x * S.star x) = x * S.star x * b * b := by
          rw [mul_assoc b b (x * S.star x), hbc, ← mul_assoc, hbc]
        rw [hbc2]
        calc b * x * (S.star x * b) = b * (x * S.star x) * b := by noncomm_ring
          _ = x * S.star x * b * b := by rw [hbc]
      · show S.star x * b * S.star (S.star x * b) = q
        rw [stM, stI, hbs]
        have hxs : S.star x * p = S.star x := by rw [← hp.1, ← stM, hpx]
        have hq' : S.star x * S.star y = q := by rw [← stM, hyx, hq.1]
        calc S.star x * b * (b * x) = S.star x * b * b * (x * q) := by rw [hxq]; noncomm_ring
          _ = S.star x * b * b * x * (S.star x * S.star y) := by rw [← hq']; noncomm_ring
          _ = S.star x * (b * b * (x * S.star x)) * S.star y := by noncomm_ring
          _ = S.star x * p * S.star y := by rw [hbbp]
          _ = q := by rw [hxs, hq']
  · have cancel : ∀ m : R, m = S.add m m → m = S.zero := by
      intro m h
      calc m = S.add S.zero m := (S.zero_add m).symm
        _ = S.add (S.add m (S.neg m)) m := by rw [S.add_neg]
        _ = S.add (S.add (S.neg m) m) m := by rw [S.add_comm m (S.neg m)]
        _ = S.add (S.neg m) (S.add m m) := S.add_assoc _ _ _
        _ = S.add (S.neg m) m := by rw [← h]
        _ = S.add m (S.neg m) := S.add_comm _ _
        _ = S.zero := S.add_neg m
    have hzm : ∀ a, S.mul S.zero a = S.zero := fun a => cancel _ (by
      have := S.right_distrib S.zero S.zero a; rw [S.zero_add] at this; exact this)
    have hmz : ∀ a, S.mul a S.zero = S.zero := fun a => cancel _ (by
      have := S.left_distrib a S.zero S.zero; rw [S.zero_add] at this; exact this)
    let iz : Zero R := ⟨S.zero⟩
    let io : One R := ⟨S.one⟩
    let ia : Add R := ⟨S.add⟩
    let ine : Neg R := ⟨S.neg⟩
    let im : Mul R := ⟨S.mul⟩
    let iR : Ring R :=
      { zero := S.zero, one := S.one, add := S.add, neg := S.neg, mul := S.mul,
        add_assoc := S.add_assoc, zero_add := S.zero_add,
        add_zero := fun a => by
          show S.add a S.zero = a
          rw [S.add_comm]; exact S.zero_add a
        add_comm := S.add_comm,
        neg_add_cancel := fun a => by
          show S.add (S.neg a) a = S.zero
          rw [S.add_comm]; exact S.add_neg a
        mul_assoc := S.mul_assoc, one_mul := S.one_mul, mul_one := S.mul_one,
        left_distrib := S.left_distrib, right_distrib := S.right_distrib,
        zero_mul := hzm, mul_zero := hmz,
        nsmul := nsmulRec, zsmul := zsmulRec,
        sub := fun a b => S.add a (S.neg b) }
    have sA : ∀ a b : R, S.add a b = a + b := fun _ _ => rfl
    have sM : ∀ a b : R, S.mul a b = a * b := fun _ _ => rfl
    have sN : ∀ a : R, S.neg a = -a := fun _ => rfl
    have s0 : S.zero = (0 : R) := rfl
    have s1 : S.one = (1 : R) := rfl
    have stA : ∀ a b : R, S.star (a + b) = S.star a + S.star b := S.star_add
    have stM : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have stI : ∀ a : R, S.star (S.star a) = a := S.star_invol
    have st0 : S.star (0 : R) = 0 := by
      have h := stA 0 0
      rw [add_zero] at h
      calc S.star 0 = S.star 0 + S.star 0 - S.star 0 := (add_sub_cancel_right _ _).symm
        _ = S.star 0 - S.star 0 := by rw [← h]
        _ = 0 := sub_self _
    have stN : ∀ a : R, S.star (-a) = -S.star a := by
      intro a
      have h := stA a (-a)
      rw [add_neg_cancel, st0] at h
      exact (neg_eq_of_add_eq_zero_right h.symm).symm
    have st1 : S.star (1 : R) = 1 := by
      calc S.star 1 = S.star 1 * 1 := (mul_one _).symm
        _ = S.star 1 * S.star (S.star 1) := by rw [stI]
        _ = S.star (S.star 1 * 1) := by rw [stM]
        _ = 1 := by rw [mul_one, stI]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨p, by rw [hp.1]; exact hp.2, by rw [hp.1]; exact hp.2⟩
    · rintro p q ⟨v, h1, h2⟩
      exact ⟨S.star v, by rw [S.star_invol]; exact h2, by rw [S.star_invol]; exact h1⟩
    · rintro p q r hp _ hr ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
      simp only [IsProj, sM] at hp hr hv1 hv2 hw1 hw2
      refine ⟨w * v, ?_, ?_⟩
      · show S.star (w * v) * (w * v) = p
        rw [stM]
        calc S.star v * S.star w * (w * v) = S.star v * (S.star w * w) * v := by noncomm_ring
          _ = S.star v * (v * S.star v) * v := by rw [hw1, ← hv2]
          _ = (S.star v * v) * (S.star v * v) := by noncomm_ring
          _ = p := by rw [hv1, hp.2]
      · show w * v * S.star (w * v) = r
        rw [stM]
        calc w * v * (S.star v * S.star w) = w * (v * S.star v) * S.star w := by noncomm_ring
          _ = w * (S.star w * w) * S.star w := by rw [hv2, ← hw1]
          _ = (w * S.star w) * (w * S.star w) := by noncomm_ring
          _ = r := by rw [hw2, hr.2]
    · intro p q hp hq
      simp only [IsProj, mat2StarRing, diag2, Mat2.mk.injEq, sA, sM, s0] at hp hq ⊢
      simp [hp.1, hp.2, hq.1, hq.2, st0]
    · rintro p₁ p₂ q₁ q₂ ⟨v₁, h11, h12⟩ ⟨v₂, h21, h22⟩
      refine ⟨diag2 S v₁ v₂, ?_, ?_⟩
      · simp only [mat2StarRing, diag2, Mat2.mk.injEq, sA, sM, s0] at h11 h12 h21 h22 ⊢
        simp [h11, h21, st0]
      · simp only [mat2StarRing, diag2, Mat2.mk.injEq, sA, sM, s0] at h11 h12 h21 h22 ⊢
        simp [h12, h22, st0]
    · refine ⟨?_, fun p q => ⟨?_, fun hp hq => ?_⟩⟩
      · simp only [IsUnitary, mat2StarRing, swapMat2, Mat2.mk.injEq, sA, sM, s0, s1]
        simp [st0, st1]
      · simp only [mat2StarRing, swapMat2, diag2, Mat2.mk.injEq, sA, sM, s0, s1]
        simp [st0, st1]
      · simp only [IsProj, sM] at hp hq
        refine ⟨⟨S.zero, q, p, S.zero⟩, ?_, ?_⟩
        · simp only [mat2StarRing, diag2, Mat2.mk.injEq, sA, sM, s0]
          simp [st0, hp.1, hp.2, hq.1, hq.2]
        · simp only [mat2StarRing, diag2, Mat2.mk.injEq, sA, sM, s0]
          simp [st0, hp.1, hp.2, hq.1, hq.2]
  · intro K R half hhalf hne
    have cancel : ∀ m : K, m = R.add m m → m = R.zero := by
      intro m h
      calc m = R.add R.zero m := (R.zero_add m).symm
        _ = R.add (R.add m (R.neg m)) m := by rw [R.add_neg]
        _ = R.add (R.add (R.neg m) m) m := by rw [R.add_comm m (R.neg m)]
        _ = R.add (R.neg m) (R.add m m) := R.add_assoc _ _ _
        _ = R.add (R.neg m) m := by rw [← h]
        _ = R.add m (R.neg m) := R.add_comm _ _
        _ = R.zero := R.add_neg m
    have hmz : ∀ a, R.mul a R.zero = R.zero := fun a => cancel _ (by
      have := R.left_distrib a R.zero R.zero; rw [R.zero_add] at this; exact this)
    let iz : Zero K := ⟨R.zero⟩
    let ia : Add K := ⟨R.add⟩
    let ine : Neg K := ⟨R.neg⟩
    let iK : CommRing K :=
      { zero := R.zero, one := R.one, add := R.add, neg := R.neg, mul := R.mul,
        add_assoc := R.add_assoc, zero_add := R.zero_add,
        add_zero := fun a => by
          show R.add a R.zero = a
          rw [R.add_comm]; exact R.zero_add a
        add_comm := R.add_comm,
        neg_add_cancel := fun a => by
          show R.add (R.neg a) a = R.zero
          rw [R.add_comm]; exact R.add_neg a
        mul_assoc := R.mul_assoc, one_mul := R.one_mul,
        mul_one := fun a => by
          show R.mul a R.one = a
          rw [R.mul_comm]; exact R.one_mul a
        mul_comm := R.mul_comm,
        left_distrib := R.left_distrib,
        right_distrib := fun a b c => by
          show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
          rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
        zero_mul := fun a => by
          show R.mul R.zero a = R.zero
          rw [R.mul_comm]; exact hmz a
        mul_zero := hmz,
        nsmul := nsmulRec, zsmul := zsmulRec,
        sub := fun a b => R.add a (R.neg b) }
    have rA : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have rM : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have rN : ∀ a : K, R.neg a = -a := fun _ => rfl
    have r0 : R.zero = (0 : K) := rfl
    have r1 : R.one = (1 : K) := rfl
    simp only [rA, rM, r1] at hhalf
    rw [r0, r1] at hne
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [IsIdemp, mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, r0, r1]
      simp
    · simp only [ne_eq, mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, r0, r1, id]
      intro h
      exact hne h.2.2.1
    · simp only [kaplanskyZ, mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, rN, r0, r1, id]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination hhalf | linear_combination 2 * hhalf | linear_combination (-1 : K) * hhalf
    · simp only [kaplanskyZ, mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, rN, r0, r1, id]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination hhalf | linear_combination 2 * hhalf | linear_combination (-1 : K) * hhalf
    · simp only [mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, rN, r0, r1, id]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination hhalf | linear_combination 2 * hhalf | linear_combination (-1 : K) * hhalf
    · simp only [IsProj, mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, r0, r1, id]
      simp
    · refine ⟨⟨R.one, R.zero, R.zero, R.zero⟩, ⟨R.one, R.one, R.zero, R.zero⟩, ?_, ?_⟩
      · simp only [mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, r0, r1]
        simp
      · simp only [mat2StarRing, commStarRing, Mat2.mk.injEq, rA, rM, r0, r1]
        simp
