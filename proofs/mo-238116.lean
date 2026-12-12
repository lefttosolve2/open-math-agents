-- Upstream: statements/mo-238116.lean (declaration OMA.S_mo_238116.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_238116
import Mathlib

namespace OMA.S_mo_238116

theorem sb_zm {R : Type} (S : StarRingData R) (a : R) : S.mul S.zero a = S.zero := by
  have h := S.right_distrib S.zero S.zero a
  rw [S.zero_add] at h
  have h1 := congrArg (S.add (S.neg (S.mul S.zero a))) h
  rw [S.add_comm (S.neg _) (S.mul S.zero a), S.add_neg,
      ← S.add_assoc, S.add_comm (S.neg _) (S.mul S.zero a), S.add_neg, S.zero_add] at h1
  exact h1.symm

theorem sb_mz {R : Type} (S : StarRingData R) (a : R) : S.mul a S.zero = S.zero := by
  have h := S.left_distrib a S.zero S.zero
  rw [S.zero_add] at h
  have h1 := congrArg (S.add (S.neg (S.mul a S.zero))) h
  rw [S.add_comm (S.neg _) (S.mul a S.zero), S.add_neg,
      ← S.add_assoc, S.add_comm (S.neg _) (S.mul a S.zero), S.add_neg, S.zero_add] at h1
  exact h1.symm

def sbRing {R : Type} (S : StarRingData R) : Ring R where
  add := S.add
  zero := S.zero
  neg := S.neg
  mul := S.mul
  one := S.one
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_zero := fun a => (S.add_comm a S.zero).trans (S.zero_add a)
  add_comm := S.add_comm
  mul_assoc := S.mul_assoc
  one_mul := S.one_mul
  mul_one := S.mul_one
  left_distrib := S.left_distrib
  right_distrib := S.right_distrib
  zero_mul := sb_zm S
  mul_zero := sb_mz S
  neg_add_cancel := fun a => (S.add_comm (S.neg a) a).trans (S.add_neg a)
  nsmul := @nsmulRec R ⟨S.zero⟩ ⟨S.add⟩
  zsmul := @zsmulRec R ⟨S.zero⟩ ⟨S.add⟩ ⟨S.neg⟩ (@nsmulRec R ⟨S.zero⟩ ⟨S.add⟩)

def sbCRing {K : Type} (R : CommRingData K) : CommRing K :=
  { sbRing (commStarRing R) with mul_comm := R.mul_comm }

section
variable {R : Type} [Ring R] [StarRing R]

theorem sb_k_uv (e p : R) (he : e * e = e) (hp : p * p = p) (hep : e * p = p) (hpe : p * e = e) :
    (1 + -e + p) * (1 + -p + e) = 1 ∧ (1 + -p + e) * (1 + -e + p) = 1 ∧
    (1 + -p + e) * e * (1 + -e + p) = p := by
  refine ⟨?_, ?_, ?_⟩
  · calc (1 + -e + p) * (1 + -p + e)
          = 1 + -p + e + -e + e * p + -(e * e) + p + -(p * p) + p * e := by noncomm_ring
      _ = 1 := by rw [hep, he, hp, hpe]; abel
  · calc (1 + -p + e) * (1 + -e + p)
          = 1 + -e + p + -p + p * e + -(p * p) + e + -(e * e) + e * p := by noncomm_ring
      _ = 1 := by rw [hep, he, hp, hpe]; abel
  · calc (1 + -p + e) * e * (1 + -e + p)
          = e + -(e * e) + e * p + -(p * e) + p * e * e + -(p * e * p) + e * e
            + -(e * e * e) + e * e * p := by noncomm_ring
      _ = p := by simp only [he, hpe, hep]; abel

theorem sb_kap (e zinv z p : R) (hz : z = 1 + (e + -star e) * (star e + -e))
    (hp : p = e * star e * zinv) (he : e * e = e) (h1 : z * zinv = 1) (h2 : zinv * z = 1) :
    star z = z ∧ e * z = z * e ∧ (star p = p ∧ p * p = p) ∧ e * p = p ∧ p * e = e ∧
      (∃ x y : R, x * y = e ∧ y * x = p) ∧
      (1 + -e + p) * (1 + -p + e) = 1 ∧ (1 + -p + e) * (1 + -e + p) = 1 ∧
      (1 + -p + e) * e * (1 + -e + p) = p := by
  set s := star e with hsdef
  have hs : s * s = s := by rw [hsdef, ← star_mul, he]
  have hss : star s = e := star_star e
  have hez : e * z = e * s * e := by
    rw [hz]
    calc e * (1 + (e + -s) * (s + -e))
        = e + e * e * s + -(e * e * e) + -(e * (s * s)) + e * s * e := by noncomm_ring
      _ = e * s * e := by simp only [he, hs]; abel
  have hze : z * e = e * s * e := by
    rw [hz]
    calc (1 + (e + -s) * (s + -e)) * e
        = e + e * s * e + -(e * e * e) + -(s * s * e) + s * (e * e) := by noncomm_ring
      _ = e * s * e := by simp only [he, hs]; abel
  have hsz : s * z = s * e * s := by
    rw [hz]
    calc s * (1 + (e + -s) * (s + -e))
        = s + s * e * s + -(s * (e * e)) + -(s * s * s) + s * s * e := by noncomm_ring
      _ = s * e * s := by simp only [he, hs]; abel
  have hzs : z * s = s * e * s := by
    rw [hz]
    calc (1 + (e + -s) * (s + -e)) * s
        = s + e * (s * s) + -(e * e * s) + -(s * (s * s)) + s * e * s := by noncomm_ring
      _ = s * e * s := by simp only [he, hs]; abel
  have hce : zinv * e = e * zinv := by
    calc zinv * e = zinv * e * (z * zinv) := by rw [h1, mul_one]
      _ = zinv * (e * z) * zinv := by simp only [mul_assoc]
      _ = zinv * (z * e) * zinv := by rw [hez, hze]
      _ = (zinv * z) * e * zinv := by simp only [mul_assoc]
      _ = e * zinv := by rw [h2, one_mul]
  have hcs : zinv * s = s * zinv := by
    calc zinv * s = zinv * s * (z * zinv) := by rw [h1, mul_one]
      _ = zinv * (s * z) * zinv := by simp only [mul_assoc]
      _ = zinv * (z * s) * zinv := by rw [hsz, hzs]
      _ = (zinv * z) * s * zinv := by simp only [mul_assoc]
      _ = s * zinv := by rw [h2, one_mul]
  have hstz : star z = z := by
    rw [hz]
    simp only [star_add, star_mul, star_neg, star_one, hss]
    rfl
  have hszi : star zinv = zinv := by
    calc star zinv = star zinv * (z * zinv) := by rw [h1, mul_one]
      _ = (star zinv * star z) * zinv := by rw [hstz, mul_assoc]
      _ = zinv := by rw [← star_mul, h1, star_one, one_mul]
  have hep : e * p = p := by
    rw [hp]
    calc e * (e * s * zinv) = (e * e) * s * zinv := by simp only [mul_assoc]
      _ = e * s * zinv := by rw [he]
  have hpe : p * e = e := by
    rw [hp]
    calc e * s * zinv * e = e * s * (zinv * e) := by simp only [mul_assoc]
      _ = (e * s * e) * zinv := by rw [hce]; simp only [mul_assoc]
      _ = e * (z * zinv) := by rw [← hez]; simp only [mul_assoc]
      _ = e := by rw [h1, mul_one]
  have hpp : p * p = p := by
    rw [hp]
    calc e * s * zinv * (e * s * zinv) = e * s * (zinv * e) * s * zinv := by simp only [mul_assoc]
      _ = (e * s * e) * zinv * s * zinv := by rw [hce]; simp only [mul_assoc]
      _ = e * (z * zinv) * s * zinv := by rw [← hez]; simp only [mul_assoc]
      _ = e * s * zinv := by rw [h1, mul_one]
  have hsp : star p = p := by
    rw [hp]
    calc star (e * s * zinv) = zinv * e * s := by
          simp only [star_mul, hss, hszi, mul_assoc]
          rfl
      _ = e * (zinv * s) := by rw [hce, mul_assoc]
      _ = e * s * zinv := by rw [hcs, mul_assoc]
  obtain ⟨u1, u2, u3⟩ := sb_k_uv e p he hpp hep hpe
  exact ⟨hstz, by rw [hez, hze], ⟨hsp, hpp⟩, hep, hpe, ⟨p, e, hpe, hep⟩, u1, u2, u3⟩

theorem sb_iso (e f : R) (he : e * e = e) (hf : f * f = f) :
    (∃ (φ ψ : R → R),
      (∀ r, f * φ r = φ r) ∧ (∀ r, e * ψ r = ψ r) ∧
      (∀ r t, φ (r * t) = φ r * t) ∧ (∀ r t, ψ (r * t) = ψ r * t) ∧
      (∀ r, e * r = r → ψ (φ r) = r) ∧ (∀ r, f * r = r → φ (ψ r) = r)) ↔
    (∃ x y : R, x * y = e ∧ y * x = f) := by
  constructor
  · rintro ⟨φ, ψ, hφ1, hψ1, hφm, hψm, hψφ, hφψ⟩
    refine ⟨ψ f, φ e, ?_, ?_⟩
    · rw [← hψm, hφ1, hψφ e he]
    · rw [← hφm, hψ1, hφψ f hf]
  · rintro ⟨x, y, hxy, hyx⟩
    refine ⟨fun r => f * y * e * r, fun r => e * x * f * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp only [← mul_assoc, hf]
    · intro r; simp only [← mul_assoc, he]
    · intro r t; simp only [mul_assoc]
    · intro r t; simp only [mul_assoc]
    · intro r hr
      have : e * x * f * (f * y * e) = e := by
        rw [← hyx]
        calc e * x * (y * x) * (y * x * y * e) = e * (x * y) * (x * y) * (x * y) * e := by
              simp only [mul_assoc]
          _ = e := by rw [hxy]; simp only [he]
      show e * x * f * (f * y * e * r) = r
      rw [← hr]
      calc e * x * f * (f * y * e * (e * r)) = (e * x * f * (f * y * e)) * (e * r) := by
            simp only [mul_assoc]
        _ = e * r := by rw [this, ← mul_assoc, he]
    · intro r hr
      have : f * y * e * (e * x * f) = f := by
        rw [← hxy]
        calc f * y * (x * y) * (x * y * x * f) = f * (y * x) * (y * x) * (y * x) * f := by
              simp only [mul_assoc]
          _ = f := by rw [hyx]; simp only [hf]
      show f * y * e * (e * x * f * r) = r
      rw [← hr]
      calc f * y * e * (e * x * f * (f * r)) = (f * y * e * (e * x * f)) * (f * r) := by
            simp only [mul_assoc]
        _ = f * r := by rw [this, ← mul_assoc, hf]

theorem sb_2c (p q x y b : R) (hq : star q = q ∧ q * q = q)
    (hyx : y * x = q) (hpx : p * x = x) (hxq : x * q = x) (hb : star b = b)
    (hbc : b * (x * star x) = (x * star x) * b) (hbb : b * b * (x * star x) = p) :
    ∃ v : R, star v * v = p ∧ v * star v = q := by
  refine ⟨star x * b, ?_, ?_⟩
  · calc star (star x * b) * (star x * b) = b * (x * star x) * b := by
          simp only [star_mul, star_star, hb, mul_assoc]
      _ = b * (b * (x * star x)) := by rw [mul_assoc, hbc]
      _ = p := by rw [← mul_assoc, hbb]
  · have hc : (x * star x) * (b * b) = p := by
      calc (x * star x) * (b * b) = (x * star x * b) * b := by simp only [mul_assoc]
        _ = b * (x * star x) * b := by rw [← hbc]
        _ = b * b * (x * star x) := by rw [mul_assoc, ← hbc, ← mul_assoc]
        _ = p := hbb
    set w := star x * (b * b) * x with hw
    have hxw : x * w = x := by
      rw [hw]
      calc x * (star x * (b * b) * x) = ((x * star x) * (b * b)) * x := by simp only [mul_assoc]
        _ = x := by rw [hc, hpx]
    have hwq : w * q = w := by rw [hw, mul_assoc, hxq]
    have hqw : q * w = q := by rw [← hyx, mul_assoc, hxw]
    have hsw : star w = w := by
      rw [hw]; simp only [star_mul, star_star, hb, mul_assoc]
    have hv : star x * b * star (star x * b) = w := by
      rw [hw]; simp only [star_mul, star_star, hb, mul_assoc]
    rw [hv]
    calc w = star (w * q) := by rw [hwq, hsw]
      _ = q := by rw [star_mul, hq.1, hsw, hqw]

theorem sb_trans (p q r : R) (hp : star p = p ∧ p * p = p) (hr : star r = r ∧ r * r = r)
    (v w : R) (hv1 : star v * v = p) (hv2 : v * star v = q) (hw1 : star w * w = q)
    (hw2 : w * star w = r) : ∃ u : R, star u * u = p ∧ u * star u = r := by
  refine ⟨w * v, ?_, ?_⟩
  · calc star (w * v) * (w * v) = star v * (star w * w) * v := by
          simp only [star_mul, mul_assoc]
      _ = (star v * v) * (star v * v) := by rw [hw1, ← hv2]; simp only [mul_assoc]
      _ = p := by rw [hv1, hp.2]
  · calc w * v * star (w * v) = w * (v * star v) * star w := by
          simp only [star_mul, mul_assoc]
      _ = (w * star w) * (w * star w) := by rw [hv2, ← hw1]; simp only [mul_assoc]
      _ = r := by rw [hw2, hr.2]

end

theorem sb_main :
    (∀ (R : Type) (S : StarRingData R) (e zinv : R),
      IsIdemp S e →
      S.mul (kaplanskyZ S e) zinv = S.one →
      S.mul zinv (kaplanskyZ S e) = S.one →
      let z := kaplanskyZ S e
      let p := S.mul (S.mul e (S.star e)) zinv
      let u := S.add (S.add S.one (S.neg e)) p
      let v := S.add (S.add S.one (S.neg p)) e
      S.star z = z ∧
      S.mul e z = S.mul z e ∧
      IsProj S p ∧
      S.mul e p = p ∧
      S.mul p e = e ∧
      AlgEquiv S e p ∧
      S.mul u v = S.one ∧
      S.mul v u = S.one ∧
      S.mul (S.mul v e) u = p) ∧
    (∀ (R : Type) (S : StarRingData R),
      (∀ e f, IsIdemp S e → IsIdemp S f → (RightModIso S e f ↔ AlgEquiv S e f)) ∧
      (∀ p q, IsProj S p → IsProj S q → MvNEquiv S p q → AlgEquiv S p q) ∧
      (∀ p q x y b,
        IsProj S p → IsProj S q →
        S.mul x y = p → S.mul y x = q →
        S.mul p x = x → S.mul x q = x →
        S.star b = b → S.mul p b = b → S.mul b p = b →
        S.mul b (S.mul x (S.star x)) = S.mul (S.mul x (S.star x)) b →
        S.mul (S.mul b b) (S.mul x (S.star x)) = p →
        MvNEquiv S p q)) ∧
    (∀ (R : Type) (S : StarRingData R),
      (∀ p, IsProj S p → MvNEquiv S p p) ∧
      (∀ p q, MvNEquiv S p q → MvNEquiv S q p) ∧
      (∀ p q r, IsProj S p → IsProj S q → IsProj S r →
        MvNEquiv S p q → MvNEquiv S q r → MvNEquiv S p r) ∧
      (∀ p q, IsProj S p → IsProj S q → IsProj (mat2StarRing S) (diag2 S p q)) ∧
      (∀ p₁ p₂ q₁ q₂, MvNEquiv S p₁ q₁ → MvNEquiv S p₂ q₂ →
        MvNEquiv (mat2StarRing S) (diag2 S p₁ p₂) (diag2 S q₁ q₂)) ∧
      (IsUnitary (mat2StarRing S) (swapMat2 S) ∧
        ∀ p q, (mat2StarRing S).mul
          ((mat2StarRing S).mul (swapMat2 S) (diag2 S p q))
          ((mat2StarRing S).star (swapMat2 S)) = diag2 S q p ∧
        (IsProj S p → IsProj S q →
          MvNEquiv (mat2StarRing S) (diag2 S p q) (diag2 S q p)))) ∧
    (∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (R.add R.one R.one) = R.one →
      R.one ≠ R.zero →
      let M := mat2StarRing (commStarRing R)
      let e : Mat2 K := ⟨R.one, R.one, R.zero, R.zero⟩
      let p : Mat2 K := ⟨R.one, R.zero, R.zero, R.zero⟩
      let zinv : Mat2 K := ⟨half, R.zero, R.zero, half⟩
      IsIdemp M e ∧
      M.star e ≠ e ∧
      M.mul (kaplanskyZ M e) zinv = M.one ∧
      M.mul zinv (kaplanskyZ M e) = M.one ∧
      M.mul (M.mul e (M.star e)) zinv = p ∧
      IsProj M p ∧
      AlgEquiv M e p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S e zinv he h1 h2
    letI := sbRing S
    letI : StarRing R := { star := S.star, star_involutive := S.star_invol, star_mul := S.star_mul, star_add := S.star_add }
    exact sb_kap e zinv _ _ rfl rfl he h1 h2
  · intro R S
    letI := sbRing S
    letI : StarRing R := { star := S.star, star_involutive := S.star_invol, star_mul := S.star_mul, star_add := S.star_add }
    refine ⟨fun e f he hf => sb_iso e f he hf, ?_, ?_⟩
    · rintro p q - - ⟨v, h1, h2⟩
      exact ⟨star v, v, h1, h2⟩
    · intro p q x y b _ hq _ hyx hpx hxq hb _ _ hbc hbb
      exact sb_2c p q x y b hq hyx hpx hxq hb hbc hbb
  · intro R S
    letI := sbRing S
    letI : StarRing R := { star := S.star, star_involutive := S.star_invol, star_mul := S.star_mul, star_add := S.star_add }
    have hm : ∀ a b, S.mul a b = a * b := fun _ _ => rfl
    have ha : ∀ a b, S.add a b = a + b := fun _ _ => rfl
    have hs : ∀ a, S.star a = star a := fun _ => rfl
    have ho : S.one = 1 := rfl
    have hz : S.zero = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      refine ⟨p, ?_, ?_⟩ <;> rw [hp.1, hp.2]
    · rintro p q ⟨v, h1, h2⟩
      refine ⟨S.star v, ?_, ?_⟩ <;> rw [S.star_invol] <;> assumption
    · intro p q r hp _ hr ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
      exact sb_trans p q r hp hr v w hv1 hv2 hw1 hw2
    · intro p q hp hq
      simp only [IsProj, hm, hs] at hp hq
      simp only [IsProj, mat2StarRing, diag2, Mat2.mk.injEq, hm, ha, hs, hz]
      simp [hp.1, hp.2, hq.1, hq.2]
    · rintro p₁ p₂ q₁ q₂ ⟨v₁, h₁, h₁'⟩ ⟨v₂, h₂, h₂'⟩
      simp only [hm, hs] at h₁ h₁' h₂ h₂'
      refine ⟨⟨v₁, S.zero, S.zero, v₂⟩, ?_, ?_⟩ <;>
        simp only [mat2StarRing, diag2, Mat2.mk.injEq, hm, ha, hs, hz] <;>
        simp [h₁, h₁', h₂, h₂']
    · refine ⟨?_, fun p q => ⟨?_, fun hp hq => ⟨⟨S.zero, q, p, S.zero⟩, ?_, ?_⟩⟩⟩
      · simp only [IsUnitary, mat2StarRing, swapMat2, Mat2.mk.injEq, hm, ha, hs, ho, hz]
        simp
      · simp only [mat2StarRing, diag2, swapMat2, Mat2.mk.injEq, hm, ha, hs, ho, hz]
        simp
      · simp only [IsProj, hm, hs] at hp hq
        simp only [mat2StarRing, diag2, Mat2.mk.injEq, hm, ha, hs, hz]
        simp [hp.1, hp.2, hq.1, hq.2]
      · simp only [IsProj, hm, hs] at hp hq
        simp only [mat2StarRing, diag2, Mat2.mk.injEq, hm, ha, hs, hz]
        simp [hp.1, hp.2, hq.1, hq.2]
  · intro K R half h hne M e p zinv
    letI := sbCRing R
    have hm : ∀ a b, R.mul a b = a * b := fun _ _ => rfl
    have ha : ∀ a b, R.add a b = a + b := fun _ _ => rfl
    have hn : ∀ a, R.neg a = -a := fun _ => rfl
    have ho : R.one = 1 := rfl
    have hz : R.zero = 0 := rfl
    simp only [hm, ha, ho] at h
    refine ⟨?_, fun hc => hne (congrArg Mat2.a12 hc).symm, ?_, ?_, ?_, ?_, p, e, ?_, ?_⟩ <;>
      simp only [IsIdemp, IsProj, kaplanskyZ, M, e, p, zinv, mat2StarRing, commStarRing,
        Mat2.mk.injEq, id, hm, ha, hn, ho, hz] <;>
      and_intros <;> first | ring1 | linear_combination h | trivial

end OMA.S_mo_238116

theorem OMA.solution : type_of% @OMA.S_mo_238116.main := OMA.S_mo_238116.sb_main
