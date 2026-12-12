import OMAStatements.S_mo_238116
import Mathlib

/-!
Each part builds a local Mathlib `Ring` (or `CommRing`) instance from the raw operations of the
structure, so that every identity becomes a (noncommutative) ring identity. The Kaplansky part
uses `e z = z e = e e* e`, the self-adjointness of `z` and of its inverse, and the commutation of
`z⁻¹` with `e` and `e*`. The matrix parts are computed entrywise.
-/

open OMA.S_mo_238116 in
theorem OMA.solution : type_of% @OMA.S_mo_238116.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S e zi he hz1 hz2
    let _ : Ring R := @Ring.ofMinimalAxioms R ⟨S.add⟩ ⟨S.mul⟩ ⟨S.neg⟩ ⟨S.zero⟩ ⟨S.one⟩
      S.add_assoc S.zero_add (fun a => (S.add_comm (S.neg a) a).trans (S.add_neg a))
      S.mul_assoc S.one_mul S.mul_one S.left_distrib S.right_distrib
    have st_add : ∀ a b : R, S.star (a + b) = S.star a + S.star b := S.star_add
    have st_mul : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have st_invol : ∀ a : R, S.star (S.star a) = a := S.star_invol
    have st_zero : S.star (0 : R) = 0 := by
      have h := st_mul 0 (S.star 0)
      rw [zero_mul, st_invol, zero_mul] at h
      exact h
    have st_one : S.star (1 : R) = 1 := by
      have h := st_mul 1 (S.star 1)
      rw [one_mul, st_invol, one_mul] at h
      exact h.symm
    have st_neg : ∀ a : R, S.star (-a) = -S.star a := by
      intro a
      have h := st_add (-a) a
      rw [neg_add_cancel, st_zero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have he' : e * e = e := he
    have hE : S.star e * S.star e = S.star e := by rw [← st_mul, he']
    obtain ⟨Z, hZ⟩ : ∃ Z : R, Z = 1 + (e + -S.star e) * (S.star e + -e) := ⟨_, rfl⟩
    have hz1' : Z * zi = 1 := by rw [hZ]; exact hz1
    have hz2' : zi * Z = 1 := by rw [hZ]; exact hz2
    have hZe : e * Z = e * S.star e * e := by
      rw [hZ]
      calc e * (1 + (e + -S.star e) * (S.star e + -e))
          = e + e * e * S.star e - e * e * e - e * (S.star e * S.star e) + e * S.star e * e := by
            noncomm_ring
        _ = e + e * S.star e - e - e * S.star e + e * S.star e * e := by rw [he', he', hE]
        _ = e * S.star e * e := by noncomm_ring
    have hZe' : Z * e = e * S.star e * e := by
      rw [hZ]
      calc (1 + (e + -S.star e) * (S.star e + -e)) * e
          = e + e * S.star e * e - e * e * e - S.star e * S.star e * e + S.star e * (e * e) := by
            noncomm_ring
        _ = e + e * S.star e * e - e - S.star e * e + S.star e * e := by rw [he', he', hE]
        _ = e * S.star e * e := by noncomm_ring
    have hZc : e * Z = Z * e := hZe.trans hZe'.symm
    have hstZ : S.star Z = Z := by
      rw [hZ, st_add, st_one, st_mul, st_add, st_add, st_neg, st_neg, st_invol]
    have hzist : S.star zi = zi := by
      have h := congrArg S.star hz1'
      rw [st_mul, hstZ, st_one] at h
      calc S.star zi = S.star zi * (Z * zi) := by rw [hz1', mul_one]
        _ = S.star zi * Z * zi := by noncomm_ring
        _ = zi := by rw [h, one_mul]
    have hzie : zi * e = e * zi := by
      calc zi * e = zi * e * (Z * zi) := by rw [hz1', mul_one]
        _ = zi * (e * Z) * zi := by noncomm_ring
        _ = zi * (Z * e) * zi := by rw [hZc]
        _ = zi * Z * e * zi := by noncomm_ring
        _ = e * zi := by rw [hz2', one_mul]
    have hZf : Z * S.star e = S.star e * Z := by
      have h := congrArg S.star hZc
      rw [st_mul, st_mul, hstZ] at h
      exact h
    have hzif : zi * S.star e = S.star e * zi := by
      calc zi * S.star e = zi * S.star e * (Z * zi) := by rw [hz1', mul_one]
        _ = zi * (S.star e * Z) * zi := by noncomm_ring
        _ = zi * (Z * S.star e) * zi := by rw [hZf]
        _ = zi * Z * S.star e * zi := by noncomm_ring
        _ = S.star e * zi := by rw [hz2', one_mul]
    have hPc : zi * (e * S.star e) = e * S.star e * zi := by
      calc zi * (e * S.star e) = zi * e * S.star e := by noncomm_ring
        _ = e * zi * S.star e := by rw [hzie]
        _ = e * (zi * S.star e) := by noncomm_ring
        _ = e * (S.star e * zi) := by rw [hzif]
        _ = e * S.star e * zi := by noncomm_ring
    have hstP : S.star (e * S.star e * zi) = e * S.star e * zi := by
      rw [st_mul, st_mul, st_invol, hzist, hPc]
    have hPe : e * S.star e * zi * e = e := by
      calc e * S.star e * zi * e = e * S.star e * (zi * e) := by noncomm_ring
        _ = e * S.star e * (e * zi) := by rw [hzie]
        _ = e * S.star e * e * zi := by noncomm_ring
        _ = e * Z * zi := by rw [hZe]
        _ = e * (Z * zi) := by noncomm_ring
        _ = e := by rw [hz1', mul_one]
    have heP : e * (e * S.star e * zi) = e * S.star e * zi := by
      calc e * (e * S.star e * zi) = e * e * S.star e * zi := by noncomm_ring
        _ = e * S.star e * zi := by rw [he']
    have hPP : e * S.star e * zi * (e * S.star e * zi) = e * S.star e * zi := by
      calc e * S.star e * zi * (e * S.star e * zi) = e * S.star e * zi * e * S.star e * zi := by
            noncomm_ring
        _ = e * S.star e * zi := by rw [hPe]
    have huv : (1 + -e + e * S.star e * zi) * (1 + -(e * S.star e * zi) + e) = 1 := by
      calc (1 + -e + e * S.star e * zi) * (1 + -(e * S.star e * zi) + e)
          = 1 + -(e * S.star e * zi) + e + -e + e * (e * S.star e * zi) + -(e * e)
            + e * S.star e * zi + -(e * S.star e * zi * (e * S.star e * zi))
            + e * S.star e * zi * e := by noncomm_ring
        _ = 1 + -(e * S.star e * zi) + e + -e + e * S.star e * zi + -e
            + e * S.star e * zi + -(e * S.star e * zi) + e := by rw [heP, he', hPP, hPe]
        _ = 1 := by noncomm_ring
    have hvu : (1 + -(e * S.star e * zi) + e) * (1 + -e + e * S.star e * zi) = 1 := by
      calc (1 + -(e * S.star e * zi) + e) * (1 + -e + e * S.star e * zi)
          = 1 + -e + e * S.star e * zi + -(e * S.star e * zi) + e * S.star e * zi * e
            + -(e * S.star e * zi * (e * S.star e * zi)) + e + -(e * e)
            + e * (e * S.star e * zi) := by noncomm_ring
        _ = 1 + -e + e * S.star e * zi + -(e * S.star e * zi) + e
            + -(e * S.star e * zi) + e + -e + e * S.star e * zi := by rw [hPe, hPP, he', heP]
        _ = 1 := by noncomm_ring
    have hveu : (1 + -(e * S.star e * zi) + e) * e * (1 + -e + e * S.star e * zi)
        = e * S.star e * zi := by
      calc (1 + -(e * S.star e * zi) + e) * e * (1 + -e + e * S.star e * zi)
          = (e + -(e * S.star e * zi * e) + e * e) * (1 + -e + e * S.star e * zi) := by
            noncomm_ring
        _ = (e + -e + e) * (1 + -e + e * S.star e * zi) := by rw [hPe, he']
        _ = e + -(e * e) + e * (e * S.star e * zi) := by noncomm_ring
        _ = e * S.star e * zi := by rw [he', heP]; noncomm_ring
    subst hZ
    intro z p u v
    exact ⟨hstZ, hZc, And.intro hstP hPP, heP, hPe,
      Exists.intro (e * S.star e * zi) (Exists.intro e ⟨hPe, heP⟩), huv, hvu, hveu⟩
  · intro R S
    let _ : Ring R := @Ring.ofMinimalAxioms R ⟨S.add⟩ ⟨S.mul⟩ ⟨S.neg⟩ ⟨S.zero⟩ ⟨S.one⟩
      S.add_assoc S.zero_add (fun a => (S.add_comm (S.neg a) a).trans (S.add_neg a))
      S.mul_assoc S.one_mul S.mul_one S.left_distrib S.right_distrib
    have st_mul : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have st_invol : ∀ a : R, S.star (S.star a) = a := S.star_invol
    refine ⟨?_, ?_, ?_⟩
    · intro e f he hf
      constructor
      · rintro ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩
        refine ⟨ψ f, φ e, ?_, ?_⟩
        · rw [← h4, h1, h5 e he]
        · rw [← h3, h2, h6 f hf]
      · rintro ⟨x, y, hxy, hyx⟩
        have hxy' : x * y = e := hxy
        have hyx' : y * x = f := hyx
        have he' : e * e = e := he
        have hf' : f * f = f := hf
        refine ⟨fun r => f * y * e * r, fun r => e * x * f * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r
          show f * (f * y * e * r) = f * y * e * r
          calc f * (f * y * e * r) = f * f * y * e * r := by noncomm_ring
            _ = f * y * e * r := by rw [hf']
        · intro r
          show e * (e * x * f * r) = e * x * f * r
          calc e * (e * x * f * r) = e * e * x * f * r := by noncomm_ring
            _ = e * x * f * r := by rw [he']
        · intro r t
          show f * y * e * (r * t) = f * y * e * r * t
          noncomm_ring
        · intro r t
          show e * x * f * (r * t) = e * x * f * r * t
          noncomm_ring
        · intro r hr
          have hr' : e * r = r := hr
          show e * x * f * (f * y * e * r) = r
          calc e * x * f * (f * y * e * r) = e * x * (f * f) * y * e * r := by noncomm_ring
            _ = e * (x * f * y) * e * r := by rw [hf']; noncomm_ring
            _ = e * (x * (y * x) * y) * e * r := by rw [hyx']
            _ = e * (x * y) * (x * y) * e * r := by noncomm_ring
            _ = e * e * e * e * r := by rw [hxy']
            _ = r := by rw [he', he', he', hr']
        · intro r hr
          have hr' : f * r = r := hr
          show f * y * e * (e * x * f * r) = r
          calc f * y * e * (e * x * f * r) = f * y * (e * e) * x * f * r := by noncomm_ring
            _ = f * (y * e * x) * f * r := by rw [he']; noncomm_ring
            _ = f * (y * (x * y) * x) * f * r := by rw [hxy']
            _ = f * (y * x) * (y * x) * f * r := by noncomm_ring
            _ = f * f * f * f * r := by rw [hyx']
            _ = r := by rw [hf', hf', hf', hr']
    · rintro p q - - ⟨v, hv1, hv2⟩
      exact ⟨S.star v, v, hv1, hv2⟩
    · intro p q x y b _ hq hxy hyx hpx hxq hb _ _ hbX hbbX
      obtain ⟨hq1, -⟩ := hq
      have hyx' : y * x = q := hyx
      have hpx' : p * x = x := hpx
      have hxq' : x * q = x := hxq
      have hbX' : b * (x * S.star x) = x * S.star x * b := hbX
      have hbbX' : b * b * (x * S.star x) = p := hbbX
      have _hxy' : x * y = p := hxy
      have hX2 : b * b * (x * S.star x) = x * S.star x * (b * b) := by
        calc b * b * (x * S.star x) = b * (b * (x * S.star x)) := by noncomm_ring
          _ = b * (x * S.star x * b) := by rw [hbX']
          _ = b * (x * S.star x) * b := by noncomm_ring
          _ = x * S.star x * b * b := by rw [hbX']
          _ = x * S.star x * (b * b) := by noncomm_ring
      have hqw : q * (S.star x * (b * b) * x) = q := by
        calc q * (S.star x * (b * b) * x) = y * x * (S.star x * (b * b) * x) := by rw [hyx']
          _ = y * (x * S.star x * (b * b)) * x := by noncomm_ring
          _ = y * (b * b * (x * S.star x)) * x := by rw [hX2]
          _ = y * p * x := by rw [hbbX']
          _ = y * (p * x) := by noncomm_ring
          _ = q := by rw [hpx', hyx']
      have hwq : S.star x * (b * b) * x * q = S.star x * (b * b) * x := by
        calc S.star x * (b * b) * x * q = S.star x * (b * b) * (x * q) := by noncomm_ring
          _ = S.star x * (b * b) * x := by rw [hxq']
      have hstw : S.star (S.star x * (b * b) * x) = S.star x * (b * b) * x := by
        rw [st_mul, st_mul, st_mul, hb, st_invol]; noncomm_ring
      have hw : S.star x * (b * b) * x = q := by
        calc S.star x * (b * b) * x = S.star (S.star x * (b * b) * x) := hstw.symm
          _ = S.star (S.star x * (b * b) * x * q) := by rw [hwq]
          _ = S.star q * S.star (S.star x * (b * b) * x) := st_mul _ _
          _ = q * (S.star x * (b * b) * x) := by rw [hq1, hstw]
          _ = q := hqw
      refine ⟨S.star x * b, ?_, ?_⟩
      · calc S.star (S.star x * b) * (S.star x * b) = b * x * (S.star x * b) := by
              rw [st_mul, hb, st_invol]
          _ = b * (x * S.star x * b) := by noncomm_ring
          _ = b * (b * (x * S.star x)) := by rw [hbX']
          _ = b * b * (x * S.star x) := by noncomm_ring
          _ = p := hbbX'
      · calc S.star x * b * S.star (S.star x * b) = S.star x * b * (b * x) := by
              rw [st_mul, hb, st_invol]
          _ = S.star x * (b * b) * x := by noncomm_ring
          _ = q := hw
  · intro R S
    let _ : Ring R := @Ring.ofMinimalAxioms R ⟨S.add⟩ ⟨S.mul⟩ ⟨S.neg⟩ ⟨S.zero⟩ ⟨S.one⟩
      S.add_assoc S.zero_add (fun a => (S.add_comm (S.neg a) a).trans (S.add_neg a))
      S.mul_assoc S.one_mul S.mul_one S.left_distrib S.right_distrib
    have st_mul : ∀ a b : R, S.star (a * b) = S.star b * S.star a := S.star_mul
    have st_invol : ∀ a : R, S.star (S.star a) = a := S.star_invol
    have st_zero : S.star (0 : R) = 0 := by
      have h := st_mul 0 (S.star 0)
      rw [zero_mul, st_invol, zero_mul] at h
      exact h
    have st_one : S.star (1 : R) = 1 := by
      have h := st_mul 1 (S.star 1)
      rw [one_mul, st_invol, one_mul] at h
      exact h.symm
    have hmul : ∀ X Y : Mat2 R, (mat2StarRing S).mul X Y =
        ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
          X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩ := fun _ _ => rfl
    have hstar : ∀ X : Mat2 R, (mat2StarRing S).star X =
        ⟨S.star X.a11, S.star X.a21, S.star X.a12, S.star X.a22⟩ := fun _ => rfl
    have hdiag : ∀ p q : R, diag2 S p q = ⟨p, 0, 0, q⟩ := fun _ _ => rfl
    have hswap : swapMat2 S = ⟨0, 1, 1, 0⟩ := rfl
    have hone : (mat2StarRing S).one = ⟨1, 0, 0, 1⟩ := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨p, ?_, ?_⟩
      · rw [hp1, hp2]
      · rw [hp1, hp2]
    · rintro p q ⟨v, hv1, hv2⟩
      refine ⟨S.star v, ?_, ?_⟩
      · rw [S.star_invol]; exact hv2
      · rw [S.star_invol]; exact hv1
    · rintro p q r hp - hr ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩
      obtain ⟨-, hp2⟩ := hp
      obtain ⟨-, hr2⟩ := hr
      have hp2' : p * p = p := hp2
      have hr2' : r * r = r := hr2
      have hv1' : S.star v * v = p := hv1
      have hv2' : v * S.star v = q := hv2
      have hw1' : S.star w * w = q := hw1
      have hw2' : w * S.star w = r := hw2
      refine ⟨w * v, ?_, ?_⟩
      · calc S.star (w * v) * (w * v) = S.star v * (S.star w * w) * v := by
              rw [st_mul]; noncomm_ring
          _ = S.star v * (v * S.star v) * v := by rw [hw1', hv2']
          _ = S.star v * v * (S.star v * v) := by noncomm_ring
          _ = p := by rw [hv1', hp2']
      · calc w * v * S.star (w * v) = w * (v * S.star v) * S.star w := by
              rw [st_mul]; noncomm_ring
          _ = w * (S.star w * w) * S.star w := by rw [hv2', hw1']
          _ = w * S.star w * (w * S.star w) := by noncomm_ring
          _ = r := by rw [hw2', hr2']
    · intro p q hp hq
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hq1, hq2⟩ := hq
      have hp2' : p * p = p := hp2
      have hq2' : q * q = q := hq2
      refine ⟨?_, ?_⟩
      · rw [hdiag, hstar]; simp [hp1, hq1, st_zero]
      · rw [hdiag, hmul]; simp [hp2', hq2']
    · rintro p₁ p₂ q₁ q₂ ⟨v₁, h11, h12⟩ ⟨v₂, h21, h22⟩
      have h11' : S.star v₁ * v₁ = p₁ := h11
      have h12' : v₁ * S.star v₁ = q₁ := h12
      have h21' : S.star v₂ * v₂ = p₂ := h21
      have h22' : v₂ * S.star v₂ = q₂ := h22
      refine ⟨⟨v₁, 0, 0, v₂⟩, ?_, ?_⟩
      · rw [hstar, hmul, hdiag]; simp [st_zero, h11', h21']
      · rw [hstar, hmul, hdiag]; simp [st_zero, h12', h22']
    · refine ⟨⟨?_, ?_⟩, fun p q => ⟨?_, fun hp hq => ?_⟩⟩
      · rw [hstar, hmul, hswap, hone]; simp [st_zero, st_one]
      · rw [hstar, hmul, hswap, hone]; simp [st_zero, st_one]
      · rw [hstar, hmul, hmul, hswap, hdiag, hdiag]; simp [st_zero, st_one]
      · obtain ⟨hp1, hp2⟩ := hp
        obtain ⟨hq1, hq2⟩ := hq
        have hp2' : p * p = p := hp2
        have hq2' : q * q = q := hq2
        refine ⟨⟨0, q, p, 0⟩, ?_, ?_⟩
        · rw [hstar, hmul, hdiag]; simp [st_zero, hp1, hq1, hp2', hq2']
        · rw [hstar, hmul, hdiag]; simp [st_zero, hp1, hq1, hp2', hq2']
  · intro K R half hh h10
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have hh' : half * (1 + 1) = 1 := hh
    have ext : ∀ a b c d a' b' c' d' : K, a = a' → b = b' → c = c' → d = d' →
        (⟨a, b, c, d⟩ : Mat2 K) = ⟨a', b', c', d'⟩ := by
      intro a b c d a' b' c' d' h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    have hmul : ∀ X Y : Mat2 K, (mat2StarRing (commStarRing R)).mul X Y =
        ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
          X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩ := fun _ _ => rfl
    have hstar : ∀ X : Mat2 K, (mat2StarRing (commStarRing R)).star X =
        ⟨X.a11, X.a21, X.a12, X.a22⟩ := fun _ => rfl
    have hadd : ∀ X Y : Mat2 K, (mat2StarRing (commStarRing R)).add X Y =
        ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩ := fun _ _ => rfl
    have hneg : ∀ X : Mat2 K, (mat2StarRing (commStarRing R)).neg X =
        ⟨-X.a11, -X.a12, -X.a21, -X.a22⟩ := fun _ => rfl
    have hone : (mat2StarRing (commStarRing R)).one = ⟨1, 0, 0, 1⟩ := rfl
    have A1 : (mat2StarRing (commStarRing R)).mul ⟨1, 1, 0, 0⟩ ⟨1, 1, 0, 0⟩ =
        (⟨1, 1, 0, 0⟩ : Mat2 K) := by
      rw [hmul]; dsimp only
      exact ext _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    have A2 : (mat2StarRing (commStarRing R)).star ⟨1, 1, 0, 0⟩ ≠ (⟨1, 1, 0, 0⟩ : Mat2 K) := by
      intro h
      exact h10 (congrArg Mat2.a12 h).symm
    have hZ : kaplanskyZ (mat2StarRing (commStarRing R)) ⟨1, 1, 0, 0⟩ =
        (⟨1 + 1, 0, 0, 1 + 1⟩ : Mat2 K) := by
      simp only [kaplanskyZ, hadd, hmul, hneg, hstar, hone]
      refine ext _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> ring
    have A3 : (mat2StarRing (commStarRing R)).mul
        (kaplanskyZ (mat2StarRing (commStarRing R)) ⟨1, 1, 0, 0⟩) ⟨half, 0, 0, half⟩ =
        (mat2StarRing (commStarRing R)).one := by
      rw [hZ, hmul, hone]; dsimp only
      refine ext _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · linear_combination hh'
      · ring
      · ring
      · linear_combination hh'
    have A4 : (mat2StarRing (commStarRing R)).mul ⟨half, 0, 0, half⟩
        (kaplanskyZ (mat2StarRing (commStarRing R)) ⟨1, 1, 0, 0⟩) =
        (mat2StarRing (commStarRing R)).one := by
      rw [hZ, hmul, hone]; dsimp only
      refine ext _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · linear_combination hh'
      · ring
      · ring
      · linear_combination hh'
    have A5 : (mat2StarRing (commStarRing R)).mul
        ((mat2StarRing (commStarRing R)).mul ⟨1, 1, 0, 0⟩
          ((mat2StarRing (commStarRing R)).star ⟨1, 1, 0, 0⟩)) ⟨half, 0, 0, half⟩ =
        (⟨1, 0, 0, 0⟩ : Mat2 K) := by
      rw [hstar, hmul, hmul]; dsimp only
      refine ext _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · linear_combination hh'
      · ring
      · ring
      · ring
    have A6 : (mat2StarRing (commStarRing R)).star ⟨1, 0, 0, 0⟩ = (⟨1, 0, 0, 0⟩ : Mat2 K) := rfl
    have A7 : (mat2StarRing (commStarRing R)).mul ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ =
        (⟨1, 0, 0, 0⟩ : Mat2 K) := by
      rw [hmul]; dsimp only
      exact ext _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    have A8 : (mat2StarRing (commStarRing R)).mul ⟨1, 0, 0, 0⟩ ⟨1, 1, 0, 0⟩ =
        (⟨1, 1, 0, 0⟩ : Mat2 K) := by
      rw [hmul]; dsimp only
      exact ext _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    have A9 : (mat2StarRing (commStarRing R)).mul ⟨1, 1, 0, 0⟩ ⟨1, 0, 0, 0⟩ =
        (⟨1, 0, 0, 0⟩ : Mat2 K) := by
      rw [hmul]; dsimp only
      exact ext _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    intro M e p zinv
    exact ⟨A1, A2, A3, A4, A5, And.intro A6 A7,
      Exists.intro (⟨1, 0, 0, 0⟩ : Mat2 K) (Exists.intro (⟨1, 1, 0, 0⟩ : Mat2 K) ⟨A8, A9⟩)⟩
