import OMAStatements.S_mo_323635

-- Crux:
-- ∀ (n : ℕ), 2 ≤ n → n % 2 = 0 → ∀ (k : ℕ),
--   HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2).

open OMA.S_mo_323635

private theorem modTwo_kernel {n : ℕ} [NeZero n] (hd : 2 ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod 2) x = 0 ↔ ∃ t : ZMod n, 2 * t = x := by
  constructor
  · intro hx
    have hv : (x.val : ZMod 2) = 0 := by
      rwa [← map_natCast (ZMod.castHom hd (ZMod 2)), ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero (show x.val % 2 = 0 by
      rw [← ZMod.val_natCast, hv]
      rfl)
    refine ⟨(a : ZMod n), ?_⟩
    rw [← Nat.cast_two, ← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]
  · rintro ⟨t, ht⟩
    rw [← ht, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem castHalf_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (↑(n / 2) : ZMod n) ≠ 0 := by
  intro hz
  have hv := (ZMod.val_eq_zero (↑(n / 2) : ZMod n)).mpr hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem two_mul_castHalf {n : ℕ} (he : n % 2 = 0) :
    (2 : ZMod n) * (↑(n / 2) : ZMod n) = 0 := by
  rw [← Nat.cast_two, ← Nat.cast_mul, show 2 * (n / 2) = n by omega, ZMod.natCast_self]

private theorem two_torsion {n : ℕ} [NeZero n] (x : ZMod n) (hx : 2 * x = 0) :
    x = 0 ∨ x = (↑(n / 2) : ZMod n) := by
  have ht : (x.val + x.val) % n = 0 := by
    rw [← ZMod.val_add, ← two_mul, hx]
    exact (ZMod.val_eq_zero _).mpr rfl
  have hv := ZMod.val_lt x
  have he : x.val = 0 ∨ x.val = n / 2 := by
    by_cases hs : x.val + x.val < n
    · rw [Nat.mod_eq_of_lt hs] at ht
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      omega
  rcases he with he | he
  · exact Or.inl ((ZMod.val_eq_zero x).mp he)
  · exact Or.inr (by rw [← he, ZMod.natCast_zmod_val])

private def torsionToTwo {n : ℕ} (x : ZMod n) : ZMod 2 :=
  if x = 0 then 0 else 1

private theorem torsionToTwo_add {n : ℕ} [NeZero n] (x y : ZMod n)
    (hx : 2 * x = 0) (hy : 2 * y = 0) :
    torsionToTwo (x + y) = torsionToTwo x + torsionToTwo y := by
  by_cases hx0 : x = 0
  · simp [hx0, torsionToTwo]
  by_cases hy0 : y = 0
  · simp [hy0, torsionToTwo]
  have hxy := ((two_torsion x hx).resolve_left hx0).trans
    ((two_torsion y hy).resolve_left hy0).symm
  have hsum : x + y = 0 := by rwa [← hxy, ← two_mul]
  simp [torsionToTwo, hx0, hy0, hsum, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem torsionToTwo_surjective {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (he : n % 2 = 0) (a : ZMod 2) :
    ∃ x : ZMod n, 2 * x = 0 ∧ torsionToTwo x = a := by
  have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases ha a with rfl | rfl
  · exact ⟨0, mul_zero _, by simp [torsionToTwo]⟩
  · refine ⟨(↑(n / 2) : ZMod n), two_mul_castHalf he, ?_⟩
    simp [torsionToTwo, castHalf_ne_zero hn]

private theorem gaussian_deriv {n : ℕ} (x : ZMod n × ZMod n) :
    (quadDerivMul 0 1 n).toFun x = (-(2 * x.2), 2 * x.1) := by
  simp [quadDerivMul, zmodSqAb]

private theorem quad_d_even {p q : ℤ} {n k : ℕ}
    (hk : k % 2 = 0) (x : ((hochschildQuad p q n).obj (k + 1)).Carrier) :
    ((hochschildQuad p q n).d k).toFun x = ((hochschildQuad p q n).obj k).zero := by
  unfold hochschildQuad
  dsimp only
  rw [if_pos hk]

private theorem quad_d_odd {p q : ℤ} {n k : ℕ}
    (hk : k % 2 ≠ 0) (x : ((hochschildQuad p q n).obj (k + 1)).Carrier) :
    ((hochschildQuad p q n).d k).toFun x = (quadDerivMul p q n).toFun x := by
  unfold hochschildQuad
  dsimp only
  rw [if_neg hk]

private theorem gaussian_d_odd {n k : ℕ} (hk : k % 2 ≠ 0)
    (x : ((hochschildQuad 0 1 n).obj (k + 1)).Carrier) :
    ((hochschildQuad 0 1 n).d k).toFun x = (-(2 * x.2), 2 * x.1) :=
  (quad_d_odd hk x).trans (gaussian_deriv x)

private theorem gaussian_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (k : ℕ) :
    HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2) := by
  letI : NeZero n := ⟨by omega⟩
  by_cases hk : k % 2 = 0
  · have hk' : (k + 1) % 2 ≠ 0 := by omega
    simp only [HomologySuccIso, quad_d_even hk, gaussian_d_odd hk']
    dsimp only [hochschildQuad, zmodSqAb]
    let hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
    let f := ZMod.castHom hd (ZMod 2)
    refine ⟨fun x => (f x.1, f x.2), ?_, ?_, ?_⟩
    · intro x y _ _
      exact Prod.ext (map_add f x.1 y.1) (map_add f x.2 y.2)
    · intro h
      obtain ⟨a, ha⟩ := ZMod.castHom_surjective hd h.1
      obtain ⟨b, hb⟩ := ZMod.castHom_surjective hd h.2
      exact ⟨(a, b), True.intro, Prod.ext ha hb⟩
    · intro z _
      constructor
      · intro hz
        obtain ⟨a, ha⟩ := (modTwo_kernel hd z.1).mp (congrArg Prod.fst hz)
        obtain ⟨b, hb⟩ := (modTwo_kernel hd z.2).mp (congrArg Prod.snd hz)
        exact ⟨(b, -a), Prod.ext (by simp [ha]) hb⟩
      · rintro ⟨b, hb⟩
        apply Prod.ext
        · apply (modTwo_kernel hd z.1).mpr
          exact ⟨-b.2, by simpa using congrArg Prod.fst hb⟩
        · exact (modTwo_kernel hd z.2).mpr ⟨b.1, congrArg Prod.snd hb⟩
  · have hk' : (k + 1) % 2 = 0 := by omega
    simp only [HomologySuccIso, gaussian_d_odd hk, quad_d_even hk']
    dsimp only [hochschildQuad, zmodSqAb]
    simp only [Prod.mk.injEq, neg_eq_zero]
    refine ⟨fun x => (torsionToTwo x.1, torsionToTwo x.2), ?_, ?_, ?_⟩
    · intro x y hx hy
      exact Prod.ext (torsionToTwo_add _ _ hx.2 hy.2) (torsionToTwo_add _ _ hx.1 hy.1)
    · intro h
      obtain ⟨a, ha, hfa⟩ := torsionToTwo_surjective hn he h.1
      obtain ⟨b, hb, hfb⟩ := torsionToTwo_surjective hn he h.2
      exact ⟨(a, b), ⟨hb, ha⟩, Prod.ext hfa hfb⟩
    · intro z _
      constructor
      · intro hz
        have hzero (x : ZMod n) (hx : torsionToTwo x = 0) : x = 0 := by
          by_contra hx0
          simp [torsionToTwo, hx0] at hx
        exact ⟨(0, 0), Prod.ext (hzero _ (congrArg Prod.fst hz)).symm
          (hzero _ (congrArg Prod.snd hz)).symm⟩
      · rintro ⟨_, rfl⟩
        simp [torsionToTwo]

private theorem homology_zero_of_d_zero (C : ChainCpx)
    (h : ∀ x, (C.d 0).toFun x = (C.obj 0).zero) :
    Homology0Iso C (C.obj 0) := by
  refine ⟨⟨id, fun _ _ => rfl⟩, fun x => ⟨x, rfl⟩, ?_⟩
  intro z
  change z = (C.obj 0).zero ↔ _
  constructor
  · intro hz
    exact ⟨(C.obj 1).zero, (h _).trans hz.symm⟩
  · rintro ⟨b, rfl⟩
    exact h b

private theorem hochschildZ_homology_zero (n : ℕ) :
    Homology0Iso (hochschildZ n) (zmodAb n) :=
  homology_zero_of_d_zero (hochschildZ n) fun _ => rfl

private theorem hochschildZ_exact (n k : ℕ) : IsExactAt (hochschildZ n) k := by
  unfold IsExactAt hochschildZ
  dsimp only
  by_cases hk : k % 2 = 0
  · have hk' : (k + 1) % 2 ≠ 0 := by omega
    rw [if_neg hk']
    exact fun x _ => ⟨x, rfl⟩
  · have hk' : (k + 1) % 2 = 0 := by omega
    rw [if_neg hk, if_pos hk']
    exact fun _ hx => ⟨(zmodAb n).zero, hx.symm⟩

private theorem quadEnvMu_surjective (p q : ℤ) :
    Function.Surjective (quadEnvMu p q).toFun := by
  rintro ⟨a, b⟩
  refine ⟨(a, b, 0, 0), ?_⟩
  simp [quadEnvMu, quadRingAb, quadEnvAb]

private theorem quadEnvMulU_preimage (p q : ℤ) (w : quadEnvAb.Carrier)
    (ha : w.1 = q * w.2.2.2) (hb : w.2.1 + w.2.2.1 = p * w.2.2.2) :
    ∃ x : quadEnvAb.Carrier, (quadEnvMulU p q).toFun x = w := by
  refine ⟨(w.2.1, 0, w.2.2.2, 0), ?_⟩
  apply Prod.ext
  · simpa [quadEnvMulU, quadEnvAb] using ha.symm
  apply Prod.ext
  · simp [quadEnvMulU, quadEnvAb]
  apply Prod.ext
  · dsimp [quadEnvMulU]
    omega
  · simp [quadEnvMulU, quadEnvAb]

private theorem quadEnvMu_exact (p q : ℤ) (w : quadEnvAb.Carrier)
    (hw : (quadEnvMu p q).toFun w = quadRingAb.zero) :
    ∃ x : quadEnvAb.Carrier, (quadEnvMulU p q).toFun x = w := by
  have ha := congrArg Prod.fst hw
  have hb := congrArg Prod.snd hw
  dsimp only [quadEnvMu, quadRingAb] at ha hb
  exact quadEnvMulU_preimage p q w (by omega) (by omega)

private theorem quadEnvMulV_exact (p q : ℤ) (w : quadEnvAb.Carrier)
    (hw : (quadEnvMulV p q).toFun w = quadEnvAb.zero) :
    ∃ x : quadEnvAb.Carrier, (quadEnvMulU p q).toFun x = w := by
  have ha := congrArg (fun z : quadEnvAb.Carrier => z.2.1) hw
  have hb := congrArg (fun z : quadEnvAb.Carrier => z.2.2.2) hw
  dsimp only [quadEnvMulV, quadEnvAb] at ha hb
  exact quadEnvMulU_preimage p q w (by omega) (by omega)

private theorem quadEnvMulU_exact (p q : ℤ) (w : quadEnvAb.Carrier)
    (hw : (quadEnvMulU p q).toFun w = quadEnvAb.zero) :
    ∃ x : quadEnvAb.Carrier, (quadEnvMulV p q).toFun x = w := by
  have ha := congrArg (fun z : quadEnvAb.Carrier => z.2.1) hw
  have hb := congrArg (fun z : quadEnvAb.Carrier => z.2.2.2) hw
  dsimp only [quadEnvMulU, quadEnvAb] at ha hb
  refine ⟨(w.2.1, w.2.2.2, 0, 0), ?_⟩
  apply Prod.ext
  · dsimp [quadEnvMulV]
    omega
  apply Prod.ext
  · simp [quadEnvMulV, quadEnvAb]
  apply Prod.ext
  · dsimp [quadEnvMulV]
    omega
  · simp [quadEnvMulV, quadEnvAb]

private theorem quadFreeRes_exact (p q : ℤ) (k : ℕ) :
    IsExactAt (quadFreeRes p q) k := by
  cases k with
  | zero => exact quadEnvMu_exact p q
  | succ k =>
    unfold IsExactAt quadFreeRes
    dsimp only
    by_cases hk : k % 2 = 0
    · have hk' : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos hk, if_neg hk']
      exact quadEnvMulU_exact p q
    · have hk' : (k + 1) % 2 = 0 := by omega
      rw [if_neg hk, if_pos hk']
      exact quadEnvMulV_exact p q

private theorem quadDerivMul_square (p q : ℤ) (n : ℕ) (x : (zmodSqAb n).Carrier) :
    let f := (quadDerivMul p q n).toFun
    let disc := ((p ^ 2 - 4 * q : ℤ) : ZMod n)
    f (f x) = (disc * x.1, disc * x.2) := by
  dsimp [quadDerivMul, zmodSqAb]
  push_cast
  apply Prod.ext <;> ring

private theorem quadDerivMul_bijective (p q : ℤ) (n : ℕ)
    (hg : Int.gcd (p ^ 2 - 4 * q) n = 1) :
    Function.Bijective (quadDerivMul p q n).toFun := by
  let δ := p ^ 2 - 4 * q
  let c : ZMod n := (Int.gcdA δ n : ℤ)
  have hc : (δ : ZMod n) * c = 1 := by
    have h := Int.gcd_eq_gcd_ab δ (n : ℤ)
    have hg' : Int.gcd δ n = 1 := hg
    rw [hg'] at h
    have hcast := congrArg (fun x : ℤ => (x : ZMod n)) h.symm
    simpa only [c, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one,
      ZMod.natCast_self, zero_mul, add_zero] using hcast
  have cancel (a b : ZMod n) (hab : (δ : ZMod n) * a = (δ : ZMod n) * b) :
      a = b := by
    have hc' : c * (δ : ZMod n) = 1 := (mul_comm _ _).trans hc
    simpa only [← mul_assoc, hc', one_mul] using congrArg (fun x => c * x) hab
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg (quadDerivMul p q n).toFun hxy
    rw [quadDerivMul_square, quadDerivMul_square] at h
    exact Prod.ext (cancel _ _ (congrArg Prod.fst h)) (cancel _ _ (congrArg Prod.snd h))
  · intro x
    let y : (zmodSqAb n).Carrier := (c * x.1, c * x.2)
    refine ⟨(quadDerivMul p q n).toFun y, (quadDerivMul_square p q n y).trans ?_⟩
    apply Prod.ext <;> change (δ : ZMod n) * (c * _) = _ <;> rw [← mul_assoc, hc, one_mul]

private theorem hochschildQuad_homology_zero (p q : ℤ) (n : ℕ) :
    Homology0Iso (hochschildQuad p q n) (zmodSqAb n) :=
  homology_zero_of_d_zero (hochschildQuad p q n) fun _ => rfl

private theorem hochschildQuad_exact (p q : ℤ) (n : ℕ)
    (hg : Int.gcd (p ^ 2 - 4 * q) n = 1) (k : ℕ) :
    IsExactAt (hochschildQuad p q n) k := by
  obtain ⟨hinj, hsurj⟩ := quadDerivMul_bijective p q n hg
  by_cases hk : k % 2 = 0
  · have hk' : (k + 1) % 2 ≠ 0 := by omega
    intro x _
    obtain ⟨y, hy⟩ := hsurj x
    exact ⟨y, (quad_d_odd hk' y).trans hy⟩
  · have hk' : (k + 1) % 2 = 0 := by omega
    intro x hx
    rw [quad_d_odd hk] at hx
    have hzero : (quadDerivMul p q n).toFun (zmodSqAb n).zero = (zmodSqAb n).zero := by
      change (_, _) = ((0, 0) : ZMod n × ZMod n)
      simp [quadDerivMul, zmodSqAb]
    have hx0 : x = (zmodSqAb n).zero := hinj (hx.trans hzero.symm)
    refine ⟨(zmodSqAb n).zero, ?_⟩
    exact (quad_d_even hk' _).trans hx0.symm

private theorem gaussian_odd (n : ℕ) (ho : n % 2 = 1) (k : ℕ) :
    IsExactAt (hochschildQuad 0 1 n) k := by
  have htwo : Nat.Coprime 2 n := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)
  have hfour : Nat.Coprime 4 n := htwo.pow_left 2
  apply hochschildQuad_exact
  rw [Int.gcd_eq_natAbs]
  simpa using hfour

theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _
    exact ⟨hochschildZ_homology_zero n, hochschildZ_exact n⟩
  · intro p q
    exact ⟨quadEnvMu_surjective p q, quadFreeRes_exact p q⟩
  · intro p q n _
    exact ⟨hochschildQuad_homology_zero p q n, hochschildQuad_exact p q n⟩
  · intro n hn
    exact ⟨gaussian_odd n, gaussian_even n hn⟩
