import OMAStatements.S_mo_323635

namespace OMA.P_mo_323635

open OMA.S_mo_323635

/-! ### Part 1: HH_*(ℤ, ℤ/nℤ) -/

private lemma part1 (n : ℕ) (_hn : 2 ≤ n) :
    Homology0Iso (hochschildZ n) (zmodAb n) ∧
    ∀ k : ℕ, IsExactAt (hochschildZ n) k := by
  constructor
  · refine ⟨{ toFun := fun x => x, map_add := fun _ _ => rfl }, fun h => ⟨h, rfl⟩, ?_⟩
    intro z
    dsimp only [hochschildZ, zmodAb]
    simp only [Nat.zero_mod, ite_true]
    constructor
    · intro hz; exact ⟨0, hz.symm⟩
    · rintro ⟨_, hb⟩; exact hb.symm
  · intro k x hx
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      refine ⟨x, ?_⟩
      dsimp only [hochschildZ]
      rw [if_neg hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      dsimp only [hochschildZ] at hx
      rw [if_neg hk] at hx
      refine ⟨(0 : ZMod n), ?_⟩
      dsimp only [hochschildZ]
      rw [if_pos hk1]
      exact hx.symm

/-! ### Part 2: Exactness of the 2-periodic free A_{p,q}^e-resolution -/

private lemma part2 (p q : ℤ) :
    (∀ y : quadRingAb.Carrier, ∃ x : quadEnvAb.Carrier, (quadEnvMu p q).toFun x = y) ∧
    ∀ k : ℕ, IsExactAt (quadFreeRes p q) k := by
  constructor
  · rintro ⟨r, s⟩
    refine ⟨(r, s, 0, 0), ?_⟩
    dsimp only [quadEnvMu]
    apply Prod.ext <;> ring
  · intro k x hx
    cases k with
    | zero =>
      rcases x with ⟨a, b, c, d⟩
      dsimp only [quadFreeRes, quadEnvMu, quadRingAb] at hx
      have h1 : a - q * d = 0 := congrArg Prod.fst hx
      have h2 : b + c - p * d = 0 := congrArg Prod.snd hx
      refine ⟨(b, 0, d, 0), ?_⟩
      dsimp only [quadFreeRes, quadEnvMulU]
      simp only [ite_true]
      apply Prod.ext; · dsimp only; omega
      apply Prod.ext; · dsimp only; ring
      apply Prod.ext; · dsimp only; omega
      dsimp only; ring
    | succ m =>
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        rcases x with ⟨a, b, c, d⟩
        dsimp only [quadFreeRes] at hx
        rw [if_pos hm] at hx
        dsimp only [quadEnvMulU, quadEnvAb] at hx
        have h2 : a - p * b + q * d = 0 := congrArg (fun t => t.2.1) hx
        have h4 : -b + c = 0 := congrArg (fun t => t.2.2.2) hx
        refine ⟨(b, d, 0, 0), ?_⟩
        dsimp only [quadFreeRes]
        rw [if_neg hm1]
        dsimp only [quadEnvMulV]
        apply Prod.ext; · dsimp only; omega
        apply Prod.ext; · dsimp only; omega
        apply Prod.ext; · dsimp only; omega
        dsimp only; omega
      · have hm1 : (m + 1) % 2 = 0 := by omega
        rcases x with ⟨a, b, c, d⟩
        dsimp only [quadFreeRes] at hx
        rw [if_neg hm] at hx
        dsimp only [quadEnvMulV, quadEnvAb] at hx
        have h2 : a - q * d = 0 := congrArg (fun t => t.2.1) hx
        have h4 : b + c - p * d = 0 := congrArg (fun t => t.2.2.2) hx
        refine ⟨(b, 0, d, 0), ?_⟩
        dsimp only [quadFreeRes]
        rw [if_pos hm1]
        dsimp only [quadEnvMulU]
        apply Prod.ext; · dsimp only; omega
        apply Prod.ext; · dsimp only; omega
        apply Prod.ext; · dsimp only; omega
        dsimp only; omega

/-! ### Part 3: HH_0 and Unramified Vanishing Criterion gcd(p² - 4q, n) = 1 -/

private lemma quadDerivMul_sq (p q : ℤ) (n : ℕ) (w : ZMod n × ZMod n) :
    (quadDerivMul p q n).toFun ((quadDerivMul p q n).toFun w) =
    (((p ^ 2 - 4 * q : ℤ) : ZMod n) * w.1, ((p ^ 2 - 4 * q : ℤ) : ZMod n) * w.2) := by
  dsimp only [quadDerivMul]
  push_cast
  apply Prod.ext <;> ring

private lemma bezout_zmod_unit (d : ℤ) (n : ℕ) (hg : Int.gcd d n = 1) :
    ∃ s : ZMod n, (d : ZMod n) * s = 1 := by
  have hbez := Int.gcd_eq_gcd_ab d (n : ℤ)
  have hg1 : (Int.gcd d (n : ℤ) : ℤ) = 1 := by exact_mod_cast hg
  rw [hg1] at hbez
  refine ⟨(Int.gcdA d (n : ℤ) : ZMod n), ?_⟩
  have hcast : ((1 : ℤ) : ZMod n) =
      ((d * Int.gcdA d (n : ℤ) + (n : ℤ) * Int.gcdB d (n : ℤ) : ℤ) : ZMod n) :=
    congrArg (fun z : ℤ => (z : ZMod n)) hbez
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast.symm

private lemma part3 (p q : ℤ) (n : ℕ) (_hn : 2 ≤ n) :
    Homology0Iso (hochschildQuad p q n) (zmodSqAb n) ∧
    (Int.gcd (p ^ 2 - 4 * q) n = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad p q n) k) := by
  constructor
  · refine ⟨{ toFun := fun x => x, map_add := fun _ _ => rfl }, fun h => ⟨h, rfl⟩, ?_⟩
    intro z
    dsimp only [hochschildQuad, zmodSqAb]
    simp only [Nat.zero_mod]
    constructor
    · intro hz; exact ⟨(0, 0), hz.symm⟩
    · rintro ⟨_, hb⟩; exact hb.symm
  · intro hg k x hx
    rcases bezout_zmod_unit (p ^ 2 - 4 * q) n hg with ⟨s, hs⟩
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      let mx := (quadDerivMul p q n).toFun x
      refine ⟨(s * mx.1, s * mx.2), ?_⟩
      dsimp only [hochschildQuad]
      rw [if_neg hk1]
      have hscale : (quadDerivMul p q n).toFun (s * mx.1, s * mx.2) =
          (s * ((quadDerivMul p q n).toFun mx).1, s * ((quadDerivMul p q n).toFun mx).2) := by
        dsimp only [quadDerivMul]; apply Prod.ext <;> ring
      rw [hscale]
      have hsq := quadDerivMul_sq p q n x
      dsimp only [mx]
      rw [hsq]
      apply Prod.ext
      · calc s * (((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.1)
            = (((p ^ 2 - 4 * q : ℤ) : ZMod n) * s) * x.1 := by ring
          _ = 1 * x.1 := by rw [hs]
          _ = x.1 := one_mul _
      · calc s * (((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.2)
            = (((p ^ 2 - 4 * q : ℤ) : ZMod n) * s) * x.2 := by ring
          _ = 1 * x.2 := by rw [hs]
          _ = x.2 := one_mul _
    · have hk1 : (k + 1) % 2 = 0 := by omega
      dsimp only [hochschildQuad] at hx
      rw [if_neg hk] at hx
      have hsq := quadDerivMul_sq p q n x
      rw [hx] at hsq
      have hm0 : (quadDerivMul p q n).toFun (zmodSqAb n).zero = (0, 0) := by
        dsimp only [quadDerivMul, zmodSqAb]; apply Prod.ext <;> ring
      rw [hm0] at hsq
      have hx1 : x.1 = 0 := by
        have h1 : ((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.1 = 0 := (congrArg Prod.fst hsq).symm
        calc x.1 = 1 * x.1 := (one_mul _).symm
          _ = (((p ^ 2 - 4 * q : ℤ) : ZMod n) * s) * x.1 := by rw [hs]
          _ = s * (((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.1) := by ring
          _ = s * 0 := by rw [h1]
          _ = 0 := mul_zero _
      have hx2 : x.2 = 0 := by
        have h2 : ((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.2 = 0 := (congrArg Prod.snd hsq).symm
        calc x.2 = 1 * x.2 := (one_mul _).symm
          _ = (((p ^ 2 - 4 * q : ℤ) : ZMod n) * s) * x.2 := by rw [hs]
          _ = s * (((p ^ 2 - 4 * q : ℤ) : ZMod n) * x.2) := by ring
          _ = s * 0 := by rw [h2]
          _ = 0 := mul_zero _
      refine ⟨(0, 0), ?_⟩
      dsimp only [hochschildQuad]
      rw [if_pos hk1]
      apply Prod.ext <;> [exact hx1.symm; exact hx2.symm]

/-! ### Part 4: Complete Dichotomy for Gaussian Integers ℤ[i] = A_{0,1} -/

private lemma zmod_parity_add {n : ℕ} [NeZero n] (heven : n % 2 = 0) (x y : ZMod n) :
    (((x + y).val : ℕ) : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := by
  rw [ZMod.val_add]
  have hmod : ((x.val + y.val) % n) % 2 = (x.val + y.val) % 2 := by
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    exact Nat.mod_mod_of_dvd (x.val + y.val) hdvd
  have h1 : (((x.val + y.val) % n : ℕ) : ZMod 2) = (((x.val + y.val) : ℕ) : ZMod 2) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (x.val + y.val), hmod]
  rw [h1]
  push_cast
  rfl

private lemma zmod_parity_two_mul {n : ℕ} [NeZero n] (heven : n % 2 = 0) (a : ZMod n) :
    (((2 * a).val : ℕ) : ZMod 2) = 0 := by
  have h2 : (2 : ZMod n) * a = a + a := by ring
  rw [h2, zmod_parity_add heven]
  have hchar : (a.val : ZMod 2) + (a.val : ZMod 2) = (2 : ZMod 2) * (a.val : ZMod 2) := by ring
  rw [hchar]
  have h20 : (2 : ZMod 2) = 0 := by decide
  rw [h20, zero_mul]

private lemma zmod_parity_neg_two_mul {n : ℕ} [NeZero n] (heven : n % 2 = 0) (a : ZMod n) :
    (((-2 * a).val : ℕ) : ZMod 2) = 0 := by
  have h : (-2 : ZMod n) * a = (2 : ZMod n) * (-a) := by ring
  rw [h]
  exact zmod_parity_two_mul heven (-a)

private lemma zmod_two_mul_eq_zero_iff {n : ℕ} [NeZero n] (heven : n % 2 = 0)
    (x : ZMod n) : (2 : ZMod n) * x = 0 ↔ x.val = 0 ∨ x.val = n / 2 := by
  have h2x : (2 : ZMod n) * x = (((2 * x.val : ℕ) : ZMod n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h2x, ZMod.natCast_eq_zero_iff]
  have hlt : x.val < n := ZMod.val_lt x
  constructor
  · rintro ⟨q, hq⟩
    have hqlt : q < 2 := by
      by_contra hge
      have : 2 * n ≤ n * q := by
        have h1 : 2 ≤ q := by omega
        calc 2 * n = n * 2 := Nat.mul_comm 2 n
          _ ≤ n * q := Nat.mul_le_mul_left n h1
      omega
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · left; omega
    · right; omega
  · rintro (h0 | hm)
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩

private lemma part4 (n : ℕ) (hn : 2 ≤ n) :
    (n % 2 = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad 0 1 n) k) ∧
    (n % 2 = 0 → ∀ k : ℕ, HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2)) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hodd
    have hg : Int.gcd ((0 : ℤ) ^ 2 - 4 * 1) n = 1 := by
      have h4 : ((0 : ℤ) ^ 2 - 4 * 1).natAbs = 4 := by decide
      change Nat.gcd ((0 : ℤ) ^ 2 - 4 * 1).natAbs n = 1
      rw [h4]
      have hcop : Nat.Coprime 4 n := by
        have h2 : Nat.Coprime 2 n := by
          have hndvd : ¬ (2 ∣ n) := fun ⟨r, hr⟩ => by omega
          exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd
        have : (4 : ℕ) = 2 * 2 := rfl
        rw [this]
        exact h2.mul_left h2
      exact hcop
    exact (part3 0 1 n hn).2 hg
  · intro heven k
    have hm_pos : 0 < n / 2 := by omega
    have h2m : 2 * (n / 2) = n := by omega
    by_cases hk : k % 2 = 0
    · -- Odd degree k + 1: H_{k+1} = (ZMod n)² / im(quadDerivMul 0 1 n) ≅ (ZMod 2)²
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      let π : ZMod n × ZMod n → ZMod 2 × ZMod 2 :=
        fun z => ((z.1.val : ZMod 2), (z.2.val : ZMod 2))
      refine ⟨π, ?_, ?_, ?_⟩
      · intro x y _ _
        dsimp only [π, hochschildQuad, zmodSqAb]
        apply Prod.ext
        · exact zmod_parity_add heven x.1 y.1
        · exact zmod_parity_add heven x.2 y.2
      · rintro ⟨u, v⟩
        refine ⟨((u.val : ZMod n), (v.val : ZMod n)), ?_, ?_⟩
        · dsimp only [hochschildQuad]; rw [if_pos hk]
        · dsimp only [π]
          have hu : u.val < n := lt_of_lt_of_le (ZMod.val_lt u) hn
          have hv : v.val < n := lt_of_lt_of_le (ZMod.val_lt v) hn
          rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      · rintro ⟨x, y⟩ _
        dsimp only [π, hochschildQuad]
        rw [if_neg hk1]
        dsimp only [quadDerivMul, zmodSqAb]
        simp only [Int.cast_zero, Int.cast_one]
        constructor
        · intro h0
          have hx0 : (x.val : ZMod 2) = 0 := congrArg Prod.fst h0
          have hy0 : (y.val : ZMod 2) = 0 := congrArg Prod.snd h0
          have hx2 : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hx0
          have hy2 : 2 ∣ y.val := (ZMod.natCast_eq_zero_iff y.val 2).mp hy0
          rcases hx2 with ⟨rx, hrx⟩
          rcases hy2 with ⟨ry, hry⟩
          refine ⟨((ry : ZMod n), -(rx : ZMod n)), ?_⟩
          apply Prod.ext
          · dsimp only
            have : (0 : ZMod n) * (ry : ZMod n) - (2 * 1 : ZMod n) * -(rx : ZMod n) =
                (((2 * rx : ℕ) : ZMod n)) := by push_cast; ring
            rw [this, ← hrx, ZMod.natCast_zmod_val]
          · dsimp only
            have : (2 : ZMod n) * (ry : ZMod n) - (0 : ZMod n) * -(rx : ZMod n) =
                (((2 * ry : ℕ) : ZMod n)) := by push_cast; ring
            rw [this, ← hry, ZMod.natCast_zmod_val]
        · rintro ⟨⟨a, b⟩, hab⟩
          have hx : x = (-2 : ZMod n) * b := by
            have h1 := congrArg Prod.fst hab
            dsimp only at h1
            calc x = (0 : ZMod n) * a - (2 * 1 : ZMod n) * b := h1.symm
              _ = (-2 : ZMod n) * b := by ring
          have hy : y = (2 : ZMod n) * a := by
            have h2 := congrArg Prod.snd hab
            dsimp only at h2
            calc y = (2 : ZMod n) * a - (0 : ZMod n) * b := h2.symm
              _ = (2 : ZMod n) * a := by ring
          rw [hx, hy]
          apply Prod.ext
          · exact zmod_parity_neg_two_mul heven b
          · exact zmod_parity_two_mul heven a
    · -- Even degree k + 1: H_{k+1} = ker(quadDerivMul 0 1 n) ≅ (ZMod 2)²
      have hk1 : (k + 1) % 2 = 0 := by omega
      let m : ℕ := n / 2
      let π : ZMod n × ZMod n → ZMod 2 × ZMod 2 :=
        fun z => (((z.1.val / m : ℕ) : ZMod 2), ((z.2.val / m : ℕ) : ZMod 2))
      have hker_iff : ∀ z : ZMod n × ZMod n,
          ((hochschildQuad 0 1 n).d k).toFun z = (zmodSqAb n).zero ↔
          (z.1.val = 0 ∨ z.1.val = m) ∧ (z.2.val = 0 ∨ z.2.val = m) := by
        intro z
        dsimp only [hochschildQuad]
        rw [if_neg hk]
        dsimp only [quadDerivMul, zmodSqAb]
        simp only [Int.cast_zero, Int.cast_one]
        have h1 : (0 : ZMod n) * z.1 - (2 * 1 : ZMod n) * z.2 = -((2 : ZMod n) * z.2) := by ring
        have h2 : (2 : ZMod n) * z.1 - (0 : ZMod n) * z.2 = (2 : ZMod n) * z.1 := by ring
        rw [h1, h2]
        constructor
        · intro hz
          have hf : -((2 : ZMod n) * z.2) = 0 := congrArg Prod.fst hz
          have hs : (2 : ZMod n) * z.1 = 0 := congrArg Prod.snd hz
          have hf' : (2 : ZMod n) * z.2 = 0 := by
            calc (2 : ZMod n) * z.2 = -(-((2 : ZMod n) * z.2)) := by ring
              _ = -0 := by rw [hf]
              _ = 0 := by ring
          exact ⟨(zmod_two_mul_eq_zero_iff heven z.1).mp hs,
                 (zmod_two_mul_eq_zero_iff heven z.2).mp hf'⟩
        · rintro ⟨hz1, hz2⟩
          have hs := (zmod_two_mul_eq_zero_iff heven z.1).mpr hz1
          have hf := (zmod_two_mul_eq_zero_iff heven z.2).mpr hz2
          apply Prod.ext
          · rw [hf]; ring
          · exact hs
      have hadd_half : ∀ a b : ZMod n,
          (a.val = 0 ∨ a.val = m) → (b.val = 0 ∨ b.val = m) →
          (((a + b).val / m : ℕ) : ZMod 2) = ((a.val / m : ℕ) : ZMod 2) + ((b.val / m : ℕ) : ZMod 2) := by
        intro a b ha hb
        rw [ZMod.val_add]
        rcases ha with ha0 | ham <;> rcases hb with hb0 | hbm
        · rw [ha0, hb0]; simp
        · rw [ha0, hbm]
          have hlt : 0 + m < n := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.zero_add, Nat.zero_div, Nat.div_self hm_pos]
          simp
        · rw [ham, hb0]
          have hlt : m + 0 < n := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_zero, Nat.zero_div, Nat.div_self hm_pos]
          simp
        · rw [ham, hbm]
          have hsum : m + m = n := by omega
          rw [hsum, Nat.mod_self, Nat.zero_div, Nat.div_self hm_pos]
          decide
      refine ⟨π, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hx' := (hker_iff x).mp hx
        have hy' := (hker_iff y).mp hy
        dsimp only [π, hochschildQuad, zmodSqAb]
        apply Prod.ext
        · exact hadd_half x.1 y.1 hx'.1 hy'.1
        · exact hadd_half x.2 y.2 hx'.2 hy'.2
      · rintro ⟨u, v⟩
        let z : ZMod n × ZMod n := (((u.val * m : ℕ) : ZMod n), ((v.val * m : ℕ) : ZMod n))
        have hu_lt : u.val * m < n := by
          have := ZMod.val_lt u
          have : u.val = 0 ∨ u.val = 1 := by omega
          rcases this with h | h <;> (rw [h]; dsimp only [m]; omega)
        have hv_lt : v.val * m < n := by
          have := ZMod.val_lt v
          have : v.val = 0 ∨ v.val = 1 := by omega
          rcases this with h | h <;> (rw [h]; dsimp only [m]; omega)
        have hz1 : z.1.val = u.val * m := ZMod.val_natCast_of_lt hu_lt
        have hz2 : z.2.val = v.val * m := ZMod.val_natCast_of_lt hv_lt
        refine ⟨z, (hker_iff z).mpr ?_, ?_⟩
        · have hu01 : u.val = 0 ∨ u.val = 1 := by have := ZMod.val_lt u; omega
          have hv01 : v.val = 0 ∨ v.val = 1 := by have := ZMod.val_lt v; omega
          constructor
          · rcases hu01 with h | h
            · left; rw [hz1, h]; omega
            · right; rw [hz1, h]; omega
          · rcases hv01 with h | h
            · left; rw [hz2, h]; omega
            · right; rw [hz2, h]; omega
        · dsimp only [π]
          rw [hz1, hz2, Nat.mul_div_cancel _ hm_pos, Nat.mul_div_cancel _ hm_pos,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      · intro z hz
        have hz' := (hker_iff z).mp hz
        dsimp only [π, hochschildQuad]
        rw [if_pos hk1]
        dsimp only [zmodSqAb]
        constructor
        · intro h0
          have h1 : ((z.1.val / m : ℕ) : ZMod 2) = 0 := congrArg Prod.fst h0
          have h2 : ((z.2.val / m : ℕ) : ZMod 2) = 0 := congrArg Prod.snd h0
          have hz10 : z.1 = 0 := by
            rcases hz'.1 with h | h
            · rw [← ZMod.natCast_zmod_val z.1, h]; exact Nat.cast_zero
            · rw [h, Nat.div_self hm_pos] at h1
              exact absurd h1 (by decide)
          have hz20 : z.2 = 0 := by
            rcases hz'.2 with h | h
            · rw [← ZMod.natCast_zmod_val z.2, h]; exact Nat.cast_zero
            · rw [h, Nat.div_self hm_pos] at h2
              exact absurd h2 (by decide)
          refine ⟨(0, 0), ?_⟩
          apply Prod.ext <;> [exact hz10.symm; exact hz20.symm]
        · rintro ⟨_, hb⟩
          have hz10 : z.1 = 0 := (congrArg Prod.fst hb).symm
          have hz20 : z.2 = 0 := (congrArg Prod.snd hb).symm
          rw [hz10, hz20]
          simp [ZMod.val_zero]

private theorem main_proved : type_of% @OMA.S_mo_323635.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_323635

theorem OMA.solution : type_of% @OMA.S_mo_323635.main :=
  OMA.P_mo_323635.main_proved
