import OMAStatements.S_mo_323635
import Mathlib

/-!
All complexes are explicit, so each part is a direct computation on coordinates.
`HH_0`: the differential `d_0` is zero, so the identity is the required isomorphism.
Exactness of the free resolution: explicit preimages `(x₂, 0, x₄, 0)` (for `ker μ` and `ker v`)
and `(x₂, x₄, 0, 0)` (for `ker u`), checked with `linarith`.
Unramified case: by Bezout, `p² - 4q` is invertible mod `n` with inverse `c`; the adjugate times
`-c` inverts multiplication by `2α + p`, so it is bijective on `(ℤ/n)²`.
Gaussian integers: for odd `n`, `gcd(-4, n) = 1`. For even `n = 2m`: in even degrees the
homology is `(ℤ/n)² / 2(ℤ/n)²`, detected by reduction mod 2; in odd degrees the cycles are the
pairs with entries in `{0, m}`, detected by `x ↦ if x = 0 then 0 else 1`.
-/

open OMA.S_mo_323635 in
theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  have hZ : ∀ (n k : ℕ) (x : ZMod n),
      ((hochschildZ n).d k).toFun x = (if k % 2 = 0 then (0 : ZMod n) else x) := by
    intro n k x
    unfold hochschildZ
    dsimp only
    split_ifs <;> rfl
  have hq : ∀ (p q : ℤ) (n k : ℕ) (x1 x2 : ZMod n),
      ((hochschildQuad p q n).d k).toFun (x1, x2) =
        (if k % 2 = 0 then ((0, 0) : ZMod n × ZMod n) else
          ((p : ZMod n) * x1 - (2 * q : ZMod n) * x2, (2 : ZMod n) * x1 - (p : ZMod n) * x2)) := by
    intro p q n k x1 x2
    unfold hochschildQuad
    dsimp only
    split_ifs <;> rfl
  have P3 : ∀ (p q : ℤ) (n : ℕ), 2 ≤ n →
      Homology0Iso (hochschildQuad p q n) (zmodSqAb n) ∧
      (Int.gcd (p ^ 2 - 4 * q) n = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad p q n) k) := by
    intro p q n hn
    refine ⟨⟨⟨fun x => x, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩, fun hg k => ?_⟩
    · change z = ((0, 0) : ZMod n × ZMod n) ↔
        ∃ b : ZMod n × ZMod n, ((0, 0) : ZMod n × ZMod n) = z
      exact ⟨fun h => ⟨(0, 0), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · obtain ⟨c, hc⟩ : ∃ c : ZMod n, ((p : ZMod n) ^ 2 - 4 * (q : ZMod n)) * c = 1 := by
        refine ⟨((Int.gcdA (p ^ 2 - 4 * q) n : ℤ) : ZMod n), ?_⟩
        have hb := Int.gcd_eq_gcd_ab (p ^ 2 - 4 * q) n
        rw [hg] at hb
        have h2 := congrArg (fun z : ℤ => (z : ZMod n)) hb
        push_cast at h2
        rw [ZMod.natCast_self, zero_mul, add_zero] at h2
        exact h2.symm
      intro x hx
      obtain ⟨x1, x2⟩ := x
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : ¬ (k + 1) % 2 = 0 := by omega
        refine ⟨((-c * (-(p : ZMod n) * x1 + 2 * (q : ZMod n) * x2),
          -c * (-2 * x1 + (p : ZMod n) * x2)) : ZMod n × ZMod n), ?_⟩
        show @Eq (ZMod n × ZMod n) _ _
        rw [hq, if_neg h1, Prod.mk.injEq]
        constructor
        · linear_combination x1 * hc
        · linear_combination x2 * hc
      · have h0 : ¬ k % 2 = 0 := by omega
        have h1 : (k + 1) % 2 = 0 := by omega
        change @Eq (ZMod n × ZMod n) _ (0, 0) at hx
        rw [hq, if_neg h0, Prod.mk.injEq] at hx
        obtain ⟨e1, e2⟩ := hx
        refine ⟨((0, 0) : ZMod n × ZMod n), ?_⟩
        show @Eq (ZMod n × ZMod n) _ _
        rw [hq, if_pos h1, Prod.mk.injEq]
        constructor
        · linear_combination x1 * hc - c * (p : ZMod n) * e1 + 2 * c * (q : ZMod n) * e2
        · linear_combination x2 * hc - 2 * c * e1 + c * (p : ZMod n) * e2
  refine ⟨?_, ?_, P3, ?_⟩
  · intro n _
    refine ⟨⟨⟨fun x => x, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩, fun k => ?_⟩
    · change z = (0 : ZMod n) ↔ ∃ b : ZMod n, (0 : ZMod n) = z
      exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · intro (x : ZMod n) hx
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : ¬ (k + 1) % 2 = 0 := by omega
        refine ⟨x, ?_⟩
        rw [hZ, if_neg h1]
      · have h0 : ¬ k % 2 = 0 := by omega
        have h1 : (k + 1) % 2 = 0 := by omega
        rw [hZ, if_neg h0] at hx
        refine ⟨(0 : ZMod n), ?_⟩
        rw [hZ, if_pos h1]
        exact hx.symm
  · intro p q
    refine ⟨fun y => ?_, fun k => ?_⟩
    · obtain ⟨a, b⟩ := y
      refine ⟨((a, b, 0, 0) : ℤ × ℤ × ℤ × ℤ), ?_⟩
      change ((a - q * 0, b + 0 - p * 0) : ℤ × ℤ) = (a, b)
      simp
    · cases k with
      | zero =>
        intro x hx
        obtain ⟨x1, x2, x3, x4⟩ := x
        change ((x1 - q * x4, x2 + x3 - p * x4) : ℤ × ℤ) = (0, 0) at hx
        simp only [Prod.mk.injEq] at hx
        obtain ⟨e1, e2⟩ := hx
        refine ⟨((x2, 0, x4, 0) : ℤ × ℤ × ℤ × ℤ), ?_⟩
        change ((-q * 0 + q * x4, x2 - p * 0 + q * 0, -x2 + p * x4 - q * 0, -0 + x4) :
          ℤ × ℤ × ℤ × ℤ) = (x1, x2, x3, x4)
        simp only [Prod.mk.injEq]
        refine ⟨by linarith, by ring, by linarith, by ring⟩
      | succ m =>
        intro x hx
        obtain ⟨x1, x2, x3, x4⟩ := x
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · have h1 : ¬ (m + 1) % 2 = 0 := by omega
          change (if m % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
            (x1, x2, x3, x4) = ((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) at hx
          rw [if_pos h] at hx
          change ((-q * x2 + q * x3, x1 - p * x2 + q * x4, -x1 + p * x3 - q * x4, -x2 + x3) :
            ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) at hx
          simp only [Prod.mk.injEq] at hx
          obtain ⟨e1, e2, e3, e4⟩ := hx
          refine ⟨((x2, x4, 0, 0) : ℤ × ℤ × ℤ × ℤ), ?_⟩
          change (if (m + 1) % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
            (x2, x4, 0, 0) = (x1, x2, x3, x4)
          rw [if_neg h1]
          change ((p * x2 - q * x4 - q * 0, x2 - q * 0, x2 - q * 0, x4 + 0 - p * 0) :
            ℤ × ℤ × ℤ × ℤ) = (x1, x2, x3, x4)
          simp only [Prod.mk.injEq]
          refine ⟨by linarith, by ring, by linarith, by ring⟩
        · have h0 : ¬ m % 2 = 0 := by omega
          have h1 : (m + 1) % 2 = 0 := by omega
          change (if m % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
            (x1, x2, x3, x4) = ((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) at hx
          rw [if_neg h0] at hx
          change ((p * x1 - q * x2 - q * x3, x1 - q * x4, x1 - q * x4, x2 + x3 - p * x4) :
            ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) at hx
          simp only [Prod.mk.injEq] at hx
          obtain ⟨e1, e2, e3, e4⟩ := hx
          refine ⟨((x2, 0, x4, 0) : ℤ × ℤ × ℤ × ℤ), ?_⟩
          change (if (m + 1) % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
            (x2, 0, x4, 0) = (x1, x2, x3, x4)
          rw [if_pos h1]
          change ((-q * 0 + q * x4, x2 - p * 0 + q * 0, -x2 + p * x4 - q * 0, -0 + x4) :
            ℤ × ℤ × ℤ × ℤ) = (x1, x2, x3, x4)
          simp only [Prod.mk.injEq]
          refine ⟨by linarith, by ring, by linarith, by ring⟩
  · intro n hn
    have hM : ∀ j, j % 2 = 1 → ∀ b1 b2 : ZMod n,
        @Eq (ZMod n × ZMod n) (((hochschildQuad 0 1 n).d j).toFun (b1, b2)) (2 * -b2, 2 * b1) := by
      intro j hj b1 b2
      have h0 : ¬ j % 2 = 0 := by omega
      rw [hq, if_neg h0, Prod.mk.injEq, Int.cast_zero, Int.cast_one]
      constructor <;> ring
    have hZero : ∀ j, j % 2 = 0 → ∀ b1 b2 : ZMod n,
        @Eq (ZMod n × ZMod n) (((hochschildQuad 0 1 n).d j).toFun (b1, b2)) (0, 0) := by
      intro j hj b1 b2
      rw [hq, if_pos hj]
    refine ⟨fun hodd => (P3 0 1 n hn).2 ?_, fun heven k => ?_⟩
    · change Nat.gcd 4 n = 1
      have h1 := Nat.gcd_dvd_left 4 n
      have h2 := Nat.gcd_dvd_right 4 n
      have h3 := Nat.le_of_dvd (by norm_num) h1
      have h4 := Nat.gcd_pos_of_pos_left n (show 0 < 4 by norm_num)
      generalize Nat.gcd 4 n = g at *
      interval_cases g <;> omega
    · have : NeZero n := ⟨by omega⟩
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have h1 : (k + 1) % 2 = 1 := by omega
        let φ : ZMod n →+* ZMod 2 := ZMod.castHom (Nat.dvd_of_mod_eq_zero heven) (ZMod 2)
        have half : ∀ x : ZMod n, φ x = 0 → ∃ t : ZMod n, x = 2 * t := by
          intro x hx
          rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
          obtain ⟨t, ht⟩ := hx
          refine ⟨(t : ZMod n), ?_⟩
          rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul, Nat.cast_ofNat]
        have k2 : ∀ s : ZMod n, φ (2 * s) = 0 := fun s => by
          rw [map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
        refine ⟨fun z : ZMod n × ZMod n => ((φ z.1, φ z.2) : ZMod 2 × ZMod 2), ?_, ?_, ?_⟩
        · intro x y _ _
          obtain ⟨x1, x2⟩ := x
          obtain ⟨y1, y2⟩ := y
          show ((φ (x1 + y1), φ (x2 + y2)) : ZMod 2 × ZMod 2) = (φ x1 + φ y1, φ x2 + φ y2)
          rw [map_add, map_add]
        · intro h
          obtain ⟨h1', h2'⟩ := h
          refine ⟨(((h1'.val : ℕ) : ZMod n), ((h2'.val : ℕ) : ZMod n)), hZero k hk _ _, ?_⟩
          show ((φ (h1'.val : ZMod n), φ (h2'.val : ZMod n)) : ZMod 2 × ZMod 2) = (h1', h2')
          rw [map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        · intro z _
          obtain ⟨z1, z2⟩ := z
          change ((φ z1, φ z2) : ZMod 2 × ZMod 2) = (0, 0) ↔
            ∃ b : ZMod n × ZMod n, ((hochschildQuad 0 1 n).d (k + 1)).toFun b = (z1, z2)
          rw [Prod.mk.injEq]
          constructor
          · rintro ⟨e1, e2⟩
            obtain ⟨t1, rfl⟩ := half z1 e1
            obtain ⟨t2, rfl⟩ := half z2 e2
            refine ⟨(t2, -t1), ?_⟩
            rw [hM (k + 1) h1, neg_neg]
          · rintro ⟨⟨b1, b2⟩, hb⟩
            change @Eq (ZMod n × ZMod n) _ _ at hb
            rw [hM (k + 1) h1, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact ⟨k2 _, k2 _⟩
      · have h1 : (k + 1) % 2 = 0 := by omega
        have hnm : n = n / 2 + n / 2 := by omega
        generalize n / 2 = m at hnm
        have mne : (m : ZMod n) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h
          have := Nat.le_of_dvd (by omega) h
          omega
        have mm : (m : ZMod n) + m = 0 := by
          rw [← Nat.cast_add, ← hnm, ZMod.natCast_self]
        have twom : 2 * (m : ZMod n) = 0 := by rw [two_mul, mm]
        have L : ∀ x : ZMod n, 2 * x = 0 → x = 0 ∨ x = (m : ZMod n) := by
          intro x hx
          rw [← ZMod.natCast_zmod_val x] at hx ⊢
          have hv := ZMod.val_lt x
          rw [show (2 : ZMod n) * (x.val : ZMod n) = ((2 * x.val : ℕ) : ZMod n) by
            rw [Nat.cast_mul, Nat.cast_ofNat], ZMod.natCast_eq_zero_iff] at hx
          obtain ⟨t, ht⟩ := hx
          rcases Nat.lt_or_ge t 2 with ht2 | ht2
          · interval_cases t
            · left
              rw [show x.val = 0 by omega, Nat.cast_zero]
            · right
              rw [show x.val = m by omega]
          · have : n * t ≥ n * 2 := Nat.mul_le_mul_left n ht2
            omega
        let f : ZMod n → ZMod 2 := fun x => if x = 0 then 0 else 1
        have f0 : f 0 = 0 := if_pos rfl
        have fm : f m = 1 := if_neg mne
        have fz : ∀ x, f x = 0 ↔ x = 0 := fun x =>
          ⟨fun h => by_contra (fun hx => absurd ((if_neg hx).symm.trans h) (by decide)),
            fun h => h ▸ f0⟩
        have fadd : ∀ a b : ZMod n, 2 * a = 0 → 2 * b = 0 → f (a + b) = f a + f b := by
          intro a b ha hb
          rcases L a ha with rfl | rfl <;> rcases L b hb with rfl | rfl
          · rw [add_zero, f0, add_zero]
          · rw [zero_add, f0, zero_add]
          · rw [add_zero, f0, add_zero]
          · rw [mm, f0, fm]
            decide
        have fg : ∀ t : ZMod 2, ∃ s : ZMod n, 2 * s = 0 ∧ f s = t := by
          intro t
          by_cases ht : t = 0
          · exact ⟨0, mul_zero 2, by rw [f0, ht]⟩
          · refine ⟨m, twom, ?_⟩
            rw [fm]
            revert ht
            revert t
            decide
        have cyc : ∀ x1 x2 : ZMod n,
            ((hochschildQuad 0 1 n).d k).toFun (x1, x2) = (0, 0) → 2 * x1 = 0 ∧ 2 * x2 = 0 := by
          intro x1 x2 h
          change @Eq (ZMod n × ZMod n) _ _ at h
          rw [hM k hk, Prod.mk.injEq, mul_neg, neg_eq_zero] at h
          exact ⟨h.2, h.1⟩
        refine ⟨fun z : ZMod n × ZMod n => ((f z.1, f z.2) : ZMod 2 × ZMod 2), ?_, ?_, ?_⟩
        · intro x y hx hy
          obtain ⟨x1, x2⟩ := x
          obtain ⟨y1, y2⟩ := y
          obtain ⟨a1, a2⟩ := cyc x1 x2 hx
          obtain ⟨b1, b2⟩ := cyc y1 y2 hy
          show ((f (x1 + y1), f (x2 + y2)) : ZMod 2 × ZMod 2) = (f x1 + f y1, f x2 + f y2)
          rw [fadd x1 y1 a1 b1, fadd x2 y2 a2 b2]
        · intro h
          obtain ⟨h1', h2'⟩ := h
          obtain ⟨s1, hs1, fs1⟩ := fg h1'
          obtain ⟨s2, hs2, fs2⟩ := fg h2'
          refine ⟨(s1, s2), ?_, ?_⟩
          · rw [hM k hk, mul_neg, hs2, hs1, neg_zero]
            rfl
          · show ((f s1, f s2) : ZMod 2 × ZMod 2) = (h1', h2')
            rw [fs1, fs2]
        · intro z _
          obtain ⟨z1, z2⟩ := z
          change ((f z1, f z2) : ZMod 2 × ZMod 2) = (0, 0) ↔
            ∃ b : ZMod n × ZMod n, ((hochschildQuad 0 1 n).d (k + 1)).toFun b = (z1, z2)
          constructor
          · intro h
            rw [Prod.mk.injEq, fz, fz] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨(0, 0), hZero (k + 1) h1 0 0⟩
          · rintro ⟨⟨b1, b2⟩, hb⟩
            change @Eq (ZMod n × ZMod n) _ _ at hb
            rw [hZero (k + 1) h1, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            rw [f0]
