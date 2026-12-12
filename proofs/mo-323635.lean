import OMAStatements.S_mo_323635
import Mathlib

-- Credit: @pankajarm

namespace OMA.X323635

open OMA.S_mo_323635

theorem part1 : ∀ n : ℕ, 2 ≤ n →
      Homology0Iso (hochschildZ n) (zmodAb n) ∧
      ∀ k : ℕ, IsExactAt (hochschildZ n) k := by
  intro n _
  refine ⟨⟨⟨fun x => x, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩, fun k x hx => ?_⟩
  · simp only [hochschildZ, zmodAb, Nat.zero_mod, if_true]
    constructor
    · intro h; exact ⟨0, h.symm⟩
    · rintro ⟨b, hb⟩; exact hb.symm
  · by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      refine ⟨x, ?_⟩
      simp [hochschildZ, hk1]; rfl
    · have hk1 : (k + 1) % 2 = 0 := by omega
      refine ⟨x, ?_⟩
      simp [hochschildZ, hk, hk1] at hx ⊢
      exact hx.symm

theorem part2 : ∀ p q : ℤ,
      (∀ y : quadRingAb.Carrier, ∃ x : quadEnvAb.Carrier, (quadEnvMu p q).toFun x = y) ∧
      ∀ k : ℕ, IsExactAt (quadFreeRes p q) k := by
  intro p q
  refine ⟨fun y => ⟨(y.1, y.2, 0, 0), ?_⟩, fun k => ?_⟩
  · simp [quadEnvMu]; rfl
  · rcases k with _ | m
    · rintro ⟨w1, w2, w3, w4⟩ hx
      simp only [quadFreeRes, quadEnvMu, quadRingAb, Prod.mk.injEq] at hx
      refine ⟨(w2, 0, w4, 0), ?_⟩
      simp only [quadFreeRes, Nat.zero_mod, if_true, quadEnvMulU, Prod.mk.injEq]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> linarith
    · by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        rintro ⟨w1, w2, w3, w4⟩ hx
        simp only [quadFreeRes, hm, ↓reduceIte, quadEnvMulU, quadEnvAb, Prod.mk.injEq] at hx
        refine ⟨(w2, w4, 0, 0), ?_⟩
        simp only [quadFreeRes, hm1, if_false, quadEnvMulV]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> linarith
      · have hm1 : (m + 1) % 2 = 0 := by omega
        rintro ⟨w1, w2, w3, w4⟩ hx
        simp only [quadFreeRes, hm, ↓reduceIte, quadEnvMulV, quadEnvAb, Prod.mk.injEq] at hx
        refine ⟨(w2, 0, w4, 0), ?_⟩
        simp only [quadFreeRes, hm1, if_true, quadEnvMulU]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> linarith

theorem h0quad (p q : ℤ) (n : ℕ) : Homology0Iso (hochschildQuad p q n) (zmodSqAb n) := by
  refine ⟨⟨fun x => x, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩
  simp only [hochschildQuad, zmodSqAb, Nat.zero_mod, if_true]
  constructor
  · intro h; exact ⟨(0, 0), h.symm⟩
  · rintro ⟨b, hb⟩; exact hb.symm

theorem exact_of_unit (p q : ℤ) (n : ℕ) (u : ZMod n)
    (hu : ((p ^ 2 - 4 * q : ℤ) : ZMod n) * u = 1) :
    ∀ k : ℕ, IsExactAt (hochschildQuad p q n) k := by
  intro k x hx
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    obtain ⟨x1, x2⟩ := x
    refine ⟨(u * (p * x1 - 2 * q * x2), u * (2 * x1 - p * x2)), ?_⟩
    simp only [hochschildQuad, if_neg hk1, quadDerivMul, Prod.mk.injEq]
    push_cast at hu
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination x1 * hu
    · linear_combination x2 * hu
  · have hk1 : (k + 1) % 2 = 0 := by omega
    refine ⟨(0, 0), ?_⟩
    obtain ⟨x1, x2⟩ := x
    simp only [hochschildQuad, if_neg hk, quadDerivMul, zmodSqAb, Prod.mk.injEq] at hx
    simp only [hochschildQuad, hk1, ↓reduceIte, zmodSqAb]
    push_cast at hu
    obtain ⟨h1, h2⟩ := hx
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination -(u * p) * h1 + 2 * q * u * h2 + x1 * hu
    · linear_combination -(2 * u) * h1 + p * u * h2 + x2 * hu

theorem unit_of_gcd (d : ℤ) (n : ℕ) (h : Int.gcd d n = 1) : ∃ u : ZMod n, (d : ZMod n) * u = 1 := by
  refine ⟨(Int.gcdA d n : ZMod n), ?_⟩
  have h1 := Int.gcd_eq_gcd_ab d n
  rw [h] at h1
  have h2 := congrArg (fun z : ℤ => (z : ZMod n)) h1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero, Nat.cast_one, Int.cast_one] at h2
  exact h2.symm

theorem part3 : ∀ (p q : ℤ) (n : ℕ), 2 ≤ n →
      Homology0Iso (hochschildQuad p q n) (zmodSqAb n) ∧
      (Int.gcd (p ^ 2 - 4 * q) n = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad p q n) k) := by
  intro p q n _
  refine ⟨h0quad p q n, fun h => ?_⟩
  obtain ⟨u, hu⟩ := unit_of_gcd _ n h
  exact exact_of_unit p q n u hu

theorem two_mul_eq_zero (m : ℕ) (hm : 1 ≤ m) (x : ZMod (2 * m)) (hx : 2 * x = 0) :
    x = 0 ∨ x = (m : ZMod (2 * m)) := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  have hlt := ZMod.val_lt x
  have h2 : ((2 * x.val : ℕ) : ZMod (2 * m)) = 0 := by push_cast; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨c, hc⟩ := h2
  have hc' : x.val = m * c := by
    have : 2 * x.val = 2 * (m * c) := by rw [hc]; ring
    omega
  have hc2 : c < 2 := by
    by_contra hcon
    push_neg at hcon
    have : m * c ≥ m * 2 := Nat.mul_le_mul_left m hcon
    omega
  interval_cases c
  · left; rw [hc']; simp
  · right; rw [hc']; simp

theorem m_ne_zero (m : ℕ) (hm : 1 ≤ m) : (m : ZMod (2 * m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem m_add_m (m : ℕ) : (m : ZMod (2 * m)) + m = 0 := by
  have : ((m : ZMod (2 * m)) + m) = ((2 * m : ℕ) : ZMod (2 * m)) := by push_cast; ring
  rw [this, ZMod.natCast_self]

theorem cast_eq_zero_iff (m : ℕ) (hm : 1 ≤ m) (x : ZMod (2 * m)) :
    ZMod.castHom (Dvd.intro m rfl) (ZMod 2) x = 0 ↔ ∃ c : ZMod (2 * m), x = 2 * c := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨(c : ZMod (2 * m)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hc]
    push_cast; ring
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    have : ZMod.castHom (Dvd.intro m rfl) (ZMod 2) 2 = 0 := by
      rw [map_ofNat]; rfl
    rw [this, zero_mul]

theorem gcd_odd (n : ℕ) (h : n % 2 = 1) : Int.gcd ((0 : ℤ) ^ 2 - 4 * 1) n = 1 := by
  have h4 : ((0 : ℤ) ^ 2 - 4 * 1) = -4 := by norm_num
  rw [h4]
  change Nat.gcd 4 n = 1
  have : Nat.Coprime (2 ^ 2) n :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  exact this

theorem even_case (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, HomologySuccIso (hochschildQuad 0 1 (2 * m)) k (zmodSqAb 2) := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  intro k
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    let c := ZMod.castHom (Dvd.intro m rfl) (ZMod 2)
    refine ⟨fun x => (c x.1, c x.2), ?_, ?_, ?_⟩
    · intro x y _ _
      simp only [hochschildQuad, zmodSqAb, map_add]
    · intro h
      refine ⟨((h.1.val : ZMod (2 * m)), (h.2.val : ZMod (2 * m))), ?_, ?_⟩
      · simp only [hochschildQuad, hk, ↓reduceIte, zmodSqAb]
      · simp only [c, map_natCast, ZMod.natCast_zmod_val]; rfl
    · intro z _
      simp only [hochschildQuad, hk1, ↓reduceIte, quadDerivMul, zmodSqAb, Prod.ext_iff]
      push_cast
      rw [cast_eq_zero_iff m hm, cast_eq_zero_iff m hm]
      obtain ⟨z1, z2⟩ := z
      constructor
      · rintro ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩
        refine ⟨(c2, -c1), ?_⟩
        dsimp only at hc1 hc2
        rw [hc1, hc2]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · rintro ⟨⟨b1, b2⟩, hb⟩
        simp only [Prod.mk.injEq] at hb
        obtain ⟨hb1, hb2⟩ := hb
        refine ⟨⟨-b2, ?_⟩, ⟨b1, ?_⟩⟩
        · dsimp only; rw [← hb1]; ring
        · dsimp only; rw [← hb2]; ring
  · have hk1 : (k + 1) % 2 = 0 := by omega
    classical
    let f : ZMod (2 * m) → ZMod 2 := fun x => if x = 0 then 0 else 1
    have hf0 : ∀ x, f x = 0 ↔ x = 0 := by
      intro x
      by_cases hx : x = 0
      · simp [f, hx]
      · simp [f, hx]
    have hfadd : ∀ x y : ZMod (2 * m), 2 * x = 0 → 2 * y = 0 → f (x + y) = f x + f y := by
      intro x y hx hy
      have hmn := m_ne_zero m hm
      have hmm := m_add_m m
      rcases two_mul_eq_zero m hm x hx with rfl | rfl <;>
        rcases two_mul_eq_zero m hm y hy with rfl | rfl
      · simp [f]
      · simp [f, hmn]
      · simp [f, hmn]
      · simp only [f, hmm, hmn, ↓reduceIte]; decide
    have hker : ∀ z : ZMod (2 * m) × ZMod (2 * m),
        ((hochschildQuad 0 1 (2 * m)).d k).toFun z = ((hochschildQuad 0 1 (2 * m)).obj k).zero →
        2 * z.1 = 0 ∧ 2 * z.2 = 0 := by
      intro z hz
      simp only [hochschildQuad, hk, ↓reduceIte, quadDerivMul, zmodSqAb, Prod.ext_iff] at hz
      push_cast at hz
      obtain ⟨h1, h2⟩ := hz
      exact ⟨by linear_combination h2, by linear_combination -h1⟩
    refine ⟨fun x => (f x.1, f x.2), ?_, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨hx1, hx2⟩ := hker x hx
      obtain ⟨hy1, hy2⟩ := hker y hy
      simp only [zmodSqAb, hochschildQuad]
      rw [hfadd _ _ hx1 hy1, hfadd _ _ hx2 hy2]
    · intro h
      have hpick : ∀ a : ZMod 2, ∃ x : ZMod (2 * m), 2 * x = 0 ∧ f x = a := by
        intro a
        have hmn := m_ne_zero m hm
        have h2m : 2 * (m : ZMod (2 * m)) = 0 := by linear_combination m_add_m m
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
        · exact ⟨0, by simp, by simp [f]⟩
        · exact ⟨m, h2m, by simp [f, hmn]⟩
      obtain ⟨x1, hx1, hfx1⟩ := hpick h.1
      obtain ⟨x2, hx2, hfx2⟩ := hpick h.2
      refine ⟨(x1, x2), ?_, ?_⟩
      · simp only [hochschildQuad, hk, ↓reduceIte, quadDerivMul, zmodSqAb, Prod.ext_iff]
        push_cast
        exact ⟨by linear_combination -hx2, by linear_combination hx1⟩
      · simp only [hfx1, hfx2]; rfl
    · intro z _
      simp only [hochschildQuad, hk1, ↓reduceIte, zmodSqAb, Prod.ext_iff, hf0]
      obtain ⟨z1, z2⟩ := z
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(0, 0), ?_⟩
        dsimp only at h1 h2
        rw [h1, h2]
      · rintro ⟨b, hb⟩
        simp only [Prod.mk.injEq] at hb
        exact ⟨hb.1.symm, hb.2.symm⟩

theorem part4 : ∀ n : ℕ, 2 ≤ n →
      (n % 2 = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad 0 1 n) k) ∧
      (n % 2 = 0 → ∀ k : ℕ, HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2)) := by
  intro n hn
  refine ⟨fun h => (part3 0 1 n hn).2 (gcd_odd n h), fun h => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  exact even_case m (by omega)

end OMA.X323635

theorem OMA.solution : type_of% @OMA.S_mo_323635.main :=
  ⟨OMA.X323635.part1, OMA.X323635.part2, OMA.X323635.part3, OMA.X323635.part4⟩
