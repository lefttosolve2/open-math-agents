import OMAStatements.S_arxiv_2305_17848
import Mathlib

/-! Proof (the paper's reduction mod `p`): `x^p` in `ℤ/p²` depends only on `x mod p`, and
`x^p ≡ x (mod p)`. So the orbit of `0` reduces mod `p` to `n ↦ n c`, and `T_c^{n+1}(0) = ω(n c) + c`
with `ω(r) = (lift r)^p`. The orbit hits `1` exactly when `c ≢ 0` and `c = 1 - ω(1 - c mod p)`:
one bad parameter for each nonzero residue, so `p² - (p - 1)` parameters remain. -/

private theorem pow_add_nil {R : Type*} [CommRing R] (y q : R) (hq : q ^ 2 = 0) (n : ℕ) :
    (y + q) ^ (n + 1) = y ^ (n + 1) + (n + 1) * y ^ n * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n + 1 : R) * y ^ n) * hq

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17848.main := by
  intro p hp
  classical
  have hp1 : 1 < p := hp.out.one_lt
  haveI : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hπn : ∀ n : ℕ, π n = n := fun n => map_natCast π n
  have hker : ∀ z : ZMod (p ^ 2), π z = 0 → ∃ k : ℕ, z = p * k := by
    intro z hz
    rw [← ZMod.natCast_zmod_val z, hπn, ZMod.natCast_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, ?_⟩
    rw [← ZMod.natCast_zmod_val z, hk]
    push_cast; ring
  have hpp : ((p : ℕ) : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  have hC : ∀ x y : ZMod (p ^ 2), π x = π y → x ^ p = y ^ p := by
    intro x y hxy
    obtain ⟨k, hk⟩ := hker (x - y) (by rw [map_sub, hxy, sub_self])
    have hx : x = y + p * k := by rw [← hk]; ring
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hq : ((p : ZMod (p ^ 2)) * k) ^ 2 = 0 := by
      rw [mul_pow, sq ((p : ℕ) : ZMod (p ^ 2)), hpp, zero_mul]
    have e : ((p : ℕ) : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)) + 1 := by
      have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hm
      push_cast at this
      exact this
    have h0 : ((m : ZMod (p ^ 2)) + 1) * y ^ m * (((p : ℕ) : ZMod (p ^ 2)) * k) = 0 := by
      rw [← e]
      linear_combination (y ^ m * k) * hpp
    calc x ^ p = (y + p * k) ^ (m + 1) := by rw [hx]; exact congrArg (fun j => (y + p * k) ^ j) hm
      _ = y ^ (m + 1) := by rw [pow_add_nil y _ hq m, h0, add_zero]
      _ = y ^ p := (congrArg (fun j => y ^ j) hm).symm
  have hπpow : ∀ x : ZMod (p ^ 2), π (x ^ p) = π x := fun x => by rw [map_pow, ZMod.pow_card]
  let ω : ZMod p → ZMod (p ^ 2) := fun r => ((r.val : ℕ) : ZMod (p ^ 2)) ^ p
  have hπω : ∀ r, π (ω r) = r := by
    intro r
    show π (((r.val : ℕ) : ZMod (p ^ 2)) ^ p) = r
    rw [hπpow, hπn, ZMod.natCast_zmod_val]
  have hωx : ∀ x : ZMod (p ^ 2), x ^ p = ω (π x) := fun x => hC _ _ (by
    rw [hπn, ZMod.natCast_zmod_val])
  -- the orbit
  have hxs : ∀ c : ZMod (p ^ 2), ∀ n : ℕ, (fun x : ZMod (p ^ 2) => x ^ p + c)^[n + 1] 0 =
      ω (π ((fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0)) + c := by
    intro c n
    rw [Function.iterate_succ_apply', hωx]
  have hπx : ∀ c : ZMod (p ^ 2), ∀ n : ℕ,
      π ((fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0) = n * π c := by
    intro c n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', map_add, hπpow, ih]
      push_cast; ring
  let g : ZMod p → ZMod (p ^ 2) := fun a => 1 - ω (1 - a)
  have hπg : ∀ a, π (g a) = a := by
    intro a; simp only [g]; rw [map_sub, map_one, hπω]; ring
  have key : ∀ c : ZMod (p ^ 2),
      (∀ n : ℕ, (fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0 ≠ 1) ↔ ¬ (π c ≠ 0 ∧ c = g (π c)) := by
    intro c
    constructor
    · rintro h ⟨hc0, hcg⟩
      let n := ((1 - π c) * (π c)⁻¹).val
      apply h (n + 1)
      rw [hxs, hπx]
      simp only [n, ZMod.natCast_zmod_val]
      rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      rw [hcg]; simp only [g]; rw [hπg]; ring
    · intro h n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        rw [hxs] at hn
        have h1 := congrArg π hn
        rw [map_add, hπω, map_one] at h1
        have hc : c = g (π c) := by
          simp only [g]
          have : π ((fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0) = 1 - π c := by
            rw [← h1]; ring
          rw [← this]; linear_combination hn
        have hc0 : π c = 0 := by
          by_contra hc0; exact h ⟨hc0, hc⟩
        rw [hπx, hc0, mul_zero, zero_add] at h1
        exact zero_ne_one h1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [key]
  have hB : (Finset.univ.filter fun c : ZMod (p ^ 2) => ¬ ¬ (π c ≠ 0 ∧ c = g (π c))) =
      (Finset.univ.filter fun a : ZMod p => a ≠ 0).image g := by
    ext c
    simp only [not_not, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h0, hc⟩; exact ⟨π c, h0, hc.symm⟩
    · rintro ⟨a, ha, rfl⟩; rw [hπg]; exact ⟨ha, rfl⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p ^ 2)))) (fun c => ¬ (π c ≠ 0 ∧ c = g (π c)))
  rw [hB, Finset.card_image_of_injective _ (fun a b hab => by
    rw [← hπg a, ← hπg b, hab]), Finset.card_univ, ZMod.card, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  have : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  omega
