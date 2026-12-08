import OMAReductions.R_Gilbreath_gilbreath_conjecture_R2
import Mathlib

-- Reduction Gilbreath.gilbreath_conjecture.R2.H2.R1 (child of R2, discharges R2's `H2`)
-- Credit: @scootermi

/-!
R2.H2 (row `⌊m/2⌋` is bounded by `8`) from an RH-strength gap bound and a window hypothesis

`H1` is the prime-gap bound in the R3.H2 form, `p_{j+1} - p_j ≤ 2(⌊√p_{j+1}⌋+1)(⌊log₂ p_{j+1}⌋+1)`
for all `j ≥ 1`; it is RH-conditional (Carneiro–Milinovich–Soundararajan explicit RH gap bound,
see our R3.H2.R1). Hence all row-1 entries in columns `≤ m` are `≤ G(m)`, where
`G(m) = 2(⌊√p_{m+1}⌋+1)(⌊log₂ p_{m+1}⌋+1)`. `H2` forbids, in rows `1 ≤ r ≤ ⌊m/2⌋`, any `{0,u}`-window
(`u > 8`, containing `u`) of length `ℓ(m) = ⌊m/(4G(m))⌋ − 2`. The dyadic decay lemmas (`Dy`) then
halve the band from `G(m)` down to `8` before row `⌊m/2⌋`; the arithmetic side condition
`8 G(m) ≤ m/8` for `m ≥ 2^38` is proved (`h3_proof`, via a Chebyshev bound on `p_{m+1}`).
Desk theorem: `main : H1 → H2 → R2.H2`.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R2_H2_R1.Dy

/-- L1: unique large parent. -/
theorem L1 {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D i j : Nat}
    (h0 : f i j ≤ 2*D) (h1 : f i (j+1) ≤ 2*D) (hc : D < f (i+1) j) :
    (D < f i j ∧ f i (j+1) ≤ D ∧ f (i+1) j + f i (j+1) = f i j) ∨
    (D < f i (j+1) ∧ f i j ≤ D ∧ f (i+1) j + f i j = f i (j+1)) := by
  have := hf i j; omega

/-- L2 step: along a large path the value drops by the small companion. -/
theorem L2_step {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D i j : Nat}
    (h0 : f i j ≤ 2*D) (h1 : f i (j+1) ≤ 2*D) (hc : D < f (i+1) j) :
    ∃ p, (p = j ∨ p = j+1) ∧ D < f i p ∧ f (i+1) j ≤ f i p ∧
      f i p - f (i+1) j ≤ D := by
  rcases L1 hf h0 h1 hc with h | h
  · exact ⟨j, Or.inl rfl, h.1, by omega, by omega⟩
  · exact ⟨j+1, Or.inr rfl, h.1, by omega, by omega⟩

/-- L3: upward propagation of a {0,u}-window, u > D, band ≤ 2D. Child row `y`,
window columns a..a+w-1; parent row `x`, columns a..a+w; one seed parent in {0,u}. -/
theorem L3 {x y : Nat → Nat} (hy : ∀ i, y i = Int.natAbs ((x (i+1) : Int) - x i))
    {D u a w p : Nat} (hu : D < u) (hb : ∀ i, a ≤ i → i ≤ a + w → x i ≤ 2*D)
    (h0u : ∀ i, a ≤ i → i < a + w → y i = 0 ∨ y i = u)
    (hp1 : a ≤ p) (hp2 : p ≤ a + w) (hp : x p = 0 ∨ x p = u) :
    ∀ i, a ≤ i → i ≤ a + w → x i = 0 ∨ x i = u := by
  have fwd : ∀ d, p + d ≤ a + w → x (p+d) = 0 ∨ x (p+d) = u := by
    intro d
    induction d with
    | zero => intro _; simpa using hp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := h0u (p+d) (by omega) (by omega)
      have h3 := hy (p+d)
      have h4 := hb (p+d+1) (by omega) hd
      rw [← Nat.add_assoc]; omega
  have bwd : ∀ d, d ≤ p - a → x (p-d) = 0 ∨ x (p-d) = u := by
    intro d
    induction d with
    | zero => intro _; simpa using hp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := h0u (p-(d+1)) (by omega) (by omega)
      have h3 := hy (p-(d+1))
      have h4 := hb (p-(d+1)) (by omega) (by omega)
      rw [show p - (d+1) + 1 = p - d by omega] at h3
      omega
  intro i hi1 hi2
  rcases Nat.lt_or_ge i p with h | h
  · have := bwd (p - i) (by omega); rwa [show p - (p-i) = i by omega] at this
  · have := fwd (i - p) (by omega); rwa [show p + (i-p) = i by omega] at this

/-- L3 also keeps a `u` in the parent window if the child window has one. -/
theorem L3_hasU {x y : Nat → Nat} (hy : ∀ i, y i = Int.natAbs ((x (i+1) : Int) - x i))
    {u a w : Nat} (hP : ∀ i, a ≤ i → i ≤ a + w → x i = 0 ∨ x i = u)
    (hM : ∃ i, a ≤ i ∧ i < a + w ∧ y i = u) (hu : 0 < u) :
    ∃ i, a ≤ i ∧ i ≤ a + w ∧ x i = u := by
  obtain ⟨j, hj1, hj2, hj⟩ := hM
  have := hy j
  rcases hP j hj1 (by omega) with h | h
  · exact ⟨j+1, by omega, by omega, by have := hP (j+1) (by omega) (by omega); omega⟩
  · exact ⟨j, hj1, by omega, h⟩

/-- L2 iterated: a large path from apex (k+s, c) up to row k inside the cone,
values non-decreasing upward (so total companion sum = f k p - f (k+s) c < D). -/
theorem large_path {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D : Nat} :
    ∀ s k c, (∀ i j, k ≤ i → i ≤ k + s → c ≤ j → j ≤ c + (k + s - i) → f i j ≤ 2*D) →
      D < f (k+s) c →
      ∃ p, c ≤ p ∧ p ≤ c + s ∧ f (k+s) c ≤ f k p ∧ D < f k p ∧ f k p ≤ 2*D := by
  intro s
  induction s with
  | zero =>
    intro k c hb hc
    exact ⟨c, Nat.le_refl _, by omega, by simp, by simpa using hc,
      hb k c (by omega) (by omega) (by omega) (by omega)⟩
  | succ s ih =>
    intro k c hb hc
    have hb' : ∀ i j, k+1 ≤ i → i ≤ (k+1) + s → c ≤ j → j ≤ c + ((k+1) + s - i) → f i j ≤ 2*D :=
      fun i j h1 h2 h3 h4 => hb i j (by omega) (by omega) h3 (by omega)
    rw [show k + (s+1) = (k+1) + s by omega] at hc
    obtain ⟨p, hp1, hp2, hp3, hp4, _⟩ := ih (k+1) c hb' hc
    have b0 := hb k p (by omega) (by omega) hp1 (by omega)
    have b1 := hb k (p+1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨q, hq, hq1, hq2, _⟩ := L2_step hf b0 b1 hp4
    rw [show k + (s+1) = (k+1) + s by omega]
    rcases hq with rfl | rfl
    · exact ⟨q, hp1, by omega, by omega, hq1, b0⟩
    · exact ⟨p+1, by omega, by omega, by omega, hq1, b1⟩

/-- Halving, weak form: apex > D in a 2D-band cone forces some entry in (D,2D] on every row. -/
theorem halving_weak {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D k t c : Nat} (_hkt : k ≤ t)
    (hb : ∀ i j, k ≤ i → i ≤ t → c ≤ j → j ≤ c + (t - i) → f i j ≤ 2*D)
    (hc : D < f t c) : ∀ r, k ≤ r → r ≤ t → ∃ p, c ≤ p ∧ p ≤ c + (t - r) ∧ D < f r p := by
  intro r hr1 hr2
  have hb' : ∀ i j, r ≤ i → i ≤ r + (t - r) → c ≤ j → j ≤ c + (r + (t-r) - i) → f i j ≤ 2*D :=
    fun i j h1 h2 h3 h4 => hb i j (by omega) (by omega) h3 (by omega)
  rw [show t = r + (t - r) by omega] at hc
  obtain ⟨p, h1, h2, _, h4, _⟩ := large_path hf (t - r) r c hb' hc
  exact ⟨p, h1, h2, h4⟩

theorem inv {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D ℓ : Nat} :
    ∀ s k c, (∀ i j, k ≤ i → i ≤ k + s → c ≤ j → j ≤ c + (k + s - i) → f i j ≤ 2*D) →
      D < f (k+s) c →
      (∃ r a u, k ≤ r ∧ r ≤ k+s ∧ c ≤ a ∧ a+ℓ ≤ c+(k+s-r) ∧ D < u ∧ u ≤ 2*D ∧ ((∀ j, a ≤ j → j ≤ a + ℓ → f r j = 0 ∨ f r j = u) ∧ ∃ j, a ≤ j ∧ j ≤ a + ℓ ∧ f r j = u)) ∨
      (∃ p a m, c ≤ a ∧ a ≤ p ∧ p ≤ a+m ∧ a+m ≤ c+s ∧ m ≤ ℓ ∧
        (∀ j, a ≤ j → j ≤ a+m → f k j = 0 ∨ f k j = f k p) ∧ D < f k p ∧ f k p ≤ 2*D ∧
        s + f (k+s) c * (ℓ+1) ≤ f k p * (ℓ+1) + m) := by
  intro s
  induction s with
  | zero =>
    intro k c hb hc
    refine Or.inr ⟨c, c, 0, Nat.le_refl _, Nat.le_refl _, by omega, by omega, by omega,
      fun j h1 h2 => ?_, by simpa using hc, hb k c (by omega) (by omega) (by omega) (by omega), by simp⟩
    right; rw [show j = c by omega]
  | succ s ih =>
    intro k c hb hc
    have hb' : ∀ i j, k+1 ≤ i → i ≤ (k+1) + s → c ≤ j → j ≤ c + ((k+1) + s - i) → f i j ≤ 2*D :=
      fun i j h1 h2 h3 h4 => hb i j (by omega) (by omega) h3 (by omega)
    have ek : k + (s+1) = (k+1) + s := by omega
    rw [ek] at hc ⊢
    rcases ih (k+1) c hb' hc with ⟨r, a, u, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨p, a, m, h1, h2, h3, h4, h5, hW, h6, h7, h8⟩
    · exact Or.inl ⟨r, a, u, by omega, h2, h3, by omega, h5, h6, h7⟩
    · have b0 := hb k p (by omega) (by omega) (by omega) (by omega)
      have b1 := hb k (p+1) (by omega) (by omega) (by omega) (by omega)
      have hL := L1 hf b0 b1 h6
      obtain ⟨q, hq, hq1, hq2, _⟩ := L2_step hf b0 b1 h6
      have bq : f k q ≤ 2*D := by rcases hq with rfl | rfl <;> assumption
      rcases Nat.lt_or_ge (f (k+1) p) (f k q) with hlt | hge
      · have m1 := Nat.mul_le_mul_right (ℓ+1) (show f (k+1) p + 1 ≤ f k q by omega)
        rw [Nat.add_mul, Nat.one_mul] at m1
        refine Or.inr ⟨q, q, 0, by omega, Nat.le_refl _, by omega, by omega, by omega,
          fun j h1 h2 => ?_, hq1, bq, by omega⟩
        right; rw [show j = q by omega]
      · have heq : f k q = f (k+1) p := by omega
        have hy : ∀ i, f (k+1) i = Int.natAbs ((f k (i+1) : Int) - f k i) := fun i => hf k i
        have hseed : f k q = 0 ∨ f k q = f (k+1) p := Or.inr heq
        have hW' : ∀ i, a ≤ i → i < a + (m+1) → f (k+1) i = 0 ∨ f (k+1) i = f (k+1) p :=
          fun i h1 h2 => hW i h1 (by omega)
        have hX := L3 hy h6 (fun i h1 h2 => hb k i (by omega) (by omega) (by omega) (by omega))
          hW' (show a ≤ q by omega) (show q ≤ a + (m+1) by omega) hseed
        rcases Nat.lt_or_ge m ℓ with hm | hm
        · refine Or.inr ⟨q, a, m+1, h1, by omega, by omega, by omega, hm, fun j h1 h2 => ?_, hq1, bq, by rw [heq]; omega⟩
          rw [heq]; exact hX j h1 (by omega)
        · left
          by_cases hqe : q = a + m + 1
          · refine ⟨k, a+1, f (k+1) p, Nat.le_refl _, by omega, by omega, by omega, h6, by omega,
              fun j h1 h2 => hX j (by omega) (by omega), q, by omega, by omega, heq⟩
          · refine ⟨k, a, f (k+1) p, Nat.le_refl _, by omega, h1, by omega, h6, by omega,
              fun j h1 h2 => hX j h1 (by omega), q, by omega, by omega, heq⟩

theorem halving_main {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {D k t c ℓ : Nat} (hkt : k ≤ t)
    (hb : ∀ i j, k ≤ i → i ≤ t → c ≤ j → j ≤ c + (t - i) → f i j ≤ 2*D)
    (hh : D * (ℓ+1) ≤ t - k) (hc : D < f t c) :
    ∃ r a u, k ≤ r ∧ r ≤ t ∧ c ≤ a ∧ a + ℓ ≤ c + (t - r) ∧ D < u ∧ u ≤ 2*D ∧ ((∀ j, a ≤ j → j ≤ a + ℓ → f r j = 0 ∨ f r j = u) ∧ ∃ j, a ≤ j ∧ j ≤ a + ℓ ∧ f r j = u) := by
  have et : t = k + (t - k) := by omega
  have hb' : ∀ i j, k ≤ i → i ≤ k + (t-k) → c ≤ j → j ≤ c + (k + (t-k) - i) → f i j ≤ 2*D :=
    fun i j h1 h2 h3 h4 => hb i j h1 (by omega) h3 (by omega)
  rw [et] at hc
  rcases inv (ℓ := ℓ) hf (t-k) k c hb' hc with ⟨r, a, u, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨p, a, m, _, _, _, _, h5, _, h6, h7, h8⟩
  · exact ⟨r, a, u, h1, by omega, h3, by omega, h5, h6, h7⟩
  · exfalso
    have m1 := Nat.mul_le_mul_right (ℓ+1) (show D + 1 ≤ f (k + (t-k)) c by omega)
    have m2 := Nat.mul_le_mul_right (ℓ+1) h7
    rw [Nat.add_mul, Nat.one_mul] at m1
    rw [Nat.mul_assoc, Nat.two_mul] at m2
    omega


/- Dyadic decay (Agent 106A). -/

theorem inherit {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {k c n B : Nat}
    (hb : ∀ j, c ≤ j → j ≤ c + n → f k j ≤ B) :
    ∀ d j, c ≤ j → j + d ≤ c + n → f (k+d) j ≤ B := by
  intro d
  induction d with
  | zero => intro j h1 h2; exact hb j h1 (by omega)
  | succ d ih =>
    intro j h1 h2
    have e := hf (k+d) j
    have a1 := ih j h1 (by omega)
    have a2 := ih (j+1) (by omega) (by omega)
    rw [show k + (d+1) = (k+d)+1 by omega, e]; omega

theorem band_step {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {k c n ℓ D k0 R : Nat} (hk0 : k ≤ k0)
    (hbnd : ∀ i j, k0 ≤ i → i ≤ k + n → i ≤ R → c ≤ j → j + (i - k) ≤ c + n → f i j ≤ 2*D)
    (hwin : ∀ r a u, k ≤ r → r ≤ R → c ≤ a → a + ℓ ≤ c + n - (r - k) → D < u → ¬ ((∀ j, a ≤ j → j ≤ a + ℓ → f r j = 0 ∨ f r j = u) ∧ ∃ j, a ≤ j ∧ j ≤ a + ℓ ∧ f r j = u)) :
    ∀ i j, k0 + D*(ℓ+1) ≤ i → i ≤ k + n → i ≤ R → c ≤ j → j + (i - k) ≤ c + n → f i j ≤ D := by
  intro i j h1 h2 hR h3 h4
  apply Nat.le_of_not_lt; intro hc
  obtain ⟨r, a, u, r1, r2, r3, r4, r5, _, r7⟩ := halving_main (k := k0) (t := i) (c := j) (ℓ := ℓ) hf
    (by omega) (fun i' j' g1 g2 g3 g4 => hbnd i' j' g1 (by omega) (by omega) (by omega) (by omega)) (by omega) hc
  exact hwin r a u (by omega) (by omega) (by omega) (by omega) r5 r7

theorem dyadic_decay {f : Nat → Nat → Nat} (hf : ∀ k j, f (k+1) j = Int.natAbs ((f k (j+1) : Int) - f k j)) {S s0 ℓ k c n R : Nat} (hs : s0 ≤ S)
    (hb : ∀ j, c ≤ j → j ≤ c + n → f k j ≤ 2^(S+1))
    (hwin : ∀ r a u, k ≤ r → r ≤ R → c ≤ a → a + ℓ ≤ c + n - (r - k) → 2^s0 < u → ¬ ((∀ j, a ≤ j → j ≤ a + ℓ → f r j = 0 ∨ f r j = u) ∧ ∃ j, a ≤ j ∧ j ≤ a + ℓ ∧ f r j = u)) :
    ∀ i j, k + 2^(S+1)*(ℓ+1) ≤ i → i ≤ k + n → i ≤ R → c ≤ j → j + (i - k) ≤ c + n → f i j ≤ 2^s0 := by
  have hI := inherit hf hb
  have Q : ∀ m, m ≤ S + 1 - s0 → ∀ i j, k + (2^(S+1) - 2^(S+1-m))*(ℓ+1) ≤ i → i ≤ k + n → i ≤ R →
      c ≤ j → j + (i - k) ≤ c + n → f i j ≤ 2^(S+1-m) := by
    intro m
    induction m with
    | zero =>
      intro _ i j h1 h2 _ h3 h4
      have := hI (i - k) j h3 (by omega)
      rwa [show k + (i - k) = i by omega] at this
    | succ m ih =>
      intro hm
      have e1 : 2^(S+1-m) = 2 * 2^(S-m) := by
        rw [show S+1-m = (S-m)+1 by omega, Nat.pow_succ, Nat.mul_comm]
      have e2 : S+1-(m+1) = S-m := by omega
      have hle : 2^(S-m) * 2 ≤ 2^(S+1) := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hs0 : 2^s0 ≤ 2^(S-m) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [e2]
      have ih' := ih (by omega)
      rw [e1] at ih'
      generalize 2^(S-m) = X at ih' hle hs0 ⊢
      generalize 2^(S+1) = P at ih' hle ⊢
      have st := band_step (D := X) (ℓ := ℓ) (k0 := k + (P - 2*X)*(ℓ+1)) (R := R) hf (by omega) ih'
        (fun r a u g1 g1' g2 g3 g4 => hwin r a u g1 g1' g2 g3 (by omega))
      intro i j h1 h2 hR h3 h4
      have e3 : (P - X) * (ℓ+1) = (P - 2*X)*(ℓ+1) + X*(ℓ+1) := by
        rw [← Nat.add_mul, show P - 2*X + X = P - X by omega]
      exact st i j (by omega) h2 hR h3 h4
  intro i j h1 h2 hR h3 h4
  have q := Q (S+1-s0) (Nat.le_refl _)
  rw [show S+1-(S+1-s0) = s0 by omega] at q
  have m1 : (2^(S+1) - 2^s0)*(ℓ+1) ≤ 2^(S+1)*(ℓ+1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact q i j (by omega) h2 hR h3 h4

end OMA.R_Gilbreath_gilbreath_conjecture_R2_H2_R1.Dy

namespace OMA.R_Gilbreath_gilbreath_conjecture_R2_H2_R1
open Gilbreath

/-- RH-strength prime-gap bound (R3.H2 form): `p_{j+1} - p_j ≤ 2(⌊√p_{j+1}⌋+1)(⌊log₂ p_{j+1}⌋+1)`
for `j ≥ 1`. Conditional on RH (Carneiro–Milinovich–Soundararajan; our R3.H2.R1). -/
def H1 : Prop := ∀ j : ℕ, 1 ≤ j → Gilbreath.d 1 j ≤
  2 * (Nat.sqrt (Gilbreath.d 0 (j + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (j + 1)) + 1)

/-- No `{0,u}`-window (`u > 8`, containing `u`) of length `ℓ(m)` in rows `1 ≤ r ≤ ⌊m/2⌋`, `m ≥ 2^38`,
inside the triangle. -/
def H2 : Prop := ∀ m r a u : ℕ, 2^38 ≤ m → 1 ≤ r → r ≤ m/2 → 1 ≤ a → a + (m / (4 * (2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1))) - 2) ≤ m - r + 1 →
  8 < u → ¬ ((∀ i ≤ (m / (4 * (2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1))) - 2), d r (a+i) = 0 ∨ d r (a+i) = u) ∧ ∃ i ≤ (m / (4 * (2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1))) - 2), d r (a+i) = u)

section ArithProof
open Nat Finset

theorem cheb (n : ℕ) (hn : n ≠ 0) : 2 ^ n ≤ (n + 1) * n ^ (Nat.primeCounting n) := by
  have h1 : 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
  have h2 : Nat.lcmUpto n ≤ n ^ (Nat.primeCounting n) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_log_le_self p hn)
  calc 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := h1
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem nth_le (k N : ℕ) (h : k < Nat.primeCounting N) : Nat.nth Nat.Prime k ≤ N := by
  have : Nat.nth Nat.Prime k < N + 1 := by
    apply Nat.nth_lt_of_lt_count
    simpa [Nat.primeCounting, Nat.primeCounting'] using h
  omega

theorem pbound (m : ℕ) (hm : 2^38 ≤ m) :
    Nat.nth Nat.Prime (m + 1) ≤ 2 * m * (Nat.log 2 m + 8) := by
  have hpow : ∀ n : ℕ, n < 2 ^ n := fun n => by
    exact Nat.lt_two_pow_self
  apply nth_le
  have h38 : (2:ℕ)^38 = 274877906944 := by norm_num
  have hm0 : m ≠ 0 := by omega
  set L := Nat.log 2 m with hL
  have hmL : m < 2 ^ (L+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hLm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
  have hL8 : L + 8 < 2 ^ (L+8) := hpow _
  have hLlt : L < 2 ^ L := hpow _
  set N := 2 * m * (L + 8) with hN
  have hN0 : N ≠ 0 := by rw [hN]; positivity
  have hNlt : N < 2 ^ (2*L+10) := by
    have e : (2:ℕ) ^ (2*L+10) = 2 * 2^(L+1) * 2^(L+8) := by ring
    rw [e, hN]
    exact Nat.mul_lt_mul'' (by omega) hL8
  have hK : Nat.log 2 N < 2*L+10 := Nat.log_lt_of_lt_pow hN0 hNlt
  set K := Nat.log 2 N with hKdef
  have hNK : N < 2^(K+1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hc := cheb N hN0
  have h1 : (N+1) * N^(Nat.primeCounting N) ≤ 2^(K+1) * (2^(K+1))^(Nat.primeCounting N) :=
    Nat.mul_le_mul hNK (Nat.pow_le_pow_left hNK.le _)
  have h2 : 2^N ≤ 2^((K+1)*(Nat.primeCounting N + 1)) := by
    calc 2^N ≤ _ := hc
      _ ≤ _ := h1
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3 : N ≤ (K+1)*(Nat.primeCounting N + 1) := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  by_contra hcon
  push_neg at hcon
  have h4 : (K+1)*(Nat.primeCounting N + 1) ≤ (2*L+10)*(m+2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : 2 * m * (L + 8) ≤ (2*L+10)*(m+2) := le_trans h3 h4
  nlinarith

theorem arith_helper2 (k : ℕ) (hk : 38 ≤ k) :
    (k + 8) * (2 * k + 2) ^ 2 * 2 ^ 15 ≤ 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 3 = (n - 3) + 1 := by omega
    rw [e, _root_.pow_succ]
    have : (n + 1 + 8) * (2 * (n + 1) + 2) ^ 2 ≤ 2 * ((n + 8) * (2 * n + 2) ^ 2) := by
      nlinarith
    calc (n + 1 + 8) * (2 * (n + 1) + 2) ^ 2 * 2 ^ 15
        ≤ 2 * ((n + 8) * (2 * n + 2) ^ 2) * 2 ^ 15 := Nat.mul_le_mul_right _ this
      _ = 2 * ((n + 8) * (2 * n + 2) ^ 2 * 2 ^ 15) := by ring
      _ ≤ 2 * 2 ^ (n - 3) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n - 3) * 2 := by ring

/-- Closing arithmetic inequality (proved by agent 112B). -/
theorem arith (m : ℕ) (hm : 2^38 ≤ m) :
    16 * (Nat.sqrt (2 * m * (Nat.log 2 m + 8)) + 1) *
      (Nat.log 2 (2 * m * (Nat.log 2 m + 8)) + 1) ≤ m / 8 := by
  set k := Nat.log 2 m with hkdef
  have hm0 : m ≠ 0 := by positivity
  have hk : 38 ≤ k := by
    rw [hkdef]; exact Nat.le_log_of_pow_le (by norm_num) hm
  have h2 : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h1 : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm0
  set u := 2 ^ (k - 3) with hu
  have hku : 2 ^ k = 8 * u := by
    rw [hu, show (8:ℕ) = 2^3 by norm_num, ← _root_.pow_add]; congr 1; omega
  have hm16 : m < 16 * u := by
    have : 2 ^ (k+1) = 16 * u := by rw [_root_.pow_succ, hku]; ring
    omega
  have h8u : u ≤ m / 8 := by omega
  have hH := arith_helper2 k hk
  set A := 2 * m * (k + 8) with hA
  set s := Nat.sqrt A
  set L := Nat.log 2 A
  have hk8 : k + 8 ≤ 2 ^ k := by
    have : k + 8 ≤ (k + 8) * (2 * k + 2) ^ 2 * 2 ^ 15 := by
      have : 1 ≤ (2 * k + 2) ^ 2 * 2 ^ 15 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc k + 8 = (k + 8) * 1 := by ring
        _ ≤ (k + 8) * ((2 * k + 2) ^ 2 * 2 ^ 15) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have : 2 ^ (k - 3) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hAlt : A < 2 ^ (2 * k + 2) := by
    calc A = 2 * m * (k + 8) := rfl
      _ < 2 * 2 ^ (k + 1) * (k + 8) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ 2 * 2 ^ (k + 1) * 2 ^ k := Nat.mul_le_mul_left _ hk8
      _ = 2 ^ (2 * k + 2) := by
        rw [show 2 * k + 2 = k + k + 2 by omega, _root_.pow_add, _root_.pow_add]; ring
  have hL : L + 1 ≤ 2 * k + 2 := by
    have hA0 : A ≠ 0 := by positivity
    have := Nat.log_lt_of_lt_pow hA0 hAlt
    omega
  have hss : s * s ≤ A := Nat.sqrt_le A
  have hs1 : 1 ≤ s := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    have := Nat.lt_succ_sqrt A
    have hA0 : A ≠ 0 := by positivity
    rw [show Nat.sqrt A = s from rfl, h0] at this; omega
  have key : (16 * (s + 1) * (L + 1)) * (16 * (s + 1) * (L + 1)) < u * u := by
    have e1 : (s + 1) * (s + 1) ≤ 4 * (s * s) := by nlinarith
    have e2 : (L + 1) * (L + 1) ≤ (2 * k + 2) ^ 2 := by rw [_root_.sq]; exact Nat.mul_le_mul hL hL
    have e3 : A * (2 * k + 2) ^ 2 < 32 * u * ((k + 8) * (2 * k + 2) ^ 2) := by
      calc A * (2 * k + 2) ^ 2 = (2 * m) * ((k + 8) * (2 * k + 2) ^ 2) := by rw [hA]; ring
        _ < 32 * u * ((k + 8) * (2 * k + 2) ^ 2) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (16 * (s + 1) * (L + 1)) * (16 * (s + 1) * (L + 1))
        = 256 * ((s + 1) * (s + 1)) * ((L + 1) * (L + 1)) := by ring
      _ ≤ 256 * (4 * (s * s)) * (2 * k + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) e2
      _ ≤ 1024 * (A * (2 * k + 2) ^ 2) := by
          have := Nat.mul_le_mul_right ((2 * k + 2) ^ 2) hss
          nlinarith
      _ < 1024 * (32 * u * ((k + 8) * (2 * k + 2) ^ 2)) := by omega
      _ = ((k + 8) * (2 * k + 2) ^ 2 * 2 ^ 15) * u := by ring
      _ ≤ u * u := Nat.mul_le_mul_right _ hH
  have : 16 * (s + 1) * (L + 1) < u := Nat.mul_self_lt_mul_self_iff.mp key
  omega

/-- Arithmetic side condition `8 G(m) ≤ m/8` for `m ≥ 2^38` (proved; Chebyshev-type bound
`p_{m+1} ≤ 2m(log₂ m + 8)`). -/
theorem h3_proof : ∀ m : ℕ, 2^38 ≤ m → 8 * (2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1)) ≤ m / 8 := by
  intro m hm
  have hp := pbound m hm
  have hd : Gilbreath.d 0 (m + 1) = Nat.nth Nat.Prime (m + 1) := rfl
  rw [hd]
  calc 8 * (2 * (Nat.sqrt (Nat.nth Nat.Prime (m + 1)) + 1) * (Nat.log 2 (Nat.nth Nat.Prime (m + 1)) + 1))
      = 16 * (Nat.sqrt (Nat.nth Nat.Prime (m + 1)) + 1) * (Nat.log 2 (Nat.nth Nat.Prime (m + 1)) + 1) := by ring
    _ ≤ 16 * (Nat.sqrt (2 * m * (Nat.log 2 m + 8)) + 1) *
      (Nat.log 2 (2 * m * (Nat.log 2 m + 8)) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.succ_le_succ (Nat.sqrt_le_sqrt hp)))
          (Nat.succ_le_succ (Nat.log_mono_right hp))
    _ ≤ m / 8 := arith m hm

end ArithProof

lemma isDiff_d : ∀ k j, Gilbreath.d (k+1) j = Int.natAbs ((Gilbreath.d k (j+1) : Int) - Gilbreath.d k j) := fun _ _ => rfl

lemma d0_mono {a b : ℕ} (h : a ≤ b) : d 0 a ≤ d 0 b :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h

lemma G_ge (m : ℕ) (hm : 2^38 ≤ m) : 8 ≤ 2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1) := by
  have h1 : m + 1 ≤ d 0 (m+1) := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have h2 : 3 ≤ Nat.sqrt (d 0 (m+1)) := Nat.le_sqrt.mpr (by omega)
  have : 2 * 4 * 1 ≤ 2 * (Nat.sqrt (d 0 (m + 1)) + 1) * (Nat.log 2 (d 0 (m + 1)) + 1) := by
    gcongr <;> omega
  simpa using this

lemma d1_le (h1 : H1) (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : d 1 j ≤ 2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1) := by
  refine (h1 j hj).trans ?_
  have hp := d0_mono (show j + 1 ≤ m + 1 by omega)
  gcongr

theorem T_proof (h1 : H1) (h2 : H2) : ∀ m j : ℕ, 2^38 ≤ m → 1 ≤ j → j ≤ m - m/2 + 1 →
    Gilbreath.d (m/2) j ≤ 8 := by
  intro m j hm hj1 hj2
  have h2m := h2 m
  have g8 := G_ge m hm
  have g3 := h3_proof m hm
  set g := 2 * (Nat.sqrt (Gilbreath.d 0 (m + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (m + 1)) + 1) with hg
  set S := Nat.log 2 g with hS
  have hpow : 2^S ≤ g := Nat.pow_log_le_self 2 (by omega)
  have hlt : g < 2^(S+1) := Nat.lt_pow_succ_log_self (by norm_num) g
  have hS3 : 3 ≤ S := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hP : 2^(S+1) ≤ 2 * g := by rw [Nat.pow_succ]; omega
  set l := m / (4 * g) - 2 with hl
  set Q := m / (4 * g) with hQ
  have hl' : l = Q - 2 := rfl
  have hdiv : (4 * g) * Q ≤ m := Nat.mul_div_le m (4 * g)
  have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hgl : g * l + 2 * g = g * Q := by
    rw [hl', show g * (Q - 2) + 2 * g = g * (Q - 2 + 2) by ring, Nat.sub_add_cancel hQ2]
  have hdepth : 2^(S+1) * (l+1) ≤ 2 * (g * l) + 2 * g := by
    calc 2^(S+1) * (l+1) ≤ (2*g) * (l+1) := Nat.mul_le_mul_right _ hP
      _ = 2 * (g * l) + 2 * g := by ring
  have hdiv' : 4 * (g * Q) ≤ m := by rw [← Nat.mul_assoc]; exact hdiv
  have key := Dy.dyadic_decay (f := Gilbreath.d) isDiff_d (S := S) (s0 := 3) (ℓ := l)
    (k := 1) (c := 1) (n := m - 1) (R := m/2) hS3
    (fun j' a b => (d1_le h1 m j' a (by omega)).trans hlt.le)
    (by
      intro r a u r1 r2 a1 ha hu hW
      apply h2m r a u hm r1 r2 a1 (by omega) (by norm_num at hu; omega)
      obtain ⟨hW1, i0, hi1, hi2, hi3⟩ := hW
      refine ⟨fun i hi => hW1 (a+i) (by omega) (by omega), i0 - a, by omega, ?_⟩
      rw [show a + (i0 - a) = i0 by omega]; exact hi3)
  have := key (m/2) j (by omega) (by omega) le_rfl hj1 (by omega)
  simpa using this

/-- Desk form: the two hypotheses imply R2's `H2` (the side condition is proved, `h3_proof`). -/
theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R2.H2 := by
  intro h1 h2 m j hm hj1 hj2
  have hm' : 2^38 ≤ m := hm
  exact T_proof h1 h2 m j hm' hj1 hj2

end OMA.R_Gilbreath_gilbreath_conjecture_R2_H2_R1

