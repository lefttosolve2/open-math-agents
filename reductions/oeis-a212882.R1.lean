import OMAStatements.S_oeis_a212882

/-!
Four simultaneous prime values on an explicit progression give a squarefree
Korselt number. The exact divisibility and strict growth hold for every odd
parameter, including composite parameters.
-/

namespace OMA.R_oeis_a212882_R1

open OMA.S_oeis_a212882 (IsCarmichael)

private def step (p j : ℕ) : ℕ :=
  6 * ((p / 2) * (p / 2 + 1) + p * j)

private def product (p t : ℕ) : ℕ :=
  (t + 1) * (2 * t + 1) * (p * t + 1) * (2 * p * t + 1)

private def PrimeRow (p j : ℕ) : Prop :=
  let t := step p j
  (t + 1).Prime ∧ (2 * t + 1).Prime ∧ (p * t + 1).Prime ∧ (2 * p * t + 1).Prime

private theorem step_pos {p : ℕ} (hp : 3 ≤ p) (j : ℕ) : 0 < step p j := by
  have hb : 0 < p / 2 := by omega
  unfold step
  positivity

private theorem product_sub_one {p : ℕ} (ho : Odd p) (j : ℕ) :
    (2 * p * step p j) ∣ (product p (step p j) - 1) := by
  let b := p / 2
  let u := b * (b + 1) + p * j
  let t := step p j
  have ht : t = 6 * u := rfl
  obtain ⟨v, hv⟩ := ho
  have hp : p = 2 * b + 1 := by dsimp [b]; omega
  have hres : 2 * t + 3 = p * (6 * b + 3 + 12 * j) := by
    rw [ht]
    dsimp [u]
    rw [hp]
    ring
  let k := 3 * (b + 1) + 6 * j + 3 * u * (9 + 2 * p + (6 + 6 * p) * t + 4 * p * t ^ 2)
  have h : product p t = 1 + (2 * p * t) * k := calc
    product p t = 1 + t * ((2 * t + 3) + p * (3 + t *
        (9 + 2 * p + (6 + 6 * p) * t + 4 * p * t ^ 2))) := by unfold product; ring
    _ = 1 + (2 * p * t) * k := by
      rw [hres]
      have hh : t * (9 + 2 * p + (6 + 6 * p) * t + 4 * p * t ^ 2) =
          6 * u * (9 + 2 * p + (6 + 6 * p) * t + 4 * p * t ^ 2) :=
        congrArg (fun x => x * (9 + 2 * p + (6 + 6 * p) * t + 4 * p * t ^ 2)) ht
      rw [hh]
      dsimp only [k]
      ring
  change (2 * p * t) ∣ product p t - 1
  exact ⟨k, by omega⟩

private theorem carmichael {p j : ℕ} (ho : Odd p) (hp : 3 ≤ p)
    (hr : PrimeRow p j) : IsCarmichael (product p (step p j)) := by
  let t := step p j
  let A := t + 1
  let B := 2 * t + 1
  let C := p * t + 1
  let D := 2 * p * t + 1
  change A.Prime ∧ B.Prime ∧ C.Prime ∧ D.Prime at hr
  obtain ⟨ha, hb, hc, hd⟩ := hr
  have ht := step_pos hp j
  have hab : A < B := by dsimp [A, B, t] at *; omega
  have hbc : B < C := by dsimp [B, C, t] at *; nlinarith
  have hcd : C < D := by dsimp [C, D, t] at *; nlinarith
  have co {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hlt : r < s) : Nat.Coprime r s :=
    (Nat.coprime_primes hr hs).2 hlt.ne
  have hsAB : Squarefree (A * B) :=
    (Nat.squarefree_mul (co ha hb hab)).2 ⟨ha.squarefree, hb.squarefree⟩
  have hsABC : Squarefree (A * B * C) := (Nat.squarefree_mul
    (Nat.coprime_mul_iff_left.mpr ⟨co ha hc (hab.trans hbc), co hb hc hbc⟩)).2
    ⟨hsAB, hc.squarefree⟩
  have hsABCD : Squarefree (A * B * C * D) := (Nat.squarefree_mul
    (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨co ha hd (hab.trans (hbc.trans hcd)), co hb hd (hbc.trans hcd)⟩, co hc hd hcd⟩)).2
    ⟨hsABC, hd.squarefree⟩
  have hgt : 1 < A * B * C := by
    nlinarith [ha.two_le, hb.two_le, hc.two_le,
      Nat.mul_le_mul ha.two_le hb.two_le,
      Nat.mul_le_mul (Nat.mul_le_mul ha.two_le hb.two_le) hc.two_le]
  change IsCarmichael (A * B * C * D)
  refine ⟨?_, Nat.not_prime_mul (by omega) hd.ne_one, hsABCD, ?_⟩
  · have h := Nat.mul_le_mul (show 2 ≤ A * B * C by omega) hd.two_le
    omega
  intro q hq hdiv
  have hk : (2 * p * t) ∣ (A * B * C * D - 1) := product_sub_one ho j
  have hA : A - 1 ∣ 2 * p * t := by
    change t + 1 - 1 ∣ 2 * p * t
    refine ⟨2 * p, ?_⟩
    simp [Nat.mul_comm]
  have hB : B - 1 ∣ 2 * p * t := by
    change 2 * t + 1 - 1 ∣ 2 * p * t
    refine ⟨p, ?_⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hC : C - 1 ∣ 2 * p * t := by
    change p * t + 1 - 1 ∣ 2 * p * t
    refine ⟨2, ?_⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hD : D - 1 ∣ 2 * p * t := by simp [D]
  rcases hq.dvd_mul.mp hdiv with hdiv | hdiv
  · rcases hq.dvd_mul.mp hdiv with hdiv | hdiv
    · rcases hq.dvd_mul.mp hdiv with hdiv | hdiv
      · rw [(Nat.prime_dvd_prime_iff_eq hq ha).mp hdiv]; exact hA.trans hk
      · rw [(Nat.prime_dvd_prime_iff_eq hq hb).mp hdiv]; exact hB.trans hk
    · rw [(Nat.prime_dvd_prime_iff_eq hq hc).mp hdiv]; exact hC.trans hk
  · rw [(Nat.prime_dvd_prime_iff_eq hq hd).mp hdiv]; exact hD.trans hk

private theorem product_mono {p : ℕ} (hp : 3 ≤ p) :
    StrictMono (fun j => product p (step p j)) := by
  intro i j hij
  have hp' : 0 < p := by omega
  have ht : step p i < step p j := by
    unfold step
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hp') _) (by decide)
  have hB : 2 * step p i + 1 ≤ 2 * step p j + 1 := by omega
  have hC : p * step p i + 1 ≤ p * step p j + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left p ht.le) 1
  have hD : 2 * p * step p i + 1 ≤ 2 * p * step p j + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left (2 * p) ht.le) 1
  change product p (step p i) < product p (step p j)
  unfold product
  exact Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (by omega : step p i + 1 < step p j + 1) hB (by omega)) hC
      (by omega)) hD (by omega)

/-- Simultaneous prime values of the four affine forms for odd prime parameters. -/
def H1 : Prop := ∀ p : ℕ, Odd p → 3 ≤ p → p.Prime → Set.Infinite {j : ℕ | PrimeRow p j}

/-- Simultaneous prime values of the same forms for odd composite parameters. -/
def H2 : Prop := ∀ p : ℕ, Odd p → 3 ≤ p → ¬p.Prime → Set.Infinite {j : ℕ | PrimeRow p j}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212882.main := by
  intro primes composites p ho hp
  have hr : Set.Infinite {j : ℕ | PrimeRow p j} := by
    by_cases h : p.Prime
    · exact primes p ho hp h
    · exact composites p ho hp h
  refine (hr.image (product_mono hp).injective.injOn).mono ?_
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨carmichael ho hp hj, step p j + 1, by omega, ?_⟩
  unfold product
  have h₁ : 2 * (step p j + 1) - 1 = 2 * step p j + 1 := by omega
  have h₂ : p * (step p j + 1) - p = p * step p j := by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have h₃ : 2 * p * (step p j + 1) - 2 * p = 2 * p * step p j := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  rw [h₁, h₂, h₃]

end OMA.R_oeis_a212882_R1
