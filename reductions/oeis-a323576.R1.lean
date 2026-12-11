import OMAStatements.S_oeis_a323576

-- Reduction oeis-a323576.R1 of A323576: Primes p such that 2 is a primitive root modulo p while 128 is not.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a323576_R1

open Filter OMA.S_oeis_a323576

private theorem primitiveTwo_of_primitive128 {p : ℕ} (hp : p.Prime)
    (h128 : orderOf (128 : ZMod p) = p - 1) : orderOf (2 : ZMod p) = p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow : orderOf ((2 : ZMod p) ^ 7) = p - 1 := by
    convert h128 using 2 <;> norm_num
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hzero : 0 = p - 1 := by
      simpa [hz, orderOf_zero] using hpow
    have := hp.one_lt
    omega
  have hdiv : p - 1 ∣ orderOf (2 : ZMod p) := by
    rw [← hpow]
    exact orderOf_pow_dvd 7
  exact Nat.dvd_antisymm (ZMod.orderOf_dvd_card_sub_one htwo) hdiv

private theorem count_ratio (N : ℕ) :
    (count N : ℝ) / (Nat.primeCounting N : ℝ) =
      (((Finset.range (N + 1)).filter fun p =>
        p.Prime ∧ orderOf (2 : ZMod p) = p - 1).card : ℝ) / (Nat.primeCounting N : ℝ) -
      (((Finset.range (N + 1)).filter fun p =>
        p.Prime ∧ orderOf (128 : ZMod p) = p - 1).card : ℝ) / (Nat.primeCounting N : ℝ) := by
  let withTwo := (Finset.range (N + 1)).filter (fun p =>
    p.Prime ∧ orderOf (2 : ZMod p) = p - 1)
  let with128 := (Finset.range (N + 1)).filter (fun p =>
    p.Prime ∧ orderOf (128 : ZMod p) = p - 1)
  have hsub : with128 ⊆ withTwo := by
    intro p hp
    obtain ⟨hN, hPrime, h128⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hN, hPrime, primitiveTwo_of_primitive128 hPrime h128⟩
  have hcount : count N = (withTwo \ with128).card := by
    unfold count
    congr 1
    ext p
    simp only [withTwo, with128, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hcard : count N + with128.card = withTwo.card := by
    rw [hcount]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcast : (count N : ℝ) + (with128.card : ℝ) = (withTwo.card : ℝ) := by
    exact_mod_cast hcard
  change (count N : ℝ) / _ = (withTwo.card : ℝ) / _ - (with128.card : ℝ) / _
  rw [eq_sub_of_add_eq hcast, sub_div]

/-- The Artin density for the base `2`. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (((Finset.range (N + 1)).filter fun p =>
      p.Prime ∧ orderOf (2 : ZMod p) = p - 1).card : ℝ) / (Nat.primeCounting N : ℝ))
    atTop (nhds artinConst)

/-- The Artin density for the base `2^7`, with the Euler factor at `7` adjusted. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (((Finset.range (N + 1)).filter fun p =>
      p.Prime ∧ orderOf (128 : ZMod p) = p - 1).card : ℝ) / (Nat.primeCounting N : ℝ))
    atTop (nhds ((35 / 41 : ℝ) * artinConst))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323576.main := by
  intro hTwo h128
  have hd := hTwo.sub h128
  rw [show artinConst - (35 / 41 : ℝ) * artinConst = (6 / 41 : ℝ) * artinConst by ring] at hd
  convert hd using 1
  funext N
  exact count_ratio N

end OMA.R_oeis_a323576_R1
