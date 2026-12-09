import SmallCoordinateCount

namespace TernaryObstructions.SparseCoordinateCover

/-- For each odd coordinate below the power of two a, the modulus preserves an
odd valuation of a²−z² at a prime congruent to three modulo four. -/
def Covers (a D : ℕ) : Prop :=
  ∀ z < a, Odd z → ∃ p v : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd v ∧
    p ^ v ∣ a ^ 2 - z ^ 2 ∧ ¬ p ^ (v + 1) ∣ a ^ 2 - z ^ 2 ∧ p ^ (v + 1) ∣ D

theorem exists_obstruction {a z : ℕ} (ae : Even a) (zo : Odd z) (za : z < a) :
    ∃ p v : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd v ∧ p ^ v ∣ a ^ 2 - z ^ 2 ∧
      ¬ p ^ (v + 1) ∣ a ^ 2 - z ^ 2 := by
  let R := a ^ 2 - z ^ 2
  have squares := Nat.pow_lt_pow_left za (by decide : 2 ≠ 0)
  have nz : R ≠ 0 := by dsimp [R]; omega
  have add : R + z ^ 2 = a ^ 2 := Nat.sub_add_cancel squares.le
  have modFour := congrArg (fun t : ℕ => t % 4) add
  change (R + z ^ 2) % 4 = a ^ 2 % 4 at modFour
  rw [Nat.add_mod, CoordinateCount.odd_square_mod_four, CoordinateCount.odd_square_mod_four,
    Nat.odd_iff.mp zo, Nat.even_iff.mp ae] at modFour
  have bad : ¬ ∃ u v : ℕ, R = u ^ 2 + v ^ 2 := by
    rintro ⟨u, v, h⟩
    rw [h, Nat.add_mod (u ^ 2), CoordinateCount.odd_square_mod_four,
      CoordinateCount.odd_square_mod_four] at modFour
    omega
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨p, mem, three, parity⟩ := bad
  have pp := Nat.prime_of_mem_primeFactors mem
  refine ⟨p, R.factorization p, pp, three, Nat.not_even_iff_odd.mp ?_,
    (pp.pow_dvd_iff_le_factorization nz).mpr le_rfl, ?_⟩
  · rwa [Nat.factorization_def _ pp]
  · exact fun h => Nat.not_succ_le_self _ ((pp.pow_dvd_iff_le_factorization nz).mp h)

private def eligible (R p : ℕ) : Prop :=
  p.Prime ∧ p % 4 = 3 ∧ Odd (R.factorization p)

private theorem has_eligible {a z : ℕ} (ae : Even a) (zo : Odd z) (za : z < a) :
    ∃ p, eligible (a ^ 2 - z ^ 2) p := by
  obtain ⟨p, v, pp, three, vo, lo, hi⟩ := exists_obstruction ae zo za
  have lt := Nat.pow_lt_pow_left za (by decide : 2 ≠ 0)
  have nz : a ^ 2 - z ^ 2 ≠ 0 := by omega
  have l := (pp.pow_dvd_iff_le_factorization nz).mp lo
  have u := mt (pp.pow_dvd_iff_le_factorization nz).mpr hi
  exact ⟨p, pp, three, (show v = (a ^ 2 - z ^ 2).factorization p by omega) ▸ vo⟩

/-- The least inert prime with odd valuation in the residual. -/
noncomputable def leastPrime (R : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, eligible R p then Nat.find h else 1

theorem leastPrime_le {R p : ℕ} (pp : p.Prime) (three : p % 4 = 3)
    (odd : Odd (R.factorization p)) : leastPrime R ≤ p := by
  classical
  have h : eligible R p := ⟨pp, three, odd⟩
  simp only [leastPrime, dif_pos (Exists.intro p h)]
  exact Nat.find_min' _ h

noncomputable def selected (a : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range a).filter Odd).image fun z => leastPrime (a ^ 2 - z ^ 2)

noncomputable def modulus (a : ℕ) : ℕ :=
  ∏ p ∈ selected a, p ^ (p.log (a ^ 2) + 1)

/-- One prime per odd coordinate suffices. A prime shared by several
coordinates contributes a single power to the modulus. -/
theorem selected_covers (a : ℕ) (ae : Even a) : Covers a (modulus a) := by
  classical
  intro z za zo
  let R := a ^ 2 - z ^ 2
  have ex : ∃ p, eligible R p := has_eligible ae zo za
  have chosen : eligible R (leastPrime R) := by
    simpa only [leastPrime, dif_pos ex] using Nat.find_spec ex
  let p := leastPrime R
  obtain ⟨pp, three, vo⟩ := chosen
  have nz : R ≠ 0 := by
    have := Nat.pow_lt_pow_left za (by decide : 2 ≠ 0)
    dsimp [R]; omega
  let v := R.factorization p
  have lo : p ^ v ∣ R := (pp.pow_dvd_iff_le_factorization nz).mpr le_rfl
  have hi : ¬ p ^ (v + 1) ∣ R := fun h =>
    Nat.not_succ_le_self v ((pp.pow_dvd_iff_le_factorization nz).mp h)
  have sel : p ∈ selected a :=
    Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr za, zo⟩, rfl⟩
  have bound : p ^ v ≤ a ^ 2 := (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) lo).trans (Nat.sub_le ..)
  have logBound := Nat.le_log_of_pow_le pp.one_lt bound
  exact ⟨p, v, pp, three, vo, lo, hi, (pow_dvd_pow p (Nat.succ_le_succ logBound)).trans
    (Finset.dvd_prod_of_mem (fun q => q ^ (q.log (a ^ 2) + 1)) sel)⟩

private theorem exclude {p v u : ℕ} (pp : p.Prime) (three : p % 4 = 3) (vo : Odd v)
    (lo : p ^ v ∣ u) (hi : ¬ p ^ (v + 1) ∣ u) : ¬ ∃ x y : ℕ, u = x ^ 2 + y ^ 2 := by
  have un : u ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  have vp : v ≠ 0 := by have := Nat.odd_iff.mp vo; omega
  have eq : u.factorization p = v := by
    have le := (pp.pow_dvd_iff_le_factorization un).mp lo
    have lt := mt (pp.pow_dvd_iff_le_factorization un).mpr hi
    omega
  intro rep
  have even := Nat.eq_sq_add_sq_iff.mp rep p
    (Nat.mem_primeFactors.mpr ⟨pp, (dvd_pow_self p vp).trans lo, un⟩) three
  rw [←Nat.factorization_def _ pp, eq] at even
  exact (Nat.not_even_iff_odd.mpr vo) even

theorem ternary_exclusion {a D n : ℕ} (cover : Covers a D) (seven : n % 8 = 7)
    (cong : n ≡ 125 * a ^ 2 [MOD D]) :
    ∀ z < a, ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  rintro z za ⟨x, y, rep⟩
  have zo := (CoordinateCount.all_odd seven rep).2.2
  obtain ⟨p, v, pp, three, vo, lo, hi, keep⟩ := cover z za zo
  have add := Nat.sub_add_cancel (Nat.pow_le_pow_left za.le 2)
  have sum : 125 * (a ^ 2 - z ^ 2) + 125 * z ^ 2 = 125 * a ^ 2 := by
    rw [←Nat.mul_add, add]
  have res : x ^ 2 + y ^ 2 ≡ 125 * (a ^ 2 - z ^ 2) [MOD D] :=
    Nat.ModEq.add_right_cancel' (125 * z ^ 2) (rep ▸ sum ▸ cong)
  have unit : p.Coprime 5 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have dv := (res.dvd_iff ((pow_dvd_pow p (Nat.le_succ v)).trans keep)).mpr
    (lo.trans (dvd_mul_left _ 125))
  apply exclude pp three vo dv _ ⟨x, y, rfl⟩
  exact fun h => hi (((unit.pow_left (v+1)).pow_right 3).dvd_of_dvd_mul_left ((res.dvd_iff keep).mp h))

/-- The same witnesses exclude positive square shifts when the residue has opposite sign. -/
theorem positive_square_shifts {a D y : ℕ} (cover : Covers a D) (three : y % 4 = 3)
    (cong : D ∣ y + a ^ 2) : ∀ z < a, ¬ ∃ x t : ℕ, y + z ^ 2 = x ^ 2 + t ^ 2 := by
  intro z za
  by_cases zo : Odd z
  · obtain ⟨p, v, pp, mod4, vo, lo, hi, keep⟩ := cover z za zo
    have eq : y + z ^ 2 + (a ^ 2 - z ^ 2) = y + a ^ 2 := by
      have := Nat.sub_add_cancel (Nat.pow_le_pow_left za.le 2)
      omega
    have tr {q : ℕ} (dq : q ∣ D) : q ∣ y + z ^ 2 ↔ q ∣ a ^ 2 - z ^ 2 := by
      have total : q ∣ (y + z ^ 2) + (a ^ 2 - z ^ 2) := eq ▸ dq.trans cong
      exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr total, fun h => (Nat.dvd_add_iff_left h).mpr total⟩
    exact exclude pp mod4 vo ((tr ((pow_dvd_pow p (Nat.le_succ v)).trans keep)).mpr lo)
      (fun h => hi ((tr keep).mp h))
  · rintro ⟨x, t, h⟩
    have h4 := congrArg (fun m : ℕ => m % 4) h
    change (y + z ^ 2) % 4 = (x ^ 2 + t ^ 2) % 4 at h4
    rw [Nat.add_mod, Nat.add_mod (x ^ 2), CoordinateCount.odd_square_mod_four,
      CoordinateCount.odd_square_mod_four, CoordinateCount.odd_square_mod_four, three] at h4
    rw [Nat.odd_iff] at zo
    omega

private theorem modulus_odd (a : ℕ) (ae : Even a) : (modulus a) % 2 = 1 := by
  classical
  have unit : (2 : ℕ).Coprime (modulus a) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨z, mem, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨za, zo⟩ := Finset.mem_filter.mp mem
    have ex := has_eligible ae zo (Finset.mem_range.mp za)
    have h : eligible (a ^ 2 - z ^ 2) (leastPrime (a ^ 2 - z ^ 2)) := by
      simpa only [leastPrime, dif_pos ex] using Nat.find_spec ex
    exact ((Nat.coprime_primes Nat.prime_two h.1).mpr (by have := h.2.1; omega)).pow_right _
  have := Nat.prime_two.coprime_iff_not_dvd.mp unit
  omega

/-- An explicit positive starting point for the square-shift problem. -/
theorem shift_witness (a : ℕ) (ae : Even a) :
    let D := modulus a
    let y := (4 * a ^ 2 + 3) * D ^ 2 - a ^ 2
    a ^ 2 < y ∧ y ≤ (4 * a ^ 2 + 3) * D ^ 2 ∧
      ∀ z < a, ¬ ∃ x t : ℕ, y + z ^ 2 = x ^ 2 + t ^ 2 := by
  let D := modulus a
  have odd : D % 2 = 1 := modulus_odd a ae
  have dp : 0 < D := by omega
  have pos : 1 ≤ D ^ 2 := pow_pos dp 2
  have le := Nat.mul_le_mul_left (4 * a ^ 2 + 3) pos
  simp only [Nat.mul_one] at le
  let y := (4 * a ^ 2 + 3) * D ^ 2 - a ^ 2
  have eq : y + a ^ 2 = (4 * a ^ 2 + 3) * D ^ 2 := Nat.sub_add_cancel (by omega)
  have h4 := congrArg (fun m : ℕ => m % 4) eq
  change (y + a ^ 2) % 4 = ((4 * a ^ 2 + 3) * D ^ 2) % 4 at h4
  rw [Nat.add_mod, Nat.mul_mod, CoordinateCount.odd_square_mod_four,
    CoordinateCount.odd_square_mod_four, Nat.even_iff.mp ae, odd] at h4
  have y3 : y % 4 = 3 := by omega
  refine ⟨by change a ^ 2 < y; omega, Nat.sub_le .., positive_square_shifts (selected_covers a ae) y3 ?_⟩
  rw [eq]
  exact (dvd_pow_self D (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)

/-- The selected modulus gives a represented integer with every third coordinate at least a. -/
theorem represented_witness (a : ℕ) (ae : Even a) :
    let D := modulus a
    let n := 2 * D ^ 2 + 125 * (a + D) ^ 2
    a ^ 2 < n ∧ n % 8 = 7 ∧ n ≤ 128 * (a + 1) ^ 2 * D ^ 2 ∧
      (∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2) ∧
      ∀ z < a, ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  let D := modulus a
  let n := 2 * D ^ 2 + 125 * (a + D) ^ 2
  have parity : D % 2 = 1 := modulus_odd a ae
  have dpos : 0 < D := by omega
  have oddSq {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt k (by decide : 0 < 8)
    rw [←Nat.mod_mod_of_dvd k (by decide : 2 ∣ 8)] at hk
    have h : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have both : (a + D) % 2 = 1 := by rw [Nat.add_mod, Nat.even_iff.mp ae, parity]
  have n8 : n % 8 = 7 := by
    dsimp only [n]; rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod 125, oddSq parity, oddSq both]
  have congr : n ≡ 125 * a ^ 2 [MOD D] := by
    have dd : D ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)
    simpa [n] using ((dd.pow 2).mul_left 2).add (((Nat.ModEq.refl a).add dd).pow 2 |>.mul_left 125)
  refine ⟨?_, n8, ?_, ⟨D, D, a + D, by ring⟩,
    ternary_exclusion (selected_covers a ae) n8 congr⟩
  · have le := Nat.pow_le_pow_left (Nat.le_add_right a D) 2
    change a ^ 2 < 2 * D ^ 2 + 125 * (a + D) ^ 2
    nlinarith [pow_pos dpos 2]
  · have h : a + D ≤ (a + 1) * D := by nlinarith [Nat.mul_le_mul_left a dpos]
    have hs := Nat.pow_le_pow_left h 2
    have ha : D ^ 2 ≤ (a + 1) ^ 2 * D ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
    change 2 * D ^ 2 + 125 * (a + D) ^ 2 ≤ _
    nlinarith only [hs, ha]

end TernaryObstructions.SparseCoordinateCover
