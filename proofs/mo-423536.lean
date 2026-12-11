import OMAStatements.S_mo_423536
import Mathlib

-- Problem: mo-423536
-- Upstream: https://mathoverflow.net/questions/423536
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_423536

open OMA.S_mo_423536

private theorem eq_of_coords {p q : Hurwitz}
    (h0 : p.x0 = q.x0) (h1 : p.x1 = q.x1) (h2 : p.x2 = q.x2) (h3 : p.x3 = q.x3) :
    p = q := by
  cases p
  cases q
  congr

private theorem mul_assoc (p q r : Hurwitz) :
    hmul (hmul p q) r = hmul p (hmul q r) := by
  apply eq_of_coords <;> simp only [hmul] <;> ring

private theorem mul_one (q : Hurwitz) : hmul hOne q = q ∧ hmul q hOne = q := by
  constructor <;> apply eq_of_coords <;> simp [hmul, hOne]

private theorem mul_conj (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  constructor <;> apply eq_of_coords <;> simp only [hmul, hconj, nrd] <;> ring

private theorem norm_mul (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  simp only [hmul, nrd]
  ring

private theorem norm_squares (q : Hurwitz) :
    4 * nrd q = (2 * q.x0 + q.x3)^2 + (2 * q.x1 + q.x3)^2 +
      (2 * q.x2 + q.x3)^2 + q.x3^2 := by
  unfold nrd
  ring

private theorem norm_nonneg (q : Hurwitz) : 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
  have hn := norm_squares q
  have h0 := sq_nonneg (2 * q.x0 + q.x3)
  have h1 := sq_nonneg (2 * q.x1 + q.x3)
  have h2 := sq_nonneg (2 * q.x2 + q.x3)
  have h3 := sq_nonneg q.x3
  constructor
  · linarith
  constructor
  · intro h
    have e0 : (2 * q.x0 + q.x3)^2 = 0 := by linarith
    have e1 : (2 * q.x1 + q.x3)^2 = 0 := by linarith
    have e2 : (2 * q.x2 + q.x3)^2 = 0 := by linarith
    have e3 : q.x3^2 = 0 := by linarith
    have z0 := eq_zero_of_pow_eq_zero e0
    have z1 := eq_zero_of_pow_eq_zero e1
    have z2 := eq_zero_of_pow_eq_zero e2
    have z3 := eq_zero_of_pow_eq_zero e3
    apply eq_of_coords <;> change _ = (0 : Int) <;> omega
  · rintro rfl
    rfl

private theorem cancel_right (q u v : Hurwitz) (hn : 0 < nrd q) (h : hmul u q = hmul v q) :
    u = v := by
  have hs := congrArg (fun x => hmul x (hconj q)) h
  simp only [mul_assoc, (mul_conj q).1] at hs
  have hc (f : Hurwitz → Int) (hf : ∀ a, f (hmul a ⟨nrd q, 0, 0, 0⟩) = f a * nrd q) :
      f u = f v := mul_right_cancel₀ hn.ne' (by simpa only [hf] using congrArg f hs)
  apply eq_of_coords
  all_goals exact hc _ (fun a => by simp [hmul])

private theorem norm_even (q : Hurwitz) :
    nrd q % 2 = 0 ↔ q.x3 % 2 = 0 ∧ (q.x0 + q.x1 + q.x2) % 2 = 0 := by
  have parity (a b c d : Int) (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2)
      (hc : 0 ≤ c ∧ c < 2) (hd : 0 ≤ d ∧ d < 2) :
      (a*a + b*b + c*c + d*d + (a+b+c)*d) % 2 = 0 ↔ d = 0 ∧ (a+b+c) % 2 = 0 := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    obtain ⟨hc, hc'⟩ := hc
    obtain ⟨hd, hd'⟩ := hd
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> decide
  have rem (a : Int) : 0 ≤ a % 2 ∧ a % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have ha := Int.mod_modEq q.x0 2
  have hb := Int.mod_modEq q.x1 2
  have hc := Int.mod_modEq q.x2 2
  have hd := Int.mod_modEq q.x3 2
  have hs := (ha.add hb).add hc
  have hn := ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).add (hs.mul hd)
  unfold Int.ModEq at hn hs
  unfold nrd
  rw [← hn, ← hs]
  exact parity _ _ _ _ (rem _) (rem _) (rem _) (rem _)

private theorem div_pi (q : Hurwitz) :
    nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi := by
  constructor
  · intro hn
    obtain ⟨hd, hs⟩ := (norm_even q).mp hn
    obtain ⟨a,b,c,d⟩ := q
    change d % 2 = 0 at hd
    change (a+b+c) % 2 = 0 at hs
    refine ⟨⟨(a+b-c)/2, (b-a-c-d)/2, -d/2, c+d⟩, ?_⟩
    apply eq_of_coords <;> simp [hmul, hPi] <;> omega
  · rintro ⟨q', rfl⟩
    rw [norm_mul, show nrd hPi = 2 by decide]
    omega

deriving instance DecidableEq for Hurwitz

private def normThreePairs : List (Hurwitz × Hurwitz) :=
  hurwitzUnits.flatMap fun u => norm3Reps.map fun r => (u,r)

private def pairProduct (p : Hurwitz × Hurwitz) : Hurwitz := hmul p.1 p.2

private theorem mem_pairs {u r : Hurwitz} :
    (u,r) ∈ normThreePairs ↔ u ∈ hurwitzUnits ∧ r ∈ norm3Reps := by
  simp [normThreePairs, List.mem_flatMap, List.mem_map, eq_comm, and_left_comm]

private theorem square_bound {x : Int} (h : x^2 ≤ 6) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_contra hn
    have hx : x ≤ -3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -x - 3 by omega) (show 0 ≤ -x + 3 by omega)]
  · by_contra hn
    have hx : 3 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x - 3 by omega) (show 0 ≤ x + 3 by omega)]

private theorem coord_bounds (q : Hurwitz) (h : nrd q ≤ 3) :
    ∃ a b c : Fin 5, ∃ d : Fin 7,
      q = ⟨(a.val : Int) - 2, (b.val : Int) - 2, (c.val : Int) - 2, (d.val : Int) - 3⟩ := by
  have hn := norm_squares q
  have h0 := sq_nonneg (2 * q.x0 + q.x3)
  have h1 := sq_nonneg (2 * q.x1 + q.x3)
  have h2 := sq_nonneg (2 * q.x2 + q.x3)
  have h3 := sq_nonneg q.x3
  obtain ⟨ha, ha'⟩ := square_bound (x := q.x0) (by nlinarith [sq_nonneg (2 * q.x0 + 2 * q.x3)])
  obtain ⟨hb, hb'⟩ := square_bound (x := q.x1) (by nlinarith [sq_nonneg (2 * q.x1 + 2 * q.x3)])
  obtain ⟨hc, hc'⟩ := square_bound (x := q.x2) (by nlinarith [sq_nonneg (2 * q.x2 + 2 * q.x3)])
  have hd : -3 ≤ q.x3 := by
    by_contra hneg
    nlinarith [mul_nonneg (show 0 ≤ -q.x3 - 4 by omega) (show 0 ≤ -q.x3 + 4 by omega)]
  have hd' : q.x3 ≤ 3 := by
    by_contra hneg
    nlinarith [mul_nonneg (show 0 ≤ q.x3 - 4 by omega) (show 0 ≤ q.x3 + 4 by omega)]
  refine ⟨⟨(q.x0 + 2).toNat, by omega⟩, ⟨(q.x1 + 2).toNat, by omega⟩,
    ⟨(q.x2 + 2).toNat, by omega⟩, ⟨(q.x3 + 3).toNat, by omega⟩, ?_⟩
  apply eq_of_coords <;> dsimp <;> omega

private theorem grid_check (a b : Fin 5) : ∀ (c : Fin 5) (d : Fin 7),
    let q : Hurwitz := ⟨(a.val : Int) - 2, (b.val : Int) - 2, (c.val : Int) - 2, (d.val : Int) - 3⟩
    (nrd q = 1 → q ∈ hurwitzUnits) ∧ (nrd q = 3 → q ∈ normThreePairs.map pairProduct) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem units_spec (q : Hurwitz) : nrd q = 1 ↔ q ∈ hurwitzUnits := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a,b,c,d,rfl⟩ := coord_bounds q (by omega)
    exact (grid_check a b c d).1 h
  · have h : ∀ u ∈ hurwitzUnits, nrd u = 1 := by decide
    exact h q

private theorem norm_three_spec (q : Hurwitz) :
    nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,rfl⟩ := coord_bounds q (by omega)
    obtain ⟨⟨u,r⟩, hp, he⟩ := List.mem_map.mp ((grid_check a b c d).2 h)
    exact ⟨u, (mem_pairs.mp hp).1, r, (mem_pairs.mp hp).2, he.symm⟩
  · rintro ⟨u,hu,r,hr,rfl⟩
    have reps : ∀ x ∈ norm3Reps, nrd x = 3 := by decide
    rw [norm_mul, (units_spec u).mpr hu, reps r hr, one_mul]

private theorem norm_three_unique (u₁ u₂ r₁ r₂ : Hurwitz)
    (hu₁ : u₁ ∈ hurwitzUnits) (hu₂ : u₂ ∈ hurwitzUnits)
    (hr₁ : r₁ ∈ norm3Reps) (hr₂ : r₂ ∈ norm3Reps)
    (he : hmul u₁ r₁ = hmul u₂ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  have hn : (normThreePairs.map pairProduct).Nodup := by decide
  have hp := List.inj_on_of_nodup_map hn (mem_pairs.mpr ⟨hu₁, hr₁⟩) (mem_pairs.mpr ⟨hu₂, hr₂⟩) he
  exact Prod.mk.inj hp

end OMA.Aux_mo_423536

namespace OMA.Aux_mo_423536

open OMA.S_mo_423536
open scoped BigOperators ArithmeticFunction

private theorem sum_aux_range (n : Nat) (hn : n ≠ 0) (f : Nat → Nat) (k : Nat) :
    sumDivsAux n f k = ∑ d ∈ Finset.range (k + 1), if d ∣ n then f d else 0 := by
  induction k with
  | zero => simp [sumDivsAux, hn]
  | succ k ih =>
    rw [sumDivsAux, Finset.sum_range_succ, ← ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem sum_divisors (n : Nat) (hn : n ≠ 0) (f : Nat → Nat) :
    sumDivs n f = ∑ d ∈ n.divisors, f d := by
  rw [sumDivs, sum_aux_range n hn, ← Finset.sum_filter, Nat.filter_dvd_eq_divisors hn]

private def oddDivisors (n : Nat) : Finset Nat :=
  n.divisors.filter fun d => d % 2 = 1

private theorem odd_sum {n : Nat} (hn : n ≠ 0) :
    sigma1Odd n = ∑ d ∈ oddDivisors n, d := by
  rw [sigma1Odd, sum_divisors n hn, oddDivisors, Finset.sum_filter]

private theorem odd_divisors_double {m : Nat} (hm : m ≠ 0) :
    oddDivisors (2*m) = oddDivisors m := by
  ext d
  simp only [oddDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · intro ⟨⟨hd, _⟩, ho⟩
    have hc : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd, hm⟩, ho⟩
  · intro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, ho⟩

private theorem odd_double (m : Nat) (hm : 1 ≤ m) : sigma1Odd (2*m) = sigma1Odd m := by
  have hn : m ≠ 0 := by omega
  rw [odd_sum (Nat.mul_ne_zero (by decide) hn), odd_divisors_double hn, odd_sum hn]

private theorem odd_all (n : Nat) (hn : n % 2 = 1) : sigma1Odd n = sigma1 n := by
  have hz : n ≠ 0 := by omega
  suffices oddDivisors n = n.divisors by rw [odd_sum hz, this, sigma1, sum_divisors n hz]
  apply Finset.filter_eq_self.mpr
  intro d hd
  have h : ¬ 2 ∣ d := fun he => (Nat.dvd_iff_mod_eq_zero.not.mpr (by omega : n % 2 ≠ 0))
    (he.trans (Nat.dvd_of_mem_divisors hd))
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

private theorem even_sum {m : Nat} (hm : m ≠ 0) :
    ∑ d ∈ (2*m).divisors.filter (fun d => d % 2 = 0), d = 2 * ∑ d ∈ m.divisors, d := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d _ => 2*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (dvd_refl 2) (Nat.dvd_of_mem_divisors hd), by omega⟩, by omega⟩
  · intro a _ b _ hab
    omega
  · intro d hd
    obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
    obtain ⟨k,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
    exact ⟨k, Nat.mem_divisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left (by decide)).mp (Nat.dvd_of_mem_divisors hd), hm⟩, rfl⟩

private theorem odd_even_split (m : Nat) (hm : 1 ≤ m) :
    sigma1Odd (2*m) + 2 * sigma1 m = sigma1 (2*m) := by
  have hz : m ≠ 0 := by omega
  have hz' : 2*m ≠ 0 := by omega
  unfold sigma1
  rw [odd_sum hz', sum_divisors m hz, sum_divisors (2*m) hz',
    ← even_sum hz, oddDivisors, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> simp [hd]

private theorem odd_two_pow (k : Nat) : sigma1Odd (2^k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ', odd_double _ (Nat.succ_le_of_lt (by positivity)), ih]

private def oddWeight : ArithmeticFunction Nat :=
  ⟨fun n => if n % 2 = 1 then n else 0, by decide⟩

private theorem oddWeight_mult : oddWeight.IsMultiplicative := by
  refine ⟨by decide, ?_⟩
  intro m n _
  change (if (m*n) % 2 = 1 then m*n else 0) =
    (if m % 2 = 1 then m else 0) * (if n % 2 = 1 then n else 0)
  rw [Nat.mul_mod m n 2]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hm, hn]

private theorem odd_mult (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : Nat.gcd m n = 1) :
    sigma1Odd (m*n) = sigma1Odd m * sigma1Odd n := by
  have hs (k : Nat) (hk : k ≠ 0) : sigma1Odd k = (ArithmeticFunction.zeta * oddWeight) k := by
    rw [sigma1Odd, sum_divisors k hk, ArithmeticFunction.zeta_mul_apply]
    rfl
  rw [hs _ (Nat.mul_ne_zero (by omega) (by omega)), hs m (by omega), hs n (by omega)]
  exact (ArithmeticFunction.isMultiplicative_zeta.mul oddWeight_mult).map_mul_of_coprime hc

end OMA.Aux_mo_423536

open OMA.S_mo_423536 OMA.Aux_mo_423536 in
theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  exact ⟨OMA.Aux_mo_423536.mul_assoc, OMA.Aux_mo_423536.mul_one, mul_conj, norm_mul,
    norm_nonneg, cancel_right, ⟨by decide, by decide, units_spec⟩, ⟨by decide, div_pi⟩,
    ⟨by decide, norm_three_spec, norm_three_unique⟩, odd_double, odd_all, odd_even_split,
    odd_two_pow, odd_mult⟩
