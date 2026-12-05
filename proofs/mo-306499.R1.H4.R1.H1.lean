import OMAReductions.R_mo_306499_R1_H4_R1

-- Step mo-306499.R1.H4.R1.H1: hypothesis H1 of reduction mo-306499.R1.H4.R1
-- Credit: @StefanSpengler
-- H1 := ∀ f : ℕ → ℕ, (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) → ∀ n : ℕ, 1 < n → (∃ (K r : ℕ) (g : ℕ → ℕ), 0 < r ∧ (∀ k : ℕ, g (k + r) = g k) ∧ (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) ∧ ¬ (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e) → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-!
# Periodic power patterns with a fractional factor force the orbit to repeat

Suppose the orbit of `n` never repeats and its powers are eventually given by a pattern `g` of
period `r`. The powers are bounded, the members tend to infinity, so eventually the roots exceed
every power and the one-step formula reads `b' ^ g' = P(g) * b ^ s(g)`. Fix a prime `q` and let
`z i` be the exponent of `q` in the `i`-th member (counted from a multiple of `r`). Then

  `g i * z (i + 1) = g i * v_q(P(g i)) + s(g i) * z i`,

so the differences `w i = z (i + r) - z i` satisfy `g i * w (i + 1) = s(g i) * w i`, and over a
whole period `(∏ g i) * w (i + r) = (∏ s(g i)) * w i`. If `∏ g i` does not divide `∏ s(g i)`,
cancel the gcd: `G' * W (j + 1) = S' * W j` with `G' ≥ 2` coprime to `S'`, so every `W j` is
divisible by all powers of `G'` and vanishes. Hence the exponents of all primes agree after `r`
steps: the orbit repeats, a contradiction.
-/

namespace OMA.Aux_mo_306499_R1_H4_R1_H1

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

/-- An integer sequence with `Gp * W (j + 1) = Sp * W j` and `Gp ∤ Sp` vanishes. -/
theorem zero_of_scaling {Gp Sp : ℕ} {W : ℕ → ℤ} (hG : Gp ≠ 0) (hnd : ¬ Gp ∣ Sp)
    (h : ∀ j, (Gp : ℤ) * W (j + 1) = (Sp : ℤ) * W j) : W 0 = 0 := by
  obtain ⟨g', s', hcop, hg', hs'⟩ := Nat.exists_coprime Gp Sp
  have hd0 : Nat.gcd Gp Sp ≠ 0 := Nat.gcd_ne_zero_left hG
  have hg'2 : 2 ≤ g' := by
    by_contra h2
    have h01 : g' = 0 ∨ g' = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, zero_mul] at hg'
      exact hG hg'
    · rw [h1, one_mul] at hg'
      exact hnd (Dvd.dvd.trans (dvd_of_eq hg') (Nat.gcd_dvd_right Gp Sp))
  have hw : ∀ i, (g' : ℤ) * W (i + 1) = (s' : ℤ) * W i := by
    intro i
    have h1 := h i
    have hgz : (Gp : ℤ) = (g' : ℤ) * ((Nat.gcd Gp Sp : ℕ) : ℤ) := by exact_mod_cast hg'
    have hsz : (Sp : ℤ) = (s' : ℤ) * ((Nat.gcd Gp Sp : ℕ) : ℤ) := by exact_mod_cast hs'
    have hdz : ((Nat.gcd Gp Sp : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd0
    rw [hgz, hsz] at h1
    apply mul_left_cancel₀ hdz
    linear_combination h1
  have hdiv : ∀ m i, (g' : ℤ) ^ m ∣ W i := by
    intro m
    induction m with
    | zero =>
      intro i
      simp
    | succ m ih =>
      intro i
      have h1 : (g' : ℤ) ^ (m + 1) ∣ (s' : ℤ) * W i := by
        rw [← hw i, pow_succ']
        exact mul_dvd_mul_left _ (ih (i + 1))
      have hc : IsCoprime ((g' : ℤ) ^ (m + 1)) (s' : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr hcop).pow_left
      exact hc.dvd_of_dvd_mul_left h1
  by_contra hne
  have h1 := hdiv (W 0).natAbs 0
  have h2 : (W 0).natAbs < g' ^ (W 0).natAbs :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hg'2 _)
  have h3 := Int.natAbs_dvd_natAbs.mpr h1
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h3
  have h5 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h3
  omega

end OMA.Aux_mo_306499_R1_H4_R1_H1

open OMA.Aux_mo_306499_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H1 := by
  intro f hF n _ hK
  obtain ⟨K, r, g, hr, hper, hfol, hndvd⟩ := hK
  have hf1 : f 1 = 1 := by
    have h := hF 2 0 nonpow_two
    simpa using h
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  have hne1 : ∀ k, f^[k] n ≠ 1 := by
    intro k h
    apply hne k 1 one_pos
    rw [Function.iterate_succ_apply', h, hf1]
  have hinj : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · refine hne i (j - i) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine hne j (i - j) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij
  have hfinite : ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, f^[k] n ≤ N → k ≤ M := by
    intro N
    have hfin : {k | f^[k] n ≤ N}.Finite := (Set.finite_Iic N).preimage hinj.injOn
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun k hk => hM hk⟩
  -- the pattern repeats and is bounded
  have hperm : ∀ m k, g (k + m * r) = g k := by
    intro m
    induction m with
    | zero =>
      intro k
      simp
    | succ m ih =>
      intro k
      rw [Nat.add_mul, one_mul, ← add_assoc, hper, ih]
  obtain ⟨G, hG⟩ : ∃ G, ∀ k, g k ≤ G := by
    refine ⟨(Finset.range r).sup g, fun k => ?_⟩
    have h1 : g k = g (k % r) := by
      have h2 := hperm (k / r) (k % r)
      rw [Nat.mod_add_div' k r] at h2
      exact h2
    rw [h1]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt k hr))
  obtain ⟨M, hM⟩ := hfinite (G ^ G)
  -- start at a multiple of the period beyond K and M
  obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = max K (M + 1) := ⟨_, rfl⟩
  have hJK : K ≤ J0 * r :=
    le_trans (hJ0 ▸ le_max_left K (M + 1)) (Nat.le_mul_of_pos_right _ hr)
  have hJM : M + 1 ≤ J0 * r :=
    le_trans (hJ0 ▸ le_max_right K (M + 1)) (Nat.le_mul_of_pos_right _ hr)
  have hroot : ∀ i, ∃ a, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[J0 * r + i] n = a ^ g i := by
    intro i
    obtain ⟨a, ha, he⟩ := hfol (J0 * r + i) (le_trans hJK (Nat.le_add_right _ _))
    refine ⟨a, ha, ?_⟩
    rw [he, add_comm (J0 * r) i, hperm J0 i]
  choose b hbnp hbeq using hroot
  have hg2 : ∀ i, 2 ≤ g i := by
    intro i
    by_contra h
    have h01 : g i = 0 ∨ g i = 1 := by omega
    rcases h01 with h0 | h1
    · apply hne1 (J0 * r + i)
      rw [hbeq, h0, pow_zero]
    · apply hne1 (J0 * r + i + 1)
      rw [Function.iterate_succ_apply', hbeq, h1, hF (b i) 1 (hbnp i)]
      simp
  have hbig : ∀ i, G < b i := by
    intro i
    by_contra hle
    have hgi := hg2 i
    have hGi := hG i
    have h1 : f^[J0 * r + i] n ≤ G ^ G := by
      rw [hbeq]
      calc b i ^ g i ≤ G ^ g i := Nat.pow_le_pow_left (not_lt.mp hle) _
        _ ≤ G ^ G := Nat.pow_le_pow_right (by omega) hGi
    have h2 : J0 * r + i ≤ M := hM _ h1
    omega
  have hb0 : ∀ i, b i ≠ 0 := fun i => by
    have := hbig i
    omega
  have hrec : ∀ i, b (i + 1) ^ g (i + 1)
      = (∏ d ∈ (g i).divisors, d) * b i ^ (∑ e ∈ (g i).properDivisors, e) := by
    intro i
    rw [← hbeq (i + 1), ← add_assoc, Function.iterate_succ_apply', hbeq i,
      hF (b i) (g i) (hbnp i)]
    have h1 := hbig i
    have h2 := hG i
    have h3 := hg2 i
    exact prod_formula (by omega) (by omega)
  have hP0 : ∀ i, (∏ d ∈ (g i).divisors, d) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  -- the members after one period agree
  apply hne (J0 * r) r hr
  have e0 := hbeq 0
  rw [add_zero] at e0
  have hn0 : f^[J0 * r] n ≠ 0 := by
    rw [e0]
    exact pow_ne_zero _ (hb0 0)
  have hnr : f^[J0 * r + r] n ≠ 0 := by
    rw [hbeq r]
    exact pow_ne_zero _ (hb0 r)
  apply Nat.eq_of_factorization_eq hnr hn0
  intro q
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ i, z i = (f^[J0 * r + i] n).factorization q :=
    ⟨_, fun _ => rfl⟩
  have hzb : ∀ i, z i = g i * (b i).factorization q := by
    intro i
    rw [hzdef, hbeq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hval : ∀ i, g (i + 1) * (b (i + 1)).factorization q
      = (∏ d ∈ (g i).divisors, d).factorization q
        + (∑ e ∈ (g i).properDivisors, e) * (b i).factorization q := by
    intro i
    have h := congrArg (fun x => x.factorization q) (hrec i)
    simpa only [Nat.factorization_pow, Nat.factorization_mul (hP0 i) (pow_ne_zero _ (hb0 i)),
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] using h
  have hz : ∀ i, g i * z (i + 1)
      = g i * (∏ d ∈ (g i).divisors, d).factorization q
        + (∑ e ∈ (g i).properDivisors, e) * z i := by
    intro i
    rw [hzb (i + 1), hval i, hzb i]
    ring
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ → ℤ, ∀ i, w i = (z (i + r) : ℤ) - (z i : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ i, (g i : ℤ) * w (i + 1)
      = ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℤ) * w i := by
    intro i
    have h1 := hz (i + r)
    rw [hper i] at h1
    have h2 := hz i
    have h1' : (g i : ℤ) * (z (i + r + 1) : ℤ)
        = (g i : ℤ) * ((∏ d ∈ (g i).divisors, d).factorization q : ℤ)
          + ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℤ) * (z (i + r) : ℤ) := by
      exact_mod_cast h1
    have h2' : (g i : ℤ) * (z (i + 1) : ℤ)
        = (g i : ℤ) * ((∏ d ∈ (g i).divisors, d).factorization q : ℤ)
          + ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℤ) * (z i : ℤ) := by
      exact_mod_cast h2
    rw [hwdef (i + 1), hwdef i, Nat.add_right_comm i 1 r]
    linear_combination h1' - h2'
  have htel : ∀ base t, (∏ i ∈ Finset.range t, (g (base + i) : ℤ)) * w (base + t)
      = (∏ i ∈ Finset.range t, ((∑ e ∈ (g (base + i)).properDivisors, e : ℕ) : ℤ)) * w base := by
    intro base t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← add_assoc]
      have h := hw (base + t)
      linear_combination (∏ i ∈ Finset.range t, (g (base + i) : ℤ)) * h
        + ((∑ e ∈ (g (base + t)).properDivisors, e : ℕ) : ℤ) * ih
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℤ, ∀ j, W j = w (j * r) := ⟨_, fun _ => rfl⟩
  have hW : ∀ j, ((∏ i ∈ Finset.range r, g i : ℕ) : ℤ) * W (j + 1)
      = ((∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e : ℕ) : ℤ) * W j := by
    intro j
    have h := htel (j * r) r
    have e1 : ∏ i ∈ Finset.range r, (g (j * r + i) : ℤ)
        = ((∏ i ∈ Finset.range r, g i : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl (fun i _ => by rw [add_comm (j * r) i, hperm j i])
    have e2 : ∏ i ∈ Finset.range r, ((∑ e ∈ (g (j * r + i)).properDivisors, e : ℕ) : ℤ)
        = ((∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl (fun i _ => by rw [add_comm (j * r) i, hperm j i])
    rw [e1, e2] at h
    rw [hWdef (j + 1), hWdef j, Nat.add_mul, one_mul]
    exact h
  have hGp : (∏ i ∈ Finset.range r, g i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by
      have := hg2 i
      omega)
  have hW0 := zero_of_scaling hGp hndvd hW
  rw [hWdef 0, zero_mul, hwdef 0, zero_add] at hW0
  have hzr : (z r : ℤ) = (z 0 : ℤ) := by linarith
  have hzr' : z r = z 0 := by exact_mod_cast hzr
  rw [hzdef r, hzdef 0, add_zero] at hzr'
  exact hzr'
