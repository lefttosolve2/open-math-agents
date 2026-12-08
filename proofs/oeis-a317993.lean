import OMAStatements.S_oeis_a317993
import Mathlib

-- Problem: A317993: Number of k such that (Z/kZ)* is isomorphic to (Z/nZ)*, where (Z/nZ)* is the multiplicative group of integers modulo n.
-- Upstream: formal-conjectures statements/oeis-a317993.lean:0 (declaration OMA.S_oeis_a317993.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Every positive integer is the number of `k` with `(ZMod k)ˣ ≃* (ZMod n)ˣ` for some `n`

Proof outline. Let `R` be the set of primes in `[5, y]` and `m0 = 4 * ∏ ρ ∈ R, ρ`.

* `tor n d` counts the solutions of `x ^ d = 1` in `(ZMod n)ˣ`. It is an isomorphism invariant and
  it is multiplicative on coprime moduli.
* Filter lemma (`filter_step`, `filter_all`): for an odd prime `p` not dividing `m` there is an
  exponent `e` such that every `k` with the invariants of `m * p ^ e` has the form `p ^ e * k'`
  with `p ∤ k'` and `k'` having the invariants of `m`. The exponent is chosen so that no number
  `1 + s * p ^ (e - 1)` with `s ∣ φ(m) * (p - 1)` is prime, hence the element of order
  `p ^ (e - 1)` can only come from the factor `p ^ e` itself.
* Base lemma (`base_lemma`): a `k` supported on `2` and `R` with the same order and the same number
  of square roots of one as `m0` is `m0` or `m0 / ρ * (ρ - 1)` for a prime `ρ ∈ R` with
  `ρ % 3 = 2`.
* `iso_kk`: these numbers do have a unit group isomorphic to that of `m0`.
* Pinning every other prime up to `φ(m0) + 1` with the filter lemma gives a modulus whose class
  has exactly `1 + #{ρ ∈ R | ρ % 3 = 2}` elements, and this count takes every value by Dirichlet.
-/

namespace W

/-- Number of solutions of `x ^ d = 1` in a group. -/
noncomputable def torG (G : Type*) [Group G] (d : ℕ) : ℕ := {x : G | x ^ d = 1}.ncard

theorem torG_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (d : ℕ) :
    torG G d = torG H d := by
  unfold torG
  have : {y : H | y ^ d = 1} = e '' {x : G | x ^ d = 1} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      simp only [Set.mem_setOf_eq] at hy ⊢
      rw [← map_pow, hy, map_one]
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [← map_pow, hx, map_one]
  rw [this, Set.ncard_image_of_injective _ e.injective]

theorem torG_prod (G H : Type*) [Group G] [Group H] (d : ℕ) :
    torG (G × H) d = torG G d * torG H d := by
  unfold torG
  rw [← Set.ncard_prod]
  congr 1
  ext ⟨x, y⟩
  simp [Prod.ext_iff]

theorem torG_pos (G : Type*) [Group G] [Finite G] (d : ℕ) : 0 < torG G d := by
  unfold torG
  rw [Set.ncard_pos]
  exact ⟨1, by simp⟩

theorem torG_lt_iff (G : Type*) [Group G] [Finite G] (p c : ℕ) :
    torG G (p ^ c) < torG G (p ^ (c + 1)) ↔ ∃ x : G, x ^ p ^ (c + 1) = 1 ∧ x ^ p ^ c ≠ 1 := by
  unfold torG
  have hsub : {x : G | x ^ p ^ c = 1} ⊆ {x : G | x ^ p ^ (c + 1) = 1} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [pow_succ, pow_mul, hx, one_pow]
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have h2 : {x : G | x ^ p ^ (c + 1) = 1} ⊆ {x : G | x ^ p ^ c = 1} := fun x hx => hne x hx
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    omega
  · rintro ⟨x, hx1, hx2⟩
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    exact ⟨hsub, fun h => hx2 (h hx1)⟩

theorem exists_order_iff (G : Type*) [Group G] {p : ℕ} (hp : p.Prime) (c : ℕ) :
    (∃ x : G, x ^ p ^ (c + 1) = 1 ∧ x ^ p ^ c ≠ 1) ↔ ∃ x : G, orderOf x = p ^ (c + 1) := by
  haveI := Fact.mk hp
  constructor
  · rintro ⟨x, h1, h2⟩
    exact ⟨x, orderOf_eq_prime_pow h2 h1⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · rw [← hx]; exact pow_orderOf_eq_one x
    · intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hx] at this
      have h3 := Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.mp this
      omega

/-- The invariant: number of solutions of `x ^ d = 1` in `(ZMod n)ˣ`. -/
noncomputable def tor (n d : ℕ) : ℕ := torG (ZMod n)ˣ d

theorem tor_mul {a b : ℕ} (h : a.Coprime b) (d : ℕ) : tor (a * b) d = tor a d * tor b d := by
  unfold tor
  rw [← torG_prod]
  exact torG_congr
    ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits) d

theorem tor_zero {n : ℕ} (hn : 0 < n) : tor n 0 = n.totient := by
  haveI : NeZero n := ⟨hn.ne'⟩
  unfold tor torG
  simp only [pow_zero, Set.setOf_true, Set.ncard_univ]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem tor_pos {n : ℕ} (hn : 0 < n) (d : ℕ) : 0 < tor n d := by
  haveI : NeZero n := ⟨hn.ne'⟩
  exact torG_pos _ d

/-- Transfer of elements of prime power order along equality of invariants. -/
theorem order_transfer {k n p : ℕ} (hk : 0 < k) (hn : 0 < n) (hp : p.Prime) (c : ℕ)
    (h : ∀ d, tor k d = tor n d) (hx : ∃ x : (ZMod n)ˣ, orderOf x = p ^ (c + 1)) :
    ∃ x : (ZMod k)ˣ, orderOf x = p ^ (c + 1) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero k := ⟨hk.ne'⟩
  rw [← exists_order_iff _ hp, ← torG_lt_iff] at hx ⊢
  have h1 := h (p ^ c)
  have h2 := h (p ^ (c + 1))
  unfold tor at h1 h2
  omega

/-- If `p ^ (j+1) ∣ n` (`p` odd) then `(ZMod n)ˣ` has an element of order `p ^ j`. -/
theorem exists_orderOf_prime_pow {n p j : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ (j + 1) ∣ n) : ∃ x : (ZMod n)ˣ, orderOf x = p ^ j := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set a := (1 + p : ZMod (p ^ (j + 1))) with ha_def
  have ha : IsUnit a := by
    rw [ha_def, ← Nat.cast_one (R := ZMod _), ← Nat.cast_add, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_add_self_left, Nat.coprime_one_left_eq_true]
  have ha' : orderOf ha.unit = p ^ j := by
    rw [← orderOf_injective _ Units.coeHom_injective ha.unit, Units.coeHom_apply, IsUnit.unit_spec]
    exact ZMod.orderOf_one_add_prime hp hp2 j
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective h ha.unit
  have hdvd : p ^ j ∣ orderOf b := by
    rw [← ha', ← hb]; exact orderOf_map_dvd _ b
  exact ⟨b ^ (orderOf b / p ^ j), orderOf_pow_orderOf_div (orderOf_pos b).ne' hdvd⟩

/-- An element of order `p ^ (c+1)` in `(ZMod n)ˣ` is explained by one prime of `n`. -/
theorem prime_of_orderOf (p c : ℕ) (hp : p.Prime) : ∀ n : ℕ, 0 < n →
    (∃ x : (ZMod n)ˣ, orderOf x = p ^ (c + 1)) →
    ∃ q, q.Prime ∧ q ∣ n ∧ (p ^ (c + 1) ∣ q - 1 ∨ (q = p ∧ p ^ (c + 2) ∣ n)) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q f hq hf =>
    intro _ ⟨x, hx⟩
    haveI : NeZero (q ^ f) := ⟨(pow_pos hq.pos f).ne'⟩
    have hdvd : p ^ (c + 1) ∣ q ^ (f - 1) * (q - 1) := by
      rw [← Nat.totient_prime_pow hq hf, ← ZMod.card_units_eq_totient, ← hx]
      exact orderOf_dvd_card
    refine ⟨q, hq, dvd_pow_self q hf.ne', ?_⟩
    by_cases hqp : q = p
    · right
      subst hqp
      refine ⟨rfl, ?_⟩
      have hcop : Nat.Coprime (q ^ (c + 1)) (q - 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_self_sub_right hq.pos]
        simp
      have h1 : q ^ (c + 1) ∣ q ^ (f - 1) := hcop.dvd_of_dvd_mul_right hdvd
      have h2 := Nat.pow_dvd_pow_iff_le_right hq.one_lt |>.mp h1
      exact pow_dvd_pow q (by omega)
    · left
      have hcop : Nat.Coprime (p ^ (c + 1)) (q ^ (f - 1)) := by
        apply Nat.Coprime.pow
        exact (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
      exact hcop.dvd_of_dvd_mul_left hdvd
  | zero => intro h; omega
  | one =>
    intro _ ⟨x, hx⟩
    exfalso
    have h1 : x = 1 := Subsingleton.elim _ _
    rw [h1, orderOf_one] at hx
    have := Nat.one_lt_pow (n := c + 1) (by omega) hp.one_lt
    omega
  | coprime a b ha hb hab iha ihb =>
    intro _ ⟨x, hx⟩
    let ψ : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits
    have hord : orderOf (ψ x) = p ^ (c + 1) := by
      rw [← hx]; exact orderOf_injective ψ.toMonoidHom ψ.injective x
    rw [Prod.orderOf] at hord
    have h1 : orderOf (ψ x).1 ∣ p ^ (c + 1) := hord ▸ Nat.dvd_lcm_left _ _
    have h2 : orderOf (ψ x).2 ∣ p ^ (c + 1) := hord ▸ Nat.dvd_lcm_right _ _
    obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp).mp h1
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp h2
    have hmax : i = c + 1 ∨ j = c + 1 := by
      by_contra hcon
      push_neg at hcon
      have hi2 : i ≤ c := by omega
      have hj2 : j ≤ c := by omega
      have : Nat.lcm (orderOf (ψ x).1) (orderOf (ψ x).2) ∣ p ^ c := by
        apply Nat.lcm_dvd
        · rw [hi']; exact pow_dvd_pow p hi2
        · rw [hj']; exact pow_dvd_pow p hj2
      rw [hord] at this
      have := Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.mp this
      omega
    rcases hmax with h | h
    · obtain ⟨q, hq, hqa, hq'⟩ := iha (by omega) ⟨(ψ x).1, by rw [hi', h]⟩
      refine ⟨q, hq, hqa.mul_right b, ?_⟩
      rcases hq' with h' | ⟨h', h''⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', h''.mul_right b⟩
    · obtain ⟨q, hq, hqb, hq'⟩ := ihb (by omega) ⟨(ψ x).2, by rw [hj', h]⟩
      refine ⟨q, hq, hqb.mul_left a, ?_⟩
      rcases hq' with h' | ⟨h', h''⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', h''.mul_left a⟩


theorem exists_exponent (m p : ℕ) (hm : 0 < m) (hp : p.Prime) :
    ∃ e : ℕ, 2 ≤ e ∧ m.totient < p ^ e ∧
      ∀ s, s ∣ m.totient * (p - 1) → ¬ (1 + s * p ^ (e - 1)).Prime := by
  have hφ : 0 < m.totient := Nat.totient_pos.mpr hm
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hBpos : 0 < m.totient * (p - 1) := Nat.mul_pos hφ hp1
  set Φ := ∏ s ∈ (m.totient * (p - 1)).divisors, (1 + s * p).totient with hΦ
  have hΦpos : 0 < Φ := Finset.prod_pos (fun s _ => Nat.totient_pos.mpr (by omega))
  have hprod : 0 < m.totient * Φ := Nat.mul_pos hφ hΦpos
  have hge : m.totient ≤ m.totient * Φ := Nat.le_mul_of_pos_right _ hΦpos
  have e1 : 2 + m.totient * Φ - 1 = m.totient * Φ + 1 := by omega
  refine ⟨2 + m.totient * Φ, by omega, ?_, ?_⟩
  · calc m.totient < 2 ^ m.totient := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 + m.totient * Φ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ (2 + m.totient * Φ) := Nat.pow_le_pow_left hp.two_le _
  · intro s hs hprime
    have hspos : 0 < s := Nat.pos_of_dvd_of_pos hs hBpos
    have hsmem : s ∈ (m.totient * (p - 1)).divisors := Nat.mem_divisors.mpr ⟨hs, hBpos.ne'⟩
    obtain ⟨t, ht⟩ : (1 + s * p).totient ∣ Φ :=
      Finset.dvd_prod_of_mem (fun s => (1 + s * p).totient) hsmem
    have hcop : Nat.Coprime p (1 + s * p) := by
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right p
    have h1 : p ^ (m.totient * Φ) ≡ 1 [MOD (1 + s * p)] := by
      have h := (Nat.ModEq.pow_totient hcop).pow (t * m.totient)
      rw [one_pow, ← pow_mul] at h
      have e2 : (1 + s * p).totient * (t * m.totient) = m.totient * Φ := by
        rw [ht]; ring
      rwa [e2] at h
    have h2 : 1 + s * p ^ (2 + m.totient * Φ - 1) ≡ 1 + s * p [MOD (1 + s * p)] := by
      rw [e1, pow_succ]
      have h3 := h1.mul_right p
      rw [one_mul] at h3
      exact (h3.mul_left s).add_left 1
    have hdvd : (1 + s * p) ∣ 1 + s * p ^ (2 + m.totient * Φ - 1) := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hlt : p < p ^ (2 + m.totient * Φ - 1) := by
      rw [e1]
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ (m.totient * Φ + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hlt2 : s * p < s * p ^ (2 + m.totient * Φ - 1) := Nat.mul_lt_mul_of_pos_left hlt hspos
    have hsp : 0 < s * p := Nat.mul_pos hspos hp.pos
    rcases (Nat.dvd_prime hprime).mp hdvd with h | h
    · omega
    · omega

theorem filter_step (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) :
    ∃ e : ℕ, 0 < e ∧ ∀ k : ℕ, 0 < k → (∀ d, tor k d = tor (m * p ^ e) d) →
      ∃ k', k = p ^ e * k' ∧ ¬ p ∣ k' ∧ ∀ d, tor k' d = tor m d := by
  obtain ⟨e, he2, hlt, hcand⟩ := exists_exponent m p hm hp
  refine ⟨e, by omega, ?_⟩
  intro k hk htor
  have hφm : 0 < m.totient := Nat.totient_pos.mpr hm
  have hmp : 0 < m * p ^ e := Nat.mul_pos hm (pow_pos hp.pos e)
  have hcop : Nat.Coprime m (p ^ e) :=
    Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  have hφk : k.totient = m.totient * (p ^ (e - 1) * (p - 1)) := by
    rw [← tor_zero hk, htor 0, tor_zero hmp, Nat.totient_mul hcop,
      Nat.totient_prime_pow hp (by omega)]
  have ea1 : e - 2 + 1 = e - 1 := by omega
  have ea2 : e - 2 + 2 = e := by omega
  have eb1 : e - 1 + 1 = e := by omega
  have eb2 : e - 1 + 2 = e + 1 := by omega
  -- Step A: p ^ e ∣ k
  have hA : p ^ e ∣ k := by
    have hx : ∃ x : (ZMod (m * p ^ e))ˣ, orderOf x = p ^ (e - 2 + 1) := by
      apply exists_orderOf_prime_pow hmp hp hp2
      have : e - 2 + 1 + 1 = e := by omega
      rw [this]; exact dvd_mul_left _ _
    obtain ⟨q, hq, hqk, hq'⟩ :=
      prime_of_orderOf p (e - 2) hp k hk (order_transfer hk hmp hp (e - 2) htor hx)
    rw [ea1, ea2] at hq'
    rcases hq' with h | ⟨_, h2⟩
    · exfalso
      obtain ⟨s, hs⟩ := h
      have hq1 : q - 1 ∣ k.totient := by
        have := Nat.totient_dvd_of_dvd hqk
        rwa [Nat.totient_prime hq] at this
      rw [hs, hφk] at hq1
      have hs' : s ∣ m.totient * (p - 1) := by
        have h3 : p ^ (e - 1) * s ∣ p ^ (e - 1) * (m.totient * (p - 1)) := by
          have e3 : p ^ (e - 1) * (m.totient * (p - 1)) = m.totient * (p ^ (e - 1) * (p - 1)) := by
            ring
          rw [e3]; exact hq1
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h3
      apply hcand s hs'
      have hq2 := hq.two_le
      have : 1 + s * p ^ (e - 1) = q := by
        rw [mul_comm s]; omega
      rw [this]; exact hq
    · exact h2
  -- Step B: ¬ p ^ (e+1) ∣ k
  have hB : ¬ p ^ (e + 1) ∣ k := by
    intro h
    have hx : ∃ x : (ZMod k)ˣ, orderOf x = p ^ (e - 1 + 1) := by
      rw [eb1]; exact exists_orderOf_prime_pow hk hp hp2 h
    have hx' := order_transfer hmp hk hp (e - 1) (fun d => (htor d).symm) hx
    obtain ⟨q, hq, hqd, hq'⟩ := prime_of_orderOf p (e - 1) hp _ hmp hx'
    rw [eb1, eb2] at hq'
    rcases hq' with h1 | ⟨_, h2⟩
    · by_cases hqp : q = p
      · subst hqp
        have hq2 := hq.two_le
        have hle := Nat.le_of_dvd (by omega) h1
        have : q < q ^ e := by
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ e := Nat.pow_lt_pow_right hq.one_lt (by omega)
        omega
      · have hqm : q ∣ m := by
          rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
          · exact h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
        have h3 : q - 1 ∣ m.totient := by
          have := Nat.totient_dvd_of_dvd hqm
          rwa [Nat.totient_prime hq] at this
        have h4 := Nat.le_of_dvd hφm (h1.trans h3)
        omega
    · have : p ∣ m := by
        have h5 : p ^ e * p ∣ p ^ e * m := by
          rw [← pow_succ, mul_comm (p ^ e) m]; exact h2
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h5
      exact hpm this
  -- Step C
  obtain ⟨k', rfl⟩ := hA
  have hpk' : ¬ p ∣ k' := by
    intro h
    apply hB
    rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h
  refine ⟨k', rfl, hpk', ?_⟩
  intro d
  have hcop' : Nat.Coprime (p ^ e) k' :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk')
  have h1 := htor d
  rw [tor_mul hcop' d, tor_mul hcop d, mul_comm (tor m d)] at h1
  exact Nat.eq_of_mul_eq_mul_left (tor_pos (pow_pos hp.pos e) d) h1

theorem filter_all (F : Finset ℕ) : ∀ m : ℕ, 0 < m → (∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ m) →
    ∃ M : ℕ, 0 < M ∧ Nat.Coprime M m ∧ (∀ q, q.Prime → q ∣ M → q ∈ F) ∧
      ∀ k, 0 < k → (∀ d, tor k d = tor (m * M) d) →
        ∃ k', k = M * k' ∧ (∀ p ∈ F, ¬ p ∣ k') ∧ ∀ d, tor k' d = tor m d := by
  induction F using Finset.induction_on with
  | empty =>
    intro m hm _
    refine ⟨1, one_pos, Nat.coprime_one_left m, ?_, ?_⟩
    · intro q hq hq1
      exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
    · intro k hk h
      exact ⟨k, (one_mul k).symm, by simp, fun d => by simpa using h d⟩
  | insert p₀ F hp₀ ih =>
    intro m hm hF
    obtain ⟨hp₀p, hp₀2, hp₀m⟩ := hF p₀ (Finset.mem_insert_self _ _)
    obtain ⟨M₁, hM₁, hcop₁, hprimes₁, hfil₁⟩ :=
      ih m hm (fun p hp => hF p (Finset.mem_insert_of_mem hp))
    have hp₀M : ¬ p₀ ∣ m * M₁ := by
      intro h
      rcases (Nat.Prime.dvd_mul hp₀p).mp h with h | h
      · exact hp₀m h
      · exact hp₀ (hprimes₁ p₀ hp₀p h)
    obtain ⟨e, he, hstep⟩ := filter_step (m * M₁) p₀ (Nat.mul_pos hm hM₁) hp₀p hp₀2 hp₀M
    refine ⟨M₁ * p₀ ^ e, Nat.mul_pos hM₁ (pow_pos hp₀p.pos e), ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_left hcop₁
        (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp₀p).mpr hp₀m))
    · intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · exact Finset.mem_insert_of_mem (hprimes₁ q hq h)
      · have := (Nat.prime_dvd_prime_iff_eq hq hp₀p).mp (hq.dvd_of_dvd_pow h)
        rw [this]; exact Finset.mem_insert_self _ _
    · intro k hk h
      have h' : ∀ d, tor k d = tor (m * M₁ * p₀ ^ e) d := by
        intro d; rw [h d, mul_assoc]
      obtain ⟨k₁, rfl, hp₀k₁, hk₁⟩ := hstep k hk h'
      have hk₁pos : 0 < k₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      obtain ⟨k', rfl, hFk', hk'⟩ := hfil₁ k₁ hk₁pos hk₁
      refine ⟨k', by ring, ?_, hk'⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · intro hdiv; exact hp₀k₁ (hdiv.mul_left M₁)
      · exact hFk' p hp


theorem tor_le_totient {n : ℕ} (hn : 0 < n) (d : ℕ) : tor n d ≤ n.totient := by
  haveI : NeZero n := ⟨hn.ne'⟩
  unfold tor torG
  calc _ ≤ (Set.univ : Set (ZMod n)ˣ).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n.totient := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem tor_one (d : ℕ) : tor 1 d = 1 := by
  have h1 := tor_le_totient one_pos d
  have h2 := tor_pos one_pos d
  simp at h1
  omega

theorem torG_two_le_of_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] : torG G 2 ≤ 2 := by
  classical
  haveI := Fintype.ofFinite G
  have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  unfold torG
  rw [← Set.ncard_coe_finset] at h
  convert h using 2
  ext x
  simp

theorem tor_two_prime_pow_le {q : ℕ} (f : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    tor (q ^ f) 2 ≤ 2 := by
  haveI : NeZero (q ^ f) := ⟨(pow_pos hq.pos f).ne'⟩
  haveI := ZMod.isCyclic_units_of_prime_pow q hq hq2 f
  exact torG_two_le_of_cyclic _

theorem two_le_tor_two {n : ℕ} (hn : 2 < n) : 2 ≤ tor n 2 := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (2 < n) := ⟨hn⟩
  unfold tor torG
  have hne : (1 : (ZMod n)ˣ) ≠ -1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at h'
    exact ZMod.neg_one_ne_one h'.symm
  have hsub : ({1, -1} : Set (ZMod n)ˣ) ⊆ {x | x ^ 2 = 1} := by
    intro x hx
    rcases hx with rfl | rfl <;> simp
  calc 2 = ({1, -1} : Set (ZMod n)ˣ).ncard := (Set.ncard_pair hne).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Structure of the units modulo a power of two. -/
theorem iso_two_pow (v : ℕ) :
    Nonempty ((ZMod (2 ^ (v + 2)))ˣ ≃* (ZMod 4)ˣ × Multiplicative (ZMod (2 ^ v))) := by
  haveI : NeZero (2 ^ (v + 2)) := ⟨by positivity⟩
  haveI : NeZero (2 ^ v) := ⟨by positivity⟩
  have h4 : 4 ∣ 2 ^ (v + 2) := ⟨2 ^ v, by ring⟩
  let π : (ZMod (2 ^ (v + 2)))ˣ →* (ZMod 4)ˣ := ZMod.unitsMap h4
  have h5u : IsUnit (5 : ZMod (2 ^ (v + 2))) := by
    have h5 : ((5 : ℕ) : ZMod (2 ^ (v + 2))) = 5 := by norm_cast
    rw [← h5, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    norm_num
  have hu : orderOf h5u.unit = 2 ^ v := by
    rw [← orderOf_injective _ Units.coeHom_injective h5u.unit, Units.coeHom_apply,
      IsUnit.unit_spec]
    exact ZMod.orderOf_five v
  have hπu : π h5u.unit = 1 := by
    apply Units.ext
    show (ZMod.castHom h4 (ZMod 4)) ((h5u.unit : (ZMod (2 ^ (v + 2)))ˣ) : ZMod (2 ^ (v + 2))) = 1
    rw [IsUnit.unit_spec, map_ofNat]
    decide
  have hπneg : π (-1) ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    have h'' : (ZMod.castHom h4 (ZMod 4)) (-1 : ZMod (2 ^ (v + 2))) = 1 := h'
    rw [map_neg, map_one] at h''
    revert h''
    decide
  have hneg1 : orderOf (-1 : (ZMod (2 ^ (v + 2)))ˣ) = 2 := by
    haveI := Fact.mk Nat.prime_two
    apply orderOf_eq_prime
    · simp
    · intro h
      exact hπneg (by rw [h, map_one])
  let f : Subgroup.zpowers (-1 : (ZMod (2 ^ (v + 2)))ˣ) × Subgroup.zpowers h5u.unit →*
      (ZMod (2 ^ (v + 2)))ˣ :=
    (Subgroup.subtype _).coprod (Subgroup.subtype _)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    have hab' : a * b = 1 := hab
    have hπb : π b = 1 := by
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      rw [map_zpow, hπu, one_zpow]
    have ha1 : a = 1 := by
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rcases Int.even_or_odd z with hz | hz
      · exact hz.neg_one_zpow
      · exfalso
        rw [hz.neg_one_zpow] at hab'
        apply hπneg
        have h := congrArg π hab'
        rw [map_mul, hπb, mul_one, map_one] at h
        exact h
    subst ha1
    rw [one_mul] at hab'
    subst hab'
    rfl
  have hcard : Nat.card (ZMod (2 ^ (v + 2)))ˣ ≤
      Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ (v + 2)))ˣ) × Subgroup.zpowers h5u.unit) := by
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, hu, hneg1, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
    have e1 : v + 2 - 1 = v + 1 := by omega
    rw [e1, pow_succ]
    omega
  have hbij := hf.bijective_of_nat_card_le hcard
  have c1 : Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ (v + 2)))ˣ)) = Nat.card (ZMod 4)ˣ := by
    rw [Nat.card_zpowers, hneg1, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have c2 : Nat.card (Subgroup.zpowers h5u.unit) = Nat.card (Multiplicative (ZMod (2 ^ v))) := by
    rw [Nat.card_zpowers, hu]
    exact ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)).symm
  haveI := ZMod.isCyclic_units_four
  exact ⟨(MulEquiv.ofBijective f hbij).symm.trans
    (MulEquiv.prodCongr (mulEquivOfCyclicCardEq c1) (mulEquivOfCyclicCardEq c2))⟩

theorem tor_two_pow_le (a : ℕ) : tor (2 ^ a) 2 ≤ 4 := by
  rcases Nat.lt_or_ge a 2 with h | h
  · have h1 := tor_le_totient (n := 2 ^ a) (by positivity) 2
    have h2 := Nat.totient_le (2 ^ a)
    have h3 : 2 ^ a ≤ 4 := by interval_cases a <;> norm_num
    omega
  · obtain ⟨v, rfl⟩ : ∃ v, a = v + 2 := ⟨a - 2, by omega⟩
    obtain ⟨E⟩ := iso_two_pow v
    unfold tor
    rw [torG_congr E 2, torG_prod]
    have h1 : torG (ZMod 4)ˣ 2 ≤ 2 := by
      haveI := ZMod.isCyclic_units_four
      exact torG_two_le_of_cyclic _
    have h2 : torG (Multiplicative (ZMod (2 ^ v))) 2 ≤ 2 := by
      haveI : NeZero (2 ^ v) := ⟨by positivity⟩
      exact torG_two_le_of_cyclic _
    nlinarith

theorem tor_prod_ge (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2) :
    2 ^ s.card ≤ tor (∏ q ∈ s, q) 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty]
    exact tor_pos one_pos 2
  | insert q s hq ih =>
    have hqp := (hs q (Finset.mem_insert_self _ _)).1
    have hq2 := (hs q (Finset.mem_insert_self _ _)).2
    have ih' := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      rw [Nat.coprime_primes hqp (hs r (Finset.mem_insert_of_mem hr)).1]
      rintro rfl
      exact hq hr
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, tor_mul hcop, pow_succ, mul_comm]
    have h3 : 2 ≤ tor q 2 := two_le_tor_two (by have := hqp.two_le; omega)
    exact Nat.mul_le_mul h3 ih'

theorem tor_two_le (k : ℕ) (hk : 0 < k) :
    tor k 2 ≤ (if 2 ∣ k then 4 else 1) * 2 ^ (k.primeFactors.erase 2).card := by
  have hfac : tor k 2 = k.factorization.prod (fun p e => tor (p ^ e) 2) :=
    Nat.multiplicative_factorization (fun n => tor n 2) (fun x y h => tor_mul h 2)
      (tor_one 2) hk.ne'
  rw [hfac, Finsupp.prod, Nat.support_factorization]
  have hbound : ∀ p ∈ k.primeFactors, tor (p ^ k.factorization p) 2 ≤ if p = 2 then 4 else 2 := by
    intro p hp
    split_ifs with h2
    · rw [h2]; exact tor_two_pow_le _
    · exact tor_two_prime_pow_le _ (Nat.prime_of_mem_primeFactors hp) h2
  refine (Finset.prod_le_prod' hbound).trans ?_
  by_cases h2 : 2 ∣ k
  · have hmem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hk.ne'⟩
    rw [if_pos h2, ← Finset.mul_prod_erase _ _ hmem, if_pos rfl]
    apply Nat.mul_le_mul_left
    rw [← Finset.prod_const]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_neg (Finset.ne_of_mem_erase hp)]
  · have hmem : 2 ∉ k.primeFactors := fun h => h2 (Nat.dvd_of_mem_primeFactors h)
    rw [if_neg h2, one_mul, Finset.erase_eq_of_notMem hmem, ← Finset.prod_const]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hmem hp
    rw [if_neg hp2]


/-- The allowed odd primes: the primes in `[5, y]`. -/
def RR (y : ℕ) : Finset ℕ := (Finset.Icc 5 y).filter Nat.Prime

theorem mem_RR {y ρ : ℕ} : ρ ∈ RR y ↔ (5 ≤ ρ ∧ ρ ≤ y) ∧ ρ.Prime := by
  simp [RR]

/-- The base modulus. -/
def m0 (y : ℕ) : ℕ := 4 * ∏ ρ ∈ RR y, ρ

theorem RR_prime {y ρ : ℕ} (h : ρ ∈ RR y) : ρ.Prime ∧ ρ ≠ 2 := by
  have h' := mem_RR.mp h
  exact ⟨h'.2, by omega⟩

theorem prodRR_pos (y : ℕ) : 0 < ∏ ρ ∈ RR y, ρ :=
  Finset.prod_pos (fun ρ h => (RR_prime h).1.pos)

theorem m0_pos (y : ℕ) : 0 < m0 y := Nat.mul_pos (by norm_num) (prodRR_pos y)

theorem coprime_four_prodRR (y : ℕ) : Nat.Coprime 4 (∏ ρ ∈ RR y, ρ) := by
  apply Nat.Coprime.prod_right
  intro ρ hρ
  have h := RR_prime hρ
  have h2 : Nat.Coprime 2 ρ := (Nat.coprime_primes Nat.prime_two h.1).mpr (Ne.symm h.2)
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4]
  exact Nat.Coprime.pow_left 2 h2

theorem primeFactors_m0 (y : ℕ) : (m0 y).primeFactors = insert 2 (RR y) := by
  unfold m0
  rw [Nat.primeFactors_mul (by norm_num) (prodRR_pos y).ne']
  have h4 : (4 : ℕ).primeFactors = {2} := by
    have h : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  have hR : (∏ ρ ∈ RR y, ρ).primeFactors = RR y :=
    Nat.primeFactors_prod (fun ρ h => (RR_prime h).1)
  rw [h4, hR, Finset.insert_eq]

theorem tor_m0_ge (y : ℕ) : 2 ^ ((RR y).card + 1) ≤ tor (m0 y) 2 := by
  unfold m0
  rw [tor_mul (coprime_four_prodRR y), pow_succ, mul_comm]
  exact Nat.mul_le_mul (two_le_tor_two (by norm_num)) (tor_prod_ge _ (fun q h => RR_prime h))

/-- The base lemma: the numbers supported on `2` and the allowed primes whose unit group has
the same order and the same number of square roots of one as `m0`. -/
theorem base_lemma (y k : ℕ) (hk : 0 < k)
    (hpr : ∀ q, q.Prime → q ∣ k → q = 2 ∨ q ∈ RR y)
    (h0 : k.totient = (m0 y).totient) (h2 : tor k 2 = tor (m0 y) 2) :
    k = m0 y ∨ ∃ ρ ∈ RR y, ρ % 3 = 2 ∧ k * ρ = m0 y * (ρ - 1) := by
  have hPsub : k.primeFactors.erase 2 ⊆ RR y := by
    intro q hq
    have hq2 := Finset.ne_of_mem_erase hq
    have hq' := Finset.mem_of_mem_erase hq
    rcases hpr q (Nat.prime_of_mem_primeFactors hq') (Nat.dvd_of_mem_primeFactors hq') with h | h
    · exact absurd h hq2
    · exact h
  have hcard := Finset.card_le_card hPsub
  have hup := tor_two_le k hk
  have hlow := tor_m0_ge y
  rw [← h2] at hlow
  have h2k : 2 ∣ k := by
    by_contra hcon
    rw [if_neg hcon, one_mul] at hup
    have h1 : 2 ^ ((RR y).card + 1) ≤ 2 ^ (k.primeFactors.erase 2).card := hlow.trans hup
    have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  rw [if_pos h2k] at hup
  have hcard2 : (RR y).card ≤ (k.primeFactors.erase 2).card + 1 := by
    have h1 : 2 ^ ((RR y).card + 1) ≤ 2 ^ ((k.primeFactors.erase 2).card + 2) := by
      have e : 2 ^ ((k.primeFactors.erase 2).card + 2) = 4 * 2 ^ (k.primeFactors.erase 2).card := by
        rw [pow_add]; ring
      rw [e]; exact hlow.trans hup
    have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  have hmem2 : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k, hk.ne'⟩
  have hpf : k.primeFactors = insert 2 (k.primeFactors.erase 2) := (Finset.insert_erase hmem2).symm
  have hprodpos : 0 < ∏ p ∈ k.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hk1 := Nat.totient_mul_prod_primeFactors k
  have hm1 := Nat.totient_mul_prod_primeFactors (m0 y)
  by_cases hPR : k.primeFactors.erase 2 = RR y
  · left
    have hsame : (m0 y).primeFactors = k.primeFactors := by
      rw [primeFactors_m0, hpf, hPR]
    rw [hsame, ← h0, hk1] at hm1
    exact Nat.eq_of_mul_eq_mul_right hprodpos hm1
  · right
    obtain ⟨ρ, hρR, hρP⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hPsub, hPR⟩)
    have hins : insert ρ (k.primeFactors.erase 2) = RR y := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | h
        · exact hρR
        · exact hPsub h
      · rw [Finset.card_insert_of_notMem hρP]; exact hcard2
    have hρ := mem_RR.mp hρR
    have hρk : ρ ∉ k.primeFactors := by
      intro h
      apply hρP
      exact Finset.mem_erase.mpr ⟨by omega, h⟩
    have hsame : (m0 y).primeFactors = insert ρ k.primeFactors := by
      rw [primeFactors_m0, ← hins, Finset.insert_comm, ← hpf]
    rw [hsame, Finset.prod_insert hρk, Finset.prod_insert hρk, ← h0] at hm1
    refine ⟨ρ, hρR, ?_, ?_⟩
    swap
    · -- k * ρ = m0 * (ρ - 1)
      apply Nat.eq_of_mul_eq_mul_right hprodpos
      calc k * ρ * ∏ p ∈ k.primeFactors, (p - 1)
          = (k * ∏ p ∈ k.primeFactors, (p - 1)) * ρ := by ring
        _ = (k.totient * ∏ p ∈ k.primeFactors, p) * ρ := by rw [hk1]
        _ = k.totient * (ρ * ∏ p ∈ k.primeFactors, p) := by ring
        _ = m0 y * ((ρ - 1) * ∏ p ∈ k.primeFactors, (p - 1)) := hm1
        _ = m0 y * (ρ - 1) * ∏ p ∈ k.primeFactors, (p - 1) := by ring
    · -- ρ % 3 = 2
      have hkρ : k * ρ = m0 y * (ρ - 1) := by
        apply Nat.eq_of_mul_eq_mul_right hprodpos
        calc k * ρ * ∏ p ∈ k.primeFactors, (p - 1)
            = (k * ∏ p ∈ k.primeFactors, (p - 1)) * ρ := by ring
          _ = (k.totient * ∏ p ∈ k.primeFactors, p) * ρ := by rw [hk1]
          _ = k.totient * (ρ * ∏ p ∈ k.primeFactors, p) := by ring
          _ = m0 y * ((ρ - 1) * ∏ p ∈ k.primeFactors, (p - 1)) := hm1
          _ = m0 y * (ρ - 1) * ∏ p ∈ k.primeFactors, (p - 1) := by ring
      have h3ρ : ¬ 3 ∣ ρ := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hρ.2).mp h
        omega
      have h3k : ¬ 3 ∣ k := by
        intro h
        rcases hpr 3 Nat.prime_three h with h' | h'
        · omega
        · have := (mem_RR.mp h').1
          omega
      have h3 : ¬ 3 ∣ ρ - 1 := by
        intro h
        have h4 : 3 ∣ k * ρ := by rw [hkρ]; exact h.mul_left _
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h4 with h5 | h5
        · exact h3k h5
        · exact h3ρ h5
      omega


theorem isCyclic_prod_of_coprime (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    [IsCyclic G] [IsCyclic H] (h : (Nat.card G).Coprime (Nat.card H)) : IsCyclic (G × H) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  obtain ⟨k, hk⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic H)
  apply isCyclic_of_orderOf_eq_card (g, k)
  rw [Prod.orderOf, hg, hk, Nat.card_prod]
  exact h.lcm_eq_mul

theorem card_mult_zmod (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

theorem iso_units_mul {a b : ℕ} (h : a.Coprime b) :
    Nonempty ((ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ) :=
  ⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits⟩

theorem iso_mult_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    Nonempty (Multiplicative (ZMod a) × Multiplicative (ZMod b) ≃*
      Multiplicative (ZMod (a * b))) := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  haveI : IsCyclic (Multiplicative (ZMod a) × Multiplicative (ZMod b)) := by
    apply isCyclic_prod_of_coprime
    rw [card_mult_zmod, card_mult_zmod]
    exact h
  exact ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_prod, card_mult_zmod, card_mult_zmod,
    card_mult_zmod])⟩

theorem iso_prime_pow {σ : ℕ} (hσ : σ.Prime) (hσ2 : σ ≠ 2) (w : ℕ) :
    Nonempty ((ZMod (σ ^ (w + 1)))ˣ ≃* (ZMod σ)ˣ × Multiplicative (ZMod (σ ^ w))) := by
  haveI : NeZero (σ ^ (w + 1)) := ⟨(pow_pos hσ.pos _).ne'⟩
  haveI : NeZero (σ ^ w) := ⟨(pow_pos hσ.pos _).ne'⟩
  haveI : NeZero σ := ⟨hσ.ne_zero⟩
  haveI := ZMod.isCyclic_units_of_prime_pow σ hσ hσ2 (w + 1)
  haveI := ZMod.isCyclic_units_prime hσ
  have c1 : Nat.card (ZMod σ)ˣ = σ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hσ]
  haveI : IsCyclic ((ZMod σ)ˣ × Multiplicative (ZMod (σ ^ w))) := by
    apply isCyclic_prod_of_coprime
    rw [c1, card_mult_zmod]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.coprime_self_sub_right hσ.pos]
    exact Nat.coprime_one_right σ
  refine ⟨mulEquivOfCyclicCardEq ?_⟩
  rw [Nat.card_prod, c1, card_mult_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hσ, mul_comm]

theorem coprime_pow_prod_pow {a : ℕ} (ha : a.Prime) (s : Finset ℕ) (hs : ∀ σ ∈ s, σ.Prime)
    (has : a ∉ s) (e : ℕ) (g : ℕ → ℕ) : Nat.Coprime (a ^ e) (∏ σ ∈ s, σ ^ g σ) := by
  apply Nat.Coprime.prod_right
  intro σ hσ
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes ha (hs σ hσ)]
  rintro rfl
  exact has hσ

theorem coprime_prime_prod {a : ℕ} (ha : a.Prime) (s : Finset ℕ) (hs : ∀ σ ∈ s, σ.Prime)
    (has : a ∉ s) : Nat.Coprime a (∏ σ ∈ s, σ) := by
  apply Nat.Coprime.prod_right
  intro σ hσ
  rw [Nat.coprime_primes ha (hs σ hσ)]
  rintro rfl
  exact has hσ

theorem iso_G1 (s : Finset ℕ) (hs : ∀ σ ∈ s, σ.Prime ∧ σ ≠ 2) (w : ℕ → ℕ) :
    Nonempty ((ZMod (∏ σ ∈ s, σ ^ (w σ + 1)))ˣ ≃*
      (ZMod (∏ σ ∈ s, σ))ˣ × Multiplicative (ZMod (∏ σ ∈ s, σ ^ w σ))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    haveI := ZMod.isCyclic_units_one
    have c1 : Nat.card (ZMod 1)ˣ = 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_one]
    have hc : (Nat.card (ZMod 1)ˣ).Coprime (Nat.card (Multiplicative (ZMod 1))) := by
      rw [c1]; exact Nat.coprime_one_left _
    haveI : IsCyclic ((ZMod 1)ˣ × Multiplicative (ZMod 1)) := isCyclic_prod_of_coprime _ _ hc
    have hcard : Nat.card (ZMod 1)ˣ = Nat.card ((ZMod 1)ˣ × Multiplicative (ZMod 1)) := by
      rw [Nat.card_prod, card_mult_zmod, mul_one]
    exact ⟨mulEquivOfCyclicCardEq hcard⟩
  | insert a s ha ih =>
    have hap := hs a (Finset.mem_insert_self _ _)
    have hs' : ∀ σ ∈ s, σ.Prime ∧ σ ≠ 2 := fun σ h => hs σ (Finset.mem_insert_of_mem h)
    have hsp : ∀ σ ∈ s, σ.Prime := fun σ h => (hs' σ h).1
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨E1⟩ := iso_units_mul (coprime_pow_prod_pow hap.1 s hsp ha (w a + 1) (fun σ => w σ + 1))
    obtain ⟨E2⟩ := iso_prime_pow hap.1 hap.2 (w a)
    obtain ⟨E3⟩ := ih hs'
    obtain ⟨E4⟩ := iso_units_mul (coprime_prime_prod hap.1 s hsp ha)
    obtain ⟨E5⟩ := iso_mult_zmod (pow_pos hap.1.pos (w a))
      (Finset.prod_pos (fun σ h => pow_pos (hsp σ h).pos _))
      (coprime_pow_prod_pow hap.1 s hsp ha (w a) w)
    exact ⟨E1.trans ((MulEquiv.prodCongr E2 E3).trans
      ((MulEquiv.prodProdProdComm _ _ _ _).trans (MulEquiv.prodCongr E4.symm E5)))⟩

/-- Prime factors of `ρ - 1` for an allowed prime `ρ ≡ 2 mod 3`. -/
theorem prime_dvd_pred {y ρ q : ℕ} (hρ : ρ ∈ RR y) (h3 : ρ % 3 = 2) (hq : q.Prime)
    (hqd : q ∣ ρ - 1) : q = 2 ∨ (q ∈ RR y ∧ q ≠ ρ) := by
  have hρ' := mem_RR.mp hρ
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  · right
    have hqle : q ≤ ρ - 1 := Nat.le_of_dvd (by omega) hqd
    have hq3 : q ≠ 3 := by
      rintro rfl
      omega
    have hq5 : 5 ≤ q := by
      have h2 := hq.two_le
      by_contra hlt
      have h4 : q = 4 := by omega
      rw [h4] at hq
      exact absurd hq (by norm_num)
    exact ⟨mem_RR.mpr ⟨⟨hq5, by omega⟩, hq⟩, by omega⟩

/-- The second solution attached to an allowed prime `ρ`. -/
def kk (y ρ : ℕ) : ℕ := m0 y / ρ * (ρ - 1)

theorem dvd_m0 {y ρ : ℕ} (hρ : ρ ∈ RR y) : ρ ∣ m0 y :=
  (Finset.dvd_prod_of_mem (fun σ => σ) hρ).mul_left 4

theorem kk_mul {y ρ : ℕ} (hρ : ρ ∈ RR y) : kk y ρ * ρ = m0 y * (ρ - 1) := by
  unfold kk
  have h := Nat.div_mul_cancel (dvd_m0 hρ)
  calc m0 y / ρ * (ρ - 1) * ρ = m0 y / ρ * ρ * (ρ - 1) := by ring
    _ = m0 y * (ρ - 1) := by rw [h]

theorem iso_kk (y ρ : ℕ) (hρ : ρ ∈ RR y) (h3 : ρ % 3 = 2) :
    Nonempty ((ZMod (kk y ρ))ˣ ≃* (ZMod (m0 y))ˣ) := by
  have hρ' := mem_RR.mp hρ
  have hρp := hρ'.2
  obtain ⟨s, hs_def⟩ : ∃ s, s = (RR y).erase ρ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = fun σ => (ρ - 1).factorization σ := ⟨_, rfl⟩
  have hsR : ∀ σ ∈ s, σ ∈ RR y := fun σ h => by
    rw [hs_def] at h; exact Finset.mem_of_mem_erase h
  have hsne : ∀ σ ∈ s, σ ≠ ρ := fun σ h => by
    rw [hs_def] at h; exact Finset.ne_of_mem_erase h
  have hs : ∀ σ ∈ s, σ.Prime ∧ σ ≠ 2 := fun σ h => RR_prime (hsR σ h)
  have hsp : ∀ σ ∈ s, σ.Prime := fun σ h => (hs σ h).1
  have hprodR : ∏ σ ∈ RR y, σ = ρ * ∏ σ ∈ s, σ := by
    rw [hs_def]; exact (Finset.mul_prod_erase (RR y) (fun σ => σ) hρ).symm
  have hρ1 : ρ - 1 ≠ 0 := by omega
  have h2s : 2 ∉ s := fun h => (hs 2 h).2 rfl
  have hρs : ρ ∉ s := fun h => hsne ρ h rfl
  have hsub : (ρ - 1).primeFactors ⊆ insert 2 s := by
    intro q hq
    rcases prime_dvd_pred hρ h3 (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq) with h | ⟨h, h'⟩
    · rw [h]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [hs_def]; exact Finset.mem_erase.mpr ⟨h', h⟩
  have hb : ρ - 1 = 2 ^ w 2 * ∏ σ ∈ s, σ ^ w σ := by
    have h1 : ∏ p ∈ (ρ - 1).primeFactors, p ^ w p = ρ - 1 := by
      have h := Nat.prod_factorization_pow_eq_self hρ1
      rw [Finsupp.prod, Nat.support_factorization] at h
      rw [hw]; exact h
    have hins : ∏ σ ∈ insert 2 s, σ ^ w σ = 2 ^ w 2 * ∏ σ ∈ s, σ ^ w σ := Finset.prod_insert h2s
    rw [← hins, ← Finset.prod_subset hsub]
    · exact h1.symm
    · intro x _ hx
      have h0 : (ρ - 1).factorization x = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hx
      rw [hw]
      show x ^ (ρ - 1).factorization x = 1
      rw [h0, pow_zero]
  have hA : ∏ σ ∈ s, σ ^ (w σ + 1) = (∏ σ ∈ s, σ ^ w σ) * ∏ σ ∈ s, σ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro σ _
    rw [pow_succ]
  have hρdvd : m0 y / ρ = 4 * ∏ σ ∈ s, σ := by
    unfold m0
    rw [hprodR]
    have e : 4 * (ρ * ∏ σ ∈ s, σ) = (4 * ∏ σ ∈ s, σ) * ρ := by ring
    rw [e, Nat.mul_div_cancel _ hρp.pos]
  have hkk : kk y ρ = 2 ^ (w 2 + 2) * ∏ σ ∈ s, σ ^ (w σ + 1) := by
    unfold kk
    rw [hρdvd, hA]
    nth_rewrite 1 [hb]
    ring
  have hm0 : m0 y = 4 * (∏ σ ∈ s, σ) * ρ := by
    unfold m0
    rw [hprodR]; ring
  rw [hkk, hm0]
  have h42 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have c1 : Nat.Coprime (2 ^ (w 2 + 2)) (∏ σ ∈ s, σ ^ (w σ + 1)) :=
    coprime_pow_prod_pow Nat.prime_two s hsp h2s _ _
  have c2 : Nat.Coprime 4 (∏ σ ∈ s, σ) := by
    rw [h42]
    exact Nat.Coprime.pow_left 2 (coprime_prime_prod Nat.prime_two s hsp h2s)
  have c3 : Nat.Coprime (2 ^ w 2) (∏ σ ∈ s, σ ^ w σ) :=
    coprime_pow_prod_pow Nat.prime_two s hsp h2s _ _
  have c4 : Nat.Coprime (4 * ∏ σ ∈ s, σ) ρ := by
    apply Nat.Coprime.mul_left
    · rw [h42]
      exact Nat.Coprime.pow_left 2
        ((Nat.coprime_primes Nat.prime_two hρp).mpr (by omega))
    · exact (coprime_prime_prod hρp s hsp hρs).symm
  obtain ⟨E1⟩ := iso_units_mul c1
  obtain ⟨E2⟩ := iso_two_pow (w 2)
  obtain ⟨E3⟩ := iso_G1 s hs w
  obtain ⟨E4⟩ := iso_units_mul c2
  obtain ⟨E5⟩ := iso_mult_zmod (pow_pos (by norm_num) (w 2))
    (Finset.prod_pos (fun σ h => pow_pos (hsp σ h).pos _)) c3
  obtain ⟨E6⟩ := iso_units_mul c4
  have hE7 : Nonempty (Multiplicative (ZMod (2 ^ w 2 * ∏ σ ∈ s, σ ^ w σ)) ≃* (ZMod ρ)ˣ) := by
    haveI : NeZero ρ := ⟨hρp.ne_zero⟩
    haveI := ZMod.isCyclic_units_prime hρp
    haveI : NeZero (2 ^ w 2 * ∏ σ ∈ s, σ ^ w σ) := ⟨by rw [← hb]; exact hρ1⟩
    refine ⟨mulEquivOfCyclicCardEq ?_⟩
    rw [card_mult_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hρp, ← hb]
  obtain ⟨E7⟩ := hE7
  exact ⟨E1.trans ((MulEquiv.prodCongr E2 E3).trans ((MulEquiv.prodProdProdComm _ _ _ _).trans
    ((MulEquiv.prodCongr E4.symm (E5.trans E7)).trans E6.symm)))⟩


/-- The allowed primes that are `2` modulo `3`. -/
def SS (y : ℕ) : Finset ℕ := (RR y).filter (fun ρ => ρ % 3 = 2)

theorem mem_SS {y ρ : ℕ} : ρ ∈ SS y ↔ ρ ∈ RR y ∧ ρ % 3 = 2 := by
  simp [SS]

theorem kk_pos {y ρ : ℕ} (hρ : ρ ∈ RR y) : 0 < kk y ρ := by
  have h := kk_mul hρ
  have hρ' := mem_RR.mp hρ
  have hpos : 0 < m0 y * (ρ - 1) := Nat.mul_pos (m0_pos y) (by omega)
  rw [← h] at hpos
  exact Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hpos; simp at hpos)

theorem kk_inj {y ρ ρ' : ℕ} (hρ : ρ ∈ RR y) (hρ' : ρ' ∈ RR y) (h : kk y ρ = kk y ρ') :
    ρ = ρ' := by
  have h1 := kk_mul hρ
  have h2 := kk_mul hρ'
  rw [← h] at h2
  have hm := m0_pos y
  have e : m0 y * ((ρ - 1) * ρ') = m0 y * ((ρ' - 1) * ρ) := by
    calc m0 y * ((ρ - 1) * ρ') = (m0 y * (ρ - 1)) * ρ' := by ring
      _ = kk y ρ * ρ * ρ' := by rw [h1]
      _ = (kk y ρ * ρ') * ρ := by ring
      _ = (m0 y * (ρ' - 1)) * ρ := by rw [h2]
      _ = m0 y * ((ρ' - 1) * ρ) := by ring
  have e' := Nat.eq_of_mul_eq_mul_left hm e
  have hρ5 := (mem_RR.mp hρ).1.1
  have hρ5' := (mem_RR.mp hρ').1.1
  obtain ⟨a, rfl⟩ : ∃ a, ρ = a + 1 := ⟨ρ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, ρ' = b + 1 := ⟨ρ' - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e'
  have e'' : a * b + a = a * b + b := by
    have h3 : a * (b + 1) = a * b + a := by ring
    have h4 : b * (a + 1) = a * b + b := by ring
    rw [← h3, ← h4]; exact e'
  omega

theorem kk_ne_m0 {y ρ : ℕ} (hρ : ρ ∈ RR y) : kk y ρ ≠ m0 y := by
  intro h
  have h1 := kk_mul hρ
  rw [h] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (m0_pos y) h1
  have hρ5 := (mem_RR.mp hρ).1.1
  omega

theorem prime_dvd_kk {y ρ q : ℕ} (hρ : ρ ∈ RR y) (h3 : ρ % 3 = 2) (hq : q.Prime)
    (hqd : q ∣ kk y ρ) : q = 2 ∨ q ∈ RR y := by
  have h1 : q ∣ m0 y * (ρ - 1) := by
    rw [← kk_mul hρ]; exact hqd.mul_right ρ
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
  · have hmem : q ∈ (m0 y).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, h, (m0_pos y).ne'⟩
    rw [primeFactors_m0] at hmem
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  · rcases prime_dvd_pred hρ h3 hq h with h' | ⟨h', _⟩
    · exact Or.inl h'
    · exact Or.inr h'

theorem class_eq (y : ℕ) : ∃ m : ℕ, 0 < m ∧
    {k : ℕ | 1 ≤ k ∧ Nonempty ((ZMod k)ˣ ≃* (ZMod m)ˣ)}.ncard = (SS y).card + 1 := by
  obtain ⟨F, hF_def⟩ : ∃ F : Finset ℕ, F = (Finset.Icc 3 ((m0 y).totient + 1)).filter
      (fun p => p.Prime ∧ p ∉ RR y) := ⟨_, rfl⟩
  have hFmem : ∀ p, p ∈ F ↔ (3 ≤ p ∧ p ≤ (m0 y).totient + 1) ∧ p.Prime ∧ p ∉ RR y := by
    intro p; rw [hF_def]; simp
  have hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ m0 y := by
    intro p hp
    obtain ⟨⟨h3, _⟩, hpp, hpR⟩ := (hFmem p).mp hp
    refine ⟨hpp, by omega, ?_⟩
    intro hd
    have hmem : p ∈ (m0 y).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, (m0_pos y).ne'⟩
    rw [primeFactors_m0] at hmem
    rcases Finset.mem_insert.mp hmem with h' | h'
    · omega
    · exact hpR h'
  obtain ⟨M, hM, hcop, hprimes, hfil⟩ := filter_all F (m0 y) (m0_pos y) hF
  refine ⟨m0 y * M, Nat.mul_pos (m0_pos y) hM, ?_⟩
  have hset : {k : ℕ | 1 ≤ k ∧ Nonempty ((ZMod k)ˣ ≃* (ZMod (m0 y * M))ˣ)} =
      insert (M * m0 y) ((fun ρ => M * kk y ρ) '' (SS y : Set ℕ)) := by
    ext k
    constructor
    · rintro ⟨hk, ⟨e⟩⟩
      have htor : ∀ d, tor k d = tor (m0 y * M) d := fun d => torG_congr e d
      obtain ⟨k', rfl, hFk', hk'⟩ := hfil k hk htor
      have hk'pos : 0 < k' := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      have hφ : k'.totient = (m0 y).totient := by
        rw [← tor_zero hk'pos, hk' 0, tor_zero (m0_pos y)]
      have hpr : ∀ q, q.Prime → q ∣ k' → q = 2 ∨ q ∈ RR y := by
        intro q hq hqd
        by_contra hcon
        push_neg at hcon
        have h1 : q - 1 ∣ k'.totient := by
          have := Nat.totient_dvd_of_dvd hqd
          rwa [Nat.totient_prime hq] at this
        have h2 := Nat.le_of_dvd (Nat.totient_pos.mpr hk'pos) h1
        have h3 := hq.two_le
        have hqF : q ∈ F := (hFmem q).mpr ⟨⟨by omega, by omega⟩, hq, hcon.2⟩
        exact hFk' q hqF hqd
      rcases base_lemma y k' hk'pos hpr hφ (hk' 2) with h | ⟨ρ, hρ, hρ3, hρk⟩
      · rw [h]; exact Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        refine ⟨ρ, Finset.mem_coe.mpr (mem_SS.mpr ⟨hρ, hρ3⟩), ?_⟩
        have hρpos : 0 < ρ := by have := (mem_RR.mp hρ).1.1; omega
        have : k' = kk y ρ := by
          apply Nat.eq_of_mul_eq_mul_right hρpos
          rw [hρk, kk_mul hρ]
        rw [this]
    · intro hk
      rcases Set.mem_insert_iff.mp hk with h | ⟨ρ, hρ, h⟩
      · rw [h]
        refine ⟨Nat.mul_pos hM (m0_pos y), ?_⟩
        rw [mul_comm]
        exact ⟨MulEquiv.refl _⟩
      · rw [← h]
        have hρ' := mem_SS.mp (Finset.mem_coe.mp hρ)
        refine ⟨Nat.mul_pos hM (kk_pos hρ'.1), ?_⟩
        have hc : Nat.Coprime M (kk y ρ) := by
          apply Nat.coprime_of_dvd
          intro q hq hqM hqk
          have hqF := hprimes q hq hqM
          obtain ⟨⟨h3, _⟩, _, hqR⟩ := (hFmem q).mp hqF
          rcases prime_dvd_kk hρ'.1 hρ'.2 hq hqk with h' | h'
          · omega
          · exact hqR h'
        obtain ⟨E1⟩ := iso_units_mul hc
        obtain ⟨E2⟩ := iso_kk y ρ hρ'.1 hρ'.2
        obtain ⟨E3⟩ := iso_units_mul hcop
        rw [mul_comm (m0 y) M]
        exact ⟨E1.trans ((MulEquiv.prodCongr (MulEquiv.refl _) E2).trans E3.symm)⟩
  rw [hset]
  have hinj : Set.InjOn (fun ρ => M * kk y ρ) (SS y : Set ℕ) := by
    intro a ha b hb hab
    have ha' := mem_SS.mp (Finset.mem_coe.mp ha)
    have hb' := mem_SS.mp (Finset.mem_coe.mp hb)
    exact kk_inj ha'.1 hb'.1 (Nat.eq_of_mul_eq_mul_left hM hab)
  have hnot : M * m0 y ∉ (fun ρ => M * kk y ρ) '' (SS y : Set ℕ) := by
    rintro ⟨ρ, hρ, h⟩
    have hρ' := mem_SS.mp (Finset.mem_coe.mp hρ)
    exact kk_ne_m0 hρ'.1 (Nat.eq_of_mul_eq_mul_left hM h)
  have hfin : ((fun ρ => M * kk y ρ) '' (SS y : Set ℕ)).Finite :=
    (Finset.finite_toSet (SS y)).image _
  rw [Set.ncard_insert_of_notMem hnot hfin, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset]

theorem SS_zero : (SS 0).card = 0 := by
  rw [Finset.card_eq_zero]
  ext ρ
  simp only [mem_SS, mem_RR, Finset.notMem_empty, iff_false]
  omega

theorem SS_succ_le (y : ℕ) : (SS (y + 1)).card ≤ (SS y).card + 1 := by
  have hsub : SS (y + 1) ⊆ insert (y + 1) (SS y) := by
    intro ρ hρ
    have h := mem_SS.mp hρ
    have h' := mem_RR.mp h.1
    by_cases he : ρ = y + 1
    · rw [he]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact mem_SS.mpr ⟨mem_RR.mpr ⟨⟨h'.1.1, by omega⟩, h'.2⟩, h.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem SS_unbounded (N : ℕ) : ∃ y, N ≤ (SS y).card := by
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨p, hpgt, hpp, hpmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max y 5) (q := 3) (a := 2) (by norm_num)
        (by norm_num)
    have hp3 : p % 3 = 2 := hpmod
    have hpy : y < p := lt_of_le_of_lt (le_max_left _ _) hpgt
    have hp5 : 5 < p := lt_of_le_of_lt (le_max_right _ _) hpgt
    refine ⟨p, ?_⟩
    have hsub : insert p (SS y) ⊆ SS p := by
      intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | h
      · exact mem_SS.mpr ⟨mem_RR.mpr ⟨⟨by omega, le_rfl⟩, hpp⟩, hp3⟩
      · have h1 := mem_SS.mp h
        have h2 := mem_RR.mp h1.1
        exact mem_SS.mpr ⟨mem_RR.mpr ⟨⟨h2.1.1, by omega⟩, h2.2⟩, h1.2⟩
    have hnot : p ∉ SS y := by
      intro h
      have h2 := mem_RR.mp (mem_SS.mp h).1
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

theorem exists_SS_card (j : ℕ) : ∃ y, (SS y).card = j := by
  classical
  have hex := SS_unbounded j
  have hspec := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · refine ⟨0, ?_⟩
    rw [h0] at hspec
    have := SS_zero
    omega
  · obtain ⟨z, hz⟩ : ∃ z, Nat.find hex = z + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ j ≤ (SS z).card := Nat.find_min hex (by omega)
    rw [hz] at hspec
    have := SS_succ_le z
    exact ⟨z + 1, by omega⟩

end W

theorem OMA.solution : type_of% @OMA.S_oeis_a317993.main := by
  intro c hc
  obtain ⟨y, hy⟩ := W.exists_SS_card (c - 1)
  obtain ⟨m, hm, hcard⟩ := W.class_eq y
  refine ⟨m, hm, ?_⟩
  unfold OMA.S_oeis_a317993.a
  rw [hcard, hy]
  omega
