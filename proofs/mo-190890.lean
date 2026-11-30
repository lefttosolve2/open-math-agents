import OMAStatements.S_mo_190890
import Mathlib

namespace OMA.P190890

open OMA.S_mo_190890

theorem factor_pos {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) : 0 < eulerFactor s n := by
  unfold eulerFactor
  apply inv_pos.mpr
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have : (n : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  linarith

theorem prime_mul_eq {i j k l : ℕ} (hi : i.Prime) (hj : j.Prime) (hk : k.Prime) (hl : l.Prime)
    (h : i * j = k * l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hd : i ∣ k * l := Dvd.intro j h
  rcases (Nat.Prime.dvd_mul hi).mp hd with h1 | h1
  · have e : i = k := (Nat.prime_dvd_prime_iff_eq hi hk).mp h1
    subst e
    left
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hi.pos h⟩
  · have e : i = l := (Nat.prime_dvd_prime_iff_eq hi hl).mp h1
    subst e
    right
    refine ⟨rfl, ?_⟩
    have h2 : i * j = i * k := by rw [h, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hi.pos h2

theorem mul_mem_semi {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hip : i.Prime)
    (hjp : j.Prime) : i * j ∈ semiprimesOver S := by
  unfold semiprimesOver
  rw [Finset.mem_filter, Finset.mem_range]
  have hi0 : i ≠ 0 := hip.ne_zero
  have hj0 : j ≠ 0 := hjp.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have a : i ≤ S.sup id := Finset.le_sup (f := id) hi
    have b : j ≤ S.sup id := Finset.le_sup (f := id) hj
    have c : i * j ≤ S.sup id * S.sup id := Nat.mul_le_mul a b
    rw [pow_two]
    omega
  · have hp := Nat.perm_primeFactorsList_mul hi0 hj0
    rw [Nat.primeFactorsList_prime hip, Nat.primeFactorsList_prime hjp] at hp
    rw [hp.length_eq]
    rfl
  · rw [Nat.primeFactors_mul hi0 hj0, hip.primeFactors, hjp.primeFactors]
    intro x hx
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> subst hx <;> assumption

theorem semi_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    semiprimesOver S =
      ((S ×ˢ S).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2) ∪
        S.image (fun i => i * i) := by
  ext q
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hq
    unfold semiprimesOver at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨_, hlen, hsub⟩ := hq
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    have hq0 : q ≠ 0 := by
      intro h0
      subst h0
      simp at hlen
    have hprod := Nat.prod_primeFactorsList hq0
    rw [hab] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : a ∈ S := by
      apply hsub
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hab]
      simp
    have hb : b ∈ S := by
      apply hsub
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hab]
      simp
    rcases lt_trichotomy a b with h | h | h
    · left
      refine ⟨(a, b), ?_, hprod⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, h⟩
    · right
      subst h
      exact ⟨a, ha, hprod⟩
    · left
      refine ⟨(b, a), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hb, ha⟩, h⟩
      · simp only
        rw [mul_comm]
        exact hprod
  · rintro (⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩)
    · rw [Finset.mem_filter, Finset.mem_product] at hx
      exact mul_mem_semi hx.1.1 hx.1.2 (hS _ hx.1.1) (hS _ hx.1.2)
    · exact mul_mem_semi hi hi (hS _ hi) (hS _ hi)

theorem semi_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℝ) :
    ∏ q ∈ semiprimesOver S, g q =
      (∏ x ∈ (S ×ˢ S).filter (fun x => x.1 < x.2), g (x.1 * x.2)) *
        ∏ i ∈ S, g (i * i) := by
  rw [semi_eq hS]
  rw [Finset.prod_union]
  · rw [Finset.prod_image, Finset.prod_image]
    · intro a ha b hb hab
      exact Nat.mul_self_inj.mp hab
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hy
      have e := prime_mul_eq (hS _ hx.1.1) (hS _ hx.1.2) (hS _ hy.1.1) (hS _ hy.1.2) hxy
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · omega
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_image] at hq1 hq2
    obtain ⟨x, hx, rfl⟩ := hq1
    obtain ⟨i, hi, hix⟩ := hq2
    rw [Finset.mem_filter, Finset.mem_product] at hx
    have e := prime_mul_eq (hS _ hx.1.1) (hS _ hx.1.2) (hS _ hi) (hS _ hi) hix.symm
    omega

theorem square_prod (S : Finset ℕ) (g : ℕ × ℕ → ℝ) (hg : ∀ a b, g (a, b) = g (b, a)) :
    ∏ x ∈ S ×ˢ S, g x =
      (∏ x ∈ (S ×ˢ S).filter (fun x => x.1 < x.2), g x) ^ 2 * ∏ i ∈ S, g (i, i) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (S ×ˢ S) (fun x => x.1 < x.2)]
  rw [← Finset.prod_filter_mul_prod_filter_not ((S ×ˢ S).filter (fun x => ¬ x.1 < x.2))
    (fun x => x.2 < x.1)]
  have h1 : ∏ x ∈ ((S ×ˢ S).filter (fun x => ¬ x.1 < x.2)).filter (fun x => x.2 < x.1), g x =
      ∏ x ∈ (S ×ˢ S).filter (fun x => x.1 < x.2), g x := by
    apply Finset.prod_nbij' Prod.swap Prod.swap
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at ha ⊢
      exact ⟨⟨ha.1.1.2, ha.1.1.1⟩, ha.2⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at ha ⊢
      refine ⟨⟨⟨ha.1.2, ha.1.1⟩, ?_⟩, ha.2⟩
      omega
    · intro a _
      simp
    · intro a _
      simp
    · intro a _
      obtain ⟨u, v⟩ := a
      simp only [Prod.swap_prod_mk]
      exact hg u v
  have h2 : ∏ x ∈ ((S ×ˢ S).filter (fun x => ¬ x.1 < x.2)).filter (fun x => ¬ x.2 < x.1), g x =
      ∏ i ∈ S, g (i, i) := by
    apply Finset.prod_nbij' (fun x => x.1) (fun i => (i, i))
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product] at ha
      exact ha.1.1.1
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha, ha⟩, lt_irrefl a⟩, lt_irrefl a⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product] at ha
      obtain ⟨u, v⟩ := a
      simp only at ha ⊢
      have : u = v := by omega
      rw [this]
    · intro a _
      rfl
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product] at ha
      obtain ⟨u, v⟩ := a
      simp only at ha ⊢
      have : u = v := by omega
      rw [this]
  rw [h1, h2]
  ring

theorem solution_aux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ s : ℝ, 1 < s →
    ∏ q ∈ semiprimesOver S, eulerFactor s q =
      (∏ i ∈ S, ∏ j ∈ S, eulerFactor s (i * j)) ^ (1 / 2 : ℝ) *
        (∏ i ∈ S, eulerFactor s (i ^ 2)) ^ (1 / 2 : ℝ) := by
  intro S hS s hs
  set T := (S ×ˢ S).filter (fun x => x.1 < x.2) with hT
  set Q := ∏ x ∈ T, eulerFactor s (x.1 * x.2) with hQ
  set B := ∏ i ∈ S, eulerFactor s (i * i) with hB
  have two_le : ∀ a ∈ S, ∀ b ∈ S, 2 ≤ a * b := by
    intro a ha b hb
    have := (hS a ha).two_le
    have := (hS b hb).two_le
    nlinarith
  have hQ0 : 0 ≤ Q := by
    apply Finset.prod_nonneg
    intro x hx
    rw [hT, Finset.mem_filter, Finset.mem_product] at hx
    exact (factor_pos hs (two_le _ hx.1.1 _ hx.1.2)).le
  have hB0 : 0 ≤ B := by
    apply Finset.prod_nonneg
    intro i hi
    exact (factor_pos hs (two_le _ hi _ hi)).le
  have hP : ∏ q ∈ semiprimesOver S, eulerFactor s q = Q * B :=
    semi_prod hS (eulerFactor s)
  have hA : ∏ i ∈ S, ∏ j ∈ S, eulerFactor s (i * j) = Q ^ 2 * B := by
    rw [← Finset.prod_product' (s := S) (t := S) (f := fun i j => eulerFactor s (i * j))]
    have := square_prod S (fun x => eulerFactor s (x.1 * x.2)) (by
      intro a b
      simp only
      rw [mul_comm])
    simp only at this
    rw [this]
  have hB' : ∏ i ∈ S, eulerFactor s (i ^ 2) = B := by
    rw [hB]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_two]
  rw [hP, hA, hB', ← Real.mul_rpow (by positivity) hB0]
  have : Q ^ 2 * B * B = (Q * B) ^ 2 := by ring
  rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg hQ0 hB0)]

end OMA.P190890

theorem OMA.solution : type_of% @OMA.S_mo_190890.main := by
  exact OMA.P190890.solution_aux
