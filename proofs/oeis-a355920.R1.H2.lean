import OMAReductions.R_oeis_a355920_R1

/-!
OEIS A355920, https://oeis.org/A355920
Credit: @munichconnection

An elementary incidence proof of the bound p ≤ n^4. A missing nonzero
residue t gives a set S of pairs of nth powers, with the origin removed.
The lines u · x = t indexed by u ∈ S avoid S, so a second moment count
bounds |S|² by p³. Counting the fibers of the power map finishes the proof.
-/

namespace A355920Incidence

open Finset

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

private def dot (u x : K × K) : K := u.1 * x.1 + u.2 * x.2

private def hit (t : K) (u x : K × K) : ℕ := if dot u x = t then 1 else 0

private lemma line_size (t : K) (u : K × K) (hu : u ≠ 0) :
    ∑ x : K × K, hit t u x = Fintype.card K := by
  rw [Fintype.sum_prod_type]
  by_cases h : u.1 = 0
  · have hb : u.2 ≠ 0 := fun hb => hu (Prod.ext h hb)
    have e (x y : K) : dot u (x, y) = t ↔ y = t / u.2 := by
      simp only [dot, h, zero_mul, zero_add, eq_div_iff hb, mul_comm y u.2]
    simp [hit, e]
  · rw [sum_comm]
    have e (x y : K) : dot u (x, y) = t ↔ x = (t - u.2 * y) / u.1 := by
      simp only [dot, eq_div_iff h, mul_comm x u.1, eq_sub_iff_add_eq]
    simp [hit, e]

omit [DecidableEq K] [Fintype K] in
private lemma unique_meet {t : K} (ht : t ≠ 0) {u v : K × K} (huv : u ≠ v)
    {x y : K × K} (hx : dot u x = t) (hx' : dot v x = t)
    (hy : dot u y = t) (hy' : dot v y = t) : x = y := by
  unfold dot at hx hx' hy hy'
  have hd : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    intro he
    apply huv
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1 - v.1) * t = 0 from by
        linear_combination v.1 * hx - u.1 * hx' + x.2 * he)).resolve_right ht
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.2 - v.2) * t = 0 from by
        linear_combination v.2 * hx - u.2 * hx' - x.1 * he)).resolve_right ht
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1 * v.2 - u.2 * v.1) * (x.1 - y.1) = 0 from by
      linear_combination v.2 * hx - u.2 * hx' - v.2 * hy + u.2 * hy')).resolve_left hd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1 * v.2 - u.2 * v.1) * (x.2 - y.2) = 0 from by
      linear_combination u.1 * hx' - v.1 * hx - u.1 * hy' + v.1 * hy)).resolve_left hd

private lemma pair_count {t : K} (ht : t ≠ 0) {u v : K × K} (hu : u ≠ 0) :
    ∑ x : K × K, hit t u x * hit t v x ≤
      (if u = v then Fintype.card K else 0) + 1 := by
  by_cases h : u = v
  · subst v
    have e (x : K × K) : hit t u x * hit t u x = hit t u x := by
      unfold hit
      split <;> simp
    simp only [e, line_size t u hu, if_true]
    omega
  · have e (x : K × K) : hit t u x * hit t v x =
        if dot u x = t ∧ dot v x = t then 1 else 0 := by
      by_cases he : dot u x = t <;> simp [hit, he]
    simp only [e, sum_boole, Nat.cast_id, if_neg h, zero_add]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact unique_meet ht h (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
      (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2

private def degree (t : K) (S : Finset (K × K)) (x : K × K) : ℕ :=
  ∑ u ∈ S, hit t u x

private lemma first_moment (t : K) (S : Finset (K × K)) (h0 : (0 : K × K) ∉ S) :
    ∑ x, degree t S x = S.card * Fintype.card K := by
  unfold degree
  rw [sum_comm]
  exact sum_const_nat (fun u hu => line_size t u (fun h => h0 (h ▸ hu)))

private lemma second_moment {t : K} (ht : t ≠ 0) (S : Finset (K × K))
    (h0 : (0 : K × K) ∉ S) :
    ∑ x, degree t S x ^ 2 ≤ S.card * (Fintype.card K + S.card) := by
  calc
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ x, hit t u x * hit t v x := by
      simp only [pow_two, degree, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, ((if u = v then Fintype.card K else 0) + 1) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v _ => ?_
      exact pair_count ht (fun h => h0 (h ▸ hu))
    _ = S.card * (Fintype.card K + S.card) := by
      apply sum_const_nat
      intro u hu
      rw [sum_add_distrib]
      simp [hu]

private lemma moment_arithmetic (m p c : ℕ) (hc : c + m = p * p)
    (h : (m * p) ^ 2 ≤ c * (m * (p + m))) : m ^ 2 ≤ p ^ 3 := by
  by_cases hm : m = 0
  · simp [hm]
  have h' : m * (p * p) ≤ c * (p + m) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
    calc
      _ = (m * p) ^ 2 := by ring
      _ ≤ _ := h
      _ = m * (c * (p + m)) := by ring
  rw [← hc] at h'
  nlinarith [congrArg (fun z : ℕ => z * p) hc, Nat.zero_le (m * p)]

private lemma avoidance {t : K} (ht : t ≠ 0) (S : Finset (K × K))
    (h0 : (0 : K × K) ∉ S) (hmiss : ∀ u ∈ S, ∀ x ∈ S, dot u x ≠ t) :
    S.card ^ 2 ≤ Fintype.card K ^ 3 := by
  have he : ∑ x ∈ Sᶜ, degree t S x = S.card * Fintype.card K := by
    rw [← first_moment t S h0]
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hxS : x ∈ S := by simpa using hx
    exact sum_eq_zero fun u hu => if_neg (hmiss u hu x hxS)
  apply moment_arithmetic _ _ Sᶜ.card (by simp)
  calc
    _ = (∑ x ∈ Sᶜ, degree t S x) ^ 2 := by rw [he]
    _ ≤ Sᶜ.card * ∑ x ∈ Sᶜ, degree t S x ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (Sᶜ) 1 (degree t S)
    _ ≤ Sᶜ.card * ∑ x, degree t S x ^ 2 := by
      apply Nat.mul_le_mul_left
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := Nat.mul_le_mul_left _ (second_moment ht S h0)

/-- All nonzero fibers have at most n elements. The fiber of zero has size one. -/
private lemma power_count (n : ℕ) (hn : 0 < n) :
    Fintype.card K + n ≤ (univ.image (fun x : K => x ^ n)).card * n + 1 := by
  let A := univ.image (fun x : K => x ^ n)
  have hz : (0 : K) ∈ A := mem_image.mpr ⟨0, mem_univ _, zero_pow hn.ne'⟩
  have hc : Fintype.card K ≤ (A.erase 0).card * n + 1 := by
    calc
      _ = ∑ b ∈ A, (univ.filter fun x : K => x ^ n = b).card := by
        simpa only [card_univ] using card_eq_sum_card_image (fun x : K => x ^ n) univ
      _ = (∑ b ∈ A.erase 0, (univ.filter fun x : K => x ^ n = b).card) +
            (univ.filter fun x : K => x ^ n = 0).card :=
        (sum_erase_add _ _ hz).symm
      _ ≤ (∑ _b ∈ A.erase 0, n) + 1 := by
        apply Nat.add_le_add
        · apply sum_le_sum
          intro b _
          have hsub : (univ.filter fun x : K => x ^ n = b) ⊆
              (Polynomial.nthRoots n b).toFinset := by
            intro x hx
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (mem_filter.mp hx).2)
          exact (card_le_card hsub).trans
            ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b))
        · apply card_le_one.mpr
          intro x hx y hy
          have hx0 : x = 0 := by
            by_contra h
            exact pow_ne_zero n h (mem_filter.mp hx).2
          have hy0 : y = 0 := by
            by_contra h
            exact pow_ne_zero n h (mem_filter.mp hy).2
          exact hx0.trans hy0.symm
      _ = _ := by simp
  change Fintype.card K + n ≤ A.card * n + 1
  have he := congrArg (fun z : ℕ => z * n) (card_erase_add_one hz)
  rw [add_mul, one_mul] at he
  omega

private lemma finish_bound (m b p n : ℕ) (hn : 3 ≤ n) (hp : 0 < p)
    (hb : m + 1 = b * b) (hc : p + n ≤ b * n + 1) (hm : m ^ 2 ≤ p ^ 3) :
    p ≤ n ^ 4 := by
  by_cases h : p ≤ n
  · exact h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n)
  have hsq : p * p ≤ m * (n * n) := by
    have h3 : p + (n - 1) ≤ b * n := by omega
    have h4 : (p + (n - 1)) ^ 2 ≤ (b * n) ^ 2 := Nat.pow_le_pow_left h3 _
    have h5 : n - 1 + 1 = n := by omega
    have h6 : 2 * p * (n - 1) ≥ 2 * (n - 1) + 1 := by
      nlinarith [Nat.mul_le_mul_right (n - 1) (show 2 ≤ p by omega)]
    have h7 : (b * n) ^ 2 = m * (n * n) + (n - 1 + 1) ^ 2 := by
      rw [h5, mul_pow, pow_two b, ← hb]
      ring
    nlinarith only [h4, h6, h7]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p ^ 3 by positivity)
  calc
    p ^ 3 * p = (p * p) ^ 2 := by ring
    _ ≤ (m * (n * n)) ^ 2 := Nat.pow_le_pow_left hsq _
    _ = m ^ 2 * n ^ 4 := by ring
    _ ≤ p ^ 3 * n ^ 4 := Nat.mul_le_mul_right _ hm

theorem bound (n : ℕ) (hn : 3 ≤ n) (t : K) (hmiss : ∀ x y : K, x ^ n + y ^ n ≠ t) :
    Fintype.card K ≤ n ^ 4 := by
  let A := univ.image (fun x : K => x ^ n)
  let S := (A ×ˢ A).erase (0 : K × K)
  have hn0 : 0 < n := by omega
  have hz : (0 : K) ∈ A := mem_image.mpr ⟨0, mem_univ _, zero_pow hn0.ne'⟩
  have ht : t ≠ 0 := by
    intro he
    exact hmiss 0 0 (by rw [zero_pow hn0.ne', zero_add, he])
  have hs : S.card + 1 = A.card * A.card := by
    rw [← card_product]
    exact card_erase_add_one (mem_product.mpr ⟨hz, hz⟩)
  have hm : ∀ u ∈ S, ∀ x ∈ S, dot u x ≠ t := by
    intro u hu x hx
    obtain ⟨hu₁, hu₂⟩ := mem_product.mp (mem_of_mem_erase hu)
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp (mem_of_mem_erase hx)
    obtain ⟨a, _, ha⟩ := mem_image.mp hu₁
    obtain ⟨b, _, hb⟩ := mem_image.mp hu₂
    obtain ⟨c, _, hc⟩ := mem_image.mp hx₁
    obtain ⟨d, _, hd⟩ := mem_image.mp hx₂
    intro he
    apply hmiss (a * c) (b * d)
    rw [mul_pow, mul_pow, ha, hb, hc, hd]
    exact he
  exact finish_bound _ _ _ n hn Fintype.card_pos hs (power_count (K := K) n hn0)
    (avoidance ht S (notMem_erase _ _) hm)

end A355920Incidence

theorem OMA.solution : OMA.R_oeis_a355920_R1.H2 := by
  intro n hn
  refine ⟨n ^ 4, ?_⟩
  intro p hp
  obtain ⟨⟨hprime, t, hmiss⟩, _⟩ := hp
  let : Fact p.Prime := ⟨hprime⟩
  simpa only [ZMod.card] using A355920Incidence.bound n hn t hmiss
