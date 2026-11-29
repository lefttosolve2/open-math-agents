import FormalConjectures.ErdosProblems.«288»

-- Reduction Erdos288.erdos_288.variants.i2_card_eq_1.R2 of Erdős Problem 288 — i2 card eq 1
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2

/-- Bound the endpoints for which the cofactor of the forced product of primes can be small. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ,
    let S := (Finset.Icc 1 b).filter (fun p => Nat.Prime p ∧ 2 * b + 2 ≤ 3 * p)
    let P := ∏ p ∈ S, p
    let L := (Finset.Icc 1 b).lcm id
    let Q := L / P
    ∀ x : ℕ, x ∣ Q → x ^ 2 ≤ Q → (∀ p ∈ S, p ^ 2 ∣ P * x + p) → b ≤ B

/-- Bound the endpoints for which the complementary divisor of the least common multiple can be small. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ,
    let S := (Finset.Icc 1 b).filter (fun p => Nat.Prime p ∧ 2 * b + 2 ≤ 3 * p)
    let P := ∏ p ∈ S, p
    let L := (Finset.Icc 1 b).lcm id
    let Q := L / P
    ∀ x : ℕ, x ∣ Q → x ^ 2 ≤ Q → (∀ p ∈ S, p ^ 2 ∣ L + p * x) → b ≤ B

theorem endpoint_length (a b d n : ℕ+) (hab : a ≤ b)
    (h : (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) + (d⁻¹ : ℚ) = n) :
    (a : ℕ) ≤ 2 * ((b : ℕ) + 1 - (a : ℕ)) := by
  classical
  let S := ∑ i ∈ Finset.Icc a b, (i⁻¹ : ℚ)
  rw [Set.toFinset_Icc] at h
  change S + (d : ℚ)⁻¹ = (n : ℚ) at h
  have hSpos : 0 < S := by
    apply Finset.sum_pos
    · intro i hi
      positivity
    · exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hS : (1 : ℚ) / 2 ≤ S := by
    by_cases hd : (d : ℕ) = 1
    · have hdq : (d : ℚ) = 1 := by exact_mod_cast hd
      rw [hdq, inv_one] at h
      have hn : 1 < (n : ℚ) := by linarith
      have hn' : 1 < (n : ℕ) := by exact_mod_cast hn
      have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn'
      linarith
    · have hd2 : 2 ≤ (d : ℕ) := by have := d.pos; omega
      have hd2q : (2 : ℚ) ≤ d := by exact_mod_cast hd2
      have hdi : (d : ℚ)⁻¹ ≤ (1 : ℚ)/2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hd2q
      have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast n.pos
      linarith
  have hmajor : S ≤ (Finset.Icc a b).card * (a : ℚ)⁻¹ := by
    calc
      S ≤ ∑ i ∈ Finset.Icc a b, (a : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have hai := (Finset.mem_Icc.mp hi).1
        have haiq : (a : ℚ) ≤ (i : ℚ) := by exact_mod_cast hai
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) haiq
      _ = _ := by simp
  have hbound := hS.trans hmajor
  rw [PNat.card_Icc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hbound
  have ha : (a : ℚ) ≤ 2 * (((b : ℕ) + 1 - (a : ℕ) : ℕ) : ℚ) := by linarith
  exact_mod_cast ha



theorem finite_of_bounded_right (B : ℕ)
    (bound : ∀ a b d n : ℕ+, a ≤ b →
       (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) + (d⁻¹ : ℚ) = n → (b : ℕ) ≤ B) :
    Set.Finite { (I, d) : (ℕ+ × ℕ+) × ℕ+ |
      I.1 ≤ I.2 ∧ ∃ n : ℕ+, (∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)) + (d⁻¹ : ℚ) = n } := by
  classical
  let top : ℕ+ := ⟨B+1, by omega⟩
  let r (I : ℕ+ × ℕ+) : ℚ := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
  let recover (I : ℕ+ × ℕ+) : (ℕ+ × ℕ+) × ℕ+ := (I, ⟨(r I).den, (r I).den_pos⟩)
  have hfin := Set.finite_Icc (1 : ℕ+) top
  refine ((hfin.prod hfin).image recover).subset ?_
  rintro ⟨⟨a,b⟩,d⟩ ⟨hab, n, hn⟩
  have hb := bound a b d n hab hn
  have hbt : b ≤ top := by change (b : ℕ) ≤ B+1; omega
  refine ⟨(a,b), ⟨⟨by exact a.pos, hab.trans hbt⟩, ⟨by exact b.pos, hbt⟩⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change (r (a,b)).den = (d : ℕ)
  have hr : r (a,b) = ((n : ℕ) : ℚ) - (d : ℚ)⁻¹ := eq_sub_of_add_eq hn
  rw [hr, Rat.natCast_sub_den, Rat.inv_natCast_den_of_pos d.pos]

lemma harmonic_fraction {p : ℕ} (s : Finset ℕ+)
    (hc : ∀ x ∈ s, p.Coprime (x : ℕ)) :
    ∃ u v : ℕ, 0 < v ∧ p.Coprime v ∧
      (∑ x ∈ s, ((x : ℚ)⁻¹)) = (u : ℚ) / (v : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by decide, by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨u, v, hv, hcop, huv⟩ := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    refine ⟨v + u * x, v * x, Nat.mul_pos hv x.2,
      hcop.mul_right (hc x (Finset.mem_insert_self x s)), ?_⟩
    rw [Finset.sum_insert hx, huv]
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast x.ne_zero
    have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
    push_cast
    field_simp

lemma local_divisibility (p d n u v : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hv : 0 < v) (hcop : p.Coprime v)
    (he : (u : ℚ) / (v : ℚ) + (p : ℚ)⁻¹ + (d : ℚ)⁻¹ = n) :
    p ^ 2 ∣ d + p := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hnat : u * (p * d) + v * (d + p) = (n * v) * (p * d) := by
    field_simp at he
    exact_mod_cast (show (u : ℚ) * (p * d) + v * (d + p) = (n * v) * (p * d) by linarith only [he])
  have hpd : p * d ∣ v * (d + p) := (Nat.dvd_add_right (dvd_mul_left (p*d) u)).mp
    (hnat ▸ dvd_mul_left _ _)
  have hdp : p ∣ d + p := hcop.dvd_mul_left.mp ((dvd_mul_right p d).trans hpd)
  have hdvd : p ∣ d := (Nat.dvd_add_left (dvd_refl p)).mp hdp
  exact (hcop.pow_left 2).dvd_mul_left.mp ((show p ^ 2 ∣ p * d by simpa [pow_two] using Nat.mul_dvd_mul_left p hdvd).trans hpd)

lemma interval_prime_square (a b d n : ℕ+) (p : ℕ) (hp : p.Prime)
    (ha : (a : ℕ) ≤ p) (hb : p ≤ (b : ℕ)) (hlt : (b : ℕ) < 2 * p)
    (hs : (∑ x ∈ Set.Icc a b, ((x : ℚ)⁻¹)) + ((d : ℚ)⁻¹) = (n : ℚ)) :
    p ^ 2 ∣ (d : ℕ) + p := by
  classical
  let q : ℕ+ := ⟨p, hp.pos⟩
  let S : Finset ℕ+ := (Set.Icc a b).toFinset
  have hq : q ∈ S := by exact Set.mem_toFinset.mpr ⟨ha, hb⟩
  have hcop : ∀ x ∈ S.erase q, p.Coprime (x : ℕ) := by
    intro x hx
    apply hp.coprime_iff_not_dvd.mpr
    obtain ⟨hxq, hxS⟩ := Finset.mem_erase.mp hx
    have hxb : (x : ℕ) ≤ b := (Set.mem_toFinset.mp hxS).2
    rintro ⟨k, hk⟩
    have hklt : k < 2 := (Nat.mul_lt_mul_left hp.pos).mp (calc
      p * k = (x : ℕ) := hk.symm
      _ ≤ (b : ℕ) := hxb
      _ < p * 2 := by simpa [Nat.mul_comm] using hlt)
    have hkpos : k ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by simpa using hk)
    have hk1 : k = 1 := by omega
    apply hxq
    apply PNat.coe_injective
    change (x : ℕ) = p
    rw [hk, hk1, Nat.mul_one]
  obtain ⟨u, v, hv, hcv, he⟩ := harmonic_fraction (S.erase q) hcop
  apply local_divisibility p d n u v hp d.2 hv hcv
  rw [← he]
  calc
    (∑ x ∈ S.erase q, (x : ℚ)⁻¹) + (p : ℚ)⁻¹ + (d : ℚ)⁻¹ =
        (∑ x ∈ S, (x : ℚ)⁻¹) + (d : ℚ)⁻¹ := by rw [← Finset.sum_erase_add _ _ hq]; rfl
    _ = n := hs

theorem singleton_dvd_lcm (a b d n : ℕ+)
    (h : (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) + (d⁻¹ : ℚ) = n) :
    (d : ℕ) ∣ (Finset.Icc 1 (b : ℕ)).lcm id := by
  classical
  rw [Set.toFinset_Icc] at h
  let s := ∑ i ∈ Finset.Icc a b, (i⁻¹ : ℚ)
  have hr : s = ((n : ℕ) : ℚ) - (d : ℚ)⁻¹ := eq_sub_of_add_eq h
  have hd : s.den = (d : ℕ) := by
    rw [hr, Rat.natCast_sub_den, Rat.inv_natCast_den_of_pos d.pos]
  rw [← hd]
  refine (Finset.Rat.den_sum_dvd_lcm_den (Finset.Icc a b) (fun i : ℕ+ ↦ (i : ℚ)⁻¹)).trans ?_
  refine Finset.lcm_dvd fun i hi ↦ ?_
  change ((i : ℚ)⁻¹).den ∣ _
  rw [Rat.inv_natCast_den_of_pos i.pos]
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨i.pos, (Finset.mem_Icc.mp hi).2⟩)

lemma divisor_sieve (S : Finset ℕ) (d L : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hdL : d ∣ L) (hlocal : ∀ p ∈ S, p ^ 2 ∣ d + p) :
    let P := ∏ p ∈ S, p
    let Q := L / P
    (∃ x : ℕ, x ∣ Q ∧ x ^ 2 ≤ Q ∧ ∀ p ∈ S, p ^ 2 ∣ P * x + p) ∨
    (∃ x : ℕ, x ∣ Q ∧ x ^ 2 ≤ Q ∧ ∀ p ∈ S, p ^ 2 ∣ L + p * x) := by
  let P := ∏ p ∈ S, p
  have hP : 0 < P := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hPd : P ∣ d := Finset.prod_primes_dvd d (fun p hp => (hS p hp).prime) (fun p hp => by
    have hdiv : p ∣ p ^ 2 := by simpa [pow_two] using dvd_mul_right p p
    exact (Nat.dvd_add_left (dvd_refl p)).mp (hdiv.trans (hlocal p hp)))
  obtain ⟨c, hc⟩ := hPd
  obtain ⟨v, hv⟩ := hdL
  have hQ : L / P = c * v := by rw [hv, hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ hP]
  change (∃ x : ℕ, x ∣ L / P ∧ x ^ 2 ≤ L / P ∧ ∀ p ∈ S, p ^ 2 ∣ P * x + p) ∨ _
  by_cases hcv : c ≤ v
  · left
    refine ⟨c, hQ ▸ dvd_mul_right _ _, ?_, ?_⟩
    · rw [hQ, pow_two]
      exact Nat.mul_le_mul_left c hcv
    · intro p hp
      rw [← hc]
      exact hlocal p hp
  · right
    refine ⟨v, hQ ▸ dvd_mul_left _ _, ?_, ?_⟩
    · rw [hQ, pow_two]
      exact Nat.mul_le_mul_right v (le_of_not_ge hcv)
    · intro p hp
      rw [hv, ← add_mul]
      exact dvd_mul_of_dvd_left (hlocal p hp) v

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288.variants.i2_card_eq_1 := by
  intro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  apply finite_of_bounded_right (max B₁ B₂)
  intro a b d n hab h
  let S := (Finset.Icc 1 (b : ℕ)).filter (fun p => p.Prime ∧ 2 * (b : ℕ) + 2 ≤ 3 * p)
  have hlen := endpoint_length a b d n hab h
  have hab' : (a : ℕ) ≤ (b : ℕ) := hab
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hlocal : ∀ p ∈ S, p ^ 2 ∣ (d : ℕ) + p := by
    intro p hp
    obtain ⟨hI, hP, hlarge⟩ := Finset.mem_filter.mp hp
    have hpb := (Finset.mem_Icc.mp hI).2
    exact interval_prime_square a b d n p hP (by omega) hpb (by omega) h
  rcases divisor_sieve S _ _ hprime (singleton_dvd_lcm a b d n h) hlocal with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact (h₁ b x hx.1 hx.2.1 hx.2.2).trans (le_max_left _ _)
  · exact (h₂ b x hx.1 hx.2.1 hx.2.2).trans (le_max_right _ _)

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2
