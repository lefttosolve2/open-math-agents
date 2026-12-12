import FormalConjectures.OEIS.«308734»

/-!
# A first moment criterion for the odd squarefree kernels
Credit: @Zihanbubu

Strip square factors and a possible factor 2 before sieving. Count each
surviving kernel once, regardless of multiplicity. The small-prime sieve
and the upper bound for large prime incidences are separate obligations.
-/

namespace OMA.R_OeisA308734_conjecture_R2

/-- A nonempty sifted set. No two-square condition is imposed. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → ¬ 4 ∣ n →
    ∃ v : ℕ, v ≤ n ∧ Squarefree v ∧ v % 4 = 1 ∧
      (∀ q ∈ v.primeFactors, q % 4 = 3 → n < q ^ 6) ∧
      ∃ a b c d u e : ℕ, 0 < u ∧ (e = 1 ∨ e = 2) ∧
        n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + u ^ 2 * e * v

/-- Sum the number of kernels divisible by q over the large primes
q congruent to 3 mod 4. Vacuous on an empty sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ¬ 4 ∣ n → ∀ V : Finset ℕ,
    (∀ v : ℕ, v ∈ V ↔ v ≤ n ∧ Squarefree v ∧ v % 4 = 1 ∧
      (∀ q ∈ v.primeFactors, q % 4 = 3 → n < q ^ 6) ∧
      ∃ a b c d u e : ℕ, 0 < u ∧ (e = 1 ∨ e = 2) ∧
        n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + u ^ 2 * e * v) →
    4 * (∑ q ∈ Finset.range (n+1), (V.filter (fun v =>
      q ∈ v.primeFactors ∧ q % 4 = 3 ∧ n < q ^ 6)).card) ≤ 7 * V.card

lemma square_mod (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have : x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases x % 4 <;> decide

lemma two_obstructions {v : ℕ} (sf : Squarefree v) (hv : v % 4 = 1)
    (h : ¬ ∃ x y : ℕ, v = x ^ 2 + y ^ 2) :
    ∃ p q : ℕ, p ∈ v.primeFactors ∧ p % 4 = 3 ∧
      q ∈ v.primeFactors ∧ q % 4 = 3 ∧ p ≠ q := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,hp3,_⟩ := h
  obtain ⟨w, hw⟩ := Nat.dvd_of_mem_primeFactors hp
  have hw3 : w % 4 = 3 := by
    rw [hw, Nat.mul_mod, hp3] at hv
    omega
  have bad : ¬ ∃ x y : ℕ, w = x ^ 2 + y ^ 2 := by
    rintro ⟨x,y,hxy⟩
    rw [hxy,Nat.add_mod] at hw3
    have hx := square_mod x
    have hy := square_mod y
    omega
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨q,hq,hq3,_⟩ := bad
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdv : q ∣ v := hw.symm ▸ dvd_mul_of_dvd_right hd p
  refine ⟨p,q,hp,hp3,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq,hdv,sf.ne_zero⟩,hq3,?_⟩
  rintro rfl
  have hpp : p*p ∣ v := by rw [hw]; exact Nat.mul_dvd_mul_left p hd
  exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (sf p hpp)

lemma first_moment (n : ℕ) (V : Finset ℕ) (hne : V.Nonempty)
    (hs : ∀ v ∈ V, v ≤ n ∧ Squarefree v ∧ v % 4 = 1 ∧
      ∀ q ∈ v.primeFactors, q % 4 = 3 → n < q ^ 6)
    (h : 4 * (∑ q ∈ Finset.range (n+1), (V.filter (fun v =>
      q ∈ v.primeFactors ∧ q % 4 = 3 ∧ n < q ^ 6)).card) ≤ 7 * V.card) :
    ∃ v ∈ V, ∃ x y : ℕ, v = x ^ 2 + y ^ 2 := by
  classical
  let P := fun q v : ℕ => q ∈ v.primeFactors ∧ q % 4 = 3 ∧ n < q ^ 6
  have swap :
      (∑ q ∈ Finset.range (n+1), (V.filter (P q)).card) =
      ∑ v ∈ V, ((Finset.range (n+1)).filter (fun q => P q v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  change 4 * (∑ q ∈ Finset.range (n+1), (V.filter (P q)).card) ≤ 7 * V.card at h
  rw [swap] at h
  by_contra bad
  have lb : (∑ _v ∈ V, 2 : ℕ) ≤
      ∑ v ∈ V, ((Finset.range (n+1)).filter (fun q => P q v)).card := by
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨hle, sf, hm, rough⟩ := hs v hv
    obtain ⟨p,q,hp,hp3,hq,hq3,hpq⟩ := two_obstructions sf hm
      (fun hw => bad ⟨v,hv,hw⟩)
    have mem (r : ℕ) (hr : r ∈ v.primeFactors) (hr3 : r % 4 = 3) :
        r ∈ (Finset.range (n+1)).filter (fun q => P q v) := by
      have hrle := Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero)
        (Nat.dvd_of_mem_primeFactors hr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr,hr3,rough r hr hr3⟩
    have sub : ({p,q} : Finset ℕ) ⊆
        (Finset.range (n+1)).filter (fun q => P q v) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact mem _ hp hp3
      · exact mem _ hq hq3
    simpa [hpq] using Finset.card_le_card sub
  rw [Finset.sum_const, smul_eq_mul] at lb
  have := Finset.card_pos.mpr hne
  omega

theorem main : H1 → H2 → type_of% @OeisA308734.conjecture := by
  classical
  intro seed bound n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 5
    · interval_cases n
      · exact OeisA308734.a_2
      · exact OeisA308734.a_3
      · exact OeisA308734.a_4
      · exact OeisA308734.a_5
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      obtain ⟨a,b,c,d,x,y,h⟩ := ih m (by omega) (by omega)
      refine ⟨a+1,b,c+1,d,2*x,2*y,?_⟩
      rw [h]; ring
    let Q := fun v : ℕ => v ≤ n ∧ Squarefree v ∧ v % 4 = 1 ∧
      (∀ q ∈ v.primeFactors, q % 4 = 3 → n < q ^ 6) ∧
      ∃ a b c d u e : ℕ, 0 < u ∧ (e = 1 ∨ e = 2) ∧
        n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + u ^ 2 * e * v
    let V := (Finset.range (n+1)).filter Q
    have spec : ∀ v : ℕ, v ∈ V ↔ Q v := by
      intro v
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hv => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1),hv⟩⟩
    obtain ⟨w, hw⟩ := seed n (by omega) h4
    obtain ⟨v,hv,x,y,he⟩ := first_moment n V ⟨w,(spec w).mpr hw⟩
      (fun v h => by
        obtain ⟨hl,hs,hm,hr,_⟩ := (spec v).mp h
        exact ⟨hl,hs,hm,hr⟩)
      (bound n (by omega) h4 V spec)
    obtain ⟨_,_,_,_,a,b,c,d,u,e,_,he12,eq⟩ := (spec v).mp hv
    have hu : ∃ r s : ℕ, u ^ 2 * e = r ^ 2 + s ^ 2 := by
      rcases he12 with rfl | rfl
      · exact ⟨u,0,by ring⟩
      · exact ⟨u,u,by ring⟩
    obtain ⟨r,s,hrs⟩ := hu
    obtain ⟨i,j,hij⟩ := Nat.sq_add_sq_mul hrs he
    exact ⟨a,b,c,d,i,j,by rw [eq,hij]; ring⟩

end OMA.R_OeisA308734_conjecture_R2
