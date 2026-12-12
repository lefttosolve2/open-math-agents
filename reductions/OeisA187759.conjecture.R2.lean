import FormalConjectures.OEIS.«187759»

/-!
# Four linear forms and a narrow divisor band
Credit: @Zihanbubu
The two estimates concern a small-factor sieve and a first moment,
respectively. Nine exceptions to the stronger moment bound are handled
by explicit prime quadruples below.
-/
namespace OMA.R_OeisA187759_conjecture_R2

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ∉ ({211,226,541,701} : Finset ℕ) →
    let V := fun x : ℕ => ({6*x-1,6*x+1,6*(n-x)-1,6*(n-x)+1} : Finset ℕ)
    let S := (Finset.Icc 1 ((n-1)/2)).filter fun x =>
      ∀ v ∈ V x, v ^ 12 < v.minFac ^ 25
    S.Nonempty

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n ∉ ({211,226,541,701} : Finset ℕ) →
    n ∉ ({236,256,298,536,1186,1516,2269,2636,4016} : Finset ℕ) →
    let V := fun x : ℕ => ({6*x-1,6*x+1,6*(n-x)-1,6*(n-x)+1} : Finset ℕ)
    let S := (Finset.Icc 1 ((n-1)/2)).filter fun x =>
      ∀ v ∈ V x, v ^ 12 < v.minFac ^ 25
    100 * (∑ x ∈ S, ∑ v ∈ V x, (v.primeFactors.filter fun p =>
      v ^ 12 < p ^ 25 ∧ p ^ 2 ≤ v).card) ≤ 99 * S.card

lemma witness (n x : ℕ) (hx : x ∈ Finset.Icc 1 ((n-1)/2))
    (h : (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)-1).Prime ∧ (6*(n-x)+1).Prime) :
    0 < OeisA187759.a n := by
  unfold OeisA187759.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x,hx,by simp [h]⟩

lemma band {v : ℕ} (hv : 2 ≤ v) (hs : v^12 < v.minFac^25)
    (hc : ¬ v.Prime) :
    1 ≤ (v.primeFactors.filter fun p => v^12 < p^25 ∧ p^2 ≤ v).card := by
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.minFac_dvd v
  have hb := Nat.minFac_le_div (by omega : 0 < v) hc
  rw [Nat.le_div_iff_mul_le hp.pos] at hb
  exact Finset.card_pos.mpr ⟨v.minFac, Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,hs,by rwa [pow_two]⟩⟩

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → type_of% @OeisA187759.conjecture := by
  intro sieve moment n hn hex
  by_cases h : n ∈ ({236,256,298,536,1186,1516,2269,2636,4016} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact witness 236 23 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 256 18 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 298 30 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 536 238 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 1186 283 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 1516 268 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 2269 242 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 2636 238 (by norm_num [Finset.mem_Icc]) (by norm_num)
    · exact witness 4016 1953 (by norm_num [Finset.mem_Icc]) (by norm_num)
  let V := fun x : ℕ => ({6*x-1,6*x+1,6*(n-x)-1,6*(n-x)+1} : Finset ℕ)
  let S := (Finset.Icc 1 ((n-1)/2)).filter fun x =>
    ∀ v ∈ V x, v ^ 12 < v.minFac ^ 25
  let cost := fun v : ℕ => (v.primeFactors.filter fun p =>
    v ^ 12 < p ^ 25 ∧ p ^ 2 ≤ v).card
  have hS : S.Nonempty := sieve n hn hex
  have hu : 100 * (∑ x ∈ S, ∑ v ∈ V x, cost v) ≤ 99 * S.card :=
    moment n hn hex h
  have hz : ∃ x ∈ S, (∑ v ∈ V x, cost v) = 0 := by
    by_contra! bad
    have low : (∑ _x ∈ S, 1 : ℕ) ≤ ∑ x ∈ S, ∑ v ∈ V x, cost v :=
      Finset.sum_le_sum (fun x hx => Nat.one_le_iff_ne_zero.mpr (bad x hx))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at low
    have := Finset.card_pos.mpr hS
    omega
  obtain ⟨x,hx,hz⟩ := hz
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hx
  have hh := Finset.mem_Icc.mp hi
  have prime (v : ℕ) (hv : v ∈ V x) (hl : 2 ≤ v) : v.Prime := by
    by_contra hc
    have hlo : 1 ≤ cost v := band hl (hs v hv) hc
    have hu' : cost v ≤ ∑ w ∈ V x, cost w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    omega
  apply witness n x hi
  exact ⟨prime _ (by simp [V]) (by omega), prime _ (by simp [V]) (by omega),
    prime _ (by simp [V]) (by omega), prime _ (by simp [V]) (by omega)⟩

end OMA.R_OeisA187759_conjecture_R2
