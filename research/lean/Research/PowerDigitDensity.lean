import Research.PowerSuffixLaw
import Research.DecimalDigitCounts

/-! The distribution of the number of fives in suffixes of powers of three. -/
namespace PowerSuffix
open Finset DecimalDigitCounts

private theorem split_fives (k l x : ℕ) :
    fives (k+l) x = fives l x + fives k (x/10^l) := by
  induction l generalizing x with
  | zero => simp [fives]
  | succ l ih =>
    change fives (k+l) (x/10) + _ = (fives l (x/10) + _) + fives k (x / 10^(l+1))
    rw [ih, pow_succ', ← Nat.div_div_eq_div_mul]
    omega

private theorem fives_code (k u v : ℕ) (hu : u < 10000) :
    fives (k+4) (u+10000*v) = fives 4 u + fives k v := by
  rw [split_fives, ← fives_mod 4 (u+10000*v)]
  change fives 4 ((u+10000*v)%10000) + fives k ((u+10000*v)/10000) = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hu,zero_add]

private theorem low_histogram :
    (endings.filter (fun u => fives 4 u = 0)).card = 411 ∧
    (endings.filter (fun u => fives 4 u = 1)).card = 85 ∧
    (endings.filter (fun u => fives 4 u = 2)).card = 4 := by
  decide +kernel

private theorem low_max (u : ℕ) (hu : u ∈ endings) : fives 4 u ≤ 2 := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
  have check : ∀ n : Fin 500, fives 4 (3^n.val%10000) ≤ 2 := by decide +kernel
  exact check ⟨n,mem_range.mp hn⟩

attribute [local irreducible] endings residues

private theorem end_weight (F : ℕ → ℕ) :
    ∑ u ∈ endings, F (fives 4 u) = 411*F 0 + 85*F 1 + 4*F 2 := by
  obtain ⟨h0,h1,h2⟩ := low_histogram
  calc
    _ = ∑ u ∈ endings, ((if fives 4 u = 0 then F 0 else 0)
      + (if fives 4 u = 1 then F 1 else 0) + (if fives 4 u = 2 then F 2 else 0)) := by
        apply sum_congr rfl
        intro u hu
        have h := low_max u hu
        interval_cases h' : fives 4 u <;> simp
    _ = _ := by simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, h0,h1,h2, Nat.cast_id]

def fewWays (k m : ℕ) := ∑ i ∈ range m, k.choose i * 9^(k-i)

private theorem few_residues (k m : ℕ) :
    ((residues k).filter fun x => fives (k+4) x < m).card =
      411*fewWays k m + 85*fewWays k (m-1) + 4*fewWays k (m-2) := by
  rw [residues, filter_image, card_image_of_injOn]
  · rw [card_filter, sum_product]
    have inner (u : ℕ) (hu : u ∈ endings) :
        (∑ v ∈ range (10^k), if fives (k+4) (u+10000*v) < m then 1 else 0) =
        fewWays k (m-fives 4 u) := by
      have hu' : u < 10000 := by
        rw [endings] at hu
        obtain ⟨n,_,rfl⟩ := mem_image.mp hu
        exact Nat.mod_lt _ (by decide)
      simp only [fives_code k u _ hu']
      have equiv (v : ℕ) : (fives 4 u + fives k v < m) ↔ fives k v < m - fives 4 u := by omega
      simp_rw [equiv]
      rw [← card_filter, few_count]
      rfl
    calc
      _ = ∑ u ∈ endings, fewWays k (m-fives 4 u) := sum_congr rfl inner
      _ = _ := by simpa using end_weight (fun j => fewWays k (m-j))
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
    have lt (a : ℕ) (ha : a ∈ endings) : a < 10000 := by
      rw [endings] at ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact Nat.mod_lt _ (by decide)
    have ha := lt _ (mem_product.mp (mem_filter.mp h₁).1).1
    have hc := lt _ (mem_product.mp (mem_filter.mp h₂).1).1
    change a+10000*b = c+10000*d at he
    apply Prod.ext <;> dsimp at * <;> omega

/-- The complete five-count distribution in an arbitrary block of 10^(k+4) exponents. -/
theorem suffix_few_exact (k start m : ℕ) :
    ((range (10^(k+4))).filter fun i => fives (k+4) (3^(start+i)) < m).card =
      20 * (411*fewWays k m + 85*fewWays k (m-1) + 4*fewWays k (m-2)) := by
  have hw : width k = 10^(k+4) := by rw [width,pow_add]; ring
  have hr (i : ℕ) : fives (k+4) (suffix k (start+i)) = fives (k+4) (3^(start+i)) := by
    rw [suffix,hw,fives_mod]
  have h := uniform_count k start (fun x => fives (k+4) x < m)
  simp_rw [hr] at h
  rw [hw, few_residues] at h
  exact h

/-- Bound the number of exponents whose entire power omits five. -/
theorem missing_bound (k start : ℕ) :
    ((range (10^(k+4))).filter fun i => 5 ∉ Nat.digits 10 (3^(start+i))).card ≤ 8220*9^k := by
  calc
    _ ≤ ((range (10^(k+4))).filter fun i => fives (k+4) (3^(start+i)) < 1).card := by
      apply card_le_card
      intro i hi
      obtain ⟨h,hmiss⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h, by rw [fives_eq_zero_of_missing hmiss]; decide⟩
    _ = _ := by rw [suffix_few_exact]; simp [fewWays]; ring

/-- The elementary 20·9^k upper bound holds even for widths below four digits. -/
theorem missing_power_saving (k start : ℕ) :
    ((range (10^k)).filter fun i => 5 ∉ Nat.digits 10 (3^(start+i))).card ≤ 20*9^k := by
  by_cases hk : 4 ≤ k
  · obtain ⟨n,hn⟩ : ∃ n, k=n+4 := ⟨k-4,by omega⟩
    subst k
    apply (missing_bound n start).trans
    rw [pow_add, Nat.mul_comm (9^n) (9^4), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  · apply (card_filter_le _ _).trans
    rw [card_range]
    have hk' : k ≤ 3 := by omega
    interval_cases k <;> decide

theorem fives_le_digit_count (k x : ℕ) : fives k x ≤ (Nat.digits 10 x).count 5 := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz),List.count_cons,fives]
    by_cases he : x%10=5 <;> simp [he,ih]

/-- Exponents whose *entire* power has fewer than m fives obey the binomial bound. -/
theorem few_digits_bound (k start m : ℕ) :
    ((range (10^(k+4))).filter fun i => (Nat.digits 10 (3^(start+i))).count 5 < m).card ≤
    20 * (411*fewWays k m + 85*fewWays k (m-1) + 4*fewWays k (m-2)) := by
  rw [← suffix_few_exact k start m]
  apply card_le_card
  intro i hi
  obtain ⟨ht, hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ht,(fives_le_digit_count _ _).trans_lt hc⟩

private theorem fewWays_mono (k : ℕ) : Monotone (fewWays k) := by
  intro i j hij
  unfold fewWays
  rw [← few_count, ← few_count]
  apply card_le_card
  intro x hx
  obtain ⟨hr,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr,lt_of_lt_of_le h hij⟩

private theorem weighted_bound (k m : ℕ) :
    20 * (411*fewWays k m + 85*fewWays k (m-1) + 4*fewWays k (m-2)) ≤
      10000 * (∑ i ∈ range m, k.choose i * 9^(k-i)) := by
  change _ ≤ 10000 * fewWays k m
  linarith only [fewWays_mono k (Nat.sub_le m 1), fewWays_mono k (Nat.sub_le m 2)]

theorem suffix_few_bound (k start m : ℕ) :
    ((range (10^(k+4))).filter fun i => fives (k+4) (3^(start+i)) < m).card ≤
      10000 * (∑ i ∈ range m, k.choose i * 9^(k-i)) :=
  (suffix_few_exact k start m).le.trans (weighted_bound k m)

theorem few_digits_uniform_bound (k start m : ℕ) :
    ((range (10^(k+4))).filter fun i => (Nat.digits 10 (3^(start+i))).count 5 < m).card ≤
      10000 * (∑ i ∈ range m, k.choose i * 9^(k-i)) :=
  (few_digits_bound k start m).trans (weighted_bound k m)

#print axioms suffix_few_exact
#print axioms missing_bound
#print axioms missing_power_saving
#print axioms few_digits_bound
#print axioms few_digits_uniform_bound

end PowerSuffix
