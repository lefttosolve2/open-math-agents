import Research.DecimalDigitCounts
import Research.PowerSuffixLaw

/-! Exact second moments and uniform concentration for the decimal fives in suffixes of powers of three. -/
namespace PowerSuffix
open Finset DecimalDigitCounts Filter
open scoped Topology

private theorem blocks (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (n*10), f x = ∑ q ∈ range n, ∑ b ∈ range 10, f (q*10+b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ (fun q => ∑ b ∈ range 10, f (q*10+b)), ih]

private theorem ten_digits (k : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ range (10^(k+1)), F (fives (k+1) x) =
      9 * (∑ x ∈ range (10^k), F (fives k x)) + ∑ x ∈ range (10^k), F (fives k x + 1) := by
  rw [pow_succ, blocks, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  calc
    _ = ∑ b ∈ range 10, F (fives k q + if b = 5 then 1 else 0) := by
      apply sum_congr rfl
      intro b hb
      have h := mem_range.mp hb
      simp [fives,Nat.add_comm (q*10) b,Nat.add_mul_div_right,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    _ = _ := by norm_num [sum_range_succ]; ring

/-- Unnormalized second moment for all k-digit strings, with an arbitrary shift. -/
theorem digit_second_moment (k : ℕ) (z : ℝ) :
    ∑ x ∈ range (10^k), (10*(fives k x : ℝ) - k + z)^2 = 10^k*(z^2 + 9*k) := by
  induction k generalizing z with
  | zero => simp [fives]
  | succ k ih =>
    have h := ten_digits k (fun i => (10*(i : ℝ) - (k+1 : ℕ) + z)^2)
    push_cast at h ⊢
    rw [h]
    have e (a : ℝ) : (10*a-(k+1)+z)^2 = (10*a-k+(z-1))^2 := by ring
    have f (a : ℝ) : (10*(a+1)-(k+1)+z)^2 = (10*a-k+(z+9))^2 := by ring
    simp_rw [f, e, ih]
    ring

private theorem uniform_sum (k start : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (width k), F (suffix k (start+i)) = 20*∑ x ∈ residues k, F x := by
  have per (b : ℕ) : ∑ i ∈ range (period k), F (suffix k (b+i)) = ∑ x ∈ residues k, F x := by
    rw [← translated_orbit k b, sum_image]
    intro i hi j hj h
    exact translate_inj (mem_range.mp hi) (mem_range.mp hj) h
  have blocks' (j : ℕ) : ∑ i ∈ range (period k*j), F (suffix k (start+i)) =
      j * ∑ x ∈ residues k, F x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      have h := per (start+period k*j)
      simp only [Nat.add_assoc] at h
      rw [h, Nat.cast_succ, add_mul, one_mul]
  have hw : width k = period k*20 := by unfold width period; ring
  simpa only [hw, Nat.cast_ofNat] using blocks' 20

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

private theorem ending_lt (u : ℕ) (hu : u ∈ endings) : u < 10000 := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hu
  exact Nat.mod_lt _ (by decide)

private theorem low_moments :
    endings.card = 500 ∧ (∑ u ∈ endings, fives 4 u) = 93 ∧
      (∑ u ∈ endings, (fives 4 u)^2) = 101 := by decide +kernel

attribute [local irreducible] endings residues

/-- The exact translated-block second moment, with room to shift the center. -/
theorem suffix_second_moment (k start : ℕ) (z : ℝ) :
    ∑ i ∈ range (10^(k+4)), (10*(fives (k+4) (3^(start+i)) : ℝ) - k + z)^2 =
      20 * 10^k * (500*z^2 + 1860*z + 10100 + 4500*k) := by
  have hw : width k = 10^(k+4) := by rw [width,pow_add]; ring
  have hs (i : ℕ) : fives (k+4) (suffix k (start+i)) = fives (k+4) (3^(start+i)) := by
    rw [suffix,hw,fives_mod]
  let F : ℕ → ℝ := fun x => (10*(fives (k+4) x : ℝ) - k + z)^2
  have h := uniform_sum k start F
  change (∑ i ∈ range (width k), (10*(fives (k+4) (suffix k (start+i)) : ℝ) - k + z)^2) = _ at h
  simp_rw [hs] at h
  rw [hw] at h
  rw [h, residues, sum_image, sum_product]
  · have inner (u : ℕ) (hu : u ∈ endings) : ∑ v ∈ range (10^k), F (u+10000*v) =
        10^k*((10*(fives 4 u : ℝ)+z)^2 + 9*k) := by
      have h' := digit_second_moment k (10*(fives 4 u : ℝ)+z)
      rw [← h']
      apply sum_congr rfl
      intro v _
      simp only [F, fives_code k u v (ending_lt u hu), Nat.cast_add]
      ring
    rw [sum_congr rfl inner]
    obtain ⟨hc,h1,h2⟩ := low_moments
    have s1 : (∑ u ∈ endings, (fives 4 u : ℝ)) = 93 := by exact_mod_cast h1
    have s2 : (∑ u ∈ endings, (fives 4 u : ℝ)^2) = 101 := by exact_mod_cast h2
    have expand (x : ℝ) : (10*x+z)^2 + 9*(k : ℝ) = 100*x^2 + (20*z)*x + (z^2+9*k) := by ring
    simp_rw [expand]
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hc, s1, s2]
    norm_num
    ring
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
    have ha := ending_lt a (mem_product.mp h₁).1
    have hc := ending_lt c (mem_product.mp h₂).1
    change a+10000*b = c+10000*d at he
    apply Prod.ext <;> dsimp at * <;> omega

end PowerSuffix
