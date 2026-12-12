import OMAReductions.R_oeis_a075082_R1

-- Credit: @para1lel
-- Remove the two largest factorials m!, k! and write Y for the remaining
-- product. A bound depending only on v₂(Y) removes the need to search over
-- multisets of factorials. Both tests concern ordinary consecutive products.
namespace OMA.R_oeis_a075082_R1_H2_R1

open OMA.S_oeis_a075082

/-- Gap two. For each n and k, the quotient y is uniquely determined. -/
def H1 : Prop := ∀ n k y : ℕ, 2 ≤ k → k + 2 ≤ n →
    n * (n - 1) = k.factorial * y →
    (∀ p : ℕ, p.Prime → p ∣ y → p ≤ k) →
    y ≤ 6 ^ (padicValNat 2 y) * (padicValNat 2 y).factorial → n = 9 ∨ n = 16

/-- Longer gaps. The scalar size test applies after removing k!, not before. -/
def H2 : Prop := ∀ n d k y : ℕ, 3 ≤ d → 2 ≤ k → k + d ≤ n →
    n.descFactorial d = k.factorial * y →
    (∀ p : ℕ, p.Prime → p ∣ y → p ≤ k) →
    y ≤ 6 ^ (padicValNat 2 y) * (padicValNat 2 y).factorial → n = 10

private lemma half_bound (m : ℕ) :
    (2*m+1).factorial ≤ 6^m * m.factorial * m.factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (2*m+3)*(2*m+2) ≤ 6*(m+1)*(m+1) := by nlinarith
    rw [show 2*m.succ+1 = (2*m+1+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ← mul_assoc]
    refine (Nat.mul_le_mul h ih).trans ?_
    rw [Nat.factorial_succ m, pow_succ]
    exact le_of_eq (by ring)

/-- An individual factorial has size at most 6^v v!, where v is its
2-adic valuation. Halving the argument lowers the valuation by exactly m. -/
lemma factorial_size (n : ℕ) :
    n.factorial ≤ 6 ^ (padicValNat 2 n.factorial) * (padicValNat 2 n.factorial).factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp
    let m := n / 2
    have hmn : m < n := Nat.div_lt_self (by omega) (by decide)
    let v := padicValNat 2 m.factorial
    have hv : padicValNat 2 n.factorial = v + m := by
      calc
        _ = padicValNat 2 (2*m + n%2).factorial := by rw [Nat.div_add_mod]
        _ = padicValNat 2 (2*m).factorial := padicValNat_factorial_mul_add m (Nat.mod_lt _ (by decide))
        _ = v + m := padicValNat_factorial_mul m
    rw [hv, pow_add]
    calc
      n.factorial ≤ (2*m+1).factorial := Nat.factorial_le (by unfold m; omega)
      _ ≤ 6^m * m.factorial * m.factorial := half_bound m
      _ ≤ 6^m * (6^v * v.factorial) * m.factorial := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ih m hmn))
      _ = 6^v * 6^m * (v.factorial * m.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add v m))

lemma product_size (s : Multiset ℕ) :
    let y := (s.map Nat.factorial).prod
    0 < y ∧ y ≤ 6 ^ (padicValNat 2 y) * (padicValNat 2 y).factorial := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    let y := (s.map Nat.factorial).prod
    refine ⟨Nat.mul_pos (Nat.factorial_pos _) ih.1, ?_⟩
    change a.factorial * y ≤ 6 ^ (padicValNat 2 (a.factorial * y)) *
      (padicValNat 2 (a.factorial * y)).factorial
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (show y ≠ 0 from ih.1.ne'), pow_add]
    refine (Nat.mul_le_mul (factorial_size a) ih.2).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

private lemma smooth {k : ℕ} (s : Multiset ℕ) (hk : ∀ i ∈ s, i ≤ k) :
    ∀ p : ℕ, p.Prime → p ∣ (s.map Nat.factorial).prod → p ≤ k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro p hp h
    exact (hp.not_dvd_one (by simpa using h)).elim
  | cons a s ih =>
    intro p hp h
    rw [Multiset.map_cons, Multiset.prod_cons, hp.dvd_mul] at h
    rcases h with h|h
    · exact (hp.dvd_factorial.mp h).trans (hk a (by simp))
    · exact ih (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) p hp h

private lemma take_max (s : Multiset ℕ) (hs : s ≠ 0) :
    ∃ m : ℕ, ∃ t : Multiset ℕ, s = m ::ₘ t ∧ ∀ j ∈ t, j ≤ m := by
  obtain ⟨m,hm,hmax⟩ := Multiset.exists_max_image id hs
  exact ⟨m,s.erase m,(Multiset.cons_erase hm).symm,fun j hj => hmax j (Multiset.mem_of_mem_erase hj)⟩

theorem main : H1 → H2 → OMA.R_oeis_a075082_R1.H2 := by
  rintro h1 h2 n hn _ h9 h10 ⟨s,hs,he⟩
  by_cases hs0 : s = 0
  · exact ⟨0,by simp,by
      simp [hs0] at he
      simp [show n = 1 by omega]⟩
  obtain ⟨m,t,rfl,hmax⟩ := take_max s hs0
  obtain ⟨hm,hmn⟩ := hs m (by simp)
  rw [Multiset.map_cons, Multiset.prod_cons] at he
  have ht (j : ℕ) (hj : j ∈ t) := (hs j (Multiset.mem_cons_of_mem hj)).1
  by_cases hgap : n = m + 1
  · refine ⟨t,ht,?_⟩
    rw [hgap, Nat.factorial_succ, mul_comm] at he
    exact hgap.trans (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) he)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at he
    exact (Nat.factorial_lt_of_lt (by omega) hmn).ne he.symm
  obtain ⟨k,r,rfl,hkr⟩ := take_max t ht0
  have hk := ht k (by simp)
  have hkm := hmax k (by simp)
  rw [Multiset.map_cons, Multiset.prod_cons] at he
  have hprod : n.descFactorial (n-m) = k.factorial * (r.map Nat.factorial).prod := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
    rw [show n - (n-m) = m by omega] at h
    exact h.trans he
  rcases (show n-m = 2 ∨ 3 ≤ n-m by omega) with h|h
  · rw [h, show n.descFactorial 2 = n * (n-1) by
      simp [Nat.descFactorial_succ, mul_comm]] at hprod
    have hn16 := (h1 n k _ hk (by omega) hprod (smooth r hkr) (product_size r).2).resolve_left h9
    subst n
    exact ⟨{2,2,2,2},by simp,by decide⟩
  · exact (h10 (h2 n (n-m) k _ h hk (by omega) hprod (smooth r hkr) (product_size r).2)).elim

end OMA.R_oeis_a075082_R1_H2_R1
