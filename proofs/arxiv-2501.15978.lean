import OMAStatements.S_arxiv_2501_15978

namespace OMA.X_arxiv_2501_15978
open Equiv Equiv.Perm OMA.S_arxiv_2501_15978

theorem count_even (n : ℕ) : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) →
    ∑ i ∈ Finset.Icc 1 n, s.count (2 * i) = Multiset.card (s.filter Even) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.filter_cons]
    simp only [Multiset.count_cons, Finset.sum_add_distrib]
    rw [ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]
    by_cases he : Even a
    · have h2 : ∀ i, (2 * i = a) ↔ (a / 2 = i) := fun i => by obtain ⟨j, hj⟩ := he; omega
      simp_rw [h2, Finset.sum_ite_eq]
      have hm : a / 2 ∈ Finset.Icc 1 n := by
        obtain ⟨j, hj⟩ := he; simp only [Finset.mem_Icc]; omega
      rw [if_pos hm, if_pos he, Multiset.card_add, Multiset.card_singleton, add_comm]
    · have h0 : ∑ i ∈ Finset.Icc 1 n, (if 2 * i = a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [if_neg]; intro hi; exact he ⟨i, by omega⟩
      rw [h0, if_neg he, zero_add, add_zero]

theorem sign_parity (s : Multiset ℕ) :
    (-1 : ℤˣ) ^ (s.sum + Multiset.card s) = (-1) ^ (Multiset.card (s.filter Even)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons]
    have e : a + s.sum + (Multiset.card s + 1) = (a + 1) + (s.sum + Multiset.card s) := by ring
    rw [e, pow_add, ih]
    by_cases he : Even a
    · rw [if_pos he, Multiset.card_add, Multiset.card_singleton, (he.add_one).neg_one_pow,
        pow_add, pow_one]
    · rw [if_neg he, zero_add, (Nat.not_even_iff_odd.mp he).add_one.neg_one_pow, one_mul]

theorem invol {n : ℕ} (τ : Perm (Fin n)) (h : τ * τ = 1) :
    ∃ c, n = numFixed τ + 2 * c ∧ sign τ = (-1) ^ c := by
  have hall : ∀ m ∈ τ.cycleType, m = 2 := fun m hm => by
    have h1 := two_le_of_mem_cycleType hm
    have h2 := dvd_of_mem_cycleType hm
    have h3 : orderOf τ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    have := Nat.le_of_dvd (by norm_num) (h2.trans h3)
    omega
  have hrep : τ.cycleType = Multiset.replicate (Multiset.card τ.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  refine ⟨Multiset.card τ.cycleType, ?_, ?_⟩
  · have hs := sum_cycleType τ
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin n => τ j = j)
    have hsupp : τ.support = Finset.univ.filter fun j => ¬ τ j = j := by
      ext x; simp
    unfold numFixed
    rw [Finset.card_univ, Fintype.card_fin, ← hsupp] at hc
    omega
  · rw [sign_of_cycleType, hrep, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul,
      pow_add, pow_mul]
    simp

theorem par (x y : ℕ) (h : (-1 : ℤˣ) ^ x = (-1) ^ y) : x % 2 = y % 2 := by
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
  · rw [Nat.even_iff.mp hx, Nat.even_iff.mp hy]
  · rw [hx.neg_one_pow, hy.neg_one_pow] at h; exact absurd h (by decide)
  · rw [hx.neg_one_pow, hy.neg_one_pow] at h; exact absurd h (by decide)
  · rw [Nat.odd_iff.mp hx, Nat.odd_iff.mp hy]

end OMA.X_arxiv_2501_15978

open Equiv Equiv.Perm OMA.S_arxiv_2501_15978 OMA.X_arxiv_2501_15978 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978.main := by
  intro n τR τG τB hR hG hB _
  obtain ⟨a, ha, hsa⟩ := invol τR hR
  obtain ⟨b, hb, hsb⟩ := invol τG hG
  obtain ⟨c, hc, hsc⟩ := invol τB hB
  set σ := τR * τG * τB with hσdef
  have hE := count_even n σ.partition.parts (fun x hx => ⟨σ.partition.parts_pos hx, by
    have h1 := Multiset.le_sum_of_mem hx
    rw [σ.partition.parts_sum, Fintype.card_fin] at h1
    exact h1⟩)
  have hfe : σ.partition.parts.filter Even = σ.cycleType.filter Even := by
    have h0 : Multiset.filter Even
        (Multiset.replicate (Fintype.card (Fin n) - σ.support.card) 1) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    rw [parts_partition, Multiset.filter_add, h0, add_zero]
  have hσ := sign_of_cycleType σ
  have hs3 : sign σ = (-1) ^ (a + b + c) := by
    rw [hσdef, map_mul, map_mul, hsa, hsb, hsc, ← pow_add, ← pow_add]
  rw [sign_parity, ← hfe, hs3] at hσ
  have hp := par _ _ hσ
  unfold mu k
  rw [← hσdef, show (∑ i ∈ Finset.Icc 1 n, (σ.partition.parts.count (2 * i) : ℤ)) =
    ((∑ i ∈ Finset.Icc 1 n, σ.partition.parts.count (2 * i) : ℕ) : ℤ) by push_cast; rfl, hE]
  unfold Int.ModEq
  omega
