import OMAStatements.S_mo_258722
import Mathlib

namespace OMA.Proof_mo_258722

open scoped BigOperators
open OMA.S_mo_258722

private lemma min_eq_sum_indicator {r a b : ℕ} (ha : a ≤ r) :
    min a b = ∑ i ∈ Finset.Icc 1 r, if i ≤ a ∧ i ≤ b then 1 else 0 := by
  have hfilt : (Finset.Icc 1 r).filter (fun i => i ≤ a ∧ i ≤ b) = Finset.Icc 1 (min a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

private lemma part_le_sum {r : ℕ} (l : Nat.Partition r) {a : ℕ} (ha : a ∈ l.parts) : a ≤ r := by
  have h := Multiset.le_sum_of_mem ha
  rwa [l.parts_sum] at h

private lemma sum_multiset_indicator (s : Multiset ℕ) (i : ℕ) :
    (s.map (fun a => if i ≤ a then (1 : ℕ) else 0)).sum = (s.filter (fun a => i ≤ a)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
    split_ifs <;> simp [Nat.add_comm]

lemma main_proof : ∀ (r s : ℕ) (l : Nat.Partition r) (m : Nat.Partition s),
    (l.parts.map (fun a => (m.parts.map (fun b => min a b)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 r, dual l i * dual m i := by
  intro r s l m
  have hl : (l.parts.map (fun a => (m.parts.map (fun b => min a b)).sum)).sum =
      (l.parts.map (fun a => ∑ i ∈ Finset.Icc 1 r,
        (m.parts.map (fun b => if i ≤ a ∧ i ≤ b then 1 else 0)).sum)).sum := by
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    have ha_le : a ≤ r := part_le_sum l ha
    have hm_eq : m.parts.map (fun b => min a b) =
        m.parts.map (fun b => ∑ i ∈ Finset.Icc 1 r, if i ≤ a ∧ i ≤ b then 1 else 0) :=
      Multiset.map_congr rfl fun b _ => min_eq_sum_indicator ha_le
    rw [hm_eq]
    clear hm_eq
    induction m.parts using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]
  rw [hl]
  have hswap : ∀ (u : Multiset ℕ),
      (u.map (fun a => ∑ i ∈ Finset.Icc 1 r,
        (m.parts.map (fun b => if i ≤ a ∧ i ≤ b then 1 else 0)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 r,
        (u.map (fun a => (m.parts.map (fun b => if i ≤ a ∧ i ≤ b then 1 else 0)).sum)).sum := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ a : ℕ,
      (m.parts.map (fun b => if i ≤ a ∧ i ≤ b then 1 else 0)).sum =
        (if i ≤ a then 1 else 0) * dual m i := by
    intro a
    by_cases hia : i ≤ a
    · simp only [hia, true_and, ↓reduceIte, one_mul]
      exact sum_multiset_indicator m.parts i
    · simp [hia]
  have hmap : l.parts.map (fun a => (m.parts.map (fun b => if i ≤ a ∧ i ≤ b then 1 else 0)).sum) =
      (l.parts.map (fun a => if i ≤ a then 1 else 0)).map (fun c => c * dual m i) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => hinner a
  rw [hmap, Multiset.sum_map_mul_right, Multiset.map_id', sum_multiset_indicator l.parts i]
  rfl

end OMA.Proof_mo_258722

theorem OMA.solution : type_of% @OMA.S_mo_258722.main :=
  OMA.Proof_mo_258722.main_proof
