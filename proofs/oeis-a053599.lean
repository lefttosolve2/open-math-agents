import OMAStatements.S_oeis_a053599
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace OpenMath.A053599

open Finset OMA.S_oeis_a053599

private theorem b_count (N : ℕ) :
    b N = ∑ L ∈ Icc 2 N, ∑ m ∈ Ioo 0 L, 2 ^ (L - max m (L - m) - 1) := by
  classical
  have h := (card_nbij (s := (Icc 2 N).sigma fun L => (Ioo 0 L).sigma fun m =>
      (Ioo (max m (L - m)) L).powerset) (t := bset N)
      (fun ⟨L, m, U⟩ => insert m (insert L U)) ?_ ?_ ?_).symm
  · simpa [b, card_powerset, Nat.card_Ioo] using h
  · rintro ⟨L, m, U⟩ hz
    simp only [mem_coe, mem_sigma, mem_Icc, mem_Ioo, mem_powerset] at hz
    obtain ⟨⟨_, hLN⟩, ⟨hm0, hmL⟩, hU⟩ := hz
    have hb : ∀ x ∈ insert m (insert L U), m ≤ x ∧ x ≤ L ∧ (m ≠ x → L < m + x) := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hu
      · omega
      · omega
      · have := mem_Ioo.mp (hU hu); omega
    exact mem_filter.mpr ⟨mem_powerset.mpr fun x hx => mem_Icc.mpr (by have := hb x hx; omega),
      m, by simp, L, by simp, hmL, hb⟩
  · rintro ⟨L, m, U⟩ hz ⟨L', m', U'⟩ hz' he
    dsimp only at he
    simp only [mem_coe, mem_sigma, mem_Icc, mem_Ioo, mem_powerset] at hz hz'
    have hmem : ∀ {L m} {U : Finset ℕ}, m < L → U ⊆ Ioo (max m (L - m)) L →
        ∀ x ∈ insert m (insert L U), m ≤ x ∧ x ≤ L := by
      intro L m U hml hU x hx; simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hu
      · omega
      · omega
      · have := mem_Ioo.mp (hU hu); omega
    have h1 := hmem hz.2.1.2 hz.2.2 m' (by rw [he]; simp)
    have h2 := hmem hz'.2.1.2 hz'.2.2 m (by rw [← he]; simp)
    have h3 := hmem hz.2.1.2 hz.2.2 L' (by rw [he]; simp)
    have h4 := hmem hz'.2.1.2 hz'.2.2 L (by rw [← he]; simp)
    obtain rfl : m = m' := by omega
    obtain rfl : L = L' := by omega
    congr 1; congr 1; ext x
    have hx := fun (h : x ∈ U) => mem_Ioo.mp (hz.2.2 h)
    have hx' := fun (h : x ∈ U') => mem_Ioo.mp (hz'.2.2 h)
    have := Finset.ext_iff.mp he x
    simp only [mem_insert] at this; grind
  · intro S hs
    obtain ⟨hsub, m, hm, L, hL, hmL, hcond⟩ := mem_filter.mp hs
    have hsub := mem_powerset.mp hsub
    refine ⟨⟨L, m, (S.erase m).erase L⟩, ?_, ?_⟩
    · simp only [mem_coe, mem_sigma, mem_Icc, mem_Ioo, mem_powerset]
      have h1 := mem_Icc.mp (hsub hm); have h2 := mem_Icc.mp (hsub hL)
      refine ⟨⟨by omega, h2.2⟩, ⟨by omega, hmL⟩, fun x hx => mem_Ioo.mpr ?_⟩
      simp only [mem_erase] at hx
      have := hcond x hx.2.2; grind
    · ext x; simp only [mem_insert, mem_erase]; grind

private theorem a_count (N : ℕ) :
    a N = ∑ v ∈ Icc 1 N, ∑ u ∈ Icc 1 v, 2 ^ ((v - u) / 2) := by
  classical
  have h := (card_nbij (s := (Icc 1 N).sigma fun v => (Icc 1 v).sigma fun u =>
      (Ioc u ((u + v) / 2)).powerset) (t := aset N)
      (fun ⟨v, u, U⟩ => insert u (insert v (U ∪ U.image (u + v - ·)))) ?_ ?_ ?_).symm
  · rw [a, h, card_sigma]; refine sum_congr rfl fun v _ => ?_
    rw [card_sigma]; refine sum_congr rfl fun u _ => ?_
    rw [card_powerset, Nat.card_Ioc]; congr 1; omega
  · rintro ⟨v, u, U⟩ hz
    simp only [mem_coe, mem_sigma, mem_Icc, mem_powerset] at hz
    obtain ⟨⟨_, hvN⟩, ⟨hu1, huv⟩, hU⟩ := hz
    have hb : ∀ x ∈ insert u (insert v (U ∪ U.image (u + v - ·))),
        u ≤ x ∧ x ≤ v ∧ u + v - x ∈ insert u (insert v (U ∪ U.image (u + v - ·))) := by
      intro x hx; simp only [mem_insert, mem_union, mem_image] at hx ⊢
      rcases hx with rfl | rfl | hx | ⟨y, hy, rfl⟩
      · exact ⟨le_rfl, huv, Or.inr (Or.inl (by omega))⟩
      · exact ⟨huv, le_rfl, Or.inl (by omega)⟩
      · have := mem_Ioc.mp (hU hx); exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))⟩
      · have := mem_Ioc.mp (hU hy); exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl (by rwa [show u + v - (u + v - y) = y by omega])))⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr fun x hx => mem_Icc.mpr (by have := hb x hx; omega),
      u, by simp, v, by simp, hb⟩
  · rintro ⟨v, u, U⟩ hz ⟨v', u', U'⟩ hz' he
    dsimp only at he
    simp only [mem_coe, mem_sigma, mem_Icc, mem_powerset] at hz hz'
    have hmem : ∀ {v u} {U : Finset ℕ}, u ≤ v → U ⊆ Ioc u ((u + v) / 2) →
        ∀ x ∈ insert u (insert v (U ∪ U.image (u + v - ·))), u ≤ x ∧ x ≤ v := by
      intro v u U huv hU x hx; simp only [mem_insert, mem_union, mem_image] at hx
      rcases hx with rfl | rfl | h | ⟨y, hy, rfl⟩
      · omega
      · omega
      · have := mem_Ioc.mp (hU h); omega
      · have := mem_Ioc.mp (hU hy); omega
    have h1 := hmem hz.2.1.2 hz.2.2 u' (by rw [he]; simp)
    have h2 := hmem hz'.2.1.2 hz'.2.2 u (by rw [← he]; simp)
    have h3 := hmem hz.2.1.2 hz.2.2 v' (by rw [he]; simp)
    have h4 := hmem hz'.2.1.2 hz'.2.2 v (by rw [← he]; simp)
    obtain rfl : u = u' := by omega
    obtain rfl : v = v' := by omega
    congr 1; congr 1; ext x
    have hind : ∀ {A B : Finset ℕ}, A ⊆ Ioc u ((u + v) / 2) → B ⊆ Ioc u ((u + v) / 2) →
        (∀ z, z ∈ insert u (insert v (A ∪ A.image (u + v - ·))) ↔
              z ∈ insert u (insert v (B ∪ B.image (u + v - ·)))) →
        x ∈ A → x ∈ B := by
      intro A B hA hB hiff hx
      have hx' := mem_Ioc.mp (hA hx)
      have hB' := (hiff x).mp (by simp [hx])
      simp only [mem_insert, mem_union, mem_image] at hB'
      rcases hB' with rfl | rfl | h | ⟨y, hy, hxy⟩
      · omega
      · omega
      · exact h
      · have := mem_Ioc.mp (hB hy); rwa [show x = y by omega]
    exact ⟨hind hz.2.2 hz'.2.2 (Finset.ext_iff.mp he),
           hind hz'.2.2 hz.2.2 fun z => (Finset.ext_iff.mp he z).symm⟩
  · intro S hs
    obtain ⟨hsub, u, hu, v, hv, hcond⟩ := mem_filter.mp hs
    have hsub := mem_powerset.mp hsub
    refine ⟨⟨v, u, S.filter fun x => u < x ∧ x ≤ (u + v) / 2⟩, ?_, ?_⟩
    · simp only [mem_coe, mem_sigma, mem_Icc, mem_powerset]
      exact ⟨mem_Icc.mp (hsub hv), ⟨(mem_Icc.mp (hsub hu)).1, (hcond v hv).1⟩,
        fun x hx => mem_Ioc.mpr (mem_filter.mp hx).2⟩
    · ext x; simp only [mem_insert, mem_union, mem_image, mem_filter]
      constructor
      · rintro (rfl | rfl | ⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact hu
        · exact hv
        · exact hx
        · exact (hcond y hy).2.2
      · intro hx; obtain ⟨_, _, hm⟩ := hcond x hx
        by_cases h1 : x = u; · exact Or.inl h1
        by_cases h2 : x = v; · exact Or.inr (Or.inl h2)
        by_cases h3 : x ≤ (u + v) / 2
        · exact Or.inr (Or.inr (Or.inl ⟨hx, by omega, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u + v - x, ⟨hm, by omega, by omega⟩, by omega⟩))

theorem main : b 0 = 0 ∧ b 1 = 0 ∧ ∀ n : ℕ, b (n + 2) = a (n + 1) := by
  refine ⟨by rw [b_count]; norm_num, by rw [b_count]; norm_num, fun n => ?_⟩
  rw [b_count, a_count]
  refine sum_nbij' (· - 1) (· + 1) (fun L h => by simp only [mem_Icc] at h ⊢; omega)
    (fun v h => by simp only [mem_Icc] at h ⊢; omega) (fun L h => by simp only [mem_Icc] at h; omega)
    (fun v _ => by omega) fun L hL => ?_
  have hL := (mem_Icc.mp hL).1
  refine sum_nbij' (fun m => if 2 * m ≤ L then L + 1 - 2 * m else 2 * m - L)
    (fun u => if (L - 1 - u) % 2 = 0 then (L - 1 - u) / 2 + 1 else L - 1 - (L - 1 - u) / 2)
    (fun m hm => by simp only [mem_Ioo, mem_Icc] at hm ⊢; split_ifs <;> omega)
    (fun u hu => by simp only [mem_Ioo, mem_Icc] at hu ⊢; split_ifs <;> omega)
    (fun m hm => by simp only [mem_Ioo] at hm; split_ifs <;> omega)
    (fun u hu => by simp only [mem_Icc] at hu; split_ifs <;> omega)
    (fun m hm => by simp only [mem_Ioo] at hm; congr 1; split_ifs <;> omega)

end OpenMath.A053599

theorem OMA.solution : type_of% @OMA.S_oeis_a053599.main :=
  OpenMath.A053599.main
