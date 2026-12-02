import OMAStatements.S_mo_316434
import Mathlib

open Pointwise OMA.S_mo_316434

theorem OMA.mo316434_key {G : Type} [Group G] [DecidableEq G] :
    ∀ m : ℕ, ∀ a : G, Set.InjOn (fun k : ℕ => a ^ k) (Finset.range m : Set ℕ) → 1 ≤ m →
    ∃ L : List (Finset G),
      (∀ B ∈ L, IsCyclicSet B ∧ B.card.Prime ∧
        B ⊆ (Finset.range m).image (fun k => a ^ k)) ∧
      L.prod = (Finset.range m).image (fun k => a ^ k) ∧ m = (L.map Finset.card).prod := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a hinj hm
  have hcard : ((Finset.range m).image (fun k => a ^ k)).card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · have : m = 1 := by omega
    subst this
    refine ⟨[], by simp, ?_, by simp⟩
    simp only [List.prod_nil, Finset.range_one, Finset.image_singleton, pow_zero]
    exact Finset.singleton_one.symm
  · have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpd : m.minFac ∣ m := Nat.minFac_dvd m
    by_cases hpm : m.minFac = m
    · refine ⟨[(Finset.range m).image (fun k => a ^ k)], ?_, by simp, by simp [hcard]⟩
      intro B hB
      simp only [List.mem_singleton] at hB
      subst hB
      refine ⟨⟨a, ?_, by rw [hcard]⟩, by rw [hcard, ← hpm]; exact hpp, le_refl _⟩
      exact Finset.mem_image.mpr ⟨1, by simp; omega, pow_one a⟩
    · obtain ⟨q, hq⟩ := hpd
      have hp2 := hpp.two_le
      have hq2 : 2 ≤ q := by
        rcases Nat.lt_or_ge q 2 with h | h
        · interval_cases q
          · omega
          · exact absurd (by omega : m.minFac = m) hpm
        · exact h
      have hqm : q < m := by nlinarith
      have hinjb : Set.InjOn (fun k : ℕ => (a ^ m.minFac) ^ k) (Finset.range q : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        simp only [← pow_mul] at hij
        have hi' : m.minFac * i ∈ (Finset.range m : Set ℕ) := by
          simp only [Finset.coe_range, Set.mem_Iio]; nlinarith
        have hj' : m.minFac * j ∈ (Finset.range m : Set ℕ) := by
          simp only [Finset.coe_range, Set.mem_Iio]; nlinarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) (hinj hi' hj' hij)
      obtain ⟨L, hL1, hL2, hL3⟩ := ih q hqm (a ^ m.minFac) hinjb (by omega)
      have hinj1 : Set.InjOn (fun k : ℕ => a ^ k) (Finset.range m.minFac : Set ℕ) := by
        refine hinj.mono ?_
        simp only [Finset.coe_range]
        exact Set.Iio_subset_Iio (by nlinarith)
      have hc1 : ((Finset.range m.minFac).image (fun k => a ^ k)).card = m.minFac := by
        rw [Finset.card_image_of_injOn hinj1, Finset.card_range]
      have hsubB : (Finset.range q).image (fun k => (a ^ m.minFac) ^ k) ⊆
          (Finset.range m).image (fun k => a ^ k) := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
        obtain ⟨j, hj, rfl⟩ := hx
        exact ⟨m.minFac * j, by nlinarith, by rw [pow_mul]⟩
      refine ⟨(Finset.range m.minFac).image (fun k => a ^ k) :: L, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · refine ⟨⟨a, Finset.mem_image.mpr ⟨1, by simp; omega, pow_one a⟩, by rw [hc1]⟩,
            by rw [hc1]; exact hpp, ?_⟩
          intro x hx
          simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
          obtain ⟨k, hk, rfl⟩ := hx
          exact ⟨k, by nlinarith, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hL1 B hB
          exact ⟨h1, h2, h3.trans hsubB⟩
      · rw [List.prod_cons, hL2]
        ext x
        simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨y, ⟨i, hi, rfl⟩, z, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨i + m.minFac * j, by nlinarith, by rw [pow_add, pow_mul]⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨a ^ (k % m.minFac), ⟨k % m.minFac, Nat.mod_lt _ (by omega), rfl⟩,
            (a ^ m.minFac) ^ (k / m.minFac), ⟨k / m.minFac, ?_, rfl⟩, ?_⟩
          · rw [hq] at hk
            exact Nat.div_lt_of_lt_mul hk
          · rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      · rw [List.map_cons, List.prod_cons, hc1, ← hL3]
        exact hq

theorem OMA.solution : type_of% @OMA.S_mo_316434.main := by
  intro G _ _ A hA
  obtain ⟨a, ha, hAeq⟩ := hA
  have hinj : Set.InjOn (fun k : ℕ => a ^ k) (Finset.range A.card : Set ℕ) := by
    have h : ((Finset.range A.card).image (fun k => a ^ k)).card = (Finset.range A.card).card := by
      rw [← hAeq, Finset.card_range]
    exact Finset.card_image_iff.mp h
  have hm : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨L, h1, h2, h3⟩ := OMA.mo316434_key A.card a hinj hm
  rw [← hAeq] at h1 h2
  exact ⟨L, h1, h2, h3⟩
