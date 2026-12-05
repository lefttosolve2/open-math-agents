import OMAStatements.S_mo_80285
import Mathlib

open Finset

namespace OMA.Aux80285

theorem cnt (L H m : ℕ) : ((Ioc L H).filter (fun x => m ∣ x)).card = H / m - L / m := by
  by_cases hLH : L ≤ H
  · have hu : (Ioc 0 H).filter (fun x => m ∣ x) =
        (Ioc 0 L).filter (fun x => m ∣ x) ∪ (Ioc L H).filter (fun x => m ∣ x) := by
      ext x
      simp only [mem_filter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hxL : x ≤ L
        · exact Or.inl ⟨⟨h1, hxL⟩, h3⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, by omega⟩, h3⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    have hd : Disjoint ((Ioc 0 L).filter (fun x => m ∣ x))
        ((Ioc L H).filter (fun x => m ∣ x)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_filter, mem_Ioc] at h1 h2
      omega
    have h := Finset.card_union_of_disjoint hd
    rw [← hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at h
    omega
  · have h1 : Ioc L H = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : H / m ≤ L / m := Nat.div_le_div_right (by omega)
    rw [h1, Finset.filter_empty, Finset.card_empty]
    omega

end OMA.Aux80285

open OMA.S_mo_80285 OMA.Aux80285 in
theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  classical
  intro p a hp
  intro L U E
  obtain ⟨S, hS⟩ : ∃ S : ℕ × ℕ → Finset ℕ,
      S = fun t => (Ioc L U).filter (fun x => t.1 ∣ x ∧ x ≤ t.2) := ⟨_, rfl⟩
  have hmemS : ∀ t x, x ∈ S t ↔ (L < x ∧ x ≤ U) ∧ t.1 ∣ x ∧ x ≤ t.2 := by
    intro t x
    rw [hS]
    simp only [mem_filter, mem_Ioc]
  have hsub : E.biUnion S ⊆ Ioc L U := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨t, _, hxt⟩ := hx
    rw [hmemS] at hxt
    exact mem_Ioc.mpr hxt.1
  have gen : ∀ F : Finset ℕ, (∀ x, x ∈ F ↔ (L < x ∧ x ≤ U) ∧ (x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d)) →
      F = Ioc L U \ E.biUnion S := by
    intro F hF
    ext x
    rw [hF, mem_sdiff, mem_Ioc]
    constructor
    · rintro ⟨hx, hcop, hall⟩
      refine ⟨hx, ?_⟩
      intro hxB
      rw [mem_biUnion] at hxB
      obtain ⟨t, ht, hxt⟩ := hxB
      rw [hmemS] at hxt
      obtain ⟨_, hdvd, hle⟩ := hxt
      have htE : t = (2, p ^ a - 1) ∨ t = (p, p ^ a - 1) ∨
          ∃ b, (1 < b ∧ b < a - 1) ∧ ∃ d, (0 < d ∧ d < p ^ b) ∧ (d, d * p ^ (a - b)) = t := by
        have ht' : t ∈ exclusions p a := ht
        unfold exclusions at ht'
        simpa only [mem_insert, mem_biUnion, mem_image, mem_Ioo] using ht'
      rcases htE with rfl | rfl | ⟨b, ⟨hb1, hb2⟩, d, ⟨hd0, hd1⟩, rfl⟩
      · have h2 : 2 ∣ Nat.gcd x (2 * p) := Nat.dvd_gcd hdvd (dvd_mul_right 2 p)
        rw [Nat.Coprime.gcd_eq_one hcop] at h2
        omega
      · have h2 : p ∣ Nat.gcd x (2 * p) := Nat.dvd_gcd hdvd (dvd_mul_left p 2)
        rw [Nat.Coprime.gcd_eq_one hcop] at h2
        exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
      · have h3 := hall b d hb1 hb2 hdvd hd1
        have hle' : x ≤ d * p ^ (a - b) := hle
        have h4 : x / d ≤ p ^ (a - b) := Nat.div_le_of_le_mul hle'
        omega
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, ?_, ?_⟩
      · have h2 : ¬ 2 ∣ x := by
          intro h
          apply hnot
          rw [mem_biUnion]
          refine ⟨(2, p ^ a - 1), ?_, ?_⟩
          · show (2, p ^ a - 1) ∈ exclusions p a
            unfold exclusions
            exact mem_insert_self _ _
          · rw [hmemS]
            exact ⟨hx, h, hx.2⟩
        have hpx : ¬ p ∣ x := by
          intro h
          apply hnot
          rw [mem_biUnion]
          refine ⟨(p, p ^ a - 1), ?_, ?_⟩
          · show (p, p ^ a - 1) ∈ exclusions p a
            unfold exclusions
            exact mem_insert_of_mem (mem_insert_self _ _)
          · rw [hmemS]
            exact ⟨hx, h, hx.2⟩
        apply Nat.Coprime.mul_right
        · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
        · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx)
      · intro b d hb1 hb2 hdvd hd1
        by_contra hlt
        rw [not_lt] at hlt
        have hd0 : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | h
          · rw [zero_dvd_iff] at hdvd
            omega
          · exact h
        have hxle : x ≤ d * p ^ (a - b) := by
          calc x = d * (x / d) := (Nat.mul_div_cancel' hdvd).symm
            _ ≤ d * p ^ (a - b) := Nat.mul_le_mul_left d hlt
        apply hnot
        rw [mem_biUnion]
        refine ⟨(d, d * p ^ (a - b)), ?_, ?_⟩
        · show (d, d * p ^ (a - b)) ∈ exclusions p a
          unfold exclusions
          apply mem_insert_of_mem
          apply mem_insert_of_mem
          rw [mem_biUnion]
          exact ⟨b, mem_Ioo.mpr ⟨hb1, hb2⟩, mem_image.mpr ⟨d, mem_Ioo.mpr ⟨hd0, hd1⟩, rfl⟩⟩
        · rw [hmemS]
          exact ⟨hx, hdvd, hxle⟩
  refine Eq.trans (congrArg (fun F : Finset ℕ => (F.card : ℤ))
    (gen _ (fun x => by rw [mem_filter, mem_Ioc]))) ?_
  show ((Ioc L U \ E.biUnion S).card : ℤ) = _
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Ioc]
  have hle : (E.biUnion S).card ≤ U - L := by
    have h := Finset.card_le_card hsub
    rwa [Nat.card_Ioc] at h
  rw [Nat.cast_sub hle, Finset.inclusion_exclusion_card_biUnion]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  have hD : (T.1.inf' (mem_filter.mp T.2).2 S).card =
      (T.1.inf' (mem_filter.mp T.2).2 (fun t => min U t.2)) / (T.1.lcm Prod.fst) -
        L / (T.1.lcm Prod.fst) := by
    rw [← cnt]
    congr 1
    ext x
    simp only [Finset.mem_inf', hmemS, mem_filter, mem_Ioc, Finset.le_inf'_iff,
      Finset.lcm_dvd_iff, le_min_iff]
    obtain ⟨t0, ht0⟩ := (mem_filter.mp T.2).2
    constructor
    · intro h
      exact ⟨⟨(h t0 ht0).1.1, fun t ht => ⟨(h t ht).1.2, (h t ht).2.2⟩⟩,
        fun t ht => (h t ht).2.1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ t ht
      exact ⟨⟨h1, (h2 t ht).1⟩, h3 t ht, (h2 t ht).2⟩
  rw [hD]
