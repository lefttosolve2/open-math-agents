import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1
import Mathlib

open Erdos142 Finset

lemma attained (M : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧ (A : Set ℕ).IsAPOfLengthFree 3 ∧ A.card = r 3 M := by
  classical
  let B : Set ℕ := {n | ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧
    (A : Set ℕ).IsAPOfLengthFree 3 ∧ A.card = n}
  have hB : B = {Finset.card S | (S) (_ : S ⊆ Icc 1 M)
      (_ : (S : Set ℕ).IsAPOfLengthFree 3)} := by
    ext n
    simp only [B, Set.mem_setOf_eq]
    constructor
    · rintro ⟨A, hA, hfree, hcard⟩
      exact ⟨A, hA, hfree, hcard⟩
    · rintro ⟨A, hfree, hA, hcard⟩
      exact ⟨A, hfree, hA, hcard⟩
  have hne : B.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hap
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst ht0
    exact (Set.not_isAPOfLength_empty (by decide) hap).elim
  have hbdd : BddAbove B := by
    refine ⟨M, ?_⟩
    intro n hn
    rcases hn with ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Icc 1 M).card := card_mono hA
      _ = M := by rw [Nat.card_Icc]; omega
  have hrmem : r 3 M ∈ B := by
    rw [r, Set.IsAPOfLengthFree.maxCard, ← hB]
    exact Nat.sSup_mem hne hbdd
  rcases hrmem with ⟨A, hA, hfree, hcard⟩
  exact ⟨A, hA, hfree, hcard⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.H1 := by
  intro M
  obtain ⟨A, hA, hfree, hcard⟩ := attained M
  by_cases hM : M = 0
  ·     have hA0 : A = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      have := mem_Icc.mp (hA hx)
      omega
    have hr0 : r 3 0 = 0 := by simpa [hM, hA0] using hcard.symm
    simp [hM, hr0]
  · classical
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    let Bm := A.image (fun x => x + 2 * M)
    let T := A ∪ Bm
    have hdis : Disjoint A Bm := by
      rw [disjoint_left]
      intro x hx hxB
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hxB
      have hxle := (mem_Icc.mp (hA hx)).2
      have hyge := (mem_Icc.mp (hA hy)).1
      omega
    have hBcard : Bm.card = A.card :=
      card_image_of_injOn (fun _ _ _ _ h => Nat.add_right_cancel h)
    have hTcard : T.card = 2 * A.card := by
      rw [card_union_of_disjoint hdis, hBcard, two_mul]
    have hTsub : T ⊆ Icc 1 (3 * M) := by
      intro x hx
      rw [mem_union] at hx
      rcases hx with hx | hx
      · have hxm := mem_Icc.mp (hA hx)
        exact mem_Icc.mpr ⟨hxm.1, by omega⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have hym := mem_Icc.mp (hA hy)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hTfree : (T : Set ℕ).IsAPOfLengthFree 3 := by
      intro t ht hap
      obtain ⟨a, d, henc, heq⟩ := hap
      have hx : a ∈ t := by
        rw [heq]
        exact ⟨0, by decide, by simp⟩
      have hy : a + d ∈ t := by
        rw [heq]
        exact ⟨1, by decide, by simp⟩
      have hz : a + 2 * d ∈ t := by
        rw [heq]
        exact ⟨2, by decide, by simp [two_nsmul, Nat.mul_comm]⟩
      have hsplit : ∀ {w}, w ∈ t → w ∈ A ∨ w ∈ Bm := by
        intro w hw
        exact mem_union.mp (mem_coe.mp (ht hw))
      have hlow : ∀ {w}, w ∈ A → w ≤ M := fun w hw => (mem_Icc.mp (hA hw)).2
      have hhigh : ∀ {w}, w ∈ Bm → 2 * M + 1 ≤ w := by
        intro w hw
        obtain ⟨y, hyA, rfl⟩ := mem_image.mp hw
        have hy1 := (mem_Icc.mp (hA hyA)).1
        omega
      have hsum : 2 * (a + d) = a + (a + 2 * d) := by omega
      by_cases hxa : a ∈ A
      · by_cases hya : a + d ∈ A
        · by_cases hza : a + 2 * d ∈ A
          · have htA : t ⊆ (A : Set ℕ) := by
              intro w hw
              rw [heq] at hw
              obtain ⟨n, hn, rfl⟩ := hw
              have hn3 : n < 3 := by exact_mod_cast hn
              interval_cases n
              · simpa using hxa
              · simpa using hya
              · simpa [two_nsmul, Nat.mul_comm] using hza
            exact hfree t htA hap
          · have hzh : a + 2 * d ∈ Bm := (hsplit hz).resolve_left hza
            have hyl := hlow hya
            have hzh' := hhigh hzh
            omega
        · have hyh : a + d ∈ Bm := (hsplit hy).resolve_left hya
          have hylow := hlow hxa
          have hyhi := hhigh hyh
          omega
      · have hxhi := hhigh ((hsplit hx).resolve_left hxa)
        by_cases hya : a + d ∈ A
        · have := hlow hya
          omega
        · by_cases hza : a + 2 * d ∈ A
          · have := hlow hza
            omega
          · have hyh : a + d ∈ Bm := (hsplit hy).resolve_left hya
            have hzh : a + 2 * d ∈ Bm := (hsplit hz).resolve_left hza
            let u := (fun x : ℕ => x - 2 * M) '' t
            have huA : u ⊆ (A : Set ℕ) := by
              rintro _ ⟨w, hw, rfl⟩
              have hwB : w ∈ Bm := (hsplit hw).resolve_left (by
                intro hwA
                rw [heq] at hw
                obtain ⟨n, hn, rfl⟩ := hw
                have hn3 : n < 3 := by exact_mod_cast hn
                interval_cases n
                · exact hxa hwA
                · exact hya hwA
                · exact hza (by simpa [two_nsmul, Nat.mul_comm] using hwA))
              obtain ⟨y, hyA, rfl⟩ := mem_image.mp hwB
              simpa [Nat.add_sub_cancel] using hyA
            have huAP : u.IsAPOfLength 3 := by
              refine ⟨a - 2 * M, d, ?_, ?_⟩
              · rw [← henc]
                have hinj : Set.InjOn (fun x : ℕ => x - 2 * M) t := by
                  intro x hx' y hy' hxy
                  have hxM : 2 * M ≤ x := by
                    have hxB : x ∈ Bm := (hsplit hx').resolve_left (by
                      intro hxA
                      rw [heq] at hx'
                      obtain ⟨n, hn, rfl⟩ := hx'
                      have hn3 : n < 3 := by exact_mod_cast hn
                      interval_cases n
                      · exact hxa hxA
                      · exact hya hxA
                      · exact hza (by simpa [two_nsmul, Nat.mul_comm] using hxA))
                    exact le_trans (by omega) (hhigh hxB)
                  have hyM : 2 * M ≤ y := by
                    have hyB : y ∈ Bm := (hsplit hy').resolve_left (by
                      intro hyA
                      rw [heq] at hy'
                      obtain ⟨n, hn, rfl⟩ := hy'
                      have hn3 : n < 3 := by exact_mod_cast hn
                      interval_cases n
                      · exact hxa hyA
                      · exact hya hyA
                      · exact hza (by simpa [two_nsmul, Nat.mul_comm] using hyA))
                    exact le_trans (by omega) (hhigh hyB)
                  omega
                exact hinj.encard_image
              · rw [heq]
                ext w
                simp only [Set.mem_image, Set.mem_setOf_eq]
                constructor
                · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
                  refine ⟨n, hn, ?_⟩
                  have hxM : 2 * M ≤ a + n • d := by
                    have hxB : a + n • d ∈ Bm := (hsplit (by rw [heq]; exact ⟨n, hn, rfl⟩)).resolve_left (by
                      intro hxA
                      have hn3 : n < 3 := by exact_mod_cast hn
                      interval_cases n
                      · exact hxa (by simpa using hxA)
                      · exact hya (by simpa using hxA)
                      · exact hza (by simpa [two_nsmul, Nat.mul_comm] using hxA))
                    exact hhigh hxB
                  omega
                · rintro ⟨n, hn, rfl⟩
                  refine ⟨a + n • d, ⟨n, hn, rfl⟩, ?_⟩
                  have hxM : 2 * M ≤ a + n • d := by
                    have hxB : a + n • d ∈ Bm := (hsplit (by rw [heq]; exact ⟨n, hn, rfl⟩)).resolve_left (by
                      intro hxA
                      have hn3 : n < 3 := by exact_mod_cast hn
                      interval_cases n
                      · exact hxa (by simpa using hxA)
                      · exact hya (by simpa using hxA)
                      · exact hza (by simpa [two_nsmul, Nat.mul_comm] using hxA))
                    exact hhigh hxB
                  omega
            exact hfree u huA huAP
    have hle : T.card ≤ r 3 (3 * M) := by
      unfold r Set.IsAPOfLengthFree.maxCard
      apply le_csSup
      · refine ⟨3 * M, ?_⟩
        rintro n ⟨S, hS, _, rfl⟩
        calc
          S.card ≤ (Icc 1 (3 * M)).card := card_mono hS
          _ = 3 * M := by rw [Nat.card_Icc]; omega
      · exact ⟨T, hTsub, hTfree, rfl⟩
    rw [hTcard, hcard] at hle
    exact hle
