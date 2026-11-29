import OMAStatements.S_mo_263218
import Mathlib

-- Problem mo-263218: there is no perfect binary 2-error-correcting code of length 90.
-- Upstream: statements/mo-263218.lean (declaration OMA.S_mo_263218.main)
--
-- Proof (Golay's counting argument). Fix a codeword c0 and describe words by the set of
-- coordinates where they differ from c0. Nonzero codewords then have weight at least 5, so the
-- codeword covering the weight-3 word {0, 1, j} (2 ≤ j < 90) has weight exactly 5 and contains
-- {0, 1, j}. Each such codeword covers exactly three of these 88 words, so 3 would divide 88.

open Finset

namespace OMA.P_mo_263218

/-- The word that differs from `c0` exactly on `S`. -/
private abbrev flipW (c0 : Fin 90 → Bool) (S : Finset (Fin 90)) : Fin 90 → Bool :=
  fun i => xor (c0 i) (decide (i ∈ S))

private lemma flip_dist (c0 : Fin 90 → Bool) (S T : Finset (Fin 90)) :
    hammingDist (flipW c0 S) (flipW c0 T) = #{i | (i ∈ S) ≠ (i ∈ T)} := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  cases c0 i <;> by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

private lemma flip_inj (c0 : Fin 90 → Bool) {S T : Finset (Fin 90)}
    (h : flipW c0 S = flipW c0 T) : S = T := by
  ext i
  have := congrFun h i
  cases c0 i <;> by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

private lemma flip_surj (c0 w : Fin 90 → Bool) : flipW c0 {i | w i ≠ c0 i} = w := by
  funext i
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  cases hw : w i <;> cases hc : c0 i <;> simp [hw, hc]

private lemma sd_empty (S : Finset (Fin 90)) : #{i | (i ∈ S) ≠ (i ∈ (∅ : Finset (Fin 90)))} = #S := by
  congr 1
  ext i
  simp

private lemma sd_subset {U T : Finset (Fin 90)} (h : U ⊆ T) :
    #{i | (i ∈ U) ≠ (i ∈ T)} = #T - #U := by
  rw [← card_sdiff_of_subset h]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, ne_eq]
  constructor
  · intro hi
    by_cases hU : i ∈ U
    · exact absurd (propext ⟨fun _ => h hU, fun _ => hU⟩) hi
    · exact ⟨by by_contra hT; exact hi (propext ⟨fun h' => absurd h' hU, fun h' => absurd h' hT⟩), hU⟩
  · rintro ⟨hT, hU⟩ heq
    exact hU (heq ▸ hT)

private lemma sd_ge (S T : Finset (Fin 90)) :
    #(S \ T) + #(T \ S) ≤ #{i | (i ∈ S) ≠ (i ∈ T)} := by
  rw [← card_union_of_disjoint disjoint_sdiff_sdiff]
  apply card_le_card
  intro i hi
  simp only [mem_union, mem_sdiff] at hi
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro heq; exact h2 (heq ▸ h1)
  · intro heq; exact h2 (heq ▸ h1)

end OMA.P_mo_263218

open OMA.P_mo_263218 in
theorem OMA.solution : type_of% @OMA.S_mo_263218.main := by
  rintro ⟨C, hC⟩
  obtain ⟨c0, ⟨hc0, -⟩, -⟩ := hC (fun _ => false)
  -- set-level existence and uniqueness
  have hE : ∀ S : Finset (Fin 90), ∃ T : Finset (Fin 90),
      flipW c0 T ∈ C ∧ #{i | (i ∈ S) ≠ (i ∈ T)} ≤ 2 := by
    intro S
    obtain ⟨c, ⟨hcC, hcd⟩, -⟩ := hC (flipW c0 S)
    refine ⟨({i | c i ≠ c0 i} : Finset (Fin 90)), ?_, ?_⟩
    · rw [flip_surj]; exact hcC
    · rw [← flip_dist, flip_surj]; exact hcd
  have hU : ∀ S T₁ T₂ : Finset (Fin 90), flipW c0 T₁ ∈ C → #{i | (i ∈ S) ≠ (i ∈ T₁)} ≤ 2 →
      flipW c0 T₂ ∈ C → #{i | (i ∈ S) ≠ (i ∈ T₂)} ≤ 2 → T₁ = T₂ := by
    intro S T₁ T₂ h1 d1 h2 d2
    obtain ⟨c, -, hcu⟩ := hC (flipW c0 S)
    have e1 := hcu _ ⟨h1, by rw [flip_dist]; exact d1⟩
    have e2 := hcu _ ⟨h2, by rw [flip_dist]; exact d2⟩
    exact flip_inj c0 (e1.trans e2.symm)
  have h0 : flipW c0 ∅ ∈ C := by
    have : flipW c0 ∅ = c0 := by funext i; simp [flipW]
    rw [this]; exact hc0
  -- minimum weight
  have hmin : ∀ T : Finset (Fin 90), flipW c0 T ∈ C → T ≠ ∅ → 5 ≤ #T := by
    intro T hT hne
    by_contra hlt
    obtain ⟨U, hUT, hUc⟩ := exists_subset_card_eq (s := T) (n := #T / 2) (Nat.div_le_self _ _)
    have d1 : #{i | (i ∈ U) ≠ (i ∈ (∅ : Finset (Fin 90)))} ≤ 2 := by rw [sd_empty]; omega
    have d2 : #{i | (i ∈ U) ≠ (i ∈ T)} ≤ 2 := by rw [sd_subset hUT]; omega
    exact hne (hU U ∅ T h0 d1 hT d2).symm
  choose f hfC hfd using hE
  let S : Fin 90 → Finset (Fin 90) := fun j => {0, 1, j}
  let s : Finset (Fin 90) := {j | 2 ≤ j.val}
  have hS3 : ∀ j ∈ s, #(S j) = 3 := by
    intro j hj
    have hj2 : 2 ≤ j.val := by simpa [s] using hj
    refine card_eq_three.mpr ⟨0, 1, j, by decide, ?_, ?_, rfl⟩
    · intro h; rw [← h] at hj2; simp at hj2
    · intro h; rw [← h] at hj2; simp at hj2
  -- the covering codeword of {0,1,j} has weight 5 and contains {0,1,j}
  have hcov : ∀ j ∈ s, S j ⊆ f (S j) ∧ #(f (S j)) = 5 := by
    intro j hj
    have h3 := hS3 j hj
    have hne : f (S j) ≠ ∅ := by
      intro he
      have := hfd (S j)
      rw [he, sd_empty] at this
      omega
    have h5 := hmin _ (hfC _) hne
    have hsub : S j ⊆ f (S j) := by
      by_contra hns
      obtain ⟨x, hx⟩ := not_subset.mp hns
      have hx' : 1 ≤ #(S j \ f (S j)) := card_pos.mpr ⟨x, mem_sdiff.mpr hx⟩
      have hle := le_card_sdiff (S j) (f (S j))
      have := sd_ge (S j) (f (S j))
      have := hfd (S j)
      omega
    refine ⟨hsub, ?_⟩
    have := hfd (S j)
    rw [sd_subset hsub] at this
    omega
  -- fibres have size 3
  have hfib : ∀ j ∈ s, #({k ∈ s | f (S k) = f (S j)}) = 3 := by
    intro j hj
    obtain ⟨hsub, h5⟩ := hcov j hj
    have h01 : ({0, 1} : Finset (Fin 90)) ⊆ f (S j) := by
      intro x hx
      apply hsub
      simp only [S, mem_insert, mem_singleton] at hx ⊢
      tauto
    have : ({k ∈ s | f (S k) = f (S j)}) = f (S j) \ {0, 1} := by
      ext k
      simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hk, hfk⟩
        have hk2 : 2 ≤ k.val := by simpa [s] using hk
        refine ⟨?_, ?_⟩
        · rw [← hfk]; exact (hcov k hk).1 (by simp [S])
        · rintro (rfl | rfl) <;> simp at hk2
      · rintro ⟨hkT, hk01⟩
        have hk2 : 2 ≤ k.val := by
          by_contra hlt
          have : k = 0 ∨ k = 1 := by omega
          exact hk01 this
        have hks : k ∈ s := by simpa [s] using hk2
        refine ⟨hks, ?_⟩
        have hSk : S k ⊆ f (S j) := by
          intro x hx
          simp only [S, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h01 (by simp)
          · exact h01 (by simp)
          · exact hkT
        have dk : #{i | (i ∈ S k) ≠ (i ∈ f (S j))} ≤ 2 := by
          rw [sd_subset hSk, hS3 k hks, h5]
        exact hU (S k) _ _ (hfC _) (hfd _) (hfC _) dk
    rw [this, card_sdiff_of_subset h01, h5]
    rfl
  have hsum := card_eq_sum_card_fiberwise (f := fun k => f (S k)) (s := s) (t := s.image fun k => f (S k))
    (fun k hk => mem_image_of_mem _ hk)
  have hconst : ∀ b ∈ s.image (fun k => f (S k)), #({a ∈ s | f (S a) = b}) = 3 := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact hfib j hj
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul] at hsum
  have h88 : #s = 88 := by decide
  omega
