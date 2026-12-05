import OMAStatements.S_mo_369240

-- Problem: Ellenberg and Gijswijt's result on arithmetic progressions in subsets of $\mathbb{F}_q^n$ and a generalisation to sets of linear equations
-- Upstream: formal-conjectures statements/mo-369240.lean:0 (declaration OMA.S_mo_369240.main)
-- Credit: @MartinPietzka (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_369240

open OMA.S_mo_369240
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

open Finset

lemma avoids_iff_edges {F : Type} [Field F] [Fintype F] {n : ℕ} (T : Finset F)
    (S : Finset (Point F n)) : avoids T S ↔ ∀ e ∈ edges n T, ¬ e ⊆ S := by
  constructor
  · intro h e he hsub
    simp only [edges, mem_biUnion, mem_image, mem_univ, mem_erase, true_and, and_true,
      ne_eq] at he
    obtain ⟨t, ht, x, y, hyx, rfl⟩ := he
    exact h t ht x (hsub (by simp)) y (hsub (by simp)) (Ne.symm hyx) (hsub (by simp))
  · intro h t ht x hx y hy hxy hz
    refine h {x, y, third t x y} ?_ ?_
    · simp only [edges, mem_biUnion, mem_image, mem_univ, mem_erase, true_and, and_true,
        ne_eq]
      exact ⟨t, ht, x, y, Ne.symm hxy, rfl⟩
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption

lemma card_supersets {α : Type} [Fintype α] [DecidableEq α] (B : Finset α) (k : ℕ) :
    #(univ.filter (fun A : Finset α => B ⊆ A ∧ #A = k)) =
      if #B ≤ k then (Fintype.card α - #B).choose (k - #B) else 0 := by
  split_ifs with hB
  · rw [← card_compl B, ← card_powersetCard]
    refine card_bij' (fun A _ => A \ B) (fun C _ => C ∪ B) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      rw [mem_powersetCard]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [mem_sdiff] at ha
        rw [mem_compl]
        exact ha.2
      · rw [card_sdiff_of_subset hA.1, hA.2]
    · intro C hC
      rw [mem_powersetCard] at hC
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨subset_union_right, ?_⟩
      rw [card_union_of_disjoint (Disjoint.mono_left hC.1 disjoint_compl_left), hC.2]
      omega
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      exact sdiff_union_of_subset hA.1
    · intro C hC
      rw [mem_powersetCard] at hC
      rw [union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (Disjoint.mono_left hC.1 disjoint_compl_left)
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro A - ⟨hBA, hk⟩
    exact hB (hk ▸ card_le_card hBA)

lemma exactCount_eq {F : Type} [Field F] [Fintype F] (n k : ℕ) (T : Finset F) :
    exactCount n k T =
      (#(univ.filter (fun A : Finset (Point F n) => avoids T A ∧ #A = k)) : ℤ) := by
  have IE := inclusion_exclusion_sum_inf_compl (G := ℤ) (edges n T)
    (fun e => univ.filter (fun A : Finset (Point F n) => e ⊆ A))
    (fun A => if #A = k then 1 else 0)
  have hL : (edges n T).inf (fun e => (univ.filter (fun A : Finset (Point F n) => e ⊆ A))ᶜ)
      = univ.filter (fun A => avoids T A) := by
    ext A
    simp only [mem_inf, mem_compl, mem_filter, mem_univ, true_and, avoids_iff_edges]
  have hR : ∀ U ∈ (edges n T).powerset,
      (∑ A ∈ U.inf (fun e => univ.filter (fun A : Finset (Point F n) => e ⊆ A)),
        (if #A = k then (1 : ℤ) else 0)) =
      (if #(U.biUnion id) ≤ k then
        (((Fintype.card F ^ n - #(U.biUnion id)).choose (k - #(U.biUnion id)) : ℕ) : ℤ)
        else 0) := by
    intro U _
    have hset : U.inf (fun e => univ.filter (fun A : Finset (Point F n) => e ⊆ A))
        = univ.filter (fun A => U.biUnion id ⊆ A) := by
      ext A
      simp only [mem_inf, mem_filter, mem_univ, true_and, biUnion_subset, id]
    rw [hset, sum_boole, filter_filter, card_supersets]
    simp only [Fintype.card_fun, Fintype.card_fin]
    split_ifs <;> simp
  rw [hL, sum_boole, filter_filter] at IE
  rw [IE, exactCount]
  refine sum_congr rfl (fun U hU => ?_)
  rw [smul_eq_mul, hR U hU]

theorem part1 (F : Type) [Field F] [Fintype F] (n k : ℕ) (T : Finset F) :
    (∃ S : Finset (Point F n), S.card = k ∧ avoids T S) ↔ 0 < exactCount n k T := by
  rw [exactCount_eq, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, by simp [hS, hk]⟩
  · rintro ⟨S, hS⟩
    simp only [mem_filter, mem_univ, true_and] at hS
    exact ⟨S, hS.2, hS.1⟩

lemma ne_third_left {F : Type} [Field F] {n : ℕ} {t : F} (ht : t ≠ 0) {x y : Point F n}
    (hxy : x ≠ y) : x ≠ third t x y := by
  intro h
  apply hxy
  funext i
  have h1 := congrFun h i
  simp only [third] at h1
  have h2 : t * (y i - x i) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 ht
  · exact (sub_eq_zero.mp h3).symm

lemma ne_third_right {F : Type} [Field F] {n : ℕ} {t : F} (ht : t ≠ 1) {x y : Point F n}
    (hxy : x ≠ y) : y ≠ third t x y := by
  intro h
  apply hxy
  funext i
  have h1 := congrFun h i
  simp only [third] at h1
  have h2 : (1 - t) * (x i - y i) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm ht
  · exact sub_eq_zero.mp h3

theorem part2 (n : ℕ) (S : Finset (Point (ZMod 11) n)) :
    avoids ({3,4,5,7,8,9} : Finset (ZMod 11)) S ↔ avoids {3} S := by
  have h11 : (11 : ZMod 11) = 0 := by decide
  constructor
  · intro h t ht
    rw [mem_singleton] at ht
    exact h t (by rw [ht]; simp)
  · intro h t ht x hx y hy hxy hz
    have h3 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → third (3 : ZMod 11) a b ∉ S :=
      h 3 (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 x hx y hy hxy hz
    · refine h3 x hx _ hz (ne_third_left (t := (4 : ZMod 11)) (by decide) hxy) ?_
      have e : third (3 : ZMod 11) x (third 4 x y) = y := by
        funext i; simp only [third]; linear_combination (y i - x i) * h11
      rw [e]; exact hy
    · refine h3 _ hz x hx (ne_third_left (t := (5 : ZMod 11)) (by decide) hxy).symm ?_
      have e : third (3 : ZMod 11) (third 5 x y) x = y := by
        funext i; simp only [third]; linear_combination (x i - y i) * h11
      rw [e]; exact hy
    · refine h3 _ hz y hy (ne_third_right (t := (7 : ZMod 11)) (by decide) hxy).symm ?_
      have e : third (3 : ZMod 11) (third 7 x y) y = x := by
        funext i; simp only [third]; linear_combination (x i - y i) * h11
      rw [e]; exact hx
    · refine h3 y hy _ hz (ne_third_right (t := (8 : ZMod 11)) (by decide) hxy) ?_
      have e : third (3 : ZMod 11) y (third 8 x y) = x := by
        funext i; simp only [third]; linear_combination (2 * (y i - x i)) * h11
      rw [e]; exact hx
    · refine h3 y hy x hx (Ne.symm hxy) ?_
      have e : third (3 : ZMod 11) y x = third 9 x y := by
        funext i; simp only [third]; linear_combination (x i - y i) * h11
      rw [e]; exact hz

end

end OMA.P_mo_369240

theorem OMA.solution : type_of% @OMA.S_mo_369240.main :=
  ⟨fun F _ _ n k T _ _ => OMA.P_mo_369240.part1 F n k T, OMA.P_mo_369240.part2⟩
