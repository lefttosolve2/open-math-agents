import OMAStatements.S_mse_69325

/-!
# Proof of MSE 69325

Resolves the 25-golfer quintet scheduling problem:
1. Constructs a 6-day valid schedule on `Option (ZMod 5)` via parallel classes of lines in the
   affine plane `AG(2, 5)` (`y = b` and `x + m * y = b`).
2. Bounds the number of days by `6` by observing that fixing golfer `(0, 0)`, each day assigns
   `4` distinct fellow group members out of the `24` other golfers, forcing `4 * card D ≤ 24`.
-/

namespace OMA.S_mse_69325.Proof

private def g₀ : Option (ZMod 5) → Golfer → ZMod 5
  | none => fun p => p.2
  | some m => fun p => p.1 + m * p.2

private lemma g₀_valid : valid g₀ := by
  refine ⟨?_, ?_⟩
  · intro d b
    rcases d with _ | m
    · have hset : (Finset.univ.filter fun p : Golfer => g₀ none p = b) =
          (Finset.univ : Finset (ZMod 5)).image (fun x => (x, b)) := by
        ext ⟨x, y⟩
        simp [g₀, eq_comm]
      rw [hset, Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.mp h).1),
        Finset.card_univ, ZMod.card]
    · have hset : (Finset.univ.filter fun p : Golfer => g₀ (some m) p = b) =
          (Finset.univ : Finset (ZMod 5)).image (fun y => (b - m * y, y)) := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, g₀, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨y, (eq_sub_of_add_eq h).symm, rfl⟩
        · rintro ⟨y', hx, rfl⟩
          rw [← hx]
          ring
      rw [hset, Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.mp h).2),
        Finset.card_univ, ZMod.card]
  · intro d e hde p q hd he
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rcases d with _ | m₁ <;> rcases e with _ | m₂
    · exact absurd rfl hde
    · have h2 : p.2 = q.2 := hd
      have h1 : p.1 = q.1 := by
        have hsum : p.1 + m₂ * p.2 = q.1 + m₂ * q.2 := he
        rw [h2] at hsum
        exact add_right_cancel hsum
      exact Prod.ext h1 h2
    · have h2 : p.2 = q.2 := he
      have h1 : p.1 = q.1 := by
        have hsum : p.1 + m₁ * p.2 = q.1 + m₁ * q.2 := hd
        rw [h2] at hsum
        exact add_right_cancel hsum
      exact Prod.ext h1 h2
    · have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr (fun h => hde (congrArg some h))
      have hmul : (m₁ - m₂) * (p.2 - q.2) = 0 := by
        have hhd : p.1 + m₁ * p.2 = q.1 + m₁ * q.2 := hd
        have hhe : p.1 + m₂ * p.2 = q.1 + m₂ * q.2 := he
        linear_combination hhd - hhe
      have h2 : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm)
      have h1 : p.1 = q.1 := by
        have hhd : p.1 + m₁ * p.2 = q.1 + m₁ * q.2 := hd
        rw [h2] at hhd
        exact add_right_cancel hhd
      exact Prod.ext h1 h2

private lemma card_le_six {D : Type} [Fintype D] (g : D → Golfer → ZMod 5) (hg : valid g) :
    Fintype.card D ≤ 6 := by
  classical
  let p₀ : Golfer := (0, 0)
  let S : D → Finset Golfer := fun d => (Finset.univ.filter fun p => g d p = g d p₀).erase p₀
  have hS_card : ∀ d : D, (S d).card = 4 := by
    intro d
    have hp₀ : p₀ ∈ Finset.univ.filter (fun p => g d p = g d p₀) := by simp
    rw [Finset.card_erase_of_mem hp₀, hg.1 d (g d p₀)]
  have hS_disj : ∀ d ∈ (Finset.univ : Finset D), ∀ e ∈ (Finset.univ : Finset D),
      d ≠ e → Disjoint (S d) (S e) := by
    intro d _ e _ hde
    refine Finset.disjoint_left.mpr ?_
    intro q hqd hqe
    have hneq : q ≠ p₀ := (Finset.mem_erase.mp hqd).1
    have hgd : g d q = g d p₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hqd).2).2
    have hge : g e q = g e p₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hqe).2).2
    exact hneq (hg.2 d e hde q p₀ hgd hge)
  have hsub : (Finset.univ : Finset D).biUnion S ⊆ (Finset.univ : Finset Golfer).erase p₀ := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨d, _, hqd⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hqd).1, Finset.mem_univ q⟩
  have hsum : Fintype.card D * 4 = ((Finset.univ : Finset D).biUnion S).card := by
    rw [Finset.card_biUnion hS_disj]
    simp [hS_card]
  have htop : ((Finset.univ : Finset Golfer).erase p₀).card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_prod,
      ZMod.card]
  have hle := Finset.card_le_card hsub
  omega

end OMA.S_mse_69325.Proof

theorem OMA.solution : type_of% @OMA.S_mse_69325.main :=
  ⟨⟨OMA.S_mse_69325.Proof.g₀, OMA.S_mse_69325.Proof.g₀_valid⟩,
   fun g hg => OMA.S_mse_69325.Proof.card_le_six g hg⟩
