import OMAStatements.S_mo_444566
import Mathlib

/-!
Parts 1 and 2: the moving lemma shows that `act α z` only depends on `r α`, and
`r (α * β) = act α (r β)`; hence `star x y := act α y` for any lift `α` of `x` is the unique
descended multiplication, and the torsion laws follow by expanding
`(a - η) ⋆ (b - η)`. Part 3: the ring `ℤ × ℤ` with `r = fst` and the group `ℤˣ`.
Part 4: the ring `ℤ × ZMod 3` with `r = id`, `deg = fst` and the group `ℤˣ`.
-/

open OMA.S_mo_444566 in
theorem OMA.solution : type_of% @OMA.S_mo_444566.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    have act0 : ∀ α, S.act α 0 = 0 := by
      intro α
      have h := S.act_add_right α 0 0
      rw [add_zero] at h
      have h2 : S.act α 0 + S.act α 0 = S.act α 0 + 0 := by
        rw [add_zero]
        exact h.symm
      exact add_left_cancel h2
    have r_sub : ∀ α β, S.r (α - β) = S.r α - S.r β := by
      intro α β
      have h := S.r_add (α - β) β
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have act_sub_left : ∀ α β z, S.act (α - β) z = S.act α z - S.act β z := by
      intro α β z
      have h := S.act_add_left (α - β) β z
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have hdep : ∀ α β z, S.r α = S.r β → S.act α z = S.act β z := by
      intro α β z h
      have h0 : S.r (α - β) = 0 := by rw [r_sub, h, sub_self]
      have h1 := S.moving_lemma (α - β) z h0
      rw [act_sub_left] at h1
      exact sub_eq_zero.mp h1
    have ract : ∀ α β, S.r (α * β) = S.act α (S.r β) := by
      intro α β
      rw [S.r_eq_act_eta (α * β), S.act_mul, ← S.r_eq_act_eta β]
    choose c hc using S.r_surj
    have hst : ∀ α y, S.act (c (S.r α)) y = S.act α y := fun α y => hdep _ _ y (hc _)
    refine ⟨?_, ?_, fun x y => S.act (c x) y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro α β h
      rw [ract]
      exact S.moving_lemma α _ h
    · intro α β h
      rw [ract, h, act0]
    · intro α β
      show S.act (c (S.r α)) (S.r β) = S.r (α * β)
      rw [hst, ract]
    · intro x y z
      show S.act (c (S.act (c x) y)) z = S.act (c x) (S.act (c y) z)
      have h1 : S.r (c (S.act (c x) y)) = S.r (c x * c y) := by rw [hc, ract, hc]
      rw [hdep _ _ z h1, S.act_mul]
    · intro x
      show S.act (c (S.r 1)) x = x
      rw [hst, S.act_one]
    · intro x
      show S.act (c x) (S.r 1) = x
      rw [← S.r_eq_act_eta, hc]
    · intro x y z
      show S.act (c (x + y)) z = S.act (c x) z + S.act (c y) z
      rw [← S.act_add_left]
      exact hdep _ _ z (by rw [hc, S.r_add, hc, hc])
    · intro x y z
      exact S.act_add_right _ _ _
    · intro x y
      show S.deg (S.act (c x) y) = S.deg x * S.deg y
      rw [S.deg_act, hc]
    · intro star' h' x y
      obtain ⟨h1, -⟩ := h'
      calc star' x y = star' (S.r (c x)) (S.r (c y)) := by rw [hc, hc]
        _ = S.r (c x * c y) := h1 _ _
        _ = S.act (c x) y := by rw [ract, hc]
  · intro S star hstar
    obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := hstar
    have ract : ∀ α β, S.r (α * β) = S.act α (S.r β) := by
      intro α β
      rw [S.r_eq_act_eta (α * β), S.act_mul, ← S.r_eq_act_eta β]
    have star0l : ∀ y, star 0 y = 0 := by
      intro y
      have h := h5 0 0 y
      rw [add_zero] at h
      have h2 : star 0 y + star 0 y = star 0 y + 0 := by
        rw [add_zero]
        exact h.symm
      exact add_left_cancel h2
    have star0r : ∀ x, star x 0 = 0 := by
      intro x
      have h := h6 x 0 0
      rw [add_zero] at h
      have h2 : star x 0 + star x 0 = star x 0 + 0 := by
        rw [add_zero]
        exact h.symm
      exact add_left_cancel h2
    have ssl : ∀ a b z, star (a - b) z = star a z - star b z := by
      intro a b z
      have h := h5 (a - b) b z
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have ssr : ∀ x a b, star x (a - b) = star x a - star x b := by
      intro x a b
      have h := h6 x (a - b) b
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have deg_sub : ∀ a b : S.CH0, S.deg (a - b) = S.deg a - S.deg b := by
      intro a b
      have h := S.deg_add (a - b) b
      rw [sub_add_cancel] at h
      omega
    have hnl : ∀ (m : Nat) (x y : S.CH0), natMul m (star x y) = star (natMul m x) y := by
      intro m x y
      induction m with
      | zero =>
        show (0 : S.CH0) = star 0 y
        exact (star0l y).symm
      | succ m ih =>
        show natMul m (star x y) + star x y = star (natMul m x + x) y
        rw [ih, h5]
    have hnr : ∀ (m : Nat) (x y : S.CH0), natMul m (star x y) = star x (natMul m y) := by
      intro m x y
      induction m with
      | zero =>
        show (0 : S.CH0) = star x 0
        exact (star0r x).symm
      | succ m ih =>
        show natMul m (star x y) + star x y = star x (natMul m y + y)
        rw [ih, h6]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h
      rw [h7, h, zero_mul]
    · intro x y h
      rw [h7, h, mul_zero]
    · intro m n x y hm hn
      exact ⟨by rw [hnl, hm, star0l], by rw [hnr, hn, star0r]⟩
    · intro G _ B
      have b1 : ∀ f g, S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g) := by
        intro f g
        rw [B.r_graph_mul, ract]
      have b2 : ∀ f g, star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g)) := by
        intro f g
        rw [h1, b1]
      have t1 : torsionClass S B 1 = 0 := by
        show S.r (B.graph 1) - S.r 1 = 0
        rw [B.graph_one, sub_self]
      have t2 : ∀ f, S.deg (torsionClass S B f) = 0 := by
        intro f
        have e1 := deg_sub (S.r (B.graph f)) (S.r 1)
        have e2 := B.deg_graph f
        have e3 := S.deg_eta
        show S.deg (S.r (B.graph f) - S.r 1) = 0
        omega
      have t3 : ∀ f g, torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g +
          star (torsionClass S B f) (torsionClass S B g) := by
        intro f g
        show S.r (B.graph (f * g)) - S.r 1 =
          (S.r (B.graph f) - S.r 1) + (S.r (B.graph g) - S.r 1) +
          star (S.r (B.graph f) - S.r 1) (S.r (B.graph g) - S.r 1)
        simp only [ssl, ssr, h3, h4, b2]
        abel
      refine ⟨b1, b2, t1, t2, t3, ?_, ?_, ?_⟩
      · intro f
        rw [← t3 f f⁻¹, mul_inv_cancel, t1]
      · intro f hf
        have h := t3 f f
        rw [hf, t1] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      · intro hz f g
        rw [t3, hz _ _ (t2 f) (t2 g), add_zero]
  · have e1 : (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) = (1, 2) :=
      if_neg (by decide +kernel)
    have e3 : (if (-1 : ℤˣ) * (-1) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) = (1, 1) :=
      if_pos (by decide +kernel)
    have hfst : ∀ u : ℤˣ, (if u = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)).1 = 1 := by
      intro u
      split <;> rfl
    have e2 : ((1, 2) : ℤ × ℤ) * (1, 2) = (1, 1) + ((0, 1) + (0, 1) + (0, 1)) := by
      decide +kernel
    have e4 : ((1, 2) : ℤ × ℤ) = (1, 1) + (0, 1) := by decide +kernel
    have e5 : (((1, 2) : ℤ × ℤ) * (1, 2)).1 = ((1, 1) : ℤ × ℤ).1 := by decide +kernel
    refine ⟨{ Corr := ℤ × ℤ
              CH0 := ℤ
              instRing := inferInstance
              instAddCommGroup := inferInstance
              r := fun α => α.1
              r_add := fun _ _ => rfl
              r_surj := fun z => ⟨(z, 0), rfl⟩
              act := fun α z => α.1 * z
              act_one := fun z => by
                show (1 : ℤ) * z = z
                ring
              act_mul := fun α β z => by
                show α.1 * β.1 * z = α.1 * (β.1 * z)
                ring
              act_add_left := fun α β z => by
                show (α.1 + β.1) * z = α.1 * z + β.1 * z
                ring
              act_add_right := fun α z₁ z₂ => by
                show α.1 * (z₁ + z₂) = α.1 * z₁ + α.1 * z₂
                ring
              r_eq_act_eta := fun α => by
                show α.1 = α.1 * 1
                ring
              moving_lemma := fun α z h => by
                have h' : α.1 = 0 := h
                show α.1 * z = 0
                rw [h', zero_mul]
              deg := fun z => z
              deg_add := fun _ _ => rfl
              deg_eta := rfl
              deg_act := fun _ _ => rfl },
            ((0, 1) : ℤ × ℤ), ℤˣ, inferInstance,
            { graph := fun u => if u = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)
              graph_one := if_pos rfl
              deg_graph := fun f => hfst f
              r_graph_mul := fun f g => by
                show (if f * g = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)).1 =
                  (if f = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)).1 *
                  (if g = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)).1
                rw [hfst, hfst, hfst, mul_one] },
            (-1 : ℤˣ), Int.units_mul_self _, ?_, ?_, ?_, rfl, ?_⟩
    · exact e1.trans e4
    · exact (show (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) *
          (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) = (1, 2) * (1, 2) from by
        rw [e1]).trans e2
    · intro h
      have h' : (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) *
          (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) =
          (if (-1 : ℤˣ) * (-1) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) := h
      rw [e1, e3] at h'
      exact absurd h' (by decide +kernel)
    · exact (show ((if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)) *
          (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2))).1 =
          (((1, 2) : ℤ × ℤ) * (1, 2)).1 from by rw [e1]).trans
        (e5.trans (show ((1, 1) : ℤ × ℤ).1 =
          (if (-1 : ℤˣ) * (-1) = 1 then ((1, 1) : ℤ × ℤ) else (1, 2)).1 from by rw [e3]))
  · have e1 : (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) = (1, 2) :=
      if_neg (by decide +kernel)
    have e3 : (if (-1 : ℤˣ) * (-1) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) = (1, 1) :=
      if_pos (by decide +kernel)
    have hfst : ∀ u : ℤˣ, (if u = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)).1 = 1 := by
      intro u
      split <;> rfl
    refine ⟨{ Corr := ℤ × ZMod 3
              CH0 := ℤ × ZMod 3
              instRing := inferInstance
              instAddCommGroup := inferInstance
              r := fun α => α
              r_add := fun _ _ => rfl
              r_surj := fun z => ⟨z, rfl⟩
              act := fun α z => α * z
              act_one := fun z => one_mul z
              act_mul := fun α β z => mul_assoc α β z
              act_add_left := fun α β z => add_mul α β z
              act_add_right := fun α z₁ z₂ => mul_add α z₁ z₂
              r_eq_act_eta := fun α => (mul_one α).symm
              moving_lemma := fun α z h => by
                have h' : α = 0 := h
                subst h'
                exact zero_mul z
              deg := fun z => z.1
              deg_add := fun _ _ => rfl
              deg_eta := rfl
              deg_act := fun _ _ => rfl },
            fun (x y : ℤ × ZMod 3) => x * y, ℤˣ, inferInstance,
            { graph := fun u => if u = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)
              graph_one := if_pos rfl
              deg_graph := fun f => hfst f
              r_graph_mul := fun f g => by
                show (if f * g = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) =
                  (if f = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) *
                  (if g = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2))
                rcases Int.units_eq_one_or f with rfl | rfl <;>
                  rcases Int.units_eq_one_or g with rfl | rfl <;> decide +kernel },
            (-1 : ℤˣ),
            ⟨fun _ _ => rfl, fun (x y z : ℤ × ZMod 3) => mul_assoc x y z,
              fun (x : ℤ × ZMod 3) => one_mul x, fun (x : ℤ × ZMod 3) => mul_one x,
              fun (x y z : ℤ × ZMod 3) => add_mul x y z,
              fun (x y z : ℤ × ZMod 3) => mul_add x y z, fun _ _ => rfl⟩,
            Int.units_mul_self _, ?_, ?_, ?_, ?_⟩
    · intro (x : ℤ × ZMod 3) hx
      have hx' : x.1 = 0 := hx
      refine Prod.ext ?_ ?_
      · show (0 + x.1 + x.1 + x.1 : ℤ) = 0
        omega
      · show (0 + x.2 + x.2 + x.2 : ZMod 3) = 0
        generalize x.2 = t
        revert t
        decide +kernel
    · intro h
      have h' : (if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
          ((1, 1) : ℤ × ZMod 3) = 0 := h
      rw [e1] at h'
      exact absurd h' (by decide +kernel)
    · intro h
      have h' : ((if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
          ((1, 1) : ℤ × ZMod 3)) *
          ((if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
          ((1, 1) : ℤ × ZMod 3)) = 0 := h
      rw [e1] at h'
      exact absurd h' (by decide +kernel)
    · intro h
      have h' : (if (-1 : ℤˣ) * (-1) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
          ((1, 1) : ℤ × ZMod 3) =
          ((if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
            ((1, 1) : ℤ × ZMod 3)) +
          ((if (-1 : ℤˣ) = 1 then ((1, 1) : ℤ × ZMod 3) else (1, 2)) -
            ((1, 1) : ℤ × ZMod 3)) := h
      rw [e3, e1] at h'
      exact absurd h' (by decide +kernel)
