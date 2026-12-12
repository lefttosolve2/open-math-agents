import OMAStatements.S_mo_160772
import Mathlib

/-!
`δ² = 0`: the double sum is indexed by pairs `(i, j)`, and the fixed-point-free involution
`(i, j) ↦ (i.succAbove j, j.predAbove i)` preserves the composite face map (simplicial
identity), so terms cancel in pairs mod 2. Pullback commutes with `δ` definitionally. The cone
formula: expanding `δ w (x₀, σ) = 0` along the first face gives `δ (h w) = w`. The extension
part uses associativity of the section to get the 2-cocycle identity of `w`, which makes the
bar cochain closed; twisting the section by `η` gives `ι (η g + η h + w g h) s (g h)`, so
it is multiplicative iff `δ η = w`. The rest is linearity of `δ` and of the pullback, and a
finite check on `ZMod 2`.
-/

open OMA.S_mo_160772 in
theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have dd : ∀ (X : Type) (k : ℕ) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (coboundary c) = 0 := by
    intro X k c
    funext σ
    show ∑ i : Fin (k + 3), ∑ j : Fin (k + 2), c ((σ ∘ i.succAbove) ∘ j.succAbove) = 0
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution (fun p => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
    · intro p
      have e : (σ ∘ (p.1.succAbove p.2).succAbove) ∘ (p.2.predAbove p.1).succAbove =
          (σ ∘ p.1.succAbove) ∘ p.2.succAbove := by
        funext m
        simp only [Function.comp_apply]
        rw [Fin.succAbove_succAbove_succAbove_predAbove]
      show c ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) +
        c ((σ ∘ (p.1.succAbove p.2).succAbove) ∘ (p.2.predAbove p.1).succAbove) = 0
      rw [e]
      exact two _
    · intro p _ h
      exact Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)
    · intro p
      exact Finset.mem_univ _
    · intro p
      exact Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
        (Fin.predAbove_predAbove_succAbove p.1 p.2)
  have P2 : ∀ (P X : Type) (k : ℕ) (π : P → X) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (pullback π c) = pullback π (coboundary c) := by
    intro P X k π c
    funext σ
    rfl
  have dsub : ∀ (Y : Type) (m : ℕ) (a b : (Fin (m + 1) → Y) → ZMod 2),
      coboundary (a - b) = coboundary a - coboundary b := by
    intro Y m a b
    funext σ
    show ∑ i : Fin (m + 2), (a - b) (σ ∘ i.succAbove) =
      ∑ i : Fin (m + 2), a (σ ∘ i.succAbove) - ∑ i : Fin (m + 2), b (σ ∘ i.succAbove)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  have dadd : ∀ (Y : Type) (m : ℕ) (a b : (Fin (m + 1) → Y) → ZMod 2),
      coboundary (a + b) = coboundary a + coboundary b := by
    intro Y m a b
    funext σ
    show ∑ i : Fin (m + 2), (a + b) (σ ∘ i.succAbove) =
      ∑ i : Fin (m + 2), a (σ ∘ i.succAbove) + ∑ i : Fin (m + 2), b (σ ∘ i.succAbove)
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  refine ⟨dd, P2, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩⟩
  · intro E n x₀ w hw
    funext σ
    have hc : ∀ i : Fin (n + 2), (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ i.succ.succAbove =
        Fin.cons x₀ (σ ∘ i.succAbove) := by
      intro i
      funext m
      refine Fin.cases ?_ (fun m' => ?_) m
      · simp
      · simp [Fin.succ_succAbove_succ]
    have h0 : (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ (0 : Fin (n + 3)).succAbove = σ := by
      funext m
      simp
    have h : ∑ i : Fin (n + 3), w ((Fin.cons x₀ σ : Fin (n + 3) → E) ∘ i.succAbove) = 0 :=
      congrFun hw _
    rw [Fin.sum_univ_succ, h0] at h
    simp only [hc] at h
    show ∑ i : Fin (n + 2), w (Fin.cons x₀ (σ ∘ i.succAbove)) = w σ
    have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact key _ _ h
  · intro G G' _ _ ι s w _ hadd hcen hinj hfac
    have coc : ∀ g h k : G, w g h + w (g * h) k = w h k + w g (h * k) := by
      intro g h k
      apply hinj
      have e1 : s g * s h * s k = ι (w g h + w (g * h) k) * s (g * h * k) := by
        rw [hfac g h, mul_assoc (ι (w g h)) (s (g * h)) (s k), hfac (g * h) k,
          ← mul_assoc (ι (w g h)) (ι (w (g * h) k)) (s (g * h * k)), ← hadd]
      have e2 : s g * s h * s k = ι (w h k + w g (h * k)) * s (g * h * k) := by
        rw [mul_assoc (s g) (s h) (s k), hfac h k, ← mul_assoc (s g) (ι (w h k)) (s (h * k)),
          ← hcen (w h k) (s g), mul_assoc (ι (w h k)) (s g) (s (h * k)), hfac g (h * k),
          ← mul_assoc (ι (w h k)) (ι (w g (h * k))) (s (g * (h * k))), ← hadd,
          ← mul_assoc g h k]
      exact mul_right_cancel (e1.symm.trans e2)
    constructor
    · funext σ
      rw [Pi.zero_apply]
      show ∑ i : Fin 4, barW2 w (σ ∘ i.succAbove) = 0
      rw [Fin.sum_univ_four]
      show w ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) + w ((σ 0)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) +
        w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 3) + w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) = 0
      have e1 : (σ 0)⁻¹ * σ 2 = ((σ 0)⁻¹ * σ 1) * ((σ 1)⁻¹ * σ 2) := by group
      have e2 : (σ 1)⁻¹ * σ 3 = ((σ 1)⁻¹ * σ 2) * ((σ 2)⁻¹ * σ 3) := by group
      rw [e1, e2]
      have key : ∀ a b c e : ZMod 2, e + b = a + c → a + b + c + e = 0 := by decide
      exact key _ _ _ _ (coc _ _ _)
    · intro η
      have expand : ∀ g h : G, (ι (η g) * s g) * (ι (η h) * s h) =
          ι (η g + η h + w g h) * s (g * h) := by
        intro g h
        rw [mul_assoc (ι (η g)) (s g) (ι (η h) * s h), ← mul_assoc (s g) (ι (η h)) (s h),
          ← hcen (η h) (s g), mul_assoc (ι (η h)) (s g) (s h), hfac g h,
          ← mul_assoc (ι (η h)) (ι (w g h)) (s (g * h)),
          ← mul_assoc (ι (η g)) (ι (η h) * ι (w g h)) (s (g * h)),
          ← mul_assoc (ι (η g)) (ι (η h)) (ι (w g h)), ← hadd, ← hadd]
      constructor
      · intro H g h
        have h1 := H g h
        rw [expand] at h1
        have h2 := hinj (mul_right_cancel h1)
        have key : ∀ x y z u : ZMod 2, z = x + y + u → x + y + z = u := by decide
        exact key _ _ _ _ h2
      · intro H g h
        rw [expand]
        have key : ∀ x y z u : ZMod 2, x + y + z = u → z = x + y + u := by decide
        rw [key _ _ _ _ (H g h)]
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [dsub, P2, hη, hF, sub_self]
    · intro hnorm σ hσ
      obtain ⟨x, hx⟩ := hσ
      have hp : π ∘ σ = fun _ => x := funext hx
      have e : (pullback π η - F) σ = F σ := by
        show η (π ∘ σ) - F σ = F σ
        rw [hp, hnorm x]
        exact (by decide : ∀ a : ZMod 2, 0 - a = a) _
      exact ⟨e, by rw [e]⟩
    · intro η₂ hη₂
      constructor
      · rw [dsub, hη, hη₂, sub_self]
      · funext σ
        show (η (π ∘ σ) - F σ) - (η₂ (π ∘ σ) - F σ) = η (π ∘ σ) - η₂ (π ∘ σ)
        ring
  · intro P X k π w F η β _ hη
    constructor
    · rw [dadd, dd, add_zero, hη]
    · rw [P2]
      funext σ
      show η (π ∘ σ) + coboundary β (π ∘ σ) - F σ =
        η (π ∘ σ) - F σ + coboundary β (π ∘ σ)
      ring
