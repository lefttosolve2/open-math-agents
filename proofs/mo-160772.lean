import OMAStatements.S_mo_160772

open OMA.S_mo_160772


private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨n, hn⟩
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr rfl
    | succ k => exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma zmod2_neg (a : ZMod 2) : -a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  have h1 : a + b = a + a := h.trans (zmod2_add_self a).symm
  exact add_left_cancel h1

private lemma zmod2_add_eq_iff (a b c : ZMod 2) : c = a + b ↔ a + c = b := by
  constructor
  · intro h
    rw [h, ← add_assoc, zmod2_add_self, zero_add]
  · intro h
    rw [← h, ← add_assoc, zmod2_add_self, zero_add]

private lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < p
  · have hlt : x.val < p.val := h
    rw [Fin.succAbove_of_castSucc_lt p x h, if_pos hlt]
    rfl
  · have hle : p ≤ x.castSucc := le_of_not_gt h
    have hnot : ¬ x.val < p.val := not_lt.mpr hle
    rw [Fin.succAbove_of_le_castSucc p x hle, if_neg hnot]
    rfl

private lemma simplicial_face_id {k : ℕ} (i j : Fin (k + 2)) (hij : i.val ≤ j.val)
    (m : Fin (k + 1)) :
    i.castSucc.succAbove (j.succAbove m) = j.succ.succAbove (i.succAbove m) := by
  apply Fin.ext
  rw [succAbove_val, succAbove_val, succAbove_val, succAbove_val]
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma coboundary_comp_coboundary {X : Type} {k : ℕ}
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (coboundary c) = 0 := by
  funext σ
  change ∑ i : Fin (k + 3), ∑ j : Fin (k + 2), c ((σ ∘ i.succAbove) ∘ j.succAbove) = 0
  let f : Fin (k + 3) → Fin (k + 2) → ZMod 2 :=
    fun i j => c (σ ∘ i.succAbove ∘ j.succAbove)
  have hsplit : ∀ i : Fin (k + 3), ∀ j : Fin (k + 2),
      f i j = (if i.val ≤ j.val then f i j else 0) + (if j.val < i.val then f i j else 0) := by
    intro i j
    by_cases h : i.val ≤ j.val
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  have hsum : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) =
      (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), if i.val ≤ j.val then f i j else 0) +
      (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), if j.val < i.val then f i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
  have hS1 : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), if i.val ≤ j.val then f i j else 0) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), if i.val ≤ j.val then f i.castSucc j else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (k + 2),
        if (Fin.last (k + 2)).val ≤ j.val then f (Fin.last (k + 2)) j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ¬ (Fin.last (k + 2)).val ≤ j.val := by
        simp only [Fin.val_last]
        omega
      rw [if_neg hj]
    rw [hlast, add_zero]
    rfl
  have hS2 : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), if j.val < i.val then f i j else 0) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), if i.val ≤ j.val then f j.succ i else 0 := by
    rw [Fin.sum_univ_succ]
    have hzero : (∑ j : Fin (k + 2),
        if j.val < (0 : Fin (k + 3)).val then f 0 j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ¬ j.val < (0 : Fin (k + 3)).val := by simp
      rw [if_neg hj]
    rw [hzero, zero_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : i.val < j.succ.val ↔ i.val ≤ j.val := by
      simp only [Fin.val_succ]
      omega
    by_cases h : i.val ≤ j.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have heq : (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), if i.val ≤ j.val then f i.castSucc j else 0) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), if i.val ≤ j.val then f j.succ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val ≤ j.val
    · rw [if_pos hij, if_pos hij]
      show c (σ ∘ i.castSucc.succAbove ∘ j.succAbove) = c (σ ∘ j.succ.succAbove ∘ i.succAbove)
      congr 1
      funext m
      exact congrArg σ (simplicial_face_id i j hij m)
    · rw [if_neg hij, if_neg hij]
  change (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), f i j) = 0
  rw [hsum, hS1, hS2, ← heq, zmod2_add_self]

private lemma coboundary_pullback {P X : Type} {k : ℕ} (π : P → X)
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := rfl

private lemma coboundary_add {X : Type} {k : ℕ} (c₁ c₂ : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (c₁ + c₂) = coboundary c₁ + coboundary c₂ := by
  funext σ
  exact Finset.sum_add_distrib

private lemma coboundary_sub {X : Type} {k : ℕ} (c₁ c₂ : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (c₁ - c₂) = coboundary c₁ - coboundary c₂ := by
  funext σ
  exact Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun i : Fin (k + 2) => c₁ (σ ∘ i.succAbove))
    (g := fun i : Fin (k + 2) => c₂ (σ ∘ i.succAbove))

private lemma cons_comp_succ_succAbove {E : Type} {n : ℕ} (x₀ : E) (σ : Fin (n + 2) → E)
    (j : Fin (n + 2)) :
    Fin.cons x₀ σ ∘ j.succ.succAbove = Fin.cons x₀ (σ ∘ j.succAbove) := by
  funext m
  refine Fin.cases ?_ ?_ m
  · dsimp only [Function.comp_apply]
    have h0 : j.succ.succAbove 0 = 0 := by
      apply Fin.ext
      rw [succAbove_val]
      simp
    rw [h0]
    rfl
  · intro r
    dsimp only [Function.comp_apply]
    have hr : j.succ.succAbove r.succ = (j.succAbove r).succ := by
      apply Fin.ext
      rw [succAbove_val]
      simp only [Fin.val_succ]
      rw [succAbove_val]
      split_ifs <;> omega
    rw [hr]
    rfl

private lemma coboundary_canonTriv {E : Type} {n : ℕ} (x₀ : E)
    (w : (Fin (n + 2) → E) → ZMod 2) (hw : coboundary w = 0) :
    coboundary (canonTriv x₀ w) = w := by
  funext σ
  have h0 : coboundary w (Fin.cons x₀ σ) = 0 := congrFun hw (Fin.cons x₀ σ)
  change (∑ i : Fin (n + 3), w (Fin.cons x₀ σ ∘ i.succAbove)) = 0 at h0
  rw [Fin.sum_univ_succ] at h0
  have hhead : Fin.cons x₀ σ ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext m
    dsimp only [Function.comp_apply]
    have hm : (0 : Fin (n + 3)).succAbove m = m.succ := by
      apply Fin.ext
      rw [succAbove_val]
      simp
    rw [hm]
    rfl
  rw [hhead] at h0
  have htail : (∑ j : Fin (n + 2), w (Fin.cons x₀ σ ∘ j.succ.succAbove)) =
      coboundary (canonTriv x₀ w) σ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cons_comp_succ_succAbove]
    rfl
  rw [htail] at h0
  exact zmod2_eq_of_add_eq_zero h0

private lemma barW2_cocycle_and_spin_lift {G G' : Type} [Group G] [Group G']
    (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2)
    (_h0 : ι 0 = 1)
    (hadd : ∀ a b, ι (a + b) = ι a * ι b)
    (hcomm : ∀ a g, ι a * g = g * ι a)
    (hinj : Function.Injective ι)
    (hs : ∀ g h, s g * s h = ι (w g h) * s (g * h)) :
    coboundary (barW2 w) = 0 ∧
    (∀ η : G → ZMod 2,
      (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
      (∀ g h, η g + η h + η (g * h) = w g h)) := by
  have hcoc : ∀ a b c : G, w a b + w (a * b) c = w b c + w a (b * c) := by
    intro a b c
    have hL : (s a * s b) * s c = ι (w a b + w (a * b) c) * s (a * b * c) := by
      rw [hs a b, mul_assoc, hs (a * b) c, ← mul_assoc, ← hadd]
    have hR : s a * (s b * s c) = ι (w b c + w a (b * c)) * s (a * b * c) := by
      rw [hs b c, ← mul_assoc, ← hcomm (w b c) (s a), mul_assoc, hs a (b * c),
          ← mul_assoc, ← hadd, mul_assoc]
    have heq : ι (w a b + w (a * b) c) * s (a * b * c) =
        ι (w b c + w a (b * c)) * s (a * b * c) := by
      rw [← hL, ← hR, mul_assoc]
    exact hinj (mul_right_cancel heq)
  constructor
  · funext σ
    change ∑ i : Fin 4, barW2 w (σ ∘ i.succAbove) = 0
    rw [Fin.sum_univ_four]
    let a : G := (σ 0)⁻¹ * σ 1
    let b : G := (σ 1)⁻¹ * σ 2
    let c : G := (σ 2)⁻¹ * σ 3
    have hab : (σ 0)⁻¹ * σ 2 = a * b := by
      show (σ 0)⁻¹ * σ 2 = ((σ 0)⁻¹ * σ 1) * ((σ 1)⁻¹ * σ 2)
      rw [mul_assoc, ← mul_assoc (σ 1) (σ 1)⁻¹, mul_inv_cancel, one_mul]
    have hbc : (σ 1)⁻¹ * σ 3 = b * c := by
      show (σ 1)⁻¹ * σ 3 = ((σ 1)⁻¹ * σ 2) * ((σ 2)⁻¹ * σ 3)
      rw [mul_assoc, ← mul_assoc (σ 2) (σ 2)⁻¹, mul_inv_cancel, one_mul]
    have h0' : barW2 w (σ ∘ (0 : Fin 4).succAbove) = w b c := rfl
    have h1' : barW2 w (σ ∘ (1 : Fin 4).succAbove) = w (a * b) c := by
      show w ((σ 0)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) = w (a * b) c
      rw [hab]
    have h2' : barW2 w (σ ∘ (2 : Fin 4).succAbove) = w a (b * c) := by
      show w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 3) = w a (b * c)
      rw [hbc]
    have h3' : barW2 w (σ ∘ (3 : Fin 4).succAbove) = w a b := rfl
    rw [h0', h1', h2', h3']
    have hr : w b c + w (a * b) c + w a (b * c) + w a b =
        (w b c + w a (b * c)) + (w a b + w (a * b) c) := by
      ac_rfl
    rw [hr, ← hcoc a b c, zmod2_add_self]
  · intro η
    constructor
    · intro hhom g h
      have hR : (ι (η g) * s g) * (ι (η h) * s h) =
          ι (η g + η h + w g h) * s (g * h) := by
        rw [mul_assoc, ← mul_assoc (s g) (ι (η h)), ← hcomm (η h) (s g),
            mul_assoc (ι (η h)), hs g h, ← mul_assoc (ι (η h)), ← mul_assoc (ι (η g)),
            ← mul_assoc (ι (η g)), ← hadd, ← hadd]
      have heq := (hhom g h).trans hR
      have hval : η (g * h) = (η g + η h) + w g h := hinj (mul_right_cancel heq)
      exact (zmod2_add_eq_iff (η g + η h) (w g h) (η (g * h))).mp hval
    · intro hco g h
      have hval : η (g * h) = (η g + η h) + w g h :=
        (zmod2_add_eq_iff (η g + η h) (w g h) (η (g * h))).mpr (hco g h)
      rw [hval, hadd, hadd, mul_assoc, mul_assoc, ← hs g h,
          ← mul_assoc (ι (η h)), hcomm (η h) (s g), mul_assoc (s g), ← mul_assoc]

private lemma signOf_mul_and_twist :
    (∀ a b : ZMod 2, signOf (a + b) = signOf a * signOf b) ∧
    (∀ a : ZMod 2, signOf (a + 1) = -signOf a) := by
  constructor
  · intro a b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> rfl
  · intro a
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, signOf_mul_and_twist⟩
  · intro X k c
    exact coboundary_comp_coboundary c
  · intro P X k π c
    exact coboundary_pullback π c
  · intro E n x₀ w hw
    exact coboundary_canonTriv x₀ w hw
  · intro G G' _ _ ι s w h0 hadd hcomm hinj hs
    exact barW2_cocycle_and_spin_lift ι s w h0 hadd hcomm hinj hs
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [coboundary_sub, coboundary_pullback, hη, hF, sub_self]
    · intro hnorm σ ⟨x, hx⟩
      have hcomp : π ∘ σ = fun _ => x := funext hx
      have hα : (pullback π η - F) σ = F σ := by
        change η (π ∘ σ) - F σ = F σ
        rw [hcomp, hnorm x, zero_sub, zmod2_neg]
      exact ⟨hα, congrArg signOf hα⟩
    · intro η₂ hη₂
      refine ⟨?_, ?_⟩
      · rw [coboundary_sub, hη, hη₂, sub_self]
      · funext σ
        change (η (π ∘ σ) - F σ) - (η₂ (π ∘ σ) - F σ) = η (π ∘ σ) - η₂ (π ∘ σ)
        exact sub_sub_sub_cancel_right (η (π ∘ σ)) (η₂ (π ∘ σ)) (F σ)
  · intro P X k π w F η β _hF hη
    refine ⟨?_, ?_⟩
    · rw [coboundary_add, hη, coboundary_comp_coboundary, add_zero]
    · funext σ
      change (η (π ∘ σ) + coboundary β (π ∘ σ)) - F σ =
        (η (π ∘ σ) - F σ) + coboundary (pullback π β) σ
      have hpb : coboundary (pullback π β) σ = coboundary β (π ∘ σ) := rfl
      rw [hpb, add_sub_right_comm]

