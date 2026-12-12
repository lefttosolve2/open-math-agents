import OMAStatements.S_arxiv_2111_13688

private theorem symmetric_fract_neg (x d : ℝ) :
    Int.fract (-x) ∈ Set.Icc d (1 - d) ↔ Int.fract x ∈ Set.Icc d (1 - d) := by
  by_cases h : Int.fract x = 0
  · rw [h, Int.fract_neg_eq_zero.mpr h]
  · rw [Int.fract_neg h]
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem symmetric_fract_sub (x y d : ℝ) :
    Int.fract (x - y) ∈ Set.Icc d (1 - d) ↔
      |Int.fract x - Int.fract y| ∈ Set.Icc d (1 - d) := by
  have hfract (a b : ℝ) : Int.fract (a - b) = Int.fract (Int.fract a - Int.fract b) := by
    change Int.fract (a - b) = Int.fract ((a - ↑⌊a⌋) - (b - ↑⌊b⌋))
    have h : a - (⌊a⌋ : ℝ) - (b - (⌊b⌋ : ℝ)) = (a - b) + ↑⌊b⌋ - ↑⌊a⌋ := by ring
    rw [h, Int.fract_sub_intCast, Int.fract_add_intCast]
  by_cases hxy : Int.fract y ≤ Int.fract x
  · have h : Int.fract x - Int.fract y < 1 :=
      sub_lt_iff_lt_add.mpr ((Int.fract_lt_one x).trans_le (by linarith [Int.fract_nonneg y]))
    rw [hfract x y, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hxy, h⟩,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have hle : 0 ≤ Int.fract y - Int.fract x := sub_nonneg.mpr (le_of_not_ge hxy)
    have hlt : Int.fract y - Int.fract x < 1 := by
      linarith [Int.fract_lt_one y, Int.fract_nonneg x]
    rw [show x - y = -(y - x) by ring, symmetric_fract_neg, hfract y x,
      Int.fract_eq_self.mpr ⟨hle, hlt⟩, abs_sub_comm, abs_of_nonneg hle]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13688.main := by
  intro k hk
  classical
  let d : ℝ := 1 / ((k : ℝ) + 1)
  change (∀ v : Fin (k + 1) → ℝ, Function.Injective v → ∀ i : Fin (k + 1),
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin (k + 1), j ≠ i →
        |Int.fract (t * v j) - Int.fract (t * v i)| ∈ Set.Icc d (1 - d)) ↔
    (∀ w : Fin k → ℝ, (∀ j, 0 < w j) → ∃ t : ℝ, 0 < t ∧
      ∀ j, Int.fract (t * w j) ∈ Set.Icc d (1 - d))
  constructor
  · intro h w hw
    have hcard : (Set.range w).ncard ≤ k := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_le_card_of_surjective (Set.rangeFactorization w) Set.rangeFactorization_surjective).trans (by simp)
    have hposInf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite _
    obtain ⟨s', hws', hpos, hsk'⟩ := hposInf.exists_superset_ncard_eq
      (by rintro _ ⟨j, rfl⟩; exact hw j) (Set.finite_range w) hcard
    have hsf' := Set.finite_of_ncard_ne_zero (show s'.ncard ≠ 0 by omega)
    let : Fintype s' := hsf'.fintype
    have hcard' : Fintype.card s' = k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hsk'
    let e' : Fin k ≃ s' := (Fintype.equivFinOfCardEq hcard').symm
    let v' : Fin (k + 1) → ℝ := Fin.cons 0 (fun j => (e' j).val)
    have hv' : Function.Injective v' :=
      Fin.cons_injective_of_injective (by rintro ⟨j, hj⟩; have hp : 0 < (e' j).val := hpos (e' j).prop; exact hp.ne' hj)
        (Subtype.val_injective.comp e'.injective)
    obtain ⟨t, ht, htj⟩ := h v' hv' 0
    refine ⟨t, ht, fun j => ?_⟩
    obtain ⟨l, hl⟩ := e'.surjective ⟨w j, hws' ⟨j, rfl⟩⟩
    have hl' : (e' l).val = w j := congrArg Subtype.val hl
    have hh := htj l.succ (Fin.succ_ne_zero l)
    simp only [v', Fin.cons_succ, Fin.cons_zero, hl', mul_zero, Int.fract_zero,
      sub_zero, abs_of_nonneg (Int.fract_nonneg (t * w j))] at hh
    exact hh
  · intro h v hv i
    let w : Fin k → ℝ := fun l => |v (i.succAbove l) - v i|
    have hw (l : Fin k) : 0 < w l :=
      abs_pos.mpr (sub_ne_zero.mpr (fun he => Fin.succAbove_ne i l (hv he)))
    obtain ⟨t, ht, htj⟩ := h w hw
    refine ⟨t, ht, fun j hj => ?_⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    apply (symmetric_fract_sub _ _ d).mp
    have hh := htj l
    change Int.fract (t * |v (i.succAbove l) - v i|) ∈ _ at hh
    rw [← mul_sub]
    by_cases hle : v i ≤ v (i.succAbove l)
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hh
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle)), mul_neg, symmetric_fract_neg] at hh
      exact hh
