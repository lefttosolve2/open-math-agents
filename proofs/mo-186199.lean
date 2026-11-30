import OMAStatements.S_mo_186199
import Mathlib

namespace OMA.S_mo_186199

variable {n : ℕ}

noncomputable def baseline (t : I n → ℕ) : ℕ :=
  (Finset.univ : Finset (I n)).inf'
    (by exact ⟨0, Finset.mem_univ 0⟩) t

noncomputable def normalize (t : I n → ℕ) : I n → ℕ :=
  fun i => t i - baseline t

theorem baseline_le (t : I n → ℕ) (i : I n) : baseline t ≤ t i := by
  unfold baseline
  exact Finset.inf'_le t (Finset.mem_univ i)

theorem baseline_attained (t : I n → ℕ) :
    ∃ i, t i = baseline t := by
  rcases Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (I n)))
    (⟨0, Finset.mem_univ (0:I n)⟩)
    t with ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

theorem normalize_good (d : I n → I n → ℕ)
    (t : I n → ℕ) (ht : Good d t) : Good d (normalize t) := by
  intro i j
  obtain ⟨hij,hji⟩ := ht i j
  have hmi : baseline t ≤ t i := baseline_le t i
  have hmj : baseline t ≤ t j := baseline_le t j
  constructor <;> dsimp [normalize] <;> omega

theorem normalize_zero (t : I n → ℕ) :
    ∃ i, normalize t i = 0 := by
  rcases baseline_attained t with ⟨i,hi⟩
  exact ⟨i, by simp [normalize,hi]⟩

theorem normalize_id (t : I n → ℕ) (h : ∃ i, t i=0) :
    normalize t = t := by
  have hb : baseline t=0 := by
    obtain ⟨i,hi⟩ := h
    have := baseline_le t i
    omega
  funext i
  simp [normalize, hb]

theorem normal_eq_of_shift (t u : I n → ℕ)
    (h : ∃ c : ℤ, ∀ i, (t i : ℤ) = (u i : ℤ) + c) :
    normalize t = normalize u := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨i,hi⟩ := baseline_attained t
  obtain ⟨j,hj⟩ := baseline_attained u
  have htj := baseline_le t j
  have hui := baseline_le u i
  have hb : (baseline t : ℤ) = (baseline u : ℤ) + c := by
    have hci := hc i
    have hcj := hc j
    omega
  funext k
  have hck := hc k
  have htk := baseline_le t k
  have huk := baseline_le u k
  dsimp [normalize]
  omega

theorem shift_of_normal_eq (t u : I n → ℕ)
    (h : normalize t = normalize u) :
    ∃ c : ℤ, ∀ i, (t i : ℤ) = (u i : ℤ) + c := by
  refine ⟨(baseline t : ℤ) - (baseline u : ℤ), ?_⟩
  intro i
  have he := congrFun h i
  have hmi := baseline_le t i
  have hmui := baseline_le u i
  dsimp [normalize] at he
  omega

abbrev NormalCoord (d : I n → I n → ℕ) :=
  {t : I n → ℕ // Good d t ∧ ∃ i, t i = 0}

noncomputable def toNormal (d : I n → I n → ℕ) (t : GoodCoord d) :
    NormalCoord d :=
  ⟨normalize t.1, normalize_good d t.1 t.2, normalize_zero t.1⟩

private theorem toNormal_respects (d : I n → I n → ℕ)
    (t u : GoodCoord d) (h : (shiftSetoid d).r t u) :
    toNormal d t = toNormal d u := by
  apply Subtype.ext
  exact normal_eq_of_shift t.1 u.1 h

noncomputable def quotientNormalEquiv (d : I n → I n → ℕ) :
    Quotient (shiftSetoid d) ≃ NormalCoord d where
  toFun := Quotient.lift (toNormal d) (toNormal_respects d)
  invFun := fun u => Quotient.mk (shiftSetoid d) (⟨u.1, u.2.1⟩ : GoodCoord d)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ t =>
      apply Quotient.sound
      apply shift_of_normal_eq
      exact normalize_id _ (normalize_zero t.1)
  right_inv := by
    intro u
    apply Subtype.ext
    exact normalize_id u.1 u.2.2

theorem d_le_bound (d : I n → I n → ℕ) (i j : I n) :
    d i j ≤ bound d := by
  unfold bound
  exact Finset.le_sup (s := (Finset.univ : Finset (I n × I n)))
    (f := fun p => d p.1 p.2) (Finset.mem_univ (i,j))

theorem normal_bound (d : I n → I n → ℕ)
    (t : NormalCoord d) (i : I n) : t.1 i ≤ bound d := by
  obtain ⟨j,hj⟩ := t.2.2
  have hg := (t.2.1 i j).1
  have hb := d_le_bound d i j
  omega

noncomputable def normalBoardEquiv (d : I n → I n → ℕ) :
    NormalCoord d ≃ {v : Board d // Admissible d v} where
  toFun := fun t =>
    ⟨fun i => ⟨t.1 i, Nat.lt_succ_of_le (normal_bound d t i)⟩,
      t.2⟩
  invFun := fun v => ⟨fun i => (v.1 i).val, v.2⟩
  left_inv := by
    intro t
    apply Subtype.ext
    rfl
  right_inv := by
    intro v
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl

theorem count_classes (d : I n → I n → ℕ) :
    Nat.card (Quotient (shiftSetoid d)) = answer d := by
  classical
  calc
    Nat.card (Quotient (shiftSetoid d)) =
        Nat.card (NormalCoord d) := Nat.card_congr (quotientNormalEquiv d)
    _ = Nat.card {v : Board d // Admissible d v} :=
        Nat.card_congr (normalBoardEquiv d)
    _ = answer d := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, answer]

end OMA.S_mo_186199

open OMA.S_mo_186199

theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  intro n d _ _ _
  exact count_classes d
