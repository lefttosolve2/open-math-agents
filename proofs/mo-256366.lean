import OMAStatements.S_mo_256366

-- Problem: On design of a (preferrably unimodular) matrix
-- Upstream: formal-conjectures statements/mo-256366.lean:0 (declaration OMA.S_mo_256366.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The integer inputs are exactly `l ≤ a ≤ h` with `l = ⌊βp⌋ + 1 ≥ 1`, `h = ⌈p⌉ - 1`.
* All minors: when not `small`, the 1×1 minor at the input entry equals `h > B`;
  when `small`, `A = (1)` works (its 1×1 minors are `1` and `a ≤ B`).
* `Full 1`: the single Cramer numerator is the input itself.
* Necessity of `h - l ≤ 2B`: `det (A.updateCol j (update b i a))` is affine in `a` with slope
  `cramer A (Pi.single i 1) j`; `A *ᵥ cramer A e_i = det A • e_i ≠ 0` gives a nonzero integer
  slope, so `|slope| (h - l) ≤ 2B`.
* Sufficiency: `A = !![1, l + B; 0, 1]`, input in coordinate 0, `b = (·, 1)`; the numerators are
  `a - (l + B) ∈ [-B, B]` and `1`.
-/

namespace OMA.MO256366
open OMA.S_mo_256366

lemma inputs_iff (p β : ℝ) (a : ℤ) :
    Inputs p β a ↔ ⌊β*p⌋ + 1 ≤ a ∧ a ≤ ⌈p⌉ - 1 := by
  unfold Inputs
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := Int.floor_lt.2 h1
    have e2 := Int.lt_ceil.2 h2
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨Int.floor_lt.1 (by omega), Int.lt_ceil.1 (by omega)⟩

lemma l_pos {p β : ℝ} (hβp : 0 < β * p) : 1 ≤ ⌊β*p⌋ + 1 := by
  have := Int.floor_nonneg.2 hβp.le
  omega

lemma B_ge_one {p β : ℝ} (hβp : 0 < β * p) {a : ℤ} (ha : Inputs p β a) :
    1 ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨h1, h2⟩ := ha
  have ha0 : (0 : ℤ) < a := by exact_mod_cast (lt_trans hβp h1)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have hp1 : 1 ≤ p := by linarith
  rw [Int.le_floor]
  simpa using Real.one_le_sqrt.2 hp1

lemma allOrders_one {p β : ℝ} (hβp : 0 < β * p)
    (hsmall : ⌈p⌉ - 1 < ⌊β*p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) : AllOrders 1 p β := by
  refine ⟨1, 0, fun _ => 0, by simp, ?_⟩
  intro a ha k hk r c
  have hin := (inputs_iff p β a).1 ha
  have hB : a ≤ ⌊Real.sqrt p⌋ := by rcases hsmall with h | h <;> omega
  have hl := l_pos hβp
  have hk1 : k ≤ 1 := by simpa using Fintype.card_le_of_embedding r
  obtain rfl : k = 1 := by omega
  rw [Matrix.det_unique]
  have hr : r default = 0 := Subsingleton.elim _ _
  simp only [Matrix.submatrix_apply, aug, hr]
  rcases c default with _ | j
  · simp only [Option.elim_none, Function.update_self]
    rw [abs_of_pos (by omega)]
    exact hB
  · simp only [Option.elim_some, Matrix.one_apply, abs_ite]
    split_ifs <;> simp <;> omega

lemma full_necessity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (b : Fin n → ℤ)
    (hdet : A.det ≠ 0) (B l h : ℤ) (hle : l ≤ h)
    (hl : ∀ j, |(A.updateCol j (Function.update b i l)).det| ≤ B)
    (hh : ∀ j, |(A.updateCol j (Function.update b i h)).det| ≤ B) : h - l ≤ 2 * B := by
  have hsplit : ∀ a : ℤ, Function.update b i a = Function.update b i 0 + a • Pi.single i 1 := by
    intro a; funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hlin : ∀ a j, (A.updateCol j (Function.update b i a)).det =
      (A.updateCol j (Function.update b i 0)).det + a * (A.updateCol j (Pi.single i 1)).det := by
    intro a j
    rw [hsplit a, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  obtain ⟨j, hj⟩ : ∃ j, (A.updateCol j (Pi.single i 1)).det ≠ 0 := by
    by_contra hcon
    have hc : Matrix.cramer A (Pi.single i 1) = 0 := by
      funext j
      rw [Matrix.cramer_apply]
      by_contra hne
      exact hcon ⟨j, hne⟩
    have h0 := Matrix.mulVec_cramer A (Pi.single i 1)
    rw [hc, Matrix.mulVec_zero] at h0
    have h1 := congrFun h0 i
    simp at h1
    omega
  have h1 := hl j
  have h2 := hh j
  rw [hlin] at h1 h2
  have h3 : |(h - l) * (A.updateCol j (Pi.single i 1)).det| ≤ 2 * B := by
    have e : (h - l) * (A.updateCol j (Pi.single i 1)).det =
        ((A.updateCol j (Function.update b i 0)).det + h * (A.updateCol j (Pi.single i 1)).det) -
        ((A.updateCol j (Function.update b i 0)).det + l * (A.updateCol j (Pi.single i 1)).det) := by
      ring
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 * B := by linarith
  rw [abs_mul, abs_of_nonneg (by omega : (0:ℤ) ≤ h - l)] at h3
  have hs1 : 1 ≤ |(A.updateCol j (Pi.single i 1)).det| := Int.one_le_abs hj
  nlinarith

lemma full_two {p β : ℝ} (hβp : 0 < β * p)
    (hgap : (⌈p⌉ - 1) - (⌊β*p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋) : Full 2 p β := by
  refine ⟨!![1, (⌊β*p⌋ + 1) + ⌊Real.sqrt p⌋; 0, 1], 0, ![0, 1],
    by simp [Matrix.det_fin_two], fun a ha => ?_⟩
  have hin := (inputs_iff p β a).1 ha
  have hB1 : 1 ≤ ⌊Real.sqrt p⌋ := B_ge_one hβp ha
  refine ⟨by simp [Matrix.det_fin_two]; omega, fun j => ?_⟩
  fin_cases j
  · simp [Matrix.det_fin_two, Matrix.updateCol_apply, Function.update_apply]
    rw [abs_le]
    constructor <;> omega
  · simp [Matrix.det_fin_two, Matrix.updateCol_apply, Function.update_apply]
    omega

theorem solution_main' : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hβ hβ1
  dsimp only
  have hβp : 0 < β * p := mul_pos hβ hp
  have hl1 : 1 ≤ ⌊β*p⌋ + 1 := l_pos hβp
  have inp_h : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1 → Inputs p β (⌈p⌉ - 1) := fun hle =>
    (inputs_iff p β _).2 ⟨hle, le_rfl⟩
  have inp_l : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1 → Inputs p β (⌊β*p⌋ + 1) := fun hle =>
    (inputs_iff p β _).2 ⟨le_rfl, hle⟩
  refine ⟨⟨?_, fun hs => ⟨1, allOrders_one hβp hs⟩⟩, allOrders_one hβp, ⟨?_, ?_⟩, ?_,
    fun _ hgap => full_two hβp hgap⟩
  · rintro ⟨n, A, i, b, hdet, hall⟩
    by_contra hns
    rw [not_or, not_lt, not_le] at hns
    obtain ⟨hle, hBh⟩ := hns
    have h1 := hall _ (inp_h hle) 1 one_pos ⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩
      ⟨fun _ => none, fun x y _ => Subsingleton.elim x y⟩
    rw [Matrix.det_unique] at h1
    have key : aug A (Function.update b i (⌈p⌉ - 1)) i none = ⌈p⌉ - 1 := by simp [aug]
    rw [show ((aug A (Function.update b i (⌈p⌉ - 1))).submatrix
        (⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩ : Fin 1 ↪ Fin n)
        (⟨fun _ => none, fun x y _ => Subsingleton.elim x y⟩ : Fin 1 ↪ Option (Fin n)))
        default default = aug A (Function.update b i (⌈p⌉ - 1)) i none from rfl, key] at h1
    have := le_abs_self (⌈p⌉ - 1)
    omega
  · rintro ⟨A, i, b, hdet, hall⟩
    by_contra hns
    rw [not_or, not_lt, not_le] at hns
    obtain ⟨hle, hBh⟩ := hns
    have h1 := (hall _ (inp_h hle)).2 0
    rw [Matrix.det_unique] at h1
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.updateCol_apply] at h1
    have := le_abs_self (⌈p⌉ - 1)
    omega
  · intro hs
    refine ⟨1, 0, fun _ => 0, by simp, fun a ha => ?_⟩
    have hin := (inputs_iff p β a).1 ha
    have hB : a ≤ ⌊Real.sqrt p⌋ := by rcases hs with h | h <;> omega
    refine ⟨?_, fun j => ?_⟩
    · simp only [Matrix.det_one, abs_one]
      omega
    · rw [Matrix.det_unique]
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [Matrix.updateCol_apply]
      rw [abs_of_pos (by omega)]
      exact hB
  · intro hns
    rw [not_or, not_lt, not_le] at hns
    obtain ⟨hle, hBh⟩ := hns
    constructor
    · rintro ⟨n, A, i, b, hdet, hall⟩
      exact full_necessity A i b hdet _ _ _ hle (hall _ (inp_l hle)).2 (hall _ (inp_h hle)).2
    · intro hgap
      exact ⟨2, full_two hβp hgap⟩

end OMA.MO256366

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := OMA.MO256366.solution_main'
