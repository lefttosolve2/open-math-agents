import OMAStatements.S_mo_256366
import Mathlib

namespace OMAaux256366

lemma inputs_iff (p β : ℝ) (a : ℤ) :
    OMA.S_mo_256366.Inputs p β a ↔ ⌊β * p⌋ + 1 ≤ a ∧ a ≤ ⌈p⌉ - 1 := by
  unfold OMA.S_mo_256366.Inputs
  rw [← Int.floor_lt, ← Int.lt_ceil]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

lemma one_le_B (p β : ℝ) (hp : 0 < p) (hβ : 0 < β) (hlh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1) :
    1 ≤ ⌊Real.sqrt p⌋ := by
  have h0 : (0 : ℤ) ≤ ⌊β * p⌋ := Int.floor_nonneg.mpr (mul_pos hβ hp).le
  have h1 : (1 : ℤ) < ⌈p⌉ := by omega
  have h2 : ((1 : ℤ) : ℝ) < p := Int.lt_ceil.mp h1
  have h3 : (1 : ℝ) ≤ p := by
    have h4 : ((1 : ℤ) : ℝ) = 1 := by norm_num
    linarith
  apply Int.le_floor.mpr
  have h5 : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.mpr h3
  have h4 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  linarith

/-- facts available once an input exists and the instance is small -/
lemma small_facts (p β : ℝ) (hp : 0 < p) (hβ : 0 < β)
    (hs : ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) (a : ℤ)
    (ha : OMA.S_mo_256366.Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ ∧ 1 ≤ ⌊Real.sqrt p⌋ := by
  rw [inputs_iff] at ha
  have hlh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := le_trans ha.1 ha.2
  have hB : 1 ≤ ⌊Real.sqrt p⌋ := one_le_B p β hp hβ hlh
  have h0 : (0 : ℤ) ≤ ⌊β * p⌋ := Int.floor_nonneg.mpr (mul_pos hβ hp).le
  refine ⟨?_, hB⟩
  rw [abs_le]
  constructor
  · omega
  · rcases hs with hs | hs
    · omega
    · omega

lemma allOrders_one (p β : ℝ) (hp : 0 < p) (hβ : 0 < β)
    (hs : ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) :
    OMA.S_mo_256366.AllOrders 1 p β := by
  refine ⟨1, 0, 0, by simp, ?_⟩
  intro a ha k hk r c
  obtain ⟨haB, hB⟩ := small_facts p β hp hβ hs a ha
  have hk1 : k = 1 := by
    have h1 := Fintype.card_le_of_embedding r
    simp only [Fintype.card_fin] at h1
    omega
  subst hk1
  rw [Matrix.det_fin_one]
  have hentry : ∀ o : Option (Fin 1),
      |OMA.S_mo_256366.aug (1 : OMA.S_mo_256366.Mat 1)
        (Function.update (0 : Fin 1 → ℤ) 0 a) (r 0) o| ≤ ⌊Real.sqrt p⌋ := by
    intro o
    have hr : r 0 = 0 := Subsingleton.elim _ _
    rw [hr]
    cases o with
    | none =>
      have e : OMA.S_mo_256366.aug (1 : OMA.S_mo_256366.Mat 1)
          (Function.update (0 : Fin 1 → ℤ) 0 a) 0 none = a := by
        simp [OMA.S_mo_256366.aug]
      rw [e]
      exact haB
    | some j =>
      have hj : j = 0 := Subsingleton.elim _ _
      have e : OMA.S_mo_256366.aug (1 : OMA.S_mo_256366.Mat 1)
          (Function.update (0 : Fin 1 → ℤ) 0 a) 0 (some j) = 1 := by
        simp [OMA.S_mo_256366.aug, hj]
      rw [e]
      simpa using hB
  exact hentry (c 0)

lemma small_of_allOrders (p β : ℝ) (n : ℕ) (hA : OMA.S_mo_256366.AllOrders n p β) :
    ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨A, i, b, -, hall⟩ := hA
  by_cases hlh : ⌈p⌉ - 1 < ⌊β * p⌋ + 1
  · exact Or.inl hlh
  · right
    have hin : OMA.S_mo_256366.Inputs p β (⌈p⌉ - 1) :=
      (inputs_iff p β _).mpr ⟨by omega, le_refl _⟩
    have h1 := hall _ hin 1 one_pos ⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩
      ⟨fun _ => none, fun x y _ => Subsingleton.elim x y⟩
    rw [Matrix.det_fin_one] at h1
    have h3 : |OMA.S_mo_256366.aug A (Function.update b i (⌈p⌉ - 1)) i none| ≤
        ⌊Real.sqrt p⌋ := h1
    have e : OMA.S_mo_256366.aug A (Function.update b i (⌈p⌉ - 1)) i none = ⌈p⌉ - 1 := by
      simp [OMA.S_mo_256366.aug]
    rw [e] at h3
    exact le_trans (le_abs_self _) h3

lemma full_one_iff (p β : ℝ) (hp : 0 < p) (hβ : 0 < β) :
    OMA.S_mo_256366.Full 1 p β ↔
      (⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) := by
  constructor
  · rintro ⟨A, i, b, -, hall⟩
    by_cases hlh : ⌈p⌉ - 1 < ⌊β * p⌋ + 1
    · exact Or.inl hlh
    · right
      have hin : OMA.S_mo_256366.Inputs p β (⌈p⌉ - 1) :=
        (inputs_iff p β _).mpr ⟨by omega, le_refl _⟩
      have h1 := (hall _ hin).2 0
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [Matrix.det_fin_one] at h1
      have h3 : |⌈p⌉ - 1| ≤ ⌊Real.sqrt p⌋ := by
        simpa using h1
      exact le_trans (le_abs_self _) h3
  · intro hs
    refine ⟨1, 0, 0, by simp, ?_⟩
    intro a ha
    obtain ⟨haB, hB⟩ := small_facts p β hp hβ hs a ha
    refine ⟨by simpa using hB, ?_⟩
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rw [Matrix.det_fin_one]
    simpa using haB

lemma full_bound (p β : ℝ) (n : ℕ) (hF : OMA.S_mo_256366.Full n p β)
    (hlh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1) :
    (⌈p⌉ - 1) - (⌊β * p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋ := by
  obtain ⟨A, i, b, hdet, hall⟩ := hF
  have hinl : OMA.S_mo_256366.Inputs p β (⌊β * p⌋ + 1) :=
    (inputs_iff p β _).mpr ⟨le_refl _, hlh⟩
  have hinh : OMA.S_mo_256366.Inputs p β (⌈p⌉ - 1) :=
    (inputs_iff p β _).mpr ⟨hlh, le_refl _⟩
  have hex : ∃ j, (A.updateCol j (Pi.single i 1)).det ≠ 0 := by
    by_contra hcon
    have hcon : ∀ j, (A.updateCol j (Pi.single i 1)).det = 0 := by
      intro j
      by_contra hne
      exact hcon ⟨j, hne⟩
    have hc : A.cramer (Pi.single i 1) = 0 := by
      funext j
      rw [Matrix.cramer_apply]
      exact hcon j
    have h1 := Matrix.mulVec_cramer A (Pi.single i 1)
    rw [hc, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 i
    simp at h2
    exact hdet h2.symm
  obtain ⟨j, hj⟩ := hex
  have key : ∀ a : ℤ, (A.updateCol j (Function.update b i a)).det =
      (A.updateCol j (Function.update b i 0)).det +
        a * (A.updateCol j (Pi.single i 1)).det := by
    intro a
    have e : Function.update b i a = Function.update b i 0 + a • Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk]
    rw [e, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have h1 := (hall _ hinl).2 j
  have h2 := (hall _ hinh).2 j
  rw [key] at h1 h2
  have h4 : 1 ≤ |(A.updateCol j (Pi.single i 1)).det| := Int.one_le_abs hj
  generalize (A.updateCol j (Pi.single i 1)).det = c at h1 h2 h4
  generalize (A.updateCol j (Function.update b i 0)).det = D at h1 h2
  generalize ⌊Real.sqrt p⌋ = B at h1 h2 ⊢
  generalize ⌈p⌉ - 1 = h at h1 h2 hlh ⊢
  generalize ⌊β * p⌋ + 1 = l at h1 h2 hlh ⊢
  have e1 := abs_le.mp h1
  have e2 := abs_le.mp h2
  have h3 : |(h - l) * c| ≤ 2 * B := by
    rw [abs_le]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ h - l)] at h3
  have h5 := mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ h - l)
  linarith

lemma full_two (p β : ℝ) (hB : 1 ≤ ⌊Real.sqrt p⌋)
    (hw : (⌈p⌉ - 1) - (⌊β * p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋) :
    OMA.S_mo_256366.Full 2 p β := by
  refine ⟨!![⌈p⌉ - 1 - ⌊Real.sqrt p⌋, -1; 1, 0], 0, ![0, 1], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    norm_num
  · intro a ha
    rw [inputs_iff] at ha
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simpa using hB
    · have e0 : ((!![⌈p⌉ - 1 - ⌊Real.sqrt p⌋, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).updateCol 0
          (Function.update ![0, 1] 0 a)).det = 1 := by
        rw [Matrix.det_fin_two]
        simp [Matrix.updateCol_apply, Function.update_apply]
      have e1 : ((!![⌈p⌉ - 1 - ⌊Real.sqrt p⌋, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).updateCol 1
          (Function.update ![0, 1] 0 a)).det = ⌈p⌉ - 1 - ⌊Real.sqrt p⌋ - a := by
        rw [Matrix.det_fin_two]
        simp [Matrix.updateCol_apply, Function.update_apply]
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [e0]
        simpa using hB
      · rw [e1, abs_le]
        constructor <;> omega

end OMAaux256366

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hβ _ B l h small
  have hlh_of : ¬ (⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) →
      ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := by
    intro hns
    by_contra hc
    exact hns (Or.inl (by omega))
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact OMAaux256366.small_of_allOrders p β n hn
  · intro hs
    exact ⟨1, OMAaux256366.allOrders_one p β hp hβ hs⟩
  · intro hs
    exact OMAaux256366.allOrders_one p β hp hβ hs
  · exact (OMAaux256366.full_one_iff p β hp hβ).mp
  · exact (OMAaux256366.full_one_iff p β hp hβ).mpr
  · intro hns
    have hlh := hlh_of hns
    constructor
    · rintro ⟨n, hn⟩
      exact OMAaux256366.full_bound p β n hn hlh
    · intro hw
      exact ⟨2, OMAaux256366.full_two p β (OMAaux256366.one_le_B p β hp hβ hlh) hw⟩
  · intro hns hw
    have hlh := hlh_of hns
    exact OMAaux256366.full_two p β (OMAaux256366.one_le_B p β hp hβ hlh) hw
