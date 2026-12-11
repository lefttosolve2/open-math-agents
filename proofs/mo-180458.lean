import OMAStatements.S_mo_180458

open OMA.S_mo_180458

namespace OMA.P_mo_180458

lemma list_getD_of_length_le {α : Type*} (l : List α) (d : α) {j : ℕ} (hj : l.length ≤ j) :
    l.getD j d = d := by
  induction l generalizing j with
  | nil => simp [List.getD]
  | cons a l ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      simp only [List.getD_cons_succ]
      exact ih (Nat.le_of_succ_le_succ hj)

lemma list_getD_mem_or_eq {α : Type*} (l : List α) (d : α) (j : ℕ) :
    l.getD j d = d ∨ l.getD j d ∈ l := by
  induction l generalizing j with
  | nil => left; simp [List.getD]
  | cons a l ih =>
    cases j with
    | zero => right; simp [List.getD]
    | succ j =>
      simp only [List.getD_cons_succ]
      rcases ih j with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem a h

lemma foldl_add_zero_real {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, f x = 0) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [hf x (by simp), add_zero]
    exact ih (fun y hy => hf y (by simp [hy])) init

lemma foldl_add_zero_rat {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, f x = 0) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [hf x (by simp), add_zero]
    exact ih (fun y hy => hf y (by simp [hy])) init

lemma foldl_add_eq_single_rat {l : List ℕ} {f : ℕ → ℚ} {a : ℕ}
    (ha : a ∈ l) (hnd : l.Nodup) (hz : ∀ x ∈ l, x ≠ a → f x = 0) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + f a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hax
    · have hxs : ∀ y ∈ xs, f y = 0 := fun y hy =>
        hz y (List.mem_cons_of_mem a hy) (fun h => hnd.1 (h ▸ hy))
      exact foldl_add_zero_rat xs f hxs (init + f a)
    · have hx : f x = 0 := hz x (List.mem_cons_self) (fun h => hnd.1 (h ▸ hax))
      rw [hx, add_zero]
      exact ih hax hnd.2 (fun y hy hya => hz y (List.mem_cons_of_mem x hy) hya) init

lemma foldl_add_congr_rat {l : List ℕ} {f g : ℕ → ℚ}
    (h : ∀ x ∈ l, f x = g x) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih (fun y hy => h y (by simp [hy])) _

lemma part1a (c c' : (ℕ → Fin 3 → ℝ) → ℝ) (r : ℕ) (j : Fin 3) :
    lieCartan (scaleForm c' (basisForm r j)) (scaleForm c (basisForm r j)) =
      addForm (scaleForm c' (basisForm r j)) (scaleForm c (basisForm (r + 1) j)) := by
  funext r' j' p
  simp only [lieCartan, addForm, scaleForm, basisForm]
  rcases r' with _ | r'
  · simp
  · simp [Nat.add_sub_cancel]

lemma part1b (u v w : ℝ) (k : ℕ) :
    sysF1 k (solCurve u v w) = 0 ∧ sysF2 k (solCurve u v w) = 0 := by
  cases k with
  | zero =>
    constructor
    · simp [sysF1, solCurve]
    · simp [sysF2, solCurve]; ring
  | succ n =>
    constructor
    · simp [sysF1, solCurve]
    · simp only [sysF2]
      have h0 : solCurve u v w (n + 2) 2 = 0 := by simp [solCurve]
      have hfold : (List.range (n + 2)).foldl
          (fun acc i => acc + (Nat.choose (n + 1) i : ℝ) * solCurve u v w i 1 *
            solCurve u v w (n + 1 - i) 1) 0 = 0 := by
        apply foldl_add_zero_real
        intro i hi
        cases i with
        | zero =>
          have h1 : solCurve u v w (n + 1) 1 = 0 := by simp [solCurve]
          simp [h1]
        | succ m =>
          have h1 : solCurve u v w (m + 1) 1 = 0 := by simp [solCurve]
          simp [h1]
      rw [h0, hfold, sub_zero]

def hasDeg (d : ℕ) (f : ℕ → ℚ) : Prop := ∀ k, d < k → f k = 0

lemma hasDeg_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {f : ℕ → ℚ} (hf : hasDeg d₁ f) :
    hasDeg d₂ f := fun k hk => hf k (lt_of_le_of_lt h hk)

lemma hasDeg_constPoly (c : ℚ) : hasDeg 0 (constPoly c) := by
  intro k hk
  simp [constPoly, Nat.ne_of_gt hk]

lemma hasDeg_monomPoly (n : ℕ) (c : ℚ) : hasDeg n (monomPoly n c) := by
  intro k hk
  simp [monomPoly, Nat.ne_of_gt hk]

lemma hasDeg_polyAdd {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : hasDeg d₁ f) (hg : hasDeg d₂ g) :
    hasDeg (max d₁ d₂) (polyAdd f g) := by
  intro k hk
  simp only [polyAdd]
  rw [hf k (lt_of_le_of_lt (le_max_left _ _) hk), hg k (lt_of_le_of_lt (le_max_right _ _) hk),
    add_zero]

lemma hasDeg_polyMul {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : hasDeg d₁ f) (hg : hasDeg d₂ g) :
    hasDeg (d₁ + d₂) (polyMul f g) := by
  intro k hk
  simp only [polyMul]
  apply foldl_add_zero_rat
  intro i hi
  by_cases hid : d₁ < i
  · rw [hf i hid, zero_mul]
  · have hik : d₂ < k - i := by omega
    rw [hg (k - i) hik, mul_zero]

lemma hasDeg_polyDeriv {d : ℕ} {f : ℕ → ℚ} (hf : hasDeg d f) :
    hasDeg d (polyDeriv f) := by
  intro k hk
  simp only [polyDeriv]
  rw [hf (k + 1) (lt_trans hk (Nat.lt_succ_self k)), mul_zero]

lemma hasDeg_neg {d : ℕ} {f : ℕ → ℚ} (hf : hasDeg d f) :
    hasDeg d (fun k => -f k) := by
  intro k hk
  simp [hf k hk]

lemma polyMul_top_coeff {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : hasDeg d₁ f) (hg : hasDeg d₂ g) :
    polyMul f g (d₁ + d₂) = f d₁ * g d₂ := by
  simp only [polyMul]
  have ha : d₁ ∈ List.range (d₁ + d₂ + 1) := List.mem_range.mpr (by omega)
  have hz : ∀ x ∈ List.range (d₁ + d₂ + 1), x ≠ d₁ → f x * g (d₁ + d₂ - x) = 0 := by
    intro x hx hxd
    rcases lt_or_gt_of_ne hxd with hlt | hgt
    · have hk : d₂ < d₁ + d₂ - x := by omega
      rw [hg _ hk, mul_zero]
    · rw [hf _ hgt, zero_mul]
  rw [foldl_add_eq_single_rat ha List.nodup_range hz 0, zero_add, Nat.add_sub_cancel_left]

lemma exists_top_coeff {f : ℕ → ℚ} (hf : isPoly f) (hne : ∃ k, f k ≠ 0) :
    ∃ df, f df ≠ 0 ∧ hasDeg df f := by
  obtain ⟨d, hd⟩ := hf
  induction d with
  | zero =>
    refine ⟨0, ?_, hd⟩
    obtain ⟨k, hk⟩ := hne
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hk
    · exact absurd (hd k hpos) hk
  | succ d ih =>
    by_cases h : f (d + 1) = 0
    · apply ih
      intro k hk
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · exact h
      · exact hd k hlt
    · exact ⟨d + 1, h, hd⟩

lemma polyMul_isPoly {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g) : isPoly (polyMul f g) := by
  obtain ⟨d₁, h₁⟩ := hf
  obtain ⟨d₂, h₂⟩ := hg
  exact ⟨d₁ + d₂, hasDeg_polyMul h₁ h₂⟩

lemma polyDeriv_isPoly {f : ℕ → ℚ} (hf : isPoly f) : isPoly (polyDeriv f) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, hasDeg_polyDeriv hd⟩

lemma polyAdd_isPoly {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g) : isPoly (polyAdd f g) := by
  obtain ⟨d₁, h₁⟩ := hf
  obtain ⟨d₂, h₂⟩ := hg
  exact ⟨max d₁ d₂, hasDeg_polyAdd h₁ h₂⟩

lemma polyMul_ne_zero {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g)
    (hnf : ∃ k, f k ≠ 0) (hng : ∃ k, g k ≠ 0) :
    ∃ k, polyMul f g k ≠ 0 := by
  obtain ⟨d₁, hd₁, hdeg₁⟩ := exists_top_coeff hf hnf
  obtain ⟨d₂, hd₂, hdeg₂⟩ := exists_top_coeff hg hng
  refine ⟨d₁ + d₂, ?_⟩
  rw [polyMul_top_coeff hdeg₁ hdeg₂]
  exact mul_ne_zero hd₁ hd₂

lemma polyMul_zero_left {f g : ℕ → ℚ} (hf : ∀ k, f k = 0) (k : ℕ) :
    polyMul f g k = 0 := by
  simp only [polyMul]
  apply foldl_add_zero_rat
  intro i _
  rw [hf i, zero_mul]

lemma polyMul_zero_right {f g : ℕ → ℚ} (hg : ∀ k, g k = 0) (k : ℕ) :
    polyMul f g k = 0 := by
  simp only [polyMul]
  apply foldl_add_zero_rat
  intro i _
  rw [hg (k - i), mul_zero]

lemma polyMul_constPoly_left (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    polyMul (constPoly c) f k = c * f k := by
  simp only [polyMul]
  have h0 : 0 ∈ List.range (k + 1) := List.mem_range.mpr (Nat.zero_lt_succ k)
  have hz : ∀ x ∈ List.range (k + 1), x ≠ 0 → constPoly c x * f (k - x) = 0 := by
    intro x _ hx
    simp [constPoly, hx]
  rw [foldl_add_eq_single_rat h0 List.nodup_range hz 0, zero_add]
  simp [constPoly]

lemma polyMul_constPoly_right (f : ℕ → ℚ) (c : ℚ) (k : ℕ) :
    polyMul f (constPoly c) k = f k * c := by
  simp only [polyMul]
  have hk : k ∈ List.range (k + 1) := List.mem_range.mpr (Nat.lt_succ_self k)
  have hz : ∀ x ∈ List.range (k + 1), x ≠ k → f x * constPoly c (k - x) = 0 := by
    intro x hx hxk
    have hkx : k - x ≠ 0 := by
      have hxle := List.mem_range.mp hx
      omega
    simp [constPoly, hkx]
  rw [foldl_add_eq_single_rat hk List.nodup_range hz 0, zero_add]
  simp [constPoly]

lemma polyMul_congr {f₁ f₂ g₁ g₂ : ℕ → ℚ} (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k)
    (k : ℕ) : polyMul f₁ g₁ k = polyMul f₂ g₂ k := by
  simp only [polyMul]
  apply foldl_add_congr_rat
  intro i _
  rw [hf i, hg (k - i)]

lemma polyMul_eq_const_one {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g)
    (hmul : ∀ k, polyMul f g k = constPoly 1 k) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ k, f k = constPoly c k := by
  have hnf : ∃ k, f k ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 := hmul 0
    rw [polyMul_zero_left h 0] at h0
    simp [constPoly] at h0
  have hng : ∃ k, g k ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 := hmul 0
    rw [polyMul_zero_right h 0] at h0
    simp [constPoly] at h0
  obtain ⟨d₁, hd₁, hdeg₁⟩ := exists_top_coeff hf hnf
  obtain ⟨d₂, hd₂, hdeg₂⟩ := exists_top_coeff hg hng
  have htop := hmul (d₁ + d₂)
  rw [polyMul_top_coeff hdeg₁ hdeg₂] at htop
  have hne : constPoly 1 (d₁ + d₂) ≠ 0 := by
    rw [← htop]
    exact mul_ne_zero hd₁ hd₂
  have hd12 : d₁ + d₂ = 0 := by
    by_contra h
    rw [constPoly, if_neg h] at hne
    exact hne rfl
  have hd1 : d₁ = 0 := by omega
  subst hd1
  refine ⟨f 0, hd₁, ?_⟩
  intro k
  cases k with
  | zero => simp [constPoly]
  | succ k => simp [constPoly, hdeg₁ (k + 1) (Nat.zero_lt_succ k)]

lemma opAdd_getD (P Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opAdd P Q).getD j (constPoly 0) k =
      P.getD j (constPoly 0) k + Q.getD j (constPoly 0) k := by
  induction P generalizing Q j with
  | nil =>
    cases Q with
    | nil => simp [opAdd, List.getD, constPoly]
    | cons b Q' => simp [opAdd, List.getD, constPoly]
  | cons a P' ih =>
    cases Q with
    | nil => simp [opAdd, List.getD, constPoly]
    | cons b Q' =>
      cases j with
      | zero => simp [opAdd, List.getD, polyAdd]
      | succ j =>
        simp only [opAdd, List.getD_cons_succ]
        exact ih Q' j

lemma opNeg_getD (P : List (ℕ → ℚ)) (j k : ℕ) :
    (opNeg P).getD j (constPoly 0) k = - P.getD j (constPoly 0) k := by
  induction P generalizing j with
  | nil => simp [opNeg, List.getD, constPoly]
  | cons a P' ih =>
    cases j with
    | zero => simp [opNeg, List.getD]
    | succ j =>
      simp only [opNeg, List.map_cons, List.getD_cons_succ]
      exact ih j

lemma opScale_getD (c : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opScale c Q).getD j (constPoly 0) k = polyMul c (Q.getD j (constPoly 0)) k := by
  induction Q generalizing j with
  | nil =>
    have hnil : ([] : List (ℕ → ℚ)).getD j (constPoly 0) = constPoly 0 := rfl
    have hc0 : ∀ k', constPoly 0 k' = 0 := fun k' => by simp [constPoly]
    simp only [opScale, List.map_nil, hnil]
    rw [polyMul_zero_right hc0]
    simp [constPoly]
  | cons b Q' ih =>
    cases j with
    | zero => simp [opScale, List.getD]
    | succ j =>
      simp only [opScale, List.map_cons, List.getD_cons_succ]
      exact ih j

lemma map_polyDeriv_getD (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (Q.map polyDeriv).getD j (constPoly 0) k = polyDeriv (Q.getD j (constPoly 0)) k := by
  induction Q generalizing j with
  | nil => simp [List.getD, polyDeriv, constPoly]
  | cons b Q' ih =>
    cases j with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j

lemma opLeftD_getD (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opLeftD Q).getD j (constPoly 0) k =
      polyDeriv (Q.getD j (constPoly 0)) k +
        (if j = 0 then 0 else Q.getD (j - 1) (constPoly 0) k) := by
  simp only [opLeftD, opAdd_getD, map_polyDeriv_getD]
  cases j with
  | zero => simp [List.getD, constPoly]
  | succ j => simp [List.getD_cons_succ]

lemma opEq_refl (P : List (ℕ → ℚ)) : opEq P P := fun _ _ => rfl

lemma opEq_symm {P Q : List (ℕ → ℚ)} (h : opEq P Q) : opEq Q P :=
  fun j k => (h j k).symm

lemma opEq_trans {P Q R : List (ℕ → ℚ)} (h1 : opEq P Q) (h2 : opEq Q R) : opEq P R :=
  fun j k => (h1 j k).trans (h2 j k)

lemma opAdd_congr {P₁ P₂ Q₁ Q₂ : List (ℕ → ℚ)} (hP : opEq P₁ P₂) (hQ : opEq Q₁ Q₂) :
    opEq (opAdd P₁ Q₁) (opAdd P₂ Q₂) := by
  intro j k
  simp only [opAdd_getD, hP j k, hQ j k]

lemma opNeg_congr {P₁ P₂ : List (ℕ → ℚ)} (hP : opEq P₁ P₂) :
    opEq (opNeg P₁) (opNeg P₂) := by
  intro j k
  simp only [opNeg_getD, hP j k]

lemma opScale_congr {c₁ c₂ : ℕ → ℚ} {Q₁ Q₂ : List (ℕ → ℚ)}
    (hc : ∀ k, c₁ k = c₂ k) (hQ : opEq Q₁ Q₂) :
    opEq (opScale c₁ Q₁) (opScale c₂ Q₂) := by
  intro j k
  simp only [opScale_getD]
  exact polyMul_congr hc (fun k' => hQ j k') k

lemma opLeftD_congr {Q₁ Q₂ : List (ℕ → ℚ)} (hQ : opEq Q₁ Q₂) :
    opEq (opLeftD Q₁) (opLeftD Q₂) := by
  intro j k
  simp only [opLeftD_getD]
  have hd : polyDeriv (Q₁.getD j (constPoly 0)) k = polyDeriv (Q₂.getD j (constPoly 0)) k := by
    simp only [polyDeriv, hQ j (k + 1)]
  rw [hd]
  cases j with
  | zero => rfl
  | succ j => simp [hQ j k]

lemma opMul_zero_left {P Q : List (ℕ → ℚ)} (hP : opEq P []) : opEq (opMul P Q) [] := by
  induction P generalizing Q with
  | nil => exact opEq_refl []
  | cons a P' ih =>
    intro j k
    simp only [opMul, opAdd_getD, opScale_getD]
    have ha : ∀ k', a k' = 0 := fun k' => by
      have := hP 0 k'
      simp [List.getD, constPoly] at this
      exact this
    have hP' : opEq P' [] := fun j' k' => by
      simpa [List.getD, constPoly] using hP (j' + 1) k'
    rw [polyMul_zero_left ha, ih (Q := opLeftD Q) hP' j k]
    simp [List.getD, constPoly]

lemma opMul_zero_right {P Q : List (ℕ → ℚ)} (hQ : opEq Q []) : opEq (opMul P Q) [] := by
  induction P generalizing Q with
  | nil => exact opEq_refl []
  | cons a P' ih =>
    intro j k
    simp only [opMul, opAdd_getD, opScale_getD]
    have hq : ∀ k', Q.getD j (constPoly 0) k' = 0 := fun k' => by
      have := hQ j k'
      simp [List.getD, constPoly] at this
      exact this
    have hQD : opEq (opLeftD Q) [] := by
      intro j' k'
      rw [opLeftD_getD]
      have h1 : ∀ k'', Q.getD j' (constPoly 0) k'' = 0 := fun k'' => by
        have := hQ j' k''
        simp [List.getD, constPoly] at this
        exact this
      have h2 : (if j' = 0 then 0 else Q.getD (j' - 1) (constPoly 0) k') = 0 := by
        split_ifs with hj0
        · rfl
        · have := hQ (j' - 1) k'
          simp [List.getD, constPoly] at this
          exact this
      rw [polyDeriv, h1 (k' + 1), mul_zero, h2, add_zero]
      simp [List.getD, constPoly]
    rw [polyMul_zero_right hq, ih (Q := opLeftD Q) hQD j k]
    simp [List.getD, constPoly]

lemma opMul_congr {P₁ P₂ Q₁ Q₂ : List (ℕ → ℚ)} (hP : opEq P₁ P₂) (hQ : opEq Q₁ Q₂) :
    opEq (opMul P₁ Q₁) (opMul P₂ Q₂) := by
  induction P₁ generalizing P₂ Q₁ Q₂ with
  | nil =>
    exact opEq_symm (opMul_zero_left (opEq_symm hP))
  | cons a P₁' ih =>
    cases P₂ with
    | nil => exact opMul_zero_left hP
    | cons b P₂' =>
      simp only [opMul]
      apply opAdd_congr
      · apply opScale_congr
        · intro k
          have := hP 0 k
          simp [List.getD] at this
          exact this
        · exact hQ
      · apply ih
        · intro j k
          have := hP (j + 1) k
          simp [List.getD_cons_succ] at this
          exact this
        · exact opLeftD_congr hQ

lemma mem_iff_getD {α : Type*} (l : List α) (d : α) (f : α) (hf : f ∈ l) :
    ∃ j, f = l.getD j d := by
  induction l with
  | nil => simp at hf
  | cons x xs ih =>
    rcases List.mem_cons.mp hf with rfl | hfx
    · exact ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := ih hfx
      exact ⟨j + 1, by simp [List.getD_cons_succ, hj]⟩

lemma opIsPoly_getD {P : List (ℕ → ℚ)} (hP : opIsPoly P) (j : ℕ) :
    isPoly (P.getD j (constPoly 0)) := by
  rcases list_getD_mem_or_eq P (constPoly 0) j with h | h
  · rw [h]; exact ⟨0, hasDeg_constPoly 0⟩
  · exact hP _ h

lemma opIsPoly_opLeftD {Q : List (ℕ → ℚ)} (hQ : opIsPoly Q) : opIsPoly (opLeftD Q) := by
  intro f hf
  obtain ⟨j, rfl⟩ := mem_iff_getD (opLeftD Q) (constPoly 0) f hf
  have h1 := polyDeriv_isPoly (opIsPoly_getD hQ j)
  have h2 : isPoly (if j = 0 then constPoly 0 else Q.getD (j - 1) (constPoly 0)) := by
    split_ifs
    · exact ⟨0, hasDeg_constPoly 0⟩
    · exact opIsPoly_getD hQ (j - 1)
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  refine ⟨max d₁ d₂, fun k hk => ?_⟩
  rw [opLeftD_getD]
  have a1 := hd₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
  have a2 := hd₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
  split_ifs at a2 with hj0
  · rw [if_pos hj0, a1, add_zero]
  · rw [if_neg hj0, a1, a2, add_zero]

def hasOpDeg (P : List (ℕ → ℚ)) (m : ℕ) : Prop :=
  (∃ k, P.getD m (constPoly 0) k ≠ 0) ∧
    (∀ j, m < j → ∀ k, P.getD j (constPoly 0) k = 0)

lemma exists_opDeg {P : List (ℕ → ℚ)} (hne : ∃ j k, P.getD j (constPoly 0) k ≠ 0) :
    ∃ m, hasOpDeg P m := by
  have hlen : ∀ j, P.length ≤ j → ∀ k, P.getD j (constPoly 0) k = 0 := by
    intro j hj k
    rw [list_getD_of_length_le P (constPoly 0) hj]
    simp [constPoly]
  suffices ∀ d : ℕ, (∀ j, d < j → ∀ k, P.getD j (constPoly 0) k = 0) → ∃ m, hasOpDeg P m by
    exact this P.length (fun j hj k => hlen j (le_of_lt hj) k)
  intro d hd
  induction d with
  | zero =>
    refine ⟨0, ?_, hd⟩
    obtain ⟨j, k, hjk⟩ := hne
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact ⟨k, hjk⟩
    · exact absurd (hd j hpos k) hjk
  | succ d ih =>
    by_cases h : ∀ k, P.getD (d + 1) (constPoly 0) k = 0
    · apply ih
      intro j hj k
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hlt
      · exact h k
      · exact hd j hlt k
    · push_neg at h
      exact ⟨d + 1, h, hd⟩

lemma hasOpDeg_opLeftD {Q : List (ℕ → ℚ)} {n : ℕ} (hQ : hasOpDeg Q n) :
    hasOpDeg (opLeftD Q) (n + 1) := by
  constructor
  · obtain ⟨k, hk⟩ := hQ.1
    refine ⟨k, ?_⟩
    rw [opLeftD_getD]
    have h0 : Q.getD (n + 1) (constPoly 0) (k + 1) = 0 := hQ.2 (n + 1) (Nat.lt_succ_self n) (k + 1)
    dsimp only [polyDeriv]
    rw [h0, mul_zero, zero_add, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    exact hk
  · intro j hj k
    rw [opLeftD_getD]
    have h1 : Q.getD j (constPoly 0) (k + 1) = 0 := hQ.2 j (lt_trans (Nat.lt_succ_self n) hj) (k + 1)
    have hj0 : j ≠ 0 := by omega
    have h2 : Q.getD (j - 1) (constPoly 0) k = 0 := hQ.2 (j - 1) (by omega) k
    simp [polyDeriv, h1, hj0, h2]

lemma hasOpDeg_opMul {P Q : List (ℕ → ℚ)} {m n : ℕ}
    (hpP : opIsPoly P) (hpQ : opIsPoly Q)
    (hP : hasOpDeg P m) (hQ : hasOpDeg Q n) :
    hasOpDeg (opMul P Q) (m + n) := by
  induction P generalizing m Q n with
  | nil =>
    obtain ⟨k, hk⟩ := hP.1
    simp [List.getD, constPoly] at hk
  | cons a P' ih =>
    have haPoly : isPoly a := hpP a (by simp)
    have hP'Poly : opIsPoly P' := fun f hf => hpP f (List.mem_cons_of_mem a hf)
    cases m with
    | zero =>
      have hP'zero : opEq P' [] := by
        intro j k
        have := hP.2 (j + 1) (Nat.zero_lt_succ j) k
        simp [List.getD_cons_succ, List.getD, constPoly] at this ⊢
        exact this
      have hmul0 := opMul_zero_left (Q := opLeftD Q) hP'zero
      have haNe : ∃ k, a k ≠ 0 := by
        obtain ⟨k, hk⟩ := hP.1
        exact ⟨k, by simpa [List.getD] using hk⟩
      have hQnPoly : isPoly (Q.getD n (constPoly 0)) := opIsPoly_getD hpQ n
      simp only [Nat.zero_add]
      constructor
      · obtain ⟨k, hk⟩ := polyMul_ne_zero haPoly hQnPoly haNe hQ.1
        refine ⟨k, ?_⟩
        simp only [opMul, opAdd_getD, opScale_getD]
        have h0 : (opMul P' (opLeftD Q)).getD n (constPoly 0) k = 0 := by
          have := hmul0 n k
          simpa [List.getD, constPoly] using this
        rw [h0, add_zero]
        exact hk
      · intro j hj k
        simp only [opMul, opAdd_getD, opScale_getD]
        have h1 : ∀ k', Q.getD j (constPoly 0) k' = 0 := hQ.2 j hj
        have h2 : (opMul P' (opLeftD Q)).getD j (constPoly 0) k = 0 := by
          have := hmul0 j k
          simpa [List.getD, constPoly] using this
        rw [polyMul_zero_right h1, h2, add_zero]
    | succ m' =>
      have hP'deg : hasOpDeg P' m' := by
        constructor
        · obtain ⟨k, hk⟩ := hP.1
          exact ⟨k, by simpa [List.getD_cons_succ] using hk⟩
        · intro j hj k
          simpa [List.getD_cons_succ] using hP.2 (j + 1) (Nat.succ_lt_succ hj) k
      have ih' := ih hP'Poly (opIsPoly_opLeftD hpQ) hP'deg (hasOpDeg_opLeftD hQ)
      have hm : m' + (n + 1) = m' + 1 + n := by omega
      rw [hm] at ih'
      constructor
      · obtain ⟨k, hk⟩ := ih'.1
        refine ⟨k, ?_⟩
        simp only [opMul, opAdd_getD, opScale_getD]
        have h1 : ∀ k', Q.getD (m' + 1 + n) (constPoly 0) k' = 0 :=
          hQ.2 (m' + 1 + n) (by omega)
        rw [polyMul_zero_right h1, zero_add]
        exact hk
      · intro j hj k
        simp only [opMul, opAdd_getD, opScale_getD]
        have h1 : ∀ k', Q.getD j (constPoly 0) k' = 0 := hQ.2 j (by omega)
        rw [polyMul_zero_right h1, ih'.2 j hj k, add_zero]

lemma part2 (P : List (ℕ → ℚ)) (hP : opIsPoly P) :
    ((∃ Q : List (ℕ → ℚ), opIsPoly Q ∧
        opEq (opMul P Q) [constPoly 1] ∧ opEq (opMul Q P) [constPoly 1]) ↔
      (∃ c : ℚ, c ≠ 0 ∧ opEq P [constPoly c])) := by
  constructor
  · rintro ⟨Q, hQ, hPQ, _⟩
    have hPne : ∃ j k, P.getD j (constPoly 0) k ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : opEq P [] := fun j k => by rw [h j k]; simp [List.getD, constPoly]
      have hz := opMul_zero_left (Q := Q) h0 0 0
      rw [hPQ 0 0] at hz
      simp [List.getD, constPoly] at hz
    have hQne : ∃ j k, Q.getD j (constPoly 0) k ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : opEq Q [] := fun j k => by rw [h j k]; simp [List.getD, constPoly]
      have hz := opMul_zero_right (P := P) h0 0 0
      rw [hPQ 0 0] at hz
      simp [List.getD, constPoly] at hz
    obtain ⟨m, hm⟩ := exists_opDeg hPne
    obtain ⟨n, hn⟩ := exists_opDeg hQne
    have hmul := hasOpDeg_opMul hP hQ hm hn
    obtain ⟨k, hk⟩ := hmul.1
    have hmn : m + n = 0 := by
      by_contra hne
      have heq := hPQ (m + n) k
      have h1 : [constPoly 1].getD (m + n) (constPoly 0) k = 0 := by
        cases hmn' : m + n with
        | zero => exact absurd hmn' hne
        | succ d => simp [List.getD_cons_succ, List.getD, constPoly]
      rw [h1] at heq
      exact hk heq
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm0 hn0
    have hP0 : opEq P [P.getD 0 (constPoly 0)] := by
      intro j k
      cases j with
      | zero => simp [List.getD]
      | succ j =>
        rw [hm.2 (j + 1) (Nat.zero_lt_succ j) k]
        simp [List.getD_cons_succ, List.getD, constPoly]
    have hQ0 : opEq Q [Q.getD 0 (constPoly 0)] := by
      intro j k
      cases j with
      | zero => simp [List.getD]
      | succ j =>
        rw [hn.2 (j + 1) (Nat.zero_lt_succ j) k]
        simp [List.getD_cons_succ, List.getD, constPoly]
    have hmul0 := opEq_trans (opEq_symm (opMul_congr hP0 hQ0)) hPQ
    have hpoly : ∀ k, polyMul (P.getD 0 (constPoly 0)) (Q.getD 0 (constPoly 0)) k = constPoly 1 k := by
      intro k
      have := hmul0 0 k
      simpa [opMul, opAdd, opScale, List.getD, constPoly] using this
    obtain ⟨c, hc, hfc⟩ := polyMul_eq_const_one (opIsPoly_getD hP 0) (opIsPoly_getD hQ 0) hpoly
    refine ⟨c, hc, fun j k => ?_⟩
    cases j with
    | zero => simpa [List.getD] using hfc k
    | succ j =>
      rw [hm.2 (j + 1) (Nat.zero_lt_succ j) k]
      simp [List.getD_cons_succ, List.getD, constPoly]
  · rintro ⟨c, hc, hPc⟩
    refine ⟨[constPoly c⁻¹], ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      rw [hf]
      exact ⟨0, hasDeg_constPoly c⁻¹⟩
    · apply opEq_trans (opMul_congr hPc (opEq_refl _))
      intro j k
      cases j with
      | zero =>
        simp [opMul, opAdd, opScale, List.getD, polyMul_constPoly_left, constPoly, hc]
      | succ j =>
        simp [opMul, opAdd, opScale, List.getD, constPoly]
    · apply opEq_trans (opMul_congr (opEq_refl _) hPc)
      intro j k
      cases j with
      | zero =>
        simp [opMul, opAdd, opScale, List.getD, polyMul_constPoly_left, constPoly, hc]
      | succ j =>
        simp [opMul, opAdd, opScale, List.getD, constPoly]

lemma opMul_const_one_left (Q : List (ℕ → ℚ)) :
    opEq (opMul [constPoly 1] Q) Q := by
  intro j k
  dsimp only [opMul]
  rw [opAdd_getD, opScale_getD, polyMul_constPoly_left, one_mul]
  simp [List.getD, constPoly]

lemma opLeftD_opPowD (n : ℕ) : opEq (opLeftD (opPowD n)) (opPowD (n + 1)) := by
  intro j k
  rw [opLeftD_getD]
  have hderiv : ∀ m j', polyDeriv ((opPowD m).getD j' (constPoly 0)) k = 0 := by
    intro m
    induction m with
    | zero =>
      intro j'
      cases j' with
      | zero => simp [opPowD, List.getD, polyDeriv, constPoly]
      | succ j' => simp [opPowD, List.getD, polyDeriv, constPoly]
    | succ m ih =>
      intro j'
      cases j' with
      | zero => simp [opPowD, List.getD, polyDeriv, constPoly]
      | succ j' => rw [opPowD, List.getD_cons_succ]; exact ih j'
  rw [hderiv n j, zero_add]
  cases j with
  | zero => simp [opPowD, List.getD, constPoly]
  | succ j => simp [opPowD]

def opShift : ℕ → List (ℕ → ℚ) → List (ℕ → ℚ)
  | 0, P => P
  | n + 1, P => constPoly 0 :: opShift n P

lemma opShift_getD (n : ℕ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    (opShift n P).getD j (constPoly 0) k =
      if j < n then 0 else P.getD (j - n) (constPoly 0) k := by
  induction n generalizing j with
  | zero => simp [opShift]
  | succ n ih =>
    cases j with
    | zero => simp [opShift, List.getD, constPoly]
    | succ j =>
      simp only [opShift, List.getD_cons_succ, ih j]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · simp [Nat.succ_sub_succ]

lemma opMul_opPowD_right (P : List (ℕ → ℚ)) (n : ℕ) :
    opEq (opMul P (opPowD n)) (opShift n P) := by
  induction P generalizing n with
  | nil =>
    intro j k
    simp only [opMul, opShift_getD]
    split_ifs <;> simp [List.getD, constPoly]
  | cons a P' ih =>
    intro j k
    simp only [opMul, opAdd_getD, opScale_getD]
    have hscale : polyMul a ((opPowD n).getD j (constPoly 0)) k =
        if j = n then a k else 0 := by
      by_cases hjn : j = n
      · subst hjn
        have h1 : ∀ k', (opPowD j).getD j (constPoly 0) k' = constPoly 1 k' := by
          intro k'
          induction j with
          | zero => simp [opPowD, List.getD]
          | succ j ihj => rw [opPowD, List.getD_cons_succ]; exact ihj
        rw [polyMul_congr (fun _ => rfl) h1, polyMul_constPoly_right]
        simp
      · have h0 : ∀ k', (opPowD n).getD j (constPoly 0) k' = 0 := by
          intro k'
          induction n generalizing j with
          | zero =>
            cases j with
            | zero => contradiction
            | succ j => simp [opPowD, List.getD, constPoly]
          | succ n ihn =>
            cases j with
            | zero => simp [opPowD, List.getD, constPoly]
            | succ j => rw [opPowD, List.getD_cons_succ]; exact ihn j (by omega)
        rw [polyMul_zero_right h0]
        simp [hjn]
    have htail : (opMul P' (opLeftD (opPowD n))).getD j (constPoly 0) k =
        (opShift (n + 1) P').getD j (constPoly 0) k := by
      exact opEq_trans (opMul_congr (opEq_refl P') (opLeftD_opPowD n)) (ih (n + 1)) j k
    rw [hscale, htail, opShift_getD, opShift_getD]
    by_cases hj : j < n
    · have hj1 : j < n + 1 := by omega
      have hjn : j ≠ n := by omega
      simp [hj, hj1, hjn]
    · by_cases hjn : j = n
      · subst hjn
        simp [List.getD]
      · have hj1 : ¬ j < n + 1 := by omega
        have hjs : j - n = (j - (n + 1)) + 1 := by omega
        simp [hj, hj1, hjn, hjs]

lemma opMul_const_one_right (P : List (ℕ → ℚ)) :
    opEq (opMul P [constPoly 1]) P := by
  simpa [opPowD, opShift] using opMul_opPowD_right P 0

lemma opLeftD_opNeg (Q : List (ℕ → ℚ)) :
    opEq (opLeftD (opNeg Q)) (opNeg (opLeftD Q)) := by
  intro j k
  rw [opLeftD_getD, opNeg_getD (opLeftD Q) j k, opLeftD_getD]
  have hd : polyDeriv ((opNeg Q).getD j (constPoly 0)) k =
      - polyDeriv (Q.getD j (constPoly 0)) k := by
    simp [polyDeriv, opNeg_getD]
  rw [hd]
  cases j with
  | zero => simp
  | succ j => simp [opNeg_getD]; ring

lemma opMul_opNeg_left (P Q : List (ℕ → ℚ)) :
    opEq (opMul (opNeg P) Q) (opNeg (opMul P Q)) := by
  induction P generalizing Q with
  | nil =>
    intro j k
    simp [opNeg, opMul, List.getD, constPoly]
  | cons a P' ih =>
    intro j k
    have h1 : polyMul (fun k' => -a k') (Q.getD j (constPoly 0)) k =
        - polyMul a (Q.getD j (constPoly 0)) k := by
      simp only [polyMul]
      clear ih
      suffices ∀ l : List ℕ, ∀ init : ℚ,
          l.foldl (fun acc i => acc + (-a i) * Q.getD j (constPoly 0) (k - i)) (-init) =
          -(l.foldl (fun acc i => acc + a i * Q.getD j (constPoly 0) (k - i)) init) by
        simpa using this (List.range (k + 1)) 0
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x xs ihl =>
        intro init
        simp only [List.foldl_cons]
        have heq : -init + (-a x) * Q.getD j (constPoly 0) (k - x) =
            -(init + a x * Q.getD j (constPoly 0) (k - x)) := by ring
        rw [heq]
        exact ihl _
    have h2 := ih (opLeftD Q) j k
    rw [opNeg_getD] at h2
    rw [show opNeg (a :: P') = (fun k' => -a k') :: opNeg P' from rfl]
    rw [opMul, opAdd_getD, opScale_getD, h1, h2]
    rw [opNeg_getD, opMul, opAdd_getD, opScale_getD]
    ring

lemma opMul_opNeg_right (P Q : List (ℕ → ℚ)) :
    opEq (opMul P (opNeg Q)) (opNeg (opMul P Q)) := by
  induction P generalizing Q with
  | nil =>
    intro j k
    simp [opMul, opNeg, List.getD, constPoly]
  | cons a P' ih =>
    intro j k
    simp only [opMul, opAdd_getD, opScale_getD, opNeg_getD]
    have h1 : polyMul a ((opNeg Q).getD j (constPoly 0)) k =
        - polyMul a (Q.getD j (constPoly 0)) k := by
      simp only [polyMul]
      suffices ∀ l : List ℕ, ∀ init : ℚ,
          l.foldl (fun acc i => acc + a i * (opNeg Q).getD j (constPoly 0) (k - i)) (-init) =
          -(l.foldl (fun acc i => acc + a i * Q.getD j (constPoly 0) (k - i)) init) by
        simpa using this (List.range (k + 1)) 0
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x xs ihl =>
        intro init
        simp only [List.foldl_cons]
        have heq : -init + a x * (opNeg Q).getD j (constPoly 0) (k - x) =
            -(init + a x * Q.getD j (constPoly 0) (k - x)) := by
          rw [opNeg_getD]; ring
        rw [heq]
        exact ihl _
    have h2 : (opMul P' (opLeftD (opNeg Q))).getD j (constPoly 0) k =
        - (opMul P' (opLeftD Q)).getD j (constPoly 0) k := by
      have hc := opMul_congr (opEq_refl P') (opLeftD_opNeg Q) j k
      rw [hc, ih (opLeftD Q) j k, opNeg_getD]
    rw [h1, h2]
    ring

lemma part3a (N : ℕ) :
    opMat2IsId (opMat2Mul [constPoly 1] (opPowD N) [] [constPoly 1]
      [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]) ∧
    opMat2IsId (opMat2Mul [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]
      [constPoly 1] (opPowD N) [] [constPoly 1]) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_const_one_left, opMul_zero_right (opEq_refl _) j k]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_const_one_left, opMul_const_one_right, opNeg_getD, neg_add_cancel]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_zero_left (opEq_refl _) j k, opMul_const_one_left [] j k]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_zero_left (opEq_refl _) j k, opMul_const_one_left [constPoly 1] j k]
      simp [List.getD, constPoly]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_const_one_left, opMul_zero_right (opEq_refl _) j k]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_const_one_left, opMul_opNeg_left, opNeg_getD,
        opMul_const_one_right (opPowD N) j k, add_neg_cancel]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_zero_left (opEq_refl _) j k, opMul_const_one_left [] j k]
      simp [List.getD, constPoly]
    · intro j k
      simp only [opMat2Mul, opAdd_getD]
      rw [opMul_zero_left (opEq_refl _) j k, opMul_const_one_left [constPoly 1] j k]
      simp [List.getD, constPoly]

def opHasDeg (L D : ℕ) (P : List (ℕ → ℚ)) : Prop :=
  P.length ≤ L ∧ ∀ f ∈ P, hasDeg D f

lemma opHasDeg_mono {L₁ L₂ D₁ D₂ : ℕ} (hL : L₁ ≤ L₂) (hD : D₁ ≤ D₂)
    {P : List (ℕ → ℚ)} (hP : opHasDeg L₁ D₁ P) : opHasDeg L₂ D₂ P :=
  ⟨le_trans hP.1 hL, fun f hf => hasDeg_mono hD (hP.2 f hf)⟩

lemma opHasDeg_nil : opHasDeg 0 0 [] := ⟨le_rfl, fun _ h => by simp at h⟩

lemma opHasDeg_cons {d L D : ℕ} {a : ℕ → ℚ} {P : List (ℕ → ℚ)}
    (ha : hasDeg d a) (hP : opHasDeg L D P) :
    opHasDeg (L + 1) (max d D) (a :: P) := by
  refine ⟨Nat.succ_le_succ hP.1, fun f hf => ?_⟩
  rcases List.mem_cons.mp hf with rfl | hfP
  · exact hasDeg_mono (le_max_left _ _) ha
  · exact hasDeg_mono (le_max_right _ _) (hP.2 f hfP)

lemma opHasDeg_getD_ge {L D : ℕ} {P : List (ℕ → ℚ)} (hP : opHasDeg L D P)
    {j : ℕ} (hj : L ≤ j) (k : ℕ) : P.getD j (constPoly 0) k = 0 := by
  rw [list_getD_of_length_le P (constPoly 0) (le_trans hP.1 hj)]
  simp [constPoly]

lemma opHasDeg_getD_deg {L D : ℕ} {P : List (ℕ → ℚ)} (hP : opHasDeg L D P)
    (j : ℕ) {k : ℕ} (hk : D < k) : P.getD j (constPoly 0) k = 0 := by
  rcases list_getD_mem_or_eq P (constPoly 0) j with h | h
  · rw [h]; exact hasDeg_mono (Nat.zero_le D) (hasDeg_constPoly 0) k hk
  · exact hP.2 _ h k hk

lemma opHasDeg_opAdd {L₁ L₂ D₁ D₂ : ℕ} {P Q : List (ℕ → ℚ)}
    (hP : opHasDeg L₁ D₁ P) (hQ : opHasDeg L₂ D₂ Q) :
    opHasDeg (max L₁ L₂) (max D₁ D₂) (opAdd P Q) := by
  induction P generalizing L₁ L₂ Q with
  | nil =>
    cases Q with
    | nil => simpa [opAdd] using opHasDeg_mono (Nat.zero_le _) (Nat.zero_le _) opHasDeg_nil
    | cons b Q' =>
      simpa [opAdd] using opHasDeg_mono (le_max_right _ _) (le_max_right _ _) hQ
  | cons a P' ih =>
    cases Q with
    | nil =>
      simpa [opAdd] using opHasDeg_mono (le_max_left _ _) (le_max_left _ _) hP
    | cons b Q' =>
      have hP' : opHasDeg (L₁ - 1) D₁ P' :=
        ⟨by have := hP.1; simp at this; omega, fun f hf => hP.2 f (List.mem_cons_of_mem a hf)⟩
      have hQ' : opHasDeg (L₂ - 1) D₂ Q' :=
        ⟨by have := hQ.1; simp at this; omega, fun f hf => hQ.2 f (List.mem_cons_of_mem b hf)⟩
      have ha : hasDeg D₁ a := hP.2 a (by simp)
      have hb : hasDeg D₂ b := hQ.2 b (by simp)
      have hcons := opHasDeg_cons (hasDeg_polyAdd ha hb) (ih hP' hQ')
      have hLlen : max (L₁ - 1) (L₂ - 1) + 1 ≤ max L₁ L₂ := by
        have h1 : 1 ≤ L₁ := by have := hP.1; simp at this; omega
        have h2 : 1 ≤ L₂ := by have := hQ.1; simp at this; omega
        omega
      simpa [opAdd] using opHasDeg_mono hLlen (by omega) hcons

lemma opHasDeg_opNeg {L D : ℕ} {P : List (ℕ → ℚ)} (hP : opHasDeg L D P) :
    opHasDeg L D (opNeg P) := by
  refine ⟨?_, fun f hf => ?_⟩
  · simpa [opNeg] using hP.1
  · simp only [opNeg, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hasDeg_neg (hP.2 g hg)

lemma opHasDeg_opScale {d L D : ℕ} {c : ℕ → ℚ} {Q : List (ℕ → ℚ)}
    (hc : hasDeg d c) (hQ : opHasDeg L D Q) :
    opHasDeg L (d + D) (opScale c Q) := by
  refine ⟨?_, fun f hf => ?_⟩
  · simpa [opScale] using hQ.1
  · simp only [opScale, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hasDeg_polyMul hc (hQ.2 g hg)

lemma opHasDeg_opLeftD {L D : ℕ} {Q : List (ℕ → ℚ)} (hQ : opHasDeg L D Q) :
    opHasDeg (L + 1) D (opLeftD Q) := by
  have h1 : opHasDeg L D (Q.map polyDeriv) := by
    refine ⟨by simpa using hQ.1, fun f hf => ?_⟩
    simp only [List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hasDeg_polyDeriv (hQ.2 g hg)
  have h2 : opHasDeg (L + 1) D (constPoly 0 :: Q) := by
    simpa using opHasDeg_cons (hasDeg_constPoly 0) hQ
  simpa [opLeftD] using opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd h1 h2)

lemma opHasDeg_opMul {L₁ L₂ D₁ D₂ : ℕ} {P Q : List (ℕ → ℚ)}
    (hP : opHasDeg L₁ D₁ P) (hQ : opHasDeg L₂ D₂ Q) :
    opHasDeg (L₁ + L₂) (D₁ + D₂) (opMul P Q) := by
  induction P generalizing L₁ L₂ Q with
  | nil =>
    exact opHasDeg_mono (Nat.zero_le _) (Nat.zero_le _) opHasDeg_nil
  | cons a P' ih =>
    have ha : hasDeg D₁ a := hP.2 a (by simp)
    have hP' : opHasDeg (L₁ - 1) D₁ P' :=
      ⟨by have := hP.1; simp at this; omega, fun f hf => hP.2 f (List.mem_cons_of_mem a hf)⟩
    have h1 : opHasDeg L₂ (D₁ + D₂) (opScale a Q) := opHasDeg_opScale ha hQ
    have h2 := ih hP' (opHasDeg_opLeftD hQ)
    have hL : 1 ≤ L₁ := by have := hP.1; simp at this; omega
    simpa [opMul] using opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd h1 h2)

lemma opHasDeg_commOpMul {L₁ L₂ D₁ D₂ : ℕ} {P Q : List (ℕ → ℚ)}
    (hP : opHasDeg L₁ D₁ P) (hQ : opHasDeg L₂ D₂ Q) :
    opHasDeg (L₁ + L₂) (D₁ + D₂) (commOpMul P Q) := by
  induction P generalizing L₁ Q with
  | nil =>
    exact opHasDeg_mono (Nat.zero_le _) (Nat.zero_le _) opHasDeg_nil
  | cons a P' ih =>
    have ha : hasDeg D₁ a := hP.2 a (by simp)
    have hP' : opHasDeg (L₁ - 1) D₁ P' :=
      ⟨by have := hP.1; simp at this; omega, fun f hf => hP.2 f (List.mem_cons_of_mem a hf)⟩
    have h1 : opHasDeg L₂ (D₁ + D₂) (opScale a Q) := opHasDeg_opScale ha hQ
    have h2' := ih hP' hQ
    have h2 : opHasDeg (L₁ - 1 + L₂ + 1) (D₁ + D₂) (constPoly 0 :: commOpMul P' Q) := by
      simpa using opHasDeg_cons (hasDeg_constPoly 0) h2'
    have hL : 1 ≤ L₁ := by have := hP.1; simp at this; omega
    simpa [commOpMul] using opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd h1 h2)

lemma opEq_of_bounded {P Q : List (ℕ → ℚ)} {L D : ℕ}
    (hP : opHasDeg L D P) (hQ : opHasDeg L D Q)
    (h : ∀ j : Fin L, ∀ k : Fin (D + 1),
      P.getD j.val (constPoly 0) k.val = Q.getD j.val (constPoly 0) k.val) :
    opEq P Q := by
  intro j k
  by_cases hj : j < L
  · by_cases hk : k < D + 1
    · exact h ⟨j, hj⟩ ⟨k, hk⟩
    · have hk' : D < k := by omega
      rw [opHasDeg_getD_deg hP j hk', opHasDeg_getD_deg hQ j hk']
  · have hj' : L ≤ j := by omega
    rw [opHasDeg_getD_ge hP hj' k, opHasDeg_getD_ge hQ hj' k]

section Check

@[local simp] lemma ck_constPoly (c : ℚ) (k : ℕ) : constPoly c k = if k = 0 then c else 0 := rfl
@[local simp] lemma ck_monomPoly (n : ℕ) (c : ℚ) (k : ℕ) : monomPoly n c k = if k = n then c else 0 := rfl
@[local simp] lemma ck_polyAdd (f g : ℕ → ℚ) (k : ℕ) : polyAdd f g k = f k + g k := rfl
@[local simp] lemma ck_polyDeriv (f : ℕ → ℚ) (k : ℕ) : polyDeriv f k = ((k + 1 : ℕ) : ℚ) * f (k + 1) := rfl
@[local simp] lemma ck_opAdd_nil_l (Q : List (ℕ → ℚ)) : opAdd [] Q = Q := rfl
@[local simp] lemma ck_opAdd_nil_r (P : List (ℕ → ℚ)) : opAdd P [] = P := by cases P <;> rfl
@[local simp] lemma ck_opAdd_cons (a b : ℕ → ℚ) (P Q : List (ℕ → ℚ)) :
    opAdd (a :: P) (b :: Q) = polyAdd a b :: opAdd P Q := rfl
@[local simp] lemma ck_opNeg (P : List (ℕ → ℚ)) : opNeg P = P.map (fun f k => -f k) := rfl
@[local simp] lemma ck_opScale (c : ℕ → ℚ) (Q : List (ℕ → ℚ)) : opScale c Q = Q.map (polyMul c) := rfl
@[local simp] lemma ck_opLeftD (Q : List (ℕ → ℚ)) : opLeftD Q = opAdd (Q.map polyDeriv) (constPoly 0 :: Q) := rfl
@[local simp] lemma ck_opMul_nil (Q : List (ℕ → ℚ)) : opMul [] Q = [] := rfl
@[local simp] lemma ck_opMul_cons (a : ℕ → ℚ) (P Q : List (ℕ → ℚ)) :
    opMul (a :: P) Q = opAdd (opScale a Q) (opMul P (opLeftD Q)) := rfl
@[local simp] lemma ck_commOpMul_nil (Q : List (ℕ → ℚ)) : commOpMul [] Q = [] := rfl
@[local simp] lemma ck_commOpMul_cons (a : ℕ → ℚ) (P Q : List (ℕ → ℚ)) :
    commOpMul (a :: P) Q = opAdd (opScale a Q) (constPoly 0 :: commOpMul P Q) := rfl

@[local simp] lemma ck_getD_0 {α : Type*} (l : List α) (d : α) :
    l.getD 0 d = match l with | [] => d | a :: _ => a := by cases l <;> rfl
@[local simp] lemma ck_getD_1 {α : Type*} (l : List α) (d : α) :
    l.getD 1 d = match l with | _ :: b :: _ => b | _ => d := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
@[local simp] lemma ck_getD_2 {α : Type*} (l : List α) (d : α) :
    l.getD 2 d = match l with | _ :: _ :: c :: _ => c | _ => d := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl
@[local simp] lemma ck_getD_3 {α : Type*} (l : List α) (d : α) :
    l.getD 3 d = match l with | _ :: _ :: _ :: e :: _ => e | _ => d := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩ <;> rfl

@[local simp] lemma ck_polyMul_0 (f g : ℕ → ℚ) : polyMul f g 0 = f 0 * g 0 := by
  dsimp [polyMul]; simp
@[local simp] lemma ck_polyMul_1 (f g : ℕ → ℚ) : polyMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  dsimp [polyMul]; rw [show List.range 2 = [0, 1] from rfl]; simp
@[local simp] lemma ck_polyMul_2 (f g : ℕ → ℚ) :
    polyMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  dsimp [polyMul]; rw [show List.range 3 = [0, 1, 2] from rfl]; simp
@[local simp] lemma ck_polyMul_3 (f g : ℕ → ℚ) :
    polyMul f g 3 = f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 := by
  dsimp [polyMul]; rw [show List.range 4 = [0, 1, 2, 3] from rfl]; simp
@[local simp] lemma ck_polyMul_4 (f g : ℕ → ℚ) :
    polyMul f g 4 = f 0 * g 4 + f 1 * g 3 + f 2 * g 2 + f 3 * g 1 + f 4 * g 0 := by
  dsimp [polyMul]; rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl]; simp

lemma part3b :
    (let p11 := [polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1]
     let p12 := [constPoly 0, constPoly 1]
     let p21 := [monomPoly 2 1]
     let p22 := [constPoly 1]
     let inv11 := [constPoly 1]
     let inv12 := opNeg [constPoly 0, constPoly 1]
     let inv21 := opNeg [monomPoly 2 1]
     let inv22 := [constPoly 1, monomPoly 2 1]
     opMat2IsId (opMat2Mul p11 p12 p21 p22 inv11 inv12 inv21 inv22) ∧
     opMat2IsId (opMat2Mul inv11 inv12 inv21 inv22 p11 p12 p21 p22) ∧
     opEq (commDet2 p11 p12 p21 p22) [polyAdd (constPoly 1) (monomPoly 1 2)] ∧
     ¬ ∃ g : ℕ → ℚ, isPoly g ∧
         ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g k = constPoly 1 k) := by
  intro p11 p12 p21 p22 inv11 inv12 inv21 inv22
  have hp11 : opHasDeg 2 2 p11 :=
    opHasDeg_mono (by omega) (by omega)
      (opHasDeg_cons (hasDeg_polyAdd (hasDeg_constPoly 1) (hasDeg_monomPoly 1 2))
        (opHasDeg_cons (hasDeg_monomPoly 2 1) opHasDeg_nil))
  have hp12 : opHasDeg 2 0 p12 :=
    opHasDeg_mono (by omega) (by omega)
      (opHasDeg_cons (hasDeg_constPoly 0) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil))
  have hp21 : opHasDeg 1 2 p21 :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_monomPoly 2 1) opHasDeg_nil)
  have hp22 : opHasDeg 1 0 p22 :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil)
  have hi11 : opHasDeg 1 0 inv11 := hp22
  have hi12 : opHasDeg 2 0 inv12 := opHasDeg_opNeg hp12
  have hi21 : opHasDeg 1 2 inv21 := opHasDeg_opNeg hp21
  have hi22 : opHasDeg 2 2 inv22 :=
    opHasDeg_mono (by omega) (by omega)
      (opHasDeg_cons (hasDeg_constPoly 1) (opHasDeg_cons (hasDeg_monomPoly 2 1) opHasDeg_nil))
  have h1 : opHasDeg 4 4 [constPoly 1] :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil)
  have h0 : opHasDeg 4 4 [] := opHasDeg_mono (by omega) (by omega) opHasDeg_nil
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hp11 hi11) (opHasDeg_opMul hp12 hi21)))
      h1
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [p11, p12, inv11, inv21] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hp11 hi12) (opHasDeg_opMul hp12 hi22)))
      h0
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [p11, p12, inv12, inv22] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hp21 hi11) (opHasDeg_opMul hp22 hi21)))
      h0
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [p21, p22, inv11, inv21] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hp21 hi12) (opHasDeg_opMul hp22 hi22)))
      h1
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [p21, p22, inv12, inv22] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hi11 hp11) (opHasDeg_opMul hi12 hp21)))
      h1
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [inv11, inv12, p11, p21] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hi11 hp12) (opHasDeg_opMul hi12 hp22)))
      h0
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [inv11, inv12, p12, p22] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hi21 hp11) (opHasDeg_opMul hi22 hp21)))
      h0
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [inv21, inv22, p11, p21] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega) (opHasDeg_opAdd (opHasDeg_opMul hi21 hp12) (opHasDeg_opMul hi22 hp22)))
      h1
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [inv21, inv22, p12, p22] <;> simp
  · apply opEq_of_bounded (L := 4) (D := 4)
      (opHasDeg_mono (by omega) (by omega)
        (opHasDeg_opAdd (opHasDeg_commOpMul hp11 hp22) (opHasDeg_opNeg (opHasDeg_commOpMul hp12 hp21))))
      (opHasDeg_mono (by omega) (by omega)
        (opHasDeg_cons (hasDeg_polyAdd (hasDeg_constPoly 1) (hasDeg_monomPoly 1 2)) opHasDeg_nil))
    intro j k; fin_cases j <;> fin_cases k <;> dsimp only [p11, p12, p21, p22] <;> simp
  · rintro ⟨g, hgPoly, hmul⟩
    have hfPoly : isPoly (polyAdd (constPoly 1) (monomPoly 1 2)) :=
      ⟨1, hasDeg_polyAdd (hasDeg_constPoly 1) (hasDeg_monomPoly 1 2)⟩
    obtain ⟨c, _, hc⟩ := polyMul_eq_const_one hfPoly hgPoly hmul
    have h1 := hc 1
    simp [polyAdd, constPoly, monomPoly] at h1

lemma part3c_det :
    (let q11 := [constPoly 1, monomPoly 2 1]
     let q12 := [constPoly 0, constPoly 1]
     let q21 := [monomPoly 2 1]
     let q22 := [constPoly 1]
     opEq (commDet2 q11 q12 q21 q22) [constPoly 1]) := by
  intro q11 q12 q21 q22
  have hq11 : opHasDeg 2 2 q11 :=
    opHasDeg_mono (by omega) (by omega)
      (opHasDeg_cons (hasDeg_constPoly 1) (opHasDeg_cons (hasDeg_monomPoly 2 1) opHasDeg_nil))
  have hq12 : opHasDeg 2 0 q12 :=
    opHasDeg_mono (by omega) (by omega)
      (opHasDeg_cons (hasDeg_constPoly 0) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil))
  have hq21 : opHasDeg 1 2 q21 :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_monomPoly 2 1) opHasDeg_nil)
  have hq22 : opHasDeg 1 0 q22 :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil)
  have h1 : opHasDeg 4 4 [constPoly 1] :=
    opHasDeg_mono (by omega) (by omega) (opHasDeg_cons (hasDeg_constPoly 1) opHasDeg_nil)
  apply opEq_of_bounded (L := 4) (D := 4)
    (opHasDeg_mono (by omega) (by omega)
      (opHasDeg_opAdd (opHasDeg_commOpMul hq11 hq22) (opHasDeg_opNeg (opHasDeg_commOpMul hq12 hq21))))
    h1
  intro j k; fin_cases j <;> fin_cases k <;> dsimp only [q11, q12, q21, q22] <;> simp

end Check

lemma polyMul_monomPoly_two (f : ℕ → ℚ) (k : ℕ) :
    polyMul (monomPoly 2 1) f k = if k < 2 then 0 else f (k - 2) := by
  simp only [polyMul]
  by_cases hk : k < 2
  · rw [if_pos hk]
    apply foldl_add_zero_rat
    intro i hi
    have hi' : i ≠ 2 := by
      have := List.mem_range.mp hi
      omega
    simp [monomPoly, hi']
  · rw [if_neg hk]
    have h2 : 2 ∈ List.range (k + 1) := List.mem_range.mpr (by omega)
    have hz : ∀ x ∈ List.range (k + 1), x ≠ 2 → monomPoly 2 1 x * f (k - x) = 0 := by
      intro x _ hx
      simp [monomPoly, hx]
    rw [foldl_add_eq_single_rat h2 List.nodup_range hz 0, zero_add]
    simp [monomPoly]

lemma part3c :
    (let q11 := [constPoly 1, monomPoly 2 1]
     let q12 := [constPoly 0, constPoly 1]
     let q21 := [monomPoly 2 1]
     let q22 := [constPoly 1]
     opEq (commDet2 q11 q12 q21 q22) [constPoly 1] ∧
     ¬ ∃ R11 R12 R21 R22 : List (ℕ → ℚ),
         opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
         opMat2IsId (opMat2Mul q11 q12 q21 q22 R11 R12 R21 R22)) := by
  intro q11 q12 q21 q22
  constructor
  · exact part3c_det
  · rintro ⟨R11, R12, R21, R22, hR11, _, _, _, hid⟩
    rcases hid with ⟨h11, _, h21, _⟩
    let r : ℕ → ℚ := R11.getD 0 (constPoly 0)
    have hrPoly : isPoly r := opIsPoly_getD hR11 0
    have hnil0 : ∀ k, ([] : List (ℕ → ℚ)).getD 0 (constPoly 0) k = 0 := by
      intro k; simp [List.getD, constPoly]
    have hR21_0 : ∀ k, R21.getD 0 (constPoly 0) k = - polyMul (monomPoly 2 1) r k := by
      intro k
      have hk := h21 0 k
      dsimp only [opMat2Mul] at hk
      rw [opAdd_getD] at hk
      have hq21 : (opMul q21 R11).getD 0 (constPoly 0) k = polyMul (monomPoly 2 1) r k := by
        dsimp only [q21, opMul]
        rw [opAdd_getD, opScale_getD, hnil0, add_zero]
      have hq22 : (opMul q22 R21).getD 0 (constPoly 0) k = R21.getD 0 (constPoly 0) k := by
        dsimp only [q22, opMul]
        rw [opAdd_getD, opScale_getD, polyMul_constPoly_left, one_mul, hnil0, add_zero]
      rw [hq21, hq22, hnil0] at hk
      linarith
    have hrec : ∀ k, r k + polyMul (monomPoly 2 1) (polyDeriv r) k +
        polyDeriv (R21.getD 0 (constPoly 0)) k = constPoly 1 k := by
      intro k
      have hk := h11 0 k
      dsimp only [opMat2Mul] at hk
      rw [opAdd_getD] at hk
      have hq11 : (opMul q11 R11).getD 0 (constPoly 0) k =
          r k + polyMul (monomPoly 2 1) (polyDeriv r) k := by
        dsimp only [q11, opMul]
        rw [opAdd_getD, opScale_getD, polyMul_constPoly_left, one_mul,
          opAdd_getD, opScale_getD, hnil0, add_zero]
        have hd : ∀ k', (opLeftD R11).getD 0 (constPoly 0) k' = polyDeriv r k' := by
          intro k'; rw [opLeftD_getD]; simp [r]
        rw [polyMul_congr (fun _ => rfl) hd]
      have hq12 : (opMul q12 R21).getD 0 (constPoly 0) k =
          polyDeriv (R21.getD 0 (constPoly 0)) k := by
        dsimp only [q12, opMul]
        rw [opAdd_getD, opScale_getD, polyMul_constPoly_left, zero_mul, zero_add,
          opAdd_getD, opScale_getD, polyMul_constPoly_left, one_mul, hnil0, add_zero, opLeftD_getD]
        simp
      have h1k : [constPoly 1].getD 0 (constPoly 0) k = constPoly 1 k := rfl
      rw [hq11, hq12, h1k] at hk
      exact hk
    have hr0 : r 0 = 1 := by
      have h0 := hrec 0
      simp only [polyMul_monomPoly_two, polyDeriv, hR21_0] at h0
      norm_num [constPoly] at h0
      exact h0
    have hr_succ : ∀ k, r (k + 1) = 2 * r k := by
      intro k
      have hk := hrec (k + 1)
      simp only [polyDeriv, hR21_0, polyMul_monomPoly_two] at hk
      cases k with
      | zero =>
        norm_num [constPoly] at hk
        linarith
      | succ n =>
        have hc : constPoly 1 (n + 2) = 0 := by simp [constPoly]
        rw [hc] at hk
        have hlt1 : ¬ (n + 2 < 2) := by omega
        have hlt2 : ¬ (n + 3 < 2) := by omega
        simp only [hlt1, hlt2, ↓reduceIte] at hk
        have hsub1 : n + 2 - 2 = n := by omega
        have hsub2 : n + 3 - 2 = n + 1 := by omega
        rw [hsub1, hsub2] at hk
        push_cast at hk
        linarith
    have hr_pow : ∀ k, r k = (2 : ℚ) ^ k := by
      intro k
      induction k with
      | zero => exact hr0
      | succ k ih => rw [hr_succ k, ih, pow_succ']
    obtain ⟨d, hd⟩ := hrPoly
    have h0 := hd (d + 1) (Nat.lt_succ_self d)
    rw [hr_pow (d + 1)] at h0
    have hne : (2 : ℚ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (by norm_num)
    exact hne h0

lemma part4b (a₀ h : (ℕ → Fin 3 → ℝ) → ℝ) (ha : ∀ p, a₀ p ≠ 0) :
    ¬ (∀ u v w : ℝ,
        HasDerivAt (fun u' => h (solCurve u' v w)) (-w * a₀ (solCurve u v w)) u ∧
        HasDerivAt (fun v' => h (solCurve u v' w)) (a₀ (solCurve u v w)) v ∧
        HasDerivAt (fun w' => h (solCurve u v w')) 0 w) := by
  intro H
  have hconst : ∀ u' : ℝ, h (solCurve u' 0 1) = h (solCurve u' 0 0) := by
    intro u'
    have hf : Differentiable ℝ (fun w' => h (solCurve u' 0 w')) :=
      fun w' => (H u' 0 w').2.2.differentiableAt
    have hf' : ∀ w' : ℝ, deriv (fun w' => h (solCurve u' 0 w')) w' = 0 :=
      fun w' => (H u' 0 w').2.2.deriv
    exact is_const_of_deriv_eq_zero hf hf' 1 0
  have hd0 : HasDerivAt (fun u' => h (solCurve u' 0 0)) (-0 * a₀ (solCurve 0 0 0)) 0 :=
    (H 0 0 0).1
  have hd1 : HasDerivAt (fun u' => h (solCurve u' 0 1)) (-1 * a₀ (solCurve 0 0 1)) 0 :=
    (H 0 0 1).1
  have hfun : (fun u' => h (solCurve u' 0 1)) = (fun u' => h (solCurve u' 0 0)) :=
    funext hconst
  rw [hfun] at hd1
  have heq := hd1.unique hd0
  have ha0 : a₀ (solCurve 0 0 1) = 0 := by linarith
  exact ha (solCurve 0 0 1) ha0

end OMA.P_mo_180458

theorem OMA.solution : type_of% @OMA.S_mo_180458.main := by
  refine ⟨⟨OMA.P_mo_180458.part1a, OMA.P_mo_180458.part1b, ?_⟩,
    OMA.P_mo_180458.part2,
    ⟨OMA.P_mo_180458.part3a, OMA.P_mo_180458.part3b, OMA.P_mo_180458.part3c⟩,
    ⟨?_, OMA.P_mo_180458.part4b⟩,
    ⟨?_, ?_⟩⟩
  · intro c₁ c₂ h₁ h₂
    constructor <;> linarith
  · intro a₀ ha
    exact mul_ne_zero ha ha
  · intro a11 a12 a21 a22 hdet
    by_cases ha11 : a11 = 0
    · right
      apply mul_ne_zero _ hdet
      intro ha21
      apply hdet
      rw [ha11, ha21]
      ring
    · left
      exact mul_ne_zero ha11 hdet
  · intro h1 h2 x1 x2 x3 dx2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [h1] using (hasDerivAt_id' x1).add_const (x3 * dx2)
    · simpa [h1] using hasDerivAt_const x2 (x1 + x3 * dx2)
    · simpa [h1] using ((hasDerivAt_id' x3).mul_const dx2).const_add x1
    · simpa [h1] using ((hasDerivAt_id' dx2).const_mul x3).const_add x1
    · simpa [h2] using hasDerivAt_const x1 x2
    · simpa [h2] using hasDerivAt_id' x2
    · simpa [h2] using hasDerivAt_const x3 x2
    · simpa [h2] using hasDerivAt_const dx2 x2
