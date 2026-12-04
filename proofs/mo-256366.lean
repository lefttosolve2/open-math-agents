import OMAStatements.S_mo_256366

open Matrix

namespace OMA.X_mo_256366

open OMA.S_mo_256366

private theorem input_iff (p β : ℝ) (a : ℤ) :
    Inputs p β a ↔ ⌊β * p⌋ + 1 ≤ a ∧ a ≤ ⌈p⌉ - 1 := by
  unfold Inputs
  rw [← Int.floor_lt, ← Int.lt_ceil]
  omega

private theorem input_pos {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) {a : ℤ}
    (ha : Inputs p β a) : 0 < a := by
  have h : 0 < (a : ℝ) := (mul_pos hβ hp).trans ha.1
  exact_mod_cast h

private theorem bound_pos {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) {a : ℤ}
    (ha : Inputs p β a) : 1 ≤ ⌊Real.sqrt p⌋ := by
  have h : 1 ≤ a := by have := input_pos hp hβ ha; omega
  have hp' : (1 : ℝ) ≤ p := (by exact_mod_cast h : (1 : ℝ) ≤ (a : ℝ)).trans ha.2.le
  apply Int.le_floor.mpr
  norm_num
  simpa using Real.sqrt_le_sqrt hp'

private theorem all_orders_bound {n : ℕ} {p β : ℝ} (h : AllOrders n p β)
    {a : ℤ} (ha : Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ := by
  rcases h with ⟨A, i, b, _, h⟩
  let r : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let c : Fin 1 ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩
  have hb := h a ha 1 Nat.one_pos r c
  rw [det_fin_one] at hb
  change |Function.update b i a i| ≤ _ at hb
  simpa using hb

private theorem full_one_bound {p β : ℝ} (h : Full 1 p β)
    {a : ℤ} (ha : Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ := by
  rcases h with ⟨A, i, b, _, h⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [det_fin_one, updateCol] using (h a ha).2 0

private theorem width_bound {n : ℕ} {p β : ℝ} (h : Full n p β)
    {l u : ℤ} (hl : Inputs p β l) (hu : Inputs p β u) (hle : l ≤ u) :
    u - l ≤ 2 * ⌊Real.sqrt p⌋ := by
  classical
  rcases h with ⟨A, i, b, hdet, hb⟩
  let e : Fin n → ℤ := Pi.single i 1
  obtain ⟨j, hj⟩ : ∃ j, A.cramer e j ≠ 0 := by
    by_contra! hzero
    have hz : A.cramer e = 0 := funext hzero
    have hC := A.mulVec_cramer e
    rw [hz, mulVec_zero] at hC
    exact hdet (by simpa [e, Pi.smul_apply] using (congrFun hC i).symm)
  let v (a : ℤ) := Function.update b i a
  have hv : v u - v l = (u - l) • e := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [v, e, Pi.sub_apply, Pi.smul_apply]
    · simp [v, e, hji, Function.update_of_ne, Pi.sub_apply, Pi.smul_apply]
  have heq : A.cramer (v u) j - A.cramer (v l) j = (u - l) * A.cramer e j := by
    simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun z => A.cramer z j) hv
  have hbu : |A.cramer (v u) j| ≤ ⌊Real.sqrt p⌋ := (hb u hu).2 j
  have hbl : |A.cramer (v l) j| ≤ ⌊Real.sqrt p⌋ := (hb l hl).2 j
  have hj' : 1 ≤ |A.cramer e j| := by have := abs_pos.mpr hj; omega
  calc
    u - l ≤ (u - l) * |A.cramer e j| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hle)
    _ = |A.cramer (v u) j - A.cramer (v l) j| := by
      rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    _ ≤ 2 * ⌊Real.sqrt p⌋ := by
      have h₁ := abs_le.mp hbu
      have h₂ := abs_le.mp hbl
      exact abs_le.mpr ⟨by omega, by omega⟩

private theorem all_orders_one {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hB : ∀ a, Inputs p β a → |a| ≤ ⌊Real.sqrt p⌋) : AllOrders 1 p β := by
  refine ⟨1, 0, 0, by simp, ?_⟩
  intro a ha k hk r c
  have hk' : k ≤ 1 := by
    simpa using Fintype.card_le_of_injective r r.injective
  have he : k = 1 := by omega
  subst k
  rw [det_fin_one]
  have hr : r 0 = 0 := Subsingleton.elim _ _
  cases hc : c 0 with
  | none => simpa [submatrix, aug, hr, hc] using hB a ha
  | some j =>
    have hj : j = 0 := Subsingleton.elim _ _
    change |(c 0).elim (Function.update (0 : Fin 1 → ℤ) 0 a (r 0))
      ((1 : Mat 1) (r 0))| ≤ _
    rw [hc]
    change |(1 : Mat 1) (r 0) j| ≤ _
    rw [hr, hj]
    simpa using bound_pos hp hβ ha

private theorem full_one {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hB : ∀ a, Inputs p β a → |a| ≤ ⌊Real.sqrt p⌋) : Full 1 p β := by
  refine ⟨1, 0, 0, by simp, ?_⟩
  intro a ha
  constructor
  · simpa using bound_pos hp hβ ha
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [det_fin_one, updateCol] using hB a ha

private theorem full_two {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hw : (⌈p⌉ - 1) - (⌊β * p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋) : Full 2 p β := by
  let B := ⌊Real.sqrt p⌋
  let l := ⌊β * p⌋ + 1
  let t := l + B
  let A : Mat 2 := !![1, t; 0, 1]
  refine ⟨A, 0, ![0, 1], by simp [A, det_fin_two_of], ?_⟩
  intro a ha
  have hB := bound_pos hp hβ ha
  obtain ⟨hl, hu⟩ := (input_iff p β a).mp ha
  constructor
  · simpa [A, det_fin_two_of] using hB
  · intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simp [A, det_fin_two, updateCol]
      dsimp [t, l, B]
      exact abs_le.mpr ⟨by omega, by omega⟩
    · simpa [A, det_fin_two, updateCol] using hB

end OMA.X_mo_256366

open OMA.S_mo_256366 OMA.X_mo_256366 in
theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hβ _
  dsimp only
  have hforward (hb : ∀ a, Inputs p β a → |a| ≤ ⌊Real.sqrt p⌋) :
      ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋ := by
    by_cases hh : ⌈p⌉ - 1 < ⌊β * p⌋ + 1
    · exact Or.inl hh
    · have ha := (input_iff p β (⌈p⌉ - 1)).mpr ⟨by omega, le_rfl⟩
      exact Or.inr (le_trans (le_abs_self _) (hb _ ha))
  have hback (hs : ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) (a : ℤ)
      (ha : Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ := by
    obtain ⟨hl, hu⟩ := (input_iff p β a).mp ha
    rw [abs_of_pos (input_pos hp hβ ha)]
    rcases hs with hh | hh <;> omega
  refine ⟨⟨?_, fun h => ⟨1, all_orders_one hp hβ (hback h)⟩⟩,
    fun h => all_orders_one hp hβ (hback h), ⟨?_, fun h => full_one hp hβ (hback h)⟩, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact hforward fun a ha => all_orders_bound hn ha
  · exact fun h => hforward fun a ha => full_one_bound h ha
  · intro hn
    have hh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := by omega
    refine ⟨?_, fun hw => ⟨2, full_two hp hβ hw⟩⟩
    rintro ⟨n, hf⟩
    exact width_bound hf ((input_iff _ _ _).mpr ⟨le_rfl, hh⟩)
      ((input_iff _ _ _).mpr ⟨hh, le_rfl⟩) hh
  · exact fun _ => full_two hp hβ
