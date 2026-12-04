import OMAStatements.S_mo_256412

namespace OMA.X_mo_256412
open OMA.S_mo_256412 Polynomial

def lvl (a b : ℕ) : ℕ := if a = 0 then b else a

theorem lvl_add (a1 a2 b1 b2 : ℕ) : lvl (a1 + a2) (b1 + b2) ≤ lvl a1 b1 + lvl a2 b2 := by
  unfold lvl
  by_cases h1 : a1 = 0 <;> by_cases h2 : a2 = 0 <;> simp [h1, h2] <;> omega

theorem lvl_le (a b : ℕ) : lvl a b ≤ a + b := by
  unfold lvl; split_ifs <;> omega

def Fil (i : ℕ) : Submodule ℚ PlaneRing where
  carrier := {p | ∀ a b, ((p.coeff a).coeff b ≠ 0) → lvl a b ≤ i}
  add_mem' := by
    intro p q hp hq a b h
    simp only [coeff_add] at h
    by_cases h1 : (p.coeff a).coeff b = 0
    · rw [h1, zero_add] at h; exact hq a b h
    · exact hp a b h1
  zero_mem' := by intro a b h; simp at h
  smul_mem' := by
    intro c p hp a b h
    apply hp a b
    intro h0
    apply h
    simp [coeff_smul, h0]

theorem mul_mem {i j : ℕ} {x y : PlaneRing} (hx : x ∈ Fil i) (hy : y ∈ Fil j) :
    x * y ∈ Fil (i + j) := by
  intro a b h
  by_contra hlt
  apply h
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨a1, a2⟩ ha
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨b1, b2⟩ hb
  have ha' := Finset.mem_antidiagonal.mp ha
  have hb' := Finset.mem_antidiagonal.mp hb
  simp only at ha' hb' ⊢
  by_cases h1 : (x.coeff a1).coeff b1 = 0
  · rw [h1, zero_mul]
  · by_cases h2 : (y.coeff a2).coeff b2 = 0
    · rw [h2, mul_zero]
    · exfalso
      have e1 := hx a1 b1 h1
      have e2 := hy a2 b2 h2
      have := lvl_add a1 a2 b1 b2
      rw [ha', hb'] at this
      omega

end OMA.X_mo_256412

open OMA.X_mo_256412 OMA.S_mo_256412 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  refine ⟨?_, ?_⟩
  · intro K M _ _ _ F hF hex hN φ i
    let N : ℕ →o Submodule K (F i) :=
      ⟨fun j => (Submodule.map φ (F j)).comap (F i).subtype, fun j j' hjj' =>
        Submodule.comap_mono (Submodule.map_mono (hF hjj'))⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (hN i) N
    refine ⟨n, fun m hm hmr => ?_⟩
    obtain ⟨x, hx⟩ := hmr
    obtain ⟨k, hk⟩ := hex x
    have hmem : (⟨m, hm⟩ : F i) ∈ N (max k n) := by
      show m ∈ Submodule.map φ (F (max k n))
      exact ⟨x, hF (le_max_left k n) hk, hx⟩
    rw [← hn (max k n) (le_max_right k n)] at hmem
    obtain ⟨x', hx', hx'e⟩ := hmem
    exact ⟨x', hx', hx'e⟩
  · have hQ : IsNoetherianRing ℚ := ⟨fun I => by
      rcases Ideal.eq_bot_or_top I with h | h
      · rw [h]; exact Submodule.fg_bot
      · rw [h]; exact ⟨{1}, by simp⟩⟩
    refine ⟨inferInstance, inferInstance, Fil, fun i i' h p hp a b hab => le_trans (hp a b hab) h,
      ?_, ?_, fun i j x hx y hy => mul_mem hx hy, ?_⟩
    · intro x
      let D := (Finset.range (x.natDegree + 1)).sup (fun a => (x.coeff a).natDegree)
      refine ⟨x.natDegree + D, fun a b h => ?_⟩
      have ha : a ≤ x.natDegree := le_natDegree_of_ne_zero (fun h0 => h (by rw [h0, coeff_zero]))
      have hb : b ≤ (x.coeff a).natDegree := le_natDegree_of_ne_zero h
      have hD : (x.coeff a).natDegree ≤ D :=
        Finset.le_sup (f := fun a => (x.coeff a).natDegree) (Finset.mem_range.mpr (by omega))
      have := lvl_le a b
      omega
    · intro x
      constructor
      · intro hx
        refine ⟨(x.coeff 0).coeff 0, ?_⟩
        ext a b
        rw [coeff_C]
        by_cases ha : a = 0
        · subst ha
          rw [if_pos rfl, coeff_C]
          by_cases hb : b = 0
          · subst hb; simp
          · rw [if_neg hb]
            by_contra hne
            have := hx 0 b hne
            simp [lvl] at this
            exact hb this
        · rw [if_neg ha, coeff_zero]
          by_contra hne
          have := hx a b hne
          simp [lvl, ha] at this
      · rintro ⟨c, rfl⟩ a b h
        rw [coeff_C] at h
        by_cases ha : a = 0
        · subst ha
          rw [if_pos rfl, coeff_C] at h
          by_cases hb : b = 0
          · subst hb; simp [lvl]
          · rw [if_neg hb] at h; exact absurd rfl h
        · rw [if_neg ha, coeff_zero] at h; exact absurd rfl h
    · intro j
      refine ⟨X * C (X ^ (j + 1)), ?_, ⟨_, rfl⟩, ?_⟩
      · intro a b h
        cases a with
        | zero => simp at h
        | succ a =>
          rw [coeff_X_mul] at h
          simp only [lvl, Nat.succ_ne_zero, if_false]
          by_contra hne
          rw [coeff_C, if_neg (by omega)] at h
          exact h (coeff_zero _)
      · intro x hx hxe
        have hx' : x = C (X ^ (j + 1)) := mul_left_cancel₀ X_ne_zero hxe
        subst hx'
        have := hx 0 (j + 1) (by rw [coeff_C_zero, coeff_X_pow_self]; exact one_ne_zero)
        simp [lvl] at this
