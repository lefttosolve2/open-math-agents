import FormalConjectures.GreensOpenProblems.«27»

open Filter Finset in
theorem OMA.solution : type_of% @Green27.green_27.variants.previous_lower := by
  refine .of_bound (Real.log 4) ?_
  filter_upwards [inter_mem_inf (mem_atTop 3) (mem_principal_self _)] with p ⟨hp3, hp⟩
  change 3 ≤ p at hp3
  have : Fact p.Prime := ⟨hp⟩
  have h4 : 0 < Real.log 4 := by positivity
  have huniv : HasNoUniqueRepresentation (univ : Finset (ZMod p)) := by
    rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
    rintro n ⟨q, -, -, -, huniq⟩
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := ({q.1, q.2} : Finset (ZMod p)))
      (t := univ) (by rw [card_univ, ZMod.card]; exact card_le_two.trans_lt (by omega))
    rcases huniq a (by simp) (n - a) (by simp) (by ring) with h | h <;> exact ha (by simp [h.1])
  have hkey (A : Finset (ZMod p)) (hA : A.Nonempty) (hu : HasNoUniqueRepresentation A) :
      p ≤ 4 ^ A.card := by
    by_contra! hlt
    obtain ⟨l1, l2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (l : ZMod p) (a : A) =>
      (⟨4 * (l * a).val / p, Nat.div_lt_of_lt_mul (by have := (l * a).val_lt; omega)⟩ : Fin 4))
      (by simpa [ZMod.card])
    let g a : ℤ := (l2 * a).val - (l1 * a).val
    have hgc (a) : (g a : ZMod p) = (l2 - l1) * a := by simp [g]; ring
    have hgb (a) (ha : a ∈ A) : -(p : ℤ) < 4 * g a ∧ 4 * g a < p := by
      have h : 4 * (l1 * a).val / p = 4 * (l2 * a).val / p := Fin.mk.inj (congrFun heq ⟨a, ha⟩)
      have h1 := Nat.div_mul_le_self (4 * (l1 * a).val) p
      have h2 := Nat.lt_div_mul_add (a := 4 * (l1 * a).val) hp.pos
      rw [h] at h1 h2
      have := Nat.div_mul_le_self (4 * (l2 * a).val) p
      have := Nat.lt_div_mul_add (a := 4 * (l2 * a).val) hp.pos
      dsimp [g]; omega
    have hgi (a b) (hab : g a = g b) : a = b :=
      mul_left_cancel₀ (sub_ne_zero.2 hne.symm) (by rw [← hgc, ← hgc, hab])
    obtain ⟨a0, ha0, hmax⟩ := A.exists_max_image g hA
    exact Set.eq_empty_iff_forall_notMem.1 hu _ ⟨(a0, a0), ha0, ha0, rfl, fun a1 h1 a2 h2 hs => .inl <| by
      have := hgb a1 h1; have := hgb a2 h2; have := hgb a0 ha0
      have := Int.eq_zero_of_abs_lt_dvd
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (g a1 + g a2 - 2 * g a0) p).1
          (by push_cast; linear_combination hgc a1 + hgc a2 - 2 * hgc a0 + (l2 - l1) * hs))
        (abs_lt.2 ⟨by omega, by omega⟩)
      have := hmax a1 h1; have := hmax a2 h2
      exact ⟨hgi a1 a0 (by omega), hgi a2 a0 (by omega)⟩⟩
  have hle : Real.log p ≤ Green27.m p * Real.log 4 := by
    refine (div_le_iff₀ h4).1 (le_csInf ⟨p, univ, by simpa using hp.two_le, huniv, by simp⟩ ?_)
    rintro _ ⟨A, h2, hA, rfl⟩
    rw [div_le_iff₀ h4, ← Real.log_pow]
    exact Real.log_le_log (mod_cast hp.pos) (mod_cast hkey A (card_pos.1 (by omega)) hA)
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
  nlinarith [Real.le_norm_self (Green27.m p)]
