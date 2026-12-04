import OMAStatements.S_arxiv_2111_10389

open Matrix

namespace OMA.X_arxiv_2111_10389

variable {R : Type*} [CommRing R]

abbrev Entries (q : R) := {v : R × R × R // v.1 * (q - v.1) = v.2.1 * v.2.2}

abbrev Parameters (R : Type*) [CommRing R] :=
  (R × R) ⊕ ({x : R // ¬ IsUnit x} × R)

-- A unit in the first row gives a direction (1, y). Otherwise use (x, 1) with x a nonunit.
def assemble (q : R) : Parameters R → Entries q
  | .inl (y, b) => ⟨(q - y * b, b, y * (q - y * b)), by dsimp; ring⟩
  | .inr (x, c) => ⟨((x : R) * c, (x : R) * (q - (x : R) * c), c), by dsimp; ring⟩

theorem unit_or_unit_sub [IsLocalRing R] {q : R} (hq : IsUnit q) (a : R) :
    IsUnit a ∨ IsUnit (q - a) :=
  IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (a + (q - a)) from (show a + (q - a) = q by ring).symm ▸ hq)

theorem left_unit [IsLocalRing R] {q : R} (hq : IsUnit q) (y b : R) :
    IsUnit (q - y * b) ∨ IsUnit b :=
  (unit_or_unit_sub hq (q - y * b)).imp id fun h =>
    (IsUnit.mul_iff.mp (show IsUnit (y * b) from by
      simpa only [sub_sub_cancel] using h)).2

theorem assemble_injective [IsLocalRing R] {q : R} (hq : IsUnit q) :
    Function.Injective (assemble q) := by
  intro u v h
  rcases u with ⟨y, b⟩ | ⟨x, c⟩ <;> rcases v with ⟨z, d⟩ | ⟨w, e⟩
  · have hb : b = d := congrArg (fun v : Entries q => v.val.2.1) h
    subst d
    have ha : q - y * b = q - z * b := congrArg (fun v : Entries q => v.val.1) h
    have hc : y * (q - y * b) = z * (q - z * b) :=
      congrArg (fun v : Entries q => v.val.2.2) h
    suffices h : y = z by subst z; rfl
    rcases left_unit hq y b with hqa | hb
    · apply hqa.mul_left_inj.mp
      nth_rw 2 [ha]
      exact hc
    · apply hb.mul_left_inj.mp
      linear_combination -ha
  · have ha : q - y * b = (w : R) * e := congrArg (fun v : Entries q => v.val.1) h
    have hb : b = (w : R) * (q - (w : R) * e) :=
      congrArg (fun v : Entries q => v.val.2.1) h
    rcases left_unit hq y b with hqa | hqb
    · exact (w.property (IsUnit.mul_iff.mp (ha ▸ hqa)).1).elim
    · exact (w.property (IsUnit.mul_iff.mp (hb ▸ hqb)).1).elim
  · have ha : (x : R) * c = q - z * d := congrArg (fun v : Entries q => v.val.1) h
    have hb : (x : R) * (q - (x : R) * c) = d :=
      congrArg (fun v : Entries q => v.val.2.1) h
    rcases left_unit hq z d with hqa | hqb
    · exact (x.property (IsUnit.mul_iff.mp (ha.symm ▸ hqa)).1).elim
    · exact (x.property (IsUnit.mul_iff.mp (hb.symm ▸ hqb)).1).elim
  · have hc : c = e := congrArg (fun v : Entries q => v.val.2.2) h
    subst e
    have ha : (x : R) * c = (w : R) * c := congrArg (fun v : Entries q => v.val.1) h
    have hb : (x : R) * (q - (x : R) * c) = (w : R) * (q - (w : R) * c) :=
      congrArg (fun v : Entries q => v.val.2.1) h
    have hu := (unit_or_unit_sub hq ((x : R) * c)).resolve_left fun hu =>
      x.property (IsUnit.mul_iff.mp hu).1
    have hx : (x : R) = (w : R) := hu.mul_left_inj.mp (by nth_rw 2 [ha]; exact hb)
    obtain rfl : x = w := Subtype.ext hx
    rfl

theorem assemble_surjective [IsLocalRing R] {q : R} (hq : IsUnit q) :
    Function.Surjective (assemble q) := by
  rintro ⟨⟨a, b, c⟩, he⟩
  change a * (q - a) = b * c at he
  by_cases ha : IsUnit a
  · obtain ⟨y, hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp ha).2 c
    change a * y = c at hy
    have h : q - a = y * b := ha.mul_right_inj.mp (by linear_combination he - b * hy)
    refine ⟨.inl (y, b), Subtype.ext ?_⟩
    have h' : q - y * b = a := by linear_combination h
    change (q - y * b, b, y * (q - y * b)) = (a, b, c)
    rw [h', mul_comm y a, hy]
  · by_cases hb : IsUnit b
    · obtain ⟨y, hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hb).2 (q - a)
      have hc : a * y = c := hb.mul_right_inj.mp (by linear_combination he + a * hy)
      refine ⟨.inl (y, b), Subtype.ext ?_⟩
      change (q - y * b, b, y * (q - y * b)) = (a, b, c)
      have h' : q - y * b = a := by linear_combination -hy
      rw [h', mul_comm y a, hc]
    · have hd := (unit_or_unit_sub hq a).resolve_left ha
      obtain ⟨x, hx⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hd).2 b
      change (q - a) * x = b at hx
      have hc : x * c = a := hd.mul_right_inj.mp (by linear_combination c * hx - he)
      have hxnu : ¬ IsUnit x := fun h => hb (hx ▸ hd.mul h)
      refine ⟨.inr (⟨x, hxnu⟩, c), Subtype.ext ?_⟩
      change (x * c, x * (q - x * c), c) = (a, b, c)
      rw [hc, mul_comm x, hx]

theorem diagonal_sum {g : Matrix (Fin 2) (Fin 2) R} {D : R} (hD : g.det = D)
    (h1 : (g - 1).det = 0) : g 0 0 + g 1 1 = 1 + D := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply] at hD h1
  simp only [Fin.zero_ne_one, one_ne_zero, if_true, if_false, sub_zero] at h1
  linear_combination hD - h1

def matrix_equiv (D : R) :
    {g : Matrix (Fin 2) (Fin 2) R // g.det = D ∧ (g - 1).det = 0} ≃
      Entries (1 - D) where
  toFun g :=
    ⟨(g.val 0 0 - D, g.val 0 1, g.val 1 0), by
      have hsum := diagonal_sum g.property.1 g.property.2
      have hdet := g.property.1
      rw [Matrix.det_fin_two] at hdet
      change (g.val 0 0 - D) * (1 - D - (g.val 0 0 - D)) = g.val 0 1 * g.val 1 0
      linear_combination hdet - g.val 0 0 * hsum⟩
  invFun v :=
    ⟨!![v.val.1 + D, v.val.2.1; v.val.2.2, 1 - v.val.1], by
      have h := v.property
      constructor
      · rw [Matrix.det_fin_two_of]
        linear_combination h
      · simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Fin.zero_ne_one,
          one_ne_zero, if_true, if_false, sub_zero, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination h⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change g.val 0 0 - D + D = g.val 0 0
      ring
    · rfl
    · rfl
    · change 1 - (g.val 0 0 - D) = g.val 1 1
      linear_combination -(diagonal_sum g.property.1 g.property.2)
  right_inv v := by
    apply Subtype.ext
    change (v.val.1 + D - D, v.val.2.1, v.val.2.2) = v.val
    rw [add_sub_cancel_right]

theorem card_nonunits (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card {x : ZMod (p ^ k) // ¬ IsUnit x} = p ^ (k - 1) := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p ^ k)) = p ^ k := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hsum := Nat.card_congr (Equiv.sumCompl (fun x : ZMod (p ^ k) => IsUnit x))
  rw [Nat.card_sum, hcard] at hsum
  have hu := Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod (p ^ k))).toEquiv
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk] at hu
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  change p ^ k - p ^ (k - 1) =
    Nat.card {x : ZMod (p ^ k) // IsUnit x} at hu
  have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
  omega

end OMA.X_arxiv_2111_10389

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10389.main := by
  classical
  intro p hp k hk D _ hq
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ k)) := ZMod.nontrivial_iff.mpr
    (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega)))
  let f : PadicInt p →+* ZMod (p ^ k) := PadicInt.toZModPow k
  have : IsLocalRing (ZMod (p ^ k)) := IsLocalRing.of_surjective f (ZMod.ringHom_surjective f)
  open OMA.X_arxiv_2111_10389 in
  let e := Equiv.ofBijective (assemble (1 - D)) ⟨assemble_injective hq, assemble_surjective hq⟩
  open OMA.X_arxiv_2111_10389 in
  rw [Nat.card_congr ((matrix_equiv D).trans e.symm)]
  change Nat.card ((ZMod (p ^ k) × ZMod (p ^ k)) ⊕
    ({x : ZMod (p ^ k) // ¬ IsUnit x} × ZMod (p ^ k))) = _
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, OMA.X_arxiv_2111_10389.card_nonunits p k hp (by omega)]
  have hcard : Nat.card (ZMod (p ^ k)) = p ^ k := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hexp : k - 1 + k = 2 * k - 1 := by omega
  rw [← hexp, pow_add, mul_add, mul_one]
  conv_lhs => lhs; lhs; rw [hpow]
  ring
