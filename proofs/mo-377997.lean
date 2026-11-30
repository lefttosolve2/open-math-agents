import OMAStatements.S_mo_377997
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_mo_377997

private structure P9 where
  val : Fin 9
  deriving DecidableEq

private def e9 : Fin 9 ≃ P9 where
  toFun := P9.mk
  invFun := P9.val
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype P9 := Fintype.ofEquiv (Fin 9) e9

private def leBool : Fin 9 → Fin 9 → Bool
  | ⟨0, _⟩, ⟨j, _⟩ => j == 0 || j == 2 || j == 3 || j == 4 || j == 6 || j == 7 || j == 8
  | ⟨1, _⟩, ⟨j, _⟩ => j == 1 || j == 3 || j == 4 || j == 5 || j == 6 || j == 7 || j == 8
  | ⟨2, _⟩, ⟨j, _⟩ => j == 2 || j == 7 || j == 8
  | ⟨3, _⟩, ⟨j, _⟩ => j == 3 || j == 4 || j == 7 || j == 8
  | ⟨4, _⟩, ⟨j, _⟩ => j == 4 || j == 8
  | ⟨5, _⟩, ⟨j, _⟩ => j == 5 || j == 6 || j == 8
  | ⟨6, _⟩, ⟨j, _⟩ => j == 6
  | ⟨7, _⟩, ⟨j, _⟩ => j == 7
  | ⟨8, _⟩, ⟨j, _⟩ => j == 8

private lemma leBool_refl : ∀ i : Fin 9, leBool i i = true := by decide

private lemma leBool_trans : ∀ i j k : Fin 9,
    leBool i j = true → leBool j k = true → leBool i k = true := by decide

private lemma leBool_antisymm : ∀ i j : Fin 9,
    leBool i j = true → leBool j i = true → i = j := by decide

private instance : PartialOrder P9 where
  le a b := leBool a.val b.val = true
  le_refl a := leBool_refl a.val
  le_trans a b c := leBool_trans a.val b.val c.val
  le_antisymm a b h1 h2 := by
    cases a; cases b
    exact congrArg P9.mk (leBool_antisymm _ _ h1 h2)

private instance : DecidableLE P9 := fun a b => inferInstanceAs (Decidable (leBool a.val b.val = true))

private instance : DecidableLT P9 := fun a b =>
  inferInstanceAs (Decidable (leBool a.val b.val = true ∧ ¬ leBool b.val a.val = true))

private instance : Nonempty P9 := ⟨⟨0⟩⟩

private instance : LocallyFiniteOrder P9 where
  finsetIcc a b := Finset.univ.filter (fun x => a ≤ x ∧ x ≤ b)
  finsetIco a b := Finset.univ.filter (fun x => a ≤ x ∧ x < b)
  finsetIoc a b := Finset.univ.filter (fun x => a < x ∧ x ≤ b)
  finsetIoo a b := Finset.univ.filter (fun x => a < x ∧ x < b)
  finset_mem_Icc x a b := by simp
  finset_mem_Ico x a b := by simp
  finset_mem_Ioc x a b := by simp
  finset_mem_Ioo x a b := by simp

private lemma p9_connected : OMA.S_mo_377997.IsConnectedPoset P9 := by
  let G := SimpleGraph.fromRel (fun a b : P9 => a ≤ b)
  have adj_of_le : ∀ {a b : P9}, a ≠ b → a ≤ b → G.Adj a b := by
    intro a b hne hle
    exact ⟨hne, Or.inl hle⟩
  have h03 : G.Reachable ⟨0⟩ ⟨3⟩ := (adj_of_le (by decide) (by decide)).reachable
  have h13 : G.Reachable ⟨1⟩ ⟨3⟩ := (adj_of_le (by decide) (by decide)).reachable
  have to3 : ∀ u : P9, G.Reachable u ⟨3⟩ := by
    rintro ⟨i⟩
    fin_cases i
    · exact h03
    · exact h13
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h03
    · exact SimpleGraph.Reachable.refl _
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h03
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h13
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h03
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h03
    · exact (adj_of_le (by decide) (by decide)).reachable.symm.trans h03
  exact SimpleGraph.Connected.mk fun u v => (to3 u).trans (to3 v).symm

private def Cint : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j => if leBool i j then 1 else 0

private def CinvInt : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![ 1,  0, -1, -1,  0,  0, -1,  1,  1],
    ![ 0,  1,  0, -1,  0, -1,  0,  0,  1],
    ![ 0,  0,  1,  0,  0,  0,  0, -1, -1],
    ![ 0,  0,  0,  1, -1,  0,  0, -1,  0],
    ![ 0,  0,  0,  0,  1,  0,  0,  0, -1],
    ![ 0,  0,  0,  0,  0,  1, -1,  0, -1],
    ![ 0,  0,  0,  0,  0,  0,  1,  0,  0],
    ![ 0,  0,  0,  0,  0,  0,  0,  1,  0],
    ![ 0,  0,  0,  0,  0,  0,  0,  0,  1]]

private def Mint : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![ 0,  0, -1, -1, -1,  0,  1, -1, -1],
    ![ 0,  0, -1,  0, -1,  0,  0,  0, -1],
    ![ 1,  2,  1,  2,  1,  1,  0,  1,  1],
    ![ 1,  1,  1,  1,  1,  0,  0,  1,  0],
    ![ 0,  0,  1,  0,  0,  1,  0,  0,  1],
    ![ 2,  1,  1,  1,  1,  1,  1,  0,  1],
    ![-1, -1,  0,  0,  0, -1, -1,  0,  0],
    ![-1, -1, -1, -1,  0,  0,  0, -1,  0],
    ![-1, -1, -1, -1, -1, -1,  0,  0, -1]]

private lemma Cint_mul_CinvInt : Cint * CinvInt = 1 := by decide

private lemma neg_CinvInt_mul_trans : -(CinvInt * Cint.transpose) = Mint := by decide

private lemma Mint_pow12 : Mint ^ 12 = 1 := by
  have h1 : (Mint * Mint) * (Mint * Mint) = Mint ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  have h2 : (Mint ^ 4) * (Mint ^ 4) * (Mint ^ 4) = Mint ^ 12 := by
    rw [← pow_add, ← pow_add]
  rw [← h2]
  set M2 := Mint * Mint
  set M4 := M2 * M2
  have hM4 : Mint ^ 4 = M4 := h1.symm
  rw [hM4]
  decide

private def liftMat (A : Matrix (Fin 9) (Fin 9) ℤ) : Matrix P9 P9 ℚ :=
  fun i j => (A i.val j.val : ℚ)

private lemma liftMat_one : liftMat 1 = 1 := by
  ext ⟨i⟩ ⟨j⟩
  simp only [liftMat, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : P9.mk i ≠ P9.mk j := fun heq => h (congrArg P9.val heq)
    simp [h, h']

private lemma liftMat_mul (A B : Matrix (Fin 9) (Fin 9) ℤ) :
    liftMat (A * B) = liftMat A * liftMat B := by
  ext ⟨i⟩ ⟨j⟩
  simp only [liftMat, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact (Fintype.sum_equiv e9 (fun k => (A i k : ℚ) * (B k j : ℚ))
    (fun k => (A i k.val : ℚ) * (B k.val j : ℚ)) (fun _ => rfl))

private lemma liftMat_pow (A : Matrix (Fin 9) (Fin 9) ℤ) (n : ℕ) :
    liftMat (A ^ n) = (liftMat A) ^ n := by
  induction n with
  | zero => simp [liftMat_one]
  | succ n ih => rw [pow_succ, pow_succ, liftMat_mul, ih]

private lemma cartan_eq_lift : OMA.S_mo_377997.cartan P9 = liftMat Cint := by
  ext ⟨i⟩ ⟨j⟩
  simp only [OMA.S_mo_377997.cartan, liftMat, Cint]
  change (if leBool i j = true then (1 : ℚ) else 0) =
    ↑(if leBool i j = true then (1 : ℤ) else 0)
  cases leBool i j <;> simp

private lemma p9_coxeter_pow12 : OMA.S_mo_377997.coxeter P9 ^ 12 = 1 := by
  have hmul : OMA.S_mo_377997.cartan P9 * liftMat CinvInt = 1 := by
    rw [cartan_eq_lift, ← liftMat_mul, Cint_mul_CinvInt, liftMat_one]
  have hinv : (OMA.S_mo_377997.cartan P9)⁻¹ = liftMat CinvInt :=
    Matrix.inv_eq_right_inv hmul
  have hcox : OMA.S_mo_377997.coxeter P9 = liftMat Mint := by
    rw [OMA.S_mo_377997.coxeter, hinv, cartan_eq_lift]
    have htrans : (liftMat Cint).transpose = liftMat Cint.transpose := rfl
    rw [htrans, ← liftMat_mul]
    ext ⟨i⟩ ⟨j⟩
    have := congrArg (fun M => M i j) neg_CinvInt_mul_trans
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.neg_apply, liftMat]
    exact_mod_cast this
  rw [hcox, ← liftMat_pow, Mint_pow12, liftMat_one]

private def scale (m : ℤ) (a b : P9) : ℚ :=
  if a = ⟨0⟩ ∧ b = ⟨6⟩ then (2 : ℚ) ^ m else 1

private lemma edge06_isolated : ∀ a b c : Fin 9,
    leBool a b = true → leBool b c = true →
    (a = 0 ∧ b = 6 → c = 6) ∧
    (b = 0 ∧ c = 6 → a = 0) ∧
    (a = 0 ∧ c = 6 → b = 0 ∨ b = 6) := by decide

private lemma scale_cocycle (m : ℤ) {a b c : P9} (hab : a ≤ b) (hbc : b ≤ c) :
    scale m a b * scale m b c = scale m a c := by
  obtain ⟨h1, h2, h3⟩ := edge06_isolated a.val b.val c.val hab hbc
  by_cases hac : a = ⟨0⟩ ∧ c = ⟨6⟩
  · rcases hac with ⟨rfl, rfl⟩
    have hb : b.val = 0 ∨ b.val = 6 := h3 ⟨rfl, rfl⟩
    rcases b with ⟨bv⟩
    rcases hb with rfl | rfl <;> simp [scale]
  · have hnotab : ¬ (a = ⟨0⟩ ∧ b = ⟨6⟩) := by
      rintro ⟨rfl, rfl⟩
      exact hac ⟨rfl, by cases c; exact congrArg P9.mk (h1 ⟨rfl, rfl⟩)⟩
    have hnotbc : ¬ (b = ⟨0⟩ ∧ c = ⟨6⟩) := by
      rintro ⟨rfl, rfl⟩
      exact hac ⟨by cases a; exact congrArg P9.mk (h2 ⟨rfl, rfl⟩), rfl⟩
    simp [scale, hac, hnotab, hnotbc]

private lemma scale_add (m₁ m₂ : ℤ) (a b : P9) :
    scale m₁ a b * scale m₂ a b = scale (m₁ + m₂) a b := by
  simp only [scale]
  split_ifs
  · rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  · simp

private lemma scale_zero (a b : P9) : scale 0 a b = 1 := by
  simp [scale]

private lemma scale_diag (m : ℤ) (a : P9) : scale m a a = 1 := by
  simp only [scale]
  split_ifs with h
  · exfalso
    have : (0 : Fin 9) = 6 := congrArg P9.val (h.1.symm.trans h.2)
    exact absurd this (by decide)
  · rfl

private def phi (m : ℤ) : IncidenceAlgebra ℚ P9 ≃ₐ[ℚ] IncidenceAlgebra ℚ P9 where
  toFun f := ⟨fun a b => scale m a b * f a b, fun a b h => by
    rw [f.apply_eq_zero_of_not_le h, mul_zero]⟩
  invFun f := ⟨fun a b => scale (-m) a b * f a b, fun a b h => by
    rw [f.apply_eq_zero_of_not_le h, mul_zero]⟩
  left_inv f := by
    ext a b _
    change scale (-m) a b * (scale m a b * f a b) = f a b
    rw [← mul_assoc, scale_add, neg_add_cancel, scale_zero, one_mul]
  right_inv f := by
    ext a b _
    change scale m a b * (scale (-m) a b * f a b) = f a b
    rw [← mul_assoc, scale_add, add_neg_cancel, scale_zero, one_mul]
  map_mul' f g := by
    ext a b hab
    change scale m a b * ∑ x ∈ Finset.Icc a b, f a x * g x b =
      ∑ x ∈ Finset.Icc a b, (scale m a x * f a x) * (scale m x b * g x b)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    rw [← scale_cocycle m hx.1 hx.2]
    ring
  map_add' f g := by
    ext a b _
    change scale m a b * (f a b + g a b) = scale m a b * f a b + scale m a b * g a b
    ring
  commutes' r := by
    ext a b _
    change scale m a b * ((algebraMap ℚ (IncidenceAlgebra ℚ P9) r) a b) =
      (algebraMap ℚ (IncidenceAlgebra ℚ P9) r) a b
    change scale m a b * (r * (if a = b then 1 else 0)) = r * (if a = b then 1 else 0)
    by_cases h : a = b
    · subst h; simp [scale_diag]
    · simp [h]

private def E (p q : P9) (hpq : p ≤ q) : IncidenceAlgebra ℚ P9 :=
  ⟨fun a b => if a = p ∧ b = q then 1 else 0, fun a b h => by
    split_ifs with heq
    · exfalso; exact h (heq.1.symm ▸ heq.2.symm ▸ hpq)
    · rfl⟩

private lemma not_finite_outer_aut :
    ¬ OMA.S_mo_377997.FiniteOuterAut ℚ (IncidenceAlgebra ℚ P9) := by
  rintro ⟨S, hSfin, hS⟩
  choose ψ hψS u hu using fun n : ℕ => hS (phi (n : ℤ))
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have himg : (fun n : ℕ => ψ n) '' Set.univ ⊆ S := by
    rintro _ ⟨n, -, rfl⟩; exact hψS n
  obtain ⟨n₁, -, n₂, -, hne, hψeq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo hinf (fun n _ => hψS n) hSfin
  set r : ℤ := (n₂ : ℤ) - (n₁ : ℤ)
  have hr : r ≠ 0 := by
    intro h
    apply hne
    have : (n₂ : ℤ) = (n₁ : ℤ) := sub_eq_zero.mp h
    exact_mod_cast this.symm
  set v : (IncidenceAlgebra ℚ P9)ˣ := (u n₁)⁻¹ * u n₂
  have hconj : ∀ x : IncidenceAlgebra ℚ P9,
      phi r x * (v : IncidenceAlgebra ℚ P9) = (v : IncidenceAlgebra ℚ P9) * x := by
    intro x
    have h1 := hu n₁ (((u n₁)⁻¹ : _) * (u n₂ : _) * x * ((u n₂)⁻¹ : _) * (u n₁ : _))
    have h2 := hu n₂ x
    have hEq : phi (n₂ : ℤ) x = phi (n₁ : ℤ) (((u n₁)⁻¹ : _) * (u n₂ : _) * x * ((u n₂)⁻¹ : _) * (u n₁ : _)) := by
      rw [h2, ← hψeq, h1]
      congr 1
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    have h3 : (phi (n₁ : ℤ)).symm (phi (n₂ : ℤ) x) =
        ((u n₁)⁻¹ : _) * (u n₂ : _) * x * ((u n₂)⁻¹ : _) * (u n₁ : _) := by
      rw [hEq, AlgEquiv.symm_apply_apply]
    have hphi_sub : (phi (n₁ : ℤ)).symm (phi (n₂ : ℤ) x) = phi r x := by
      ext a b _
      change scale (-(n₁ : ℤ)) a b * (scale (n₂ : ℤ) a b * x a b) = scale r a b * x a b
      rw [← mul_assoc, scale_add]
      have : -(n₁ : ℤ) + (n₂ : ℤ) = r := by dsimp only [r]; omega
      rw [this]
    rw [hphi_sub] at h3
    calc phi r x * (v : IncidenceAlgebra ℚ P9)
        = (((u n₁)⁻¹ : _) * (u n₂ : _) * x * ((u n₂)⁻¹ : _) * (u n₁ : _)) *
            (((u n₁)⁻¹ : _) * (u n₂ : _)) := by rw [h3]; rfl
      _ = ((u n₁)⁻¹ : _) * (u n₂ : _) * x := by
            simp only [mul_assoc, Units.inv_mul, Units.mul_inv_cancel_left, mul_one]
      _ = (v : IncidenceAlgebra ℚ P9) * x := rfl
  have hv_diag_ne : ∀ a : P9, (v : IncidenceAlgebra ℚ P9) a a ≠ 0 := by
    intro a hzero
    have h1 : ((v : IncidenceAlgebra ℚ P9) * ((v⁻¹ : (IncidenceAlgebra ℚ P9)ˣ) : IncidenceAlgebra ℚ P9)) a a = 1 := by
      rw [Units.mul_inv, IncidenceAlgebra.one_apply, if_pos rfl]
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton, hzero, zero_mul] at h1
    norm_num at h1
  have hrel : ∀ (p q : P9) (hpq : p ≤ q),
      scale r p q * (v : IncidenceAlgebra ℚ P9) q q = (v : IncidenceAlgebra ℚ P9) p p := by
    intro p q hpq
    have h := congrArg (fun f : IncidenceAlgebra ℚ P9 => f p q) (hconj (E p q hpq))
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply] at h
    have hlhs : ∑ x ∈ Finset.Icc p q, (phi r (E p q hpq)) p x * (v : IncidenceAlgebra ℚ P9) x q =
        scale r p q * (v : IncidenceAlgebra ℚ P9) q q := by
      rw [Finset.sum_eq_single q]
      · change (scale r p q * (if p = p ∧ q = q then 1 else 0)) * (v : IncidenceAlgebra ℚ P9) q q = _
        simp
      · intro x _ hxq
        change (scale r p x * (if p = p ∧ x = q then 1 else 0)) * (v : IncidenceAlgebra ℚ P9) x q = 0
        simp [hxq]
      · intro hq; exfalso; exact hq (Finset.mem_Icc.mpr ⟨hpq, le_rfl⟩)
    have hrhs : ∑ x ∈ Finset.Icc p q, (v : IncidenceAlgebra ℚ P9) p x * (E p q hpq) x q =
        (v : IncidenceAlgebra ℚ P9) p p := by
      rw [Finset.sum_eq_single p]
      · change (v : IncidenceAlgebra ℚ P9) p p * (if p = p ∧ q = q then 1 else 0) = _
        simp
      · intro x _ hxp
        change (v : IncidenceAlgebra ℚ P9) p x * (if x = p ∧ q = q then 1 else 0) = 0
        simp [hxp]
      · intro hp; exfalso; exact hp (Finset.mem_Icc.mpr ⟨le_rfl, hpq⟩)
    rw [hlhs, hrhs] at h
    exact h
  have h03 := hrel ⟨0⟩ ⟨3⟩ (by decide)
  have h13 := hrel ⟨1⟩ ⟨3⟩ (by decide)
  have h16 := hrel ⟨1⟩ ⟨6⟩ (by decide)
  have h06 := hrel ⟨0⟩ ⟨6⟩ (by decide)
  have hs03 : scale r ⟨0⟩ ⟨3⟩ = 1 := if_neg (by decide)
  have hs13 : scale r ⟨1⟩ ⟨3⟩ = 1 := if_neg (by decide)
  have hs16 : scale r ⟨1⟩ ⟨6⟩ = 1 := if_neg (by decide)
  have hs06 : scale r ⟨0⟩ ⟨6⟩ = (2 : ℚ) ^ r := if_pos ⟨rfl, rfl⟩
  rw [hs03, one_mul] at h03
  rw [hs13, one_mul] at h13
  rw [hs16, one_mul] at h16
  rw [hs06] at h06
  have heq : (2 : ℚ) ^ r * (v : IncidenceAlgebra ℚ P9) ⟨6⟩ ⟨6⟩ =
      1 * (v : IncidenceAlgebra ℚ P9) ⟨6⟩ ⟨6⟩ := by
    rw [one_mul, h06, ← h03, h13, ← h16]
  have hpow : (2 : ℚ) ^ r = 1 := mul_right_cancel₀ (hv_diag_ne ⟨6⟩) heq
  have hne1 : (2 : ℚ) ^ r ≠ 1 := by
    rcases lt_trichotomy r 0 with hlt | h0 | hgt
    · have : (2 : ℚ) ^ r < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
      linarith
    · exact absurd h0 hr
    · have : 1 < (2 : ℚ) ^ r := one_lt_zpow₀ (by norm_num) hgt
      linarith
  exact hne1 hpow

end OMA.P_mo_377997

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377997.main) := by
  intro hmain
  exact OMA.P_mo_377997.not_finite_outer_aut
    (hmain OMA.P_mo_377997.P9 OMA.P_mo_377997.p9_connected
      ⟨12, by norm_num, OMA.P_mo_377997.p9_coxeter_pow12⟩ ℚ)
