import OMAStatements.S_mo_183064

open OMA.S_mo_183064
open scoped Matrix.Norms.Frobenius

namespace Mo183064Disproof

/-! ### Part 1: Solvability of upper-triangular Borels and the identity Bruhat cell of `SL(n, 𝕜)` -/

private def IsUpperTri {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i j : Fin n, j < i → A i j = 0

private theorem isUpperTri_one (n : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    IsUpperTri (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)

private theorem isUpperTri_mul {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (A * B) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij hik), mul_zero]

private theorem diag_mul_of_isUpperTri {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUpperTri A) (hB : IsUpperTri B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem isUpperTri_of_mul_eq_one {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUpperTri A) (hAB : A * B = 1) :
    IsUpperTri B := by
  have hdetA : A.det = ∏ i : Fin n, A i i :=
    Matrix.det_of_isUpperTriangular fun i j h => hA i j h
  have hAnz : A.det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdiag : ∀ i : Fin n, A i i ≠ 0 := fun i hi =>
    hAnz (hdetA.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  suffices hstep : ∀ d : ℕ, ∀ i j : Fin n, n - 1 - i.1 ≤ d → j < i → B i j = 0 from
    fun i j hij => hstep (n - 1 - i.1) i j le_rfl hij
  intro d
  induction d with
  | zero =>
    intro i j hd hij
    have h0 : (A * B) i j = 0 := by rw [hAB]; exact Matrix.one_apply_ne (ne_of_gt hij)
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
    · exact (mul_eq_zero.1 h0).resolve_left (hdiag i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA i k hlt, zero_mul]
      · exfalso; have := k.2; have := Fin.lt_def.1 hgt; omega
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  | succ d ih =>
    intro i j hd hij
    have h0 : (A * B) i j = 0 := by rw [hAB]; exact Matrix.one_apply_ne (ne_of_gt hij)
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
    · exact (mul_eq_zero.1 h0).resolve_left (hdiag i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA i k hlt, zero_mul]
      · rw [ih k j (by have := k.2; have := Fin.lt_def.1 hgt; omega) (lt_trans hij hgt), mul_zero]
    · exact fun hi => (hi (Finset.mem_univ i)).elim

private def upperTriSubgroup (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) 𝕜) where
  carrier := stdUpperBorel n 𝕜
  one_mem' := isUpperTri_one n 𝕜
  mul_mem' ha hb := isUpperTri_mul ha hb
  inv_mem' {a} ha :=
    isUpperTri_of_mul_eq_one ha (by
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using congrArg Subtype.val (mul_inv_cancel a))

private theorem sln_id_cell_subset_upper {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (h : Matrix.GeneralLinearGroup (Fin n) 𝕜)
    {C : Set (Matrix.SpecialLinearGroup (Fin n) 𝕜)}
    (hC : C ∈ slnBruhatCells n 𝕜 h) (h1 : (1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) ∈ C)
    {x : Matrix.SpecialLinearGroup (Fin n) 𝕜} (hx : x ∈ C) :
    IsUpperTri ((↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (x : Matrix (Fin n) (Fin n) 𝕜) *
      (h : Matrix (Fin n) (Fin n) 𝕜)) := by
  rcases hC with ⟨σ, w, _, rfl⟩
  rcases h1 with ⟨b₁, hb₁, b₂, hb₂, he1⟩
  rcases hx with ⟨b₁', hb₁', b₂', hb₂', hex⟩
  have hh1 : (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (h : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Units.inv_mul h
  have hb1i : (↑b₁⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (b₁ : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
      congrArg Subtype.val (inv_mul_cancel b₁)
  have hb2i : (b₂ : Matrix (Fin n) (Fin n) 𝕜) * (↑b₂⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
      congrArg Subtype.val (mul_inv_cancel b₂)
  have hbw : (b₁ : Matrix (Fin n) (Fin n) 𝕜) * (w : Matrix (Fin n) (Fin n) 𝕜) *
      (b₂ : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    have := congrArg (fun M => (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * M *
      (h : Matrix (Fin n) (Fin n) 𝕜)) he1.symm
    simpa [Matrix.mul_assoc, hh1] using this
  have hweq : (w : Matrix (Fin n) (Fin n) 𝕜) =
      (↑b₁⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (↑b₂⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := by
    calc (w : Matrix (Fin n) (Fin n) 𝕜)
        = (↑b₁⁻¹ : Matrix (Fin n) (Fin n) 𝕜) *
            ((b₁ : Matrix (Fin n) (Fin n) 𝕜) * (w : Matrix (Fin n) (Fin n) 𝕜) *
              (b₂ : Matrix (Fin n) (Fin n) 𝕜)) *
            (↑b₂⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := by
          simp only [Matrix.mul_assoc, hb2i, Matrix.mul_one]
          simp only [← Matrix.mul_assoc, hb1i, Matrix.one_mul]
      _ = (↑b₁⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (↑b₂⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := by
          rw [hbw, Matrix.mul_one]
  have hwU : IsUpperTri (w : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [hweq]
    exact isUpperTri_mul ((upperTriSubgroup n 𝕜).inv_mem hb₁) ((upperTriSubgroup n 𝕜).inv_mem hb₂)
  have hxeq : (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (x : Matrix (Fin n) (Fin n) 𝕜) *
      (h : Matrix (Fin n) (Fin n) 𝕜) =
      (b₁' : Matrix (Fin n) (Fin n) 𝕜) * (w : Matrix (Fin n) (Fin n) 𝕜) *
        (b₂' : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [hex]
    simp only [Matrix.mul_assoc, hh1, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hh1, Matrix.one_mul]
  rw [hxeq]
  exact isUpperTri_mul (isUpperTri_mul hb₁' hwU) hb₂'

private def IsUniLevel {n : ℕ} {𝕜 : Type*} [Field 𝕜] (d : ℕ)
    (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, i ≠ j → j.1 < i.1 + d → A i j = 0

private theorem isUniLevel_zero_sub_one {n : ℕ} {𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUniLevel d A) {i j : Fin n} (hij : j.1 < i.1 + d) :
    (A - 1) i j = 0 := by
  by_cases h : i = j
  · subst h; simp [hA.1 i]
  · simp [hA.2 i j h hij, Matrix.one_apply_ne h]

private theorem isUniLevel_isUpperTri {n : ℕ} {𝕜 : Type*} [Field 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUniLevel d A) : IsUpperTri A :=
  fun i j hij => hA.2 i j (ne_of_gt hij) (by have := Fin.lt_def.1 hij; omega)

private theorem isUniLevel_one (n : ℕ) (𝕜 : Type*) [Field 𝕜] (d : ℕ) :
    IsUniLevel d (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  ⟨fun i => Matrix.one_apply_eq i, fun _ _ h _ => Matrix.one_apply_ne h⟩

private theorem isUniLevel_mul {n : ℕ} {𝕜 : Type*} [Field 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUniLevel d A) (hB : IsUniLevel d B) :
    IsUniLevel d (A * B) := by
  refine ⟨fun i => ?_, fun i j hij hlt => ?_⟩
  · rw [diag_mul_of_isUpperTri (isUniLevel_isUpperTri hd hA) (isUniLevel_isUpperTri hd hB),
      hA.1, hB.1, one_mul]
  · have heq : A * B = 1 + (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
    rw [heq, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.one_apply_ne hij, isUniLevel_zero_sub_one hA hlt, isUniLevel_zero_sub_one hB hlt,
      add_zero, add_zero, zero_add, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k.1 (i.1 + d) with hk | hk
    · rw [isUniLevel_zero_sub_one hA hk, zero_mul]
    · rw [isUniLevel_zero_sub_one hB (by omega), mul_zero]

private theorem isUniLevel_inv {n : ℕ} {𝕜 : Type*} [Field 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUniLevel d A) (hAB : A * B = 1) :
    IsUniLevel d B := by
  have hAU := isUniLevel_isUpperTri hd hA
  have hBU := isUpperTri_of_mul_eq_one hAU hAB
  have hBdiag : ∀ i : Fin n, B i i = 1 := fun i => by
    have := congrFun (congrFun hAB i) i
    rw [diag_mul_of_isUpperTri hAU hBU, hA.1 i, one_mul, Matrix.one_apply_eq] at this
    exact this
  refine ⟨hBdiag, fun i j hij hlt => ?_⟩
  rcases lt_or_gt_of_ne hij with hij' | hji
  swap
  · exact hBU i j hji
  · have hstep : ∀ s : ℕ, ∀ p q : Fin n, p < q → q.1 < p.1 + d → q.1 - p.1 ≤ s → B p q = 0 := by
      intro s
      induction s with
      | zero => intro p q hpq _ hs; have := Fin.lt_def.1 hpq; omega
      | succ s ih =>
        intro p q hpq hqd hs
        have h0 : (A * B) p q = 0 := by rw [hAB]; exact Matrix.one_apply_ne (ne_of_lt hpq)
        rw [Matrix.mul_apply, Finset.sum_eq_single p] at h0
        · rwa [hA.1 p, one_mul] at h0
        · intro k _ hkp
          rcases lt_or_gt_of_ne hkp with hlt' | hgt'
          · rw [hAU p k hlt', zero_mul]
          · rcases lt_or_ge q k with hqk | hkq
            · rw [hBU k q hqk, mul_zero]
            · rcases eq_or_lt_of_le hkq with rfl | hkq'
              · rw [hA.2 p k (ne_of_lt hpq) hqd, zero_mul]
              · rw [ih k q hkq' (by have := Fin.lt_def.1 hgt'; omega)
                  (by have := Fin.lt_def.1 hgt'; have := Fin.lt_def.1 hkq'; omega), mul_zero]
        · exact fun hp => (hp (Finset.mem_univ p)).elim
    exact hstep (j.1 - i.1) i j hij' hlt le_rfl

private def uniLevelSubgroup (n : ℕ) (𝕜 : Type*) [Field 𝕜] (d : ℕ) (hd : 1 ≤ d) :
    Subgroup (upperTriSubgroup n 𝕜) where
  carrier := {u | IsUniLevel d (u.1 : Matrix (Fin n) (Fin n) 𝕜)}
  one_mem' := isUniLevel_one n 𝕜 d
  mul_mem' ha hb := isUniLevel_mul hd ha hb
  inv_mem' {a} ha := isUniLevel_inv hd ha (by
    change (a.1 : Matrix (Fin n) (Fin n) 𝕜) * (↑a.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = 1
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
      congrArg Subtype.val (mul_inv_cancel a.1))

private theorem comm_upperTri_mem_uniLevel_one {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (x y : upperTriSubgroup n 𝕜) :
    IsUniLevel 1 (((x * y * x⁻¹ * y⁻¹).1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
  have hx : IsUpperTri (x.1 : Matrix (Fin n) (Fin n) 𝕜) := x.2
  have hy : IsUpperTri (y.1 : Matrix (Fin n) (Fin n) 𝕜) := y.2
  have hxi : IsUpperTri (↑x.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := x⁻¹.2
  have hyi : IsUpperTri (↑y.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := y⁻¹.2
  have hU : IsUpperTri (((x * y * x⁻¹ * y⁻¹).1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜) := (x * y * x⁻¹ * y⁻¹).2
  refine ⟨fun i => ?_, fun i j hij hlt => hU i j (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hij; omega))⟩
  have hxx : (x.1 : Matrix (Fin n) (Fin n) 𝕜) i i * (↑x.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) i i = 1 := by
    rw [← diag_mul_of_isUpperTri hx hxi]
    have : (x.1 : Matrix (Fin n) (Fin n) 𝕜) * (↑x.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using congrArg Subtype.val (mul_inv_cancel x.1)
    simpa using congrFun (congrFun this i) i
  have hyy : (y.1 : Matrix (Fin n) (Fin n) 𝕜) i i * (↑y.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) i i = 1 := by
    rw [← diag_mul_of_isUpperTri hy hyi]
    have : (y.1 : Matrix (Fin n) (Fin n) 𝕜) * (↑y.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using congrArg Subtype.val (mul_inv_cancel y.1)
    simpa using congrFun (congrFun this i) i
  change ((x.1 : Matrix (Fin n) (Fin n) 𝕜) * (y.1 : Matrix (Fin n) (Fin n) 𝕜) *
    (↑x.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (↑y.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜)) i i = 1
  rw [diag_mul_of_isUpperTri (isUpperTri_mul (isUpperTri_mul hx hy) hxi) hyi,
    diag_mul_of_isUpperTri (isUpperTri_mul hx hy) hxi, diag_mul_of_isUpperTri hx hy]
  linear_combination (y.1 : Matrix (Fin n) (Fin n) 𝕜) i i *
    (↑y.1⁻¹ : Matrix (Fin n) (Fin n) 𝕜) i i * hxx + hyy

private theorem comm_uniLevel_double {n : ℕ} {𝕜 : Type*} [Field 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {x y : upperTriSubgroup n 𝕜}
    (hx : IsUniLevel d (x.1 : Matrix (Fin n) (Fin n) 𝕜))
    (hy : IsUniLevel d (y.1 : Matrix (Fin n) (Fin n) 𝕜)) :
    IsUniLevel (2 * d)
      (((x * y * x⁻¹ * y⁻¹).1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
  let A : Matrix (Fin n) (Fin n) 𝕜 := x.1
  let B : Matrix (Fin n) (Fin n) 𝕜 := y.1
  let Ai : Matrix (Fin n) (Fin n) 𝕜 := ↑x.1⁻¹
  let Bi : Matrix (Fin n) (Fin n) 𝕜 := ↑y.1⁻¹
  have hAAi : A * Ai = 1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using congrArg Subtype.val (mul_inv_cancel x.1)
  have hBBi : B * Bi = 1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using congrArg Subtype.val (mul_inv_cancel y.1)
  have hD : ∀ i l : Fin n, l.1 < i.1 + 2 * d → (A * B - B * A) i l = 0 := fun i l hil => by
    have hid : A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by noncomm_ring
    rw [hid, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_zero fun k _ => by
        rcases lt_or_ge k.1 (i.1 + d) with hk | hk
        · rw [isUniLevel_zero_sub_one hx hk, zero_mul]
        · rw [isUniLevel_zero_sub_one hy (by omega), mul_zero],
      Finset.sum_eq_zero fun k _ => by
        rcases lt_or_ge k.1 (i.1 + d) with hk | hk
        · rw [isUniLevel_zero_sub_one hy hk, zero_mul]
        · rw [isUniLevel_zero_sub_one hx (by omega), mul_zero],
      sub_zero]
  have hcomm : A * B * Ai * Bi = 1 + (A * B - B * A) * (Ai * Bi) := by
    calc A * B * Ai * Bi
        = (B * A + (A * B - B * A)) * Ai * Bi := by noncomm_ring
      _ = B * (A * Ai) * Bi + (A * B - B * A) * (Ai * Bi) := by noncomm_ring
      _ = 1 + (A * B - B * A) * (Ai * Bi) := by rw [hAAi, Matrix.mul_one, hBBi]
  have hU : IsUpperTri (Ai * Bi) := isUpperTri_mul x⁻¹.2 y⁻¹.2
  have hprod : ∀ i j : Fin n, j.1 < i.1 + 2 * d → ((A * B - B * A) * (Ai * Bi)) i j = 0 :=
    fun i j hij => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases lt_or_ge j l with hjl | hlj
      · rw [hU l j hjl, mul_zero]
      · rw [hD i l (by have := Fin.le_def.1 hlj; omega), zero_mul]
  change IsUniLevel (2 * d) (A * B * Ai * Bi)
  rw [hcomm]
  exact ⟨fun i => by rw [Matrix.add_apply, Matrix.one_apply_eq, hprod i i (by omega), add_zero],
    fun i j hij hlt => by rw [Matrix.add_apply, Matrix.one_apply_ne hij, hprod i j hlt, add_zero]⟩

private theorem derivedSeries_upperTri_le (n : ℕ) (𝕜 : Type*) [Field 𝕜] (r : ℕ) :
    derivedSeries (upperTriSubgroup n 𝕜) (r + 1) ≤
      uniLevelSubgroup n 𝕜 (2 ^ r) (Nat.one_le_two_pow) := by
  induction r with
  | zero =>
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def]
    change IsUniLevel (2 ^ 0) (((x * y * x⁻¹ * y⁻¹).1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
    rw [pow_zero]; exact comm_upperTri_mem_uniLevel_one x y
  | succ r ih =>
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have h := comm_uniLevel_double (d := 2 ^ r) Nat.one_le_two_pow (ih hx) (ih hy)
    rw [commutatorElement_def]
    change IsUniLevel (2 ^ (r + 1)) (((x * y * x⁻¹ * y⁻¹).1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
    rwa [show 2 ^ (r + 1) = 2 * 2 ^ r by ring]

private theorem derivedSeries_upperTri_eq_bot (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    derivedSeries (upperTriSubgroup n 𝕜) (n + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  have huni : IsUniLevel (2 ^ n) (u.1 : Matrix (Fin n) (Fin n) 𝕜) :=
    derivedSeries_upperTri_le n 𝕜 n hu
  apply Subtype.ext; apply Subtype.ext; ext i j
  by_cases hij : i = j
  · subst hij; simp [huni.1 i]
  · rw [huni.2 i j hij (lt_of_lt_of_le j.2 (le_trans (Nat.lt_two_pow_self.le) (Nat.le_add_left _ _)))]
    exact (Matrix.one_apply_ne (α := 𝕜) hij).symm

/-! ### Part 2: The connected simple real Lorentz group `SO₀(4, 1) ≤ GL(5, ℝ)` -/

private def lorentzJ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1, 1, 1, 1, -1]

private theorem lorentzJ_transpose : lorentzJ.transpose = lorentzJ := by
  simp [lorentzJ]

private theorem lorentzJ_sq : lorentzJ * lorentzJ = 1 := by
  ext i j
  simp only [lorentzJ, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem lorentzJ_det : lorentzJ.det = -1 := by
  simp [lorentzJ, Matrix.det_diagonal, Fin.prod_univ_five]

private def IsSO41 (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  A.transpose * lorentzJ * A = lorentzJ ∧ A.det = 1 ∧ 0 < A 4 4

private theorem lorentz_col4_eq {A : Matrix (Fin 5) (Fin 5) ℝ}
    (h : A.transpose * lorentzJ * A = lorentzJ) :
    A 0 4 ^ 2 + A 1 4 ^ 2 + A 2 4 ^ 2 + A 3 4 ^ 2 + 1 = A 4 4 ^ 2 := by
  have h44 := congrFun (congrFun h 4) 4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzJ, Matrix.diagonal_apply,
    Fin.sum_univ_five] at h44
  simp [Fin.ext_iff] at h44
  linarith

private theorem lorentz_inv_form {A : Matrix (Fin 5) (Fin 5) ℝ}
    (h : A.transpose * lorentzJ * A = lorentzJ) :
    (lorentzJ * A.transpose * lorentzJ) * A = 1 ∧
    A * (lorentzJ * A.transpose * lorentzJ) = 1 ∧
    A * lorentzJ * A.transpose = lorentzJ := by
  have hL : (lorentzJ * A.transpose * lorentzJ) * A = 1 := by
    calc (lorentzJ * A.transpose * lorentzJ) * A
        = lorentzJ * (A.transpose * lorentzJ * A) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [h, lorentzJ_sq]
  have hR : A * (lorentzJ * A.transpose * lorentzJ) = 1 := mul_eq_one_comm.1 hL
  refine ⟨hL, hR, ?_⟩
  calc A * lorentzJ * A.transpose
      = (A * (lorentzJ * A.transpose * lorentzJ)) * lorentzJ := by
          simp only [Matrix.mul_assoc, lorentzJ_sq, Matrix.mul_one]
    _ = lorentzJ := by rw [hR, Matrix.one_mul]

private theorem isSO41_mul {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : IsSO41 A) (hB : IsSO41 B) : IsSO41 (A * B) := by
  refine ⟨?_, by rw [Matrix.det_mul, hA.2.1, hB.2.1, one_mul], ?_⟩
  · calc (A * B).transpose * lorentzJ * (A * B)
        = B.transpose * (A.transpose * lorentzJ * A) * B := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = lorentzJ := by rw [hA.1, hB.1]
  · have hrow : A 4 0 ^ 2 + A 4 1 ^ 2 + A 4 2 ^ 2 + A 4 3 ^ 2 + 1 = A 4 4 ^ 2 := by
      simpa using lorentz_col4_eq (A := A.transpose)
        (by simpa using (lorentz_inv_form hA.1).2.2)
    have hcol := lorentz_col4_eq hB.1
    set s : ℝ := A 4 0 * B 0 4 + A 4 1 * B 1 4 + A 4 2 * B 2 4 + A 4 3 * B 3 4
    have hcs : s ^ 2 ≤ (A 4 0 ^ 2 + A 4 1 ^ 2 + A 4 2 ^ 2 + A 4 3 ^ 2) *
        (B 0 4 ^ 2 + B 1 4 ^ 2 + B 2 4 ^ 2 + B 3 4 ^ 2) := by
      nlinarith [sq_nonneg (A 4 0 * B 1 4 - A 4 1 * B 0 4),
        sq_nonneg (A 4 0 * B 2 4 - A 4 2 * B 0 4),
        sq_nonneg (A 4 0 * B 3 4 - A 4 3 * B 0 4),
        sq_nonneg (A 4 1 * B 2 4 - A 4 2 * B 1 4),
        sq_nonneg (A 4 1 * B 3 4 - A 4 3 * B 1 4),
        sq_nonneg (A 4 2 * B 3 4 - A 4 3 * B 2 4)]
    have hlt : s ^ 2 < (A 4 4 * B 4 4) ^ 2 := by
      nlinarith [hrow, hcol, sq_nonneg (A 4 4), sq_nonneg (B 4 4)]
    have hprod : 0 < A 4 4 * B 4 4 := mul_pos hA.2.2 hB.2.2
    have hent : (A * B) 4 4 = s + A 4 4 * B 4 4 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_five, s]
    rw [hent]; nlinarith [sq_nonneg (s + A 4 4 * B 4 4)]

private def mkGL5 (A : Matrix (Fin 5) (Fin 5) ℝ) (h : A.transpose * lorentzJ * A = lorentzJ) :
    Matrix.GeneralLinearGroup (Fin 5) ℝ :=
  ⟨A, lorentzJ * A.transpose * lorentzJ, (lorentz_inv_form h).2.1, (lorentz_inv_form h).1⟩

private def so41 : Subgroup (Matrix.GeneralLinearGroup (Fin 5) ℝ) where
  carrier := {g | IsSO41 (g : Matrix (Fin 5) (Fin 5) ℝ)}
  one_mem' := ⟨by simp, Matrix.det_one, zero_lt_one⟩
  mul_mem' ha hb := isSO41_mul ha hb
  inv_mem' {g} hg := by
    have hinv : (↑g⁻¹ : Matrix (Fin 5) (Fin 5) ℝ) =
        lorentzJ * (g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ := by
      have h1 : (↑g⁻¹ : Matrix (Fin 5) (Fin 5) ℝ) * (g : Matrix (Fin 5) (Fin 5) ℝ) = 1 := by
        exact Units.inv_mul g
      calc (↑g⁻¹ : Matrix (Fin 5) (Fin 5) ℝ)
          = (↑g⁻¹ : Matrix (Fin 5) (Fin 5) ℝ) *
              ((g : Matrix (Fin 5) (Fin 5) ℝ) *
                (lorentzJ * (g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ)) := by
            rw [(lorentz_inv_form hg.1).2.1, Matrix.mul_one]
        _ = lorentzJ * (g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ := by
            rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, lorentzJ_transpose,
        Matrix.mul_assoc]
      calc lorentzJ * ((g : Matrix (Fin 5) (Fin 5) ℝ) * (lorentzJ * (lorentzJ *
              (lorentzJ * ((g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ)))))
          = lorentzJ * ((g : Matrix (Fin 5) (Fin 5) ℝ) * lorentzJ *
              (g : Matrix (Fin 5) (Fin 5) ℝ).transpose) * lorentzJ := by
            rw [← Matrix.mul_assoc lorentzJ lorentzJ, lorentzJ_sq, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = lorentzJ := by rw [(lorentz_inv_form hg.1).2.2, lorentzJ_sq, Matrix.one_mul]
    · rw [hinv, Matrix.det_mul, Matrix.det_mul, lorentzJ_det, Matrix.det_transpose, hg.2.1]; ring
    · rw [hinv]
      have : (lorentzJ * (g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ) 4 4 =
          (g : Matrix (Fin 5) (Fin 5) ℝ) 4 4 := by
        simp [lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [this]; exact hg.2.2

private theorem isClosed_so41 :
    IsClosed (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) := by
  have heq : (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) =
      {g : Matrix.GeneralLinearGroup (Fin 5) ℝ |
        (g : Matrix (Fin 5) (Fin 5) ℝ).transpose * lorentzJ * (g : Matrix (Fin 5) (Fin 5) ℝ) =
          lorentzJ ∧ (g : Matrix (Fin 5) (Fin 5) ℝ).det = 1 ∧
        1 ≤ (g : Matrix (Fin 5) (Fin 5) ℝ) 4 4} := by
    ext g; refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, lt_of_lt_of_le zero_lt_one h.2.2⟩⟩
    have hc := lorentz_col4_eq h.1
    nlinarith [h.2.2, sq_nonneg ((g : Matrix (Fin 5) (Fin 5) ℝ) 0 4),
      sq_nonneg ((g : Matrix (Fin 5) (Fin 5) ℝ) 1 4),
      sq_nonneg ((g : Matrix (Fin 5) (Fin 5) ℝ) 2 4),
      sq_nonneg ((g : Matrix (Fin 5) (Fin 5) ℝ) 3 4)]
  rw [heq]
  have hc : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 5) ℝ =>
      (g : Matrix (Fin 5) (Fin 5) ℝ)) := Units.continuous_val
  exact (isClosed_eq ((hc.matrix_transpose.matrix_mul continuous_const).matrix_mul hc)
    continuous_const).inter ((isClosed_eq hc.matrix_det continuous_const).inter
      (isClosed_le continuous_const ((continuous_apply 4).comp ((continuous_apply 4).comp hc))))

/-! ### Part 3: Path-connectedness of `SO₀(4, 1)` via Givens rotations and hyperbolic boosts -/

private noncomputable def givensMat (p q : Fin 5) (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if i = p ∧ j = p then Real.cos θ
    else if i = p ∧ j = q then -Real.sin θ
    else if i = q ∧ j = p then Real.sin θ
    else if i = q ∧ j = q then Real.cos θ
    else if i = j then 1 else 0

private theorem givensMat_zero {p q : Fin 5} (hpq : p ≠ q) : givensMat p q 0 = 1 := by
  ext i j; simp only [givensMat, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero]
  by_cases hip : i = p <;> by_cases hjp : j = p <;>
    by_cases hiq : i = q <;> by_cases hjq : j = q <;>
    simp_all [Matrix.one_apply]

private theorem givensMat_transpose {p q : Fin 5} (hpq : p ≠ q) (θ : ℝ) :
    (givensMat p q θ).transpose = givensMat p q (-θ) := by
  have hqp : q ≠ p := hpq.symm
  ext i j
  simp only [Matrix.transpose_apply, givensMat, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  by_cases hip : i = p
  · rw [hip]
    by_cases hjp : j = p
    · rw [hjp]; simp only [and_self, if_true]
    · by_cases hjq : j = q
      · rw [hjq]; simp only [hqp, and_self, and_false, false_and, if_true, if_false]
      · simp only [hjp, hjq, Ne.symm hjp, and_false, false_and, if_false]
  · by_cases hiq : i = q
    · rw [hiq]
      by_cases hjp : j = p
      · rw [hjp]; simp only [hqp, and_self, and_false, false_and, if_true, if_false]
      · by_cases hjq : j = q
        · rw [hjq]; simp only [hqp, and_self, and_false, false_and, if_true, if_false]
        · simp only [hjp, hjq, Ne.symm hjq, and_false, false_and, if_false]
    · simp only [hip, hiq, false_and, and_false, if_false]
      by_cases hij : i = j
      · rw [hij]
      · rw [if_neg hij, if_neg (Ne.symm hij)]

private theorem givensMat_add {p q : Fin 5} (hpq : p ≠ q) (α β : ℝ) :
    givensMat p q α * givensMat p q β = givensMat p q (α + β) := by
  have hqp : q ≠ p := hpq.symm
  ext i j
  rw [Matrix.mul_apply]
  have hp0 : ∀ (θ : ℝ) (k : Fin 5), k ≠ p → k ≠ q → givensMat p q θ p k = 0 :=
    fun θ k hkp hkq => by
      simp only [givensMat, Matrix.of_apply, hkp, hkq, Ne.symm hkp, and_false, if_false]
  have hq0 : ∀ (θ : ℝ) (k : Fin 5), k ≠ p → k ≠ q → givensMat p q θ q k = 0 :=
    fun θ k hkp hkq => by
      simp only [givensMat, Matrix.of_apply, hkp, hkq, Ne.symm hkq, and_false, if_false]
  have hpp : ∀ θ : ℝ, givensMat p q θ p p = Real.cos θ := fun θ => by
    simp only [givensMat, Matrix.of_apply, and_self, if_true]
  have hpq' : ∀ θ : ℝ, givensMat p q θ p q = -Real.sin θ := fun θ => by
    simp only [givensMat, Matrix.of_apply, hqp, and_self, and_false, if_true, if_false]
  have hqp' : ∀ θ : ℝ, givensMat p q θ q p = Real.sin θ := fun θ => by
    simp only [givensMat, Matrix.of_apply, hqp, and_self, false_and, if_true, if_false]
  have hqq : ∀ θ : ℝ, givensMat p q θ q q = Real.cos θ := fun θ => by
    simp only [givensMat, Matrix.of_apply, hqp, and_self, false_and, and_false, if_true, if_false]
  by_cases hi : i = p ∨ i = q
  · have hsub : (∑ k : Fin 5, givensMat p q α i k * givensMat p q β k j) =
        givensMat p q α i p * givensMat p q β p j +
          givensMat p q α i q * givensMat p q β q j := by
      rw [← Finset.sum_pair (f := fun k => givensMat p q α i k * givensMat p q β k j) hpq]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases hi with hip | hiq
      · rw [hip, hp0 α k hk.1 hk.2, zero_mul]
      · rw [hiq, hq0 α k hk.1 hk.2, zero_mul]
    rw [hsub]
    rcases hi with hip | hiq
    · rw [hip]
      by_cases hjp : j = p
      · rw [hjp, hpp α, hpp β, hpp (α + β), hpq', hqp', Real.cos_add]; ring
      · by_cases hjq : j = q
        · rw [hjq, hpp, hpq' α, hpq' β, hpq' (α + β), hqq, Real.sin_add]; ring
        · rw [hp0 β j hjp hjq, hq0 β j hjp hjq, hp0 (α + β) j hjp hjq]; ring
    · rw [hiq]
      by_cases hjp : j = p
      · rw [hjp, hqp' α, hqp' β, hqp' (α + β), hpp, hqq, Real.sin_add]
      · by_cases hjq : j = q
        · rw [hjq, hqp', hpq', hqq α, hqq β, hqq (α + β), Real.cos_add]; ring
        · rw [hp0 β j hjp hjq, hq0 β j hjp hjq, hq0 (α + β) j hjp hjq]; ring
  · push Not at hi
    rw [Finset.sum_eq_single i]
    · have hii : ∀ θ : ℝ, givensMat p q θ i i = 1 := fun θ => by
        simp only [givensMat, Matrix.of_apply, hi.1, hi.2, false_and, if_false, if_true]
      rw [hii, one_mul]
      simp only [givensMat, Matrix.of_apply, hi.1, hi.2, false_and, if_false]
    · intro k _ hki
      have hik : givensMat p q α i k = 0 := by
        simp only [givensMat, Matrix.of_apply, hi.1, hi.2, Ne.symm hki, false_and, if_false]
      rw [hik, zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim

private theorem givensMat_orth {p q : Fin 5} (hpq : p ≠ q) (θ : ℝ) :
    (givensMat p q θ).transpose * givensMat p q θ = 1 := by
  rw [givensMat_transpose hpq, givensMat_add hpq, neg_add_cancel, givensMat_zero hpq]

private theorem lorentzJ_diag (i : Fin 5) :
    (![(1 : ℝ), 1, 1, 1, -1] : Fin 5 → ℝ) i = if i = 4 then -1 else 1 := by
  fin_cases i <;> simp

private theorem givensMat_comm_J {p q : Fin 5} (hp : p ≠ 4) (hq : q ≠ 4) (θ : ℝ) :
    givensMat p q θ * lorentzJ = lorentzJ * givensMat p q θ := by
  ext i j
  simp only [lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul, lorentzJ_diag, givensMat,
    Matrix.of_apply]
  by_cases hi4 : i = 4 <;> by_cases hj4 : j = 4
  · rw [hi4, hj4]; ring
  · rw [hi4]
    simp only [Ne.symm hp, Ne.symm hq, Ne.symm hj4, false_and, if_false, zero_mul, mul_zero]
  · rw [hj4]
    simp only [Ne.symm hp, Ne.symm hq, hi4, and_false, if_false, zero_mul, mul_zero]
  · simp only [if_neg hi4, if_neg hj4, mul_one, one_mul]

private theorem givensMat_isSO41 {p q : Fin 5} (hpq : p ≠ q) (hp : p ≠ 4) (hq : q ≠ 4) (θ : ℝ) :
    IsSO41 (givensMat p q θ) := by
  have hJ : (givensMat p q θ).transpose * lorentzJ * givensMat p q θ = lorentzJ := by
    rw [Matrix.mul_assoc, ← givensMat_comm_J hp hq, ← Matrix.mul_assoc,
      givensMat_orth hpq, Matrix.one_mul]
  have hdet : (givensMat p q θ).det = 1 := by
    have hsq : ∀ t : ℝ, (givensMat p q t).det ^ 2 = 1 := fun t => by
      have := congrArg Matrix.det (givensMat_orth hpq t)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; linarith
    have hcont : Continuous (fun t : ℝ => (givensMat p q t).det) :=
      Continuous.matrix_det (continuous_matrix fun i j => by
        simp only [givensMat, Matrix.of_apply]
        split_ifs <;> fun_prop)
    have h0 : (givensMat p q 0).det = 1 := by rw [givensMat_zero hpq, Matrix.det_one]
    by_contra hne
    have hm1 : (givensMat p q θ).det = -1 := (sq_eq_one_iff.1 (hsq θ)).resolve_left hne
    have hmem : (0 : ℝ) ∈ (fun t => (givensMat p q t).det) '' Set.uIcc 0 θ :=
      intermediate_value_uIcc hcont.continuousOn (by rw [h0, hm1]; exact ⟨by norm_num, by norm_num⟩)
    rcases hmem with ⟨t, _, ht⟩
    have h := hsq t; dsimp only at ht; rw [ht] at h; norm_num at h
  have h44 : (givensMat p q θ) 4 4 = 1 := by
    simp [givensMat, hp.symm, hq.symm]
  exact ⟨hJ, hdet, by rw [h44]; exact zero_lt_one⟩

private noncomputable def givens (p q : Fin 5) (hpq : p ≠ q) (hp : p ≠ 4) (hq : q ≠ 4) (θ : ℝ) :
    so41 :=
  ⟨mkGL5 (givensMat p q θ) (givensMat_isSO41 hpq hp hq θ).1, givensMat_isSO41 hpq hp hq θ⟩

private noncomputable def boostMat (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if i = 3 ∧ j = 3 then Real.cosh s
    else if i = 3 ∧ j = 4 then Real.sinh s
    else if i = 4 ∧ j = 3 then Real.sinh s
    else if i = 4 ∧ j = 4 then Real.cosh s
    else if i = j then 1 else 0

private theorem boostMat_isSO41 (s : ℝ) : IsSO41 (boostMat s) := by
  have hhyp : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  have hJ : (boostMat s).transpose * lorentzJ * boostMat s = lorentzJ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostMat, lorentzJ, Matrix.mul_apply, Fin.sum_univ_five] <;> linarith
  have hdet : (boostMat s).det = 1 := by
    have h0 : (boostMat 0).det = 1 := by
      rw [show boostMat 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [boostMat], Matrix.det_one]
    have hsq : ∀ t : ℝ, (boostMat t).det ^ 2 = 1 := fun t => by
      have hh : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have ht : (boostMat t).transpose * lorentzJ * boostMat t = lorentzJ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [boostMat, lorentzJ, Matrix.mul_apply, Fin.sum_univ_five] <;> linarith
      have := congrArg Matrix.det ht
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, lorentzJ_det] at this
      nlinarith
    have hcont : Continuous (fun t : ℝ => (boostMat t).det) :=
      Continuous.matrix_det (continuous_matrix fun i j => by
        simp only [boostMat, Matrix.of_apply]; split_ifs <;> fun_prop)
    by_contra hne
    have hm1 : (boostMat s).det = -1 := (sq_eq_one_iff.1 (hsq s)).resolve_left hne
    have hmem : (0 : ℝ) ∈ (fun t => (boostMat t).det) '' Set.uIcc 0 s :=
      intermediate_value_uIcc hcont.continuousOn (by rw [h0, hm1]; exact ⟨by norm_num, by norm_num⟩)
    rcases hmem with ⟨t, _, ht⟩
    have h := hsq t; dsimp only at ht; rw [ht] at h; norm_num at h
  exact ⟨hJ, hdet, by simp [boostMat, Real.cosh_pos s]⟩

private theorem continuous_mkGL5 {f : ℝ → Matrix (Fin 5) (Fin 5) ℝ} (hf : Continuous f)
    (hJ : ∀ t, (f t).transpose * lorentzJ * f t = lorentzJ) :
    Continuous (fun t => mkGL5 (f t) (hJ t)) :=
  Units.continuous_iff.2 ⟨hf, (continuous_const.matrix_mul hf.matrix_transpose).matrix_mul
    continuous_const⟩

private theorem joined_givens_mul {p q : Fin 5} (hpq : p ≠ q) (hp : p ≠ 4) (hq : q ≠ 4)
    (θ : ℝ) {g : Matrix.GeneralLinearGroup (Fin 5) ℝ} (hg : g ∈ so41) :
    JoinedIn (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) g
      ((givens p q hpq hp hq θ).1 * g) := by
  have hc : Continuous (fun t : ℝ =>
      mkGL5 (givensMat p q (t * θ)) (givensMat_isSO41 hpq hp hq (t * θ)).1 * g) :=
    (continuous_mkGL5 (continuous_matrix fun i j => by
      simp only [givensMat, Matrix.of_apply]; split_ifs <;> fun_prop) _).mul continuous_const
  refine ⟨{ toContinuousMap := ContinuousMap.mk
              (fun t : unitInterval =>
                mkGL5 (givensMat p q ((t : ℝ) * θ)) (givensMat_isSO41 hpq hp hq _).1 * g)
              (hc.comp continuous_subtype_val)
            source' := by
              apply Units.ext
              change givensMat p q (0 * θ) * (g : Matrix (Fin 5) (Fin 5) ℝ) = (g : Matrix (Fin 5) (Fin 5) ℝ)
              rw [zero_mul, givensMat_zero hpq, Matrix.one_mul]
            target' := by
              apply Units.ext
              change givensMat p q (1 * θ) * (g : Matrix (Fin 5) (Fin 5) ℝ) =
                givensMat p q θ * (g : Matrix (Fin 5) (Fin 5) ℝ)
              rw [one_mul] },
    fun t => so41.mul_mem (givensMat_isSO41 hpq hp hq _) hg⟩

private theorem joined_boost_mul (s : ℝ)
    {g : Matrix.GeneralLinearGroup (Fin 5) ℝ} (hg : g ∈ so41) :
    JoinedIn (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) g
      (mkGL5 (boostMat s) (boostMat_isSO41 s).1 * g) := by
  have hc : Continuous (fun t : ℝ =>
      mkGL5 (boostMat (t * s)) (boostMat_isSO41 (t * s)).1 * g) :=
    (continuous_mkGL5 (continuous_matrix fun i j => by
      simp only [boostMat, Matrix.of_apply]; split_ifs <;> fun_prop) _).mul continuous_const
  refine ⟨{ toContinuousMap := ContinuousMap.mk
              (fun t : unitInterval =>
                mkGL5 (boostMat ((t : ℝ) * s)) (boostMat_isSO41 _).1 * g)
              (hc.comp continuous_subtype_val)
            source' := by
              have h0 : boostMat 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [boostMat]
              apply Units.ext
              change boostMat (0 * s) * (g : Matrix (Fin 5) (Fin 5) ℝ) = (g : Matrix (Fin 5) (Fin 5) ℝ)
              rw [zero_mul, h0, Matrix.one_mul]
            target' := by
              apply Units.ext
              change boostMat (1 * s) * (g : Matrix (Fin 5) (Fin 5) ℝ) =
                boostMat s * (g : Matrix (Fin 5) (Fin 5) ℝ)
              rw [one_mul] },
    fun t => so41.mul_mem (boostMat_isSO41 _) hg⟩

private theorem polar_elim (x y : ℝ) :
    ∃ θ : ℝ, Real.cos θ * x - Real.sin θ * y = 0 ∧ 0 ≤ Real.sin θ * x + Real.cos θ * y := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨0, by simp [h.1, h.2], by simp [h.1, h.2]⟩
  · let z : ℂ := (y : ℂ) + (x : ℂ) * Complex.I
    have hz : z ≠ 0 := fun hz0 => h ⟨by simpa [z] using congrArg Complex.im hz0,
      by simpa [z] using congrArg Complex.re hz0⟩
    refine ⟨z.arg, ?_, ?_⟩
    · rw [Complex.cos_arg hz, Complex.sin_arg]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      ring
    · rw [Complex.cos_arg hz, Complex.sin_arg]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have : x / ‖z‖ * x + y / ‖z‖ * y = (x ^ 2 + y ^ 2) / ‖z‖ := by ring
      rw [this]; positivity

private theorem elim_entry {p q c : Fin 5} (hpq : p ≠ q) (hp : p ≠ 4) (hq : q ≠ 4)
    {g : Matrix.GeneralLinearGroup (Fin 5) ℝ} (hg : g ∈ so41) :
    ∃ g' ∈ so41, JoinedIn (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) g g' ∧
      (g' : Matrix (Fin 5) (Fin 5) ℝ) p c = 0 ∧
      0 ≤ (g' : Matrix (Fin 5) (Fin 5) ℝ) q c ∧
      (∀ i : Fin 5, i ≠ p → i ≠ q → ∀ j,
        (g' : Matrix (Fin 5) (Fin 5) ℝ) i j = (g : Matrix (Fin 5) (Fin 5) ℝ) i j) ∧
      (∀ j : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℝ) p j = 0 →
        (g : Matrix (Fin 5) (Fin 5) ℝ) q j = 0 →
        (g' : Matrix (Fin 5) (Fin 5) ℝ) p j = 0 ∧ (g' : Matrix (Fin 5) (Fin 5) ℝ) q j = 0) := by
  obtain ⟨θ, h0, hnn⟩ := polar_elim ((g : Matrix (Fin 5) (Fin 5) ℝ) p c)
    ((g : Matrix (Fin 5) (Fin 5) ℝ) q c)
  let g' := (givens p q hpq hp hq θ).1 * g
  have hmul : ∀ j : Fin 5,
      (g' : Matrix (Fin 5) (Fin 5) ℝ) p j =
        Real.cos θ * (g : Matrix (Fin 5) (Fin 5) ℝ) p j -
          Real.sin θ * (g : Matrix (Fin 5) (Fin 5) ℝ) q j ∧
      (g' : Matrix (Fin 5) (Fin 5) ℝ) q j =
        Real.sin θ * (g : Matrix (Fin 5) (Fin 5) ℝ) p j +
          Real.cos θ * (g : Matrix (Fin 5) (Fin 5) ℝ) q j := fun j => by
    change (givensMat p q θ * (g : Matrix (Fin 5) (Fin 5) ℝ)) p j = _ ∧
      (givensMat p q θ * (g : Matrix (Fin 5) (Fin 5) ℝ)) q j = _
    constructor <;>
    · rw [Matrix.mul_apply]
      fin_cases p <;> fin_cases q <;> (try exact (hpq rfl).elim) <;>
        simp [givensMat, Fin.sum_univ_five] <;> ring
  refine ⟨g', so41.mul_mem (givens p q hpq hp hq θ).2 hg,
    joined_givens_mul hpq hp hq θ hg, (hmul c).1.trans h0,
    by rw [(hmul c).2]; exact hnn, fun i hip hiq j => ?_, fun j hpj hqj => ?_⟩
  · change (givensMat p q θ * (g : Matrix (Fin 5) (Fin 5) ℝ)) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [givensMat, hip, hiq]
    · intro k _ hki; simp [givensMat, hip, hiq, hki.symm]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  · exact ⟨by rw [(hmul j).1, hpj, hqj]; ring, by rw [(hmul j).2, hpj, hqj]; ring⟩

private theorem col_unit_implies_row_unit {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO41 A)
    (k : Fin 5) (hcol : ∀ i : Fin 5, A i k = if i = k then 1 else 0) :
    ∀ j : Fin 5, A k j = if j = k then 1 else 0 := fun j => by
  by_cases hjk : j = k
  · subst hjk; simpa using hcol j
  · simp only [if_neg hjk]
    have hkj := congrFun (congrFun hA.1 k) j
    rw [Matrix.mul_apply] at hkj
    have hsum : (∑ x : Fin 5, (A.transpose * lorentzJ) k x * A x j) =
        lorentzJ k k * A k j := by
      rw [Finset.sum_eq_single k]
      · simp [Matrix.mul_diagonal, lorentzJ, hcol k]
      · intro x _ hxk
        have : (A.transpose * lorentzJ) k x = 0 := by
          simp [Matrix.mul_diagonal, lorentzJ, hcol x, if_neg hxk]
        rw [this, zero_mul]
      · exact fun hk0 => (hk0 (Finset.mem_univ k)).elim
    rw [hsum, show lorentzJ k j = 0 from Matrix.diagonal_apply_ne _ (Ne.symm hjk)] at hkj
    have hJnz : lorentzJ k k ≠ 0 := by fin_cases k <;> simp [lorentzJ]
    exact (mul_eq_zero.1 hkj).resolve_left hJnz

private theorem orth_col_diag_one {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO41 A)
    {k : Fin 5} (hk : k ≠ 4) (hzero : ∀ i : Fin 5, i ≠ k → A i k = 0) (hnn : 0 ≤ A k k) :
    A k k = 1 := by
  have hkk := congrFun (congrFun hA.1 k) k
  have hsq : A k k ^ 2 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at hkk
    · simp only [lorentzJ, Matrix.mul_diagonal, lorentzJ_diag, Matrix.transpose_apply,
        Matrix.diagonal_apply_eq, if_neg hk, mul_one] at hkk
      linarith
    · intro x _ hxk; rw [hzero x hxk, mul_zero]
    · exact fun h => (h (Finset.mem_univ k)).elim
  nlinarith [sq_nonneg (A k k - 1)]

private theorem isConnected_so41 :
    IsConnected (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ)) := by
  refine (?_ : IsPathConnected (so41 : Set (Matrix.GeneralLinearGroup (Fin 5) ℝ))).isConnected
  refine ⟨1, so41.one_mem, fun {g} hg => (?_ : JoinedIn _ g 1).symm⟩
  -- Step 1: Zero entries (0,4), (1,4), (2,4) with entry (3,4) ≥ 0, then boost to col 4 = e_4.
  obtain ⟨g1, hg1, j1, h1_0, _, _, _⟩ :=
    elim_entry (p := 0) (q := 3) (c := 4) (by decide) (by decide) (by decide) hg
  obtain ⟨g2, hg2, j2, h2_1, _, h2_fix, _⟩ :=
    elim_entry (p := 1) (q := 3) (c := 4) (by decide) (by decide) (by decide) hg1
  have h2_0 : (g2 : Matrix (Fin 5) (Fin 5) ℝ) 0 4 = 0 :=
    (h2_fix 0 (by decide) (by decide) 4).trans h1_0
  obtain ⟨g3, hg3, j3, h3_2, h3_3, h3_fix, _⟩ :=
    elim_entry (p := 2) (q := 3) (c := 4) (by decide) (by decide) (by decide) hg2
  have h3_0 : (g3 : Matrix (Fin 5) (Fin 5) ℝ) 0 4 = 0 :=
    (h3_fix 0 (by decide) (by decide) 4).trans h2_0
  have h3_1 : (g3 : Matrix (Fin 5) (Fin 5) ℝ) 1 4 = 0 :=
    (h3_fix 1 (by decide) (by decide) 4).trans h2_1
  let s := Real.arsinh ((g3 : Matrix (Fin 5) (Fin 5) ℝ) 3 4)
  have hsh : Real.sinh s = (g3 : Matrix (Fin 5) (Fin 5) ℝ) 3 4 := Real.sinh_arsinh _
  have hch : Real.cosh s = (g3 : Matrix (Fin 5) (Fin 5) ℝ) 4 4 := by
    have hc := lorentz_col4_eq hg3.1
    rw [h3_0, h3_1, h3_2, ← hsh] at hc
    have hcsq : Real.cosh s ^ 2 = (g3 : Matrix (Fin 5) (Fin 5) ℝ) 4 4 ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    nlinarith [Real.cosh_pos s, hg3.2.2]
  let g4 := mkGL5 (boostMat (-s)) (boostMat_isSO41 (-s)).1 * g3
  have hg4 : g4 ∈ so41 := so41.mul_mem (boostMat_isSO41 (-s)) hg3
  have j4 := ((j1.trans j2).trans j3).trans (joined_boost_mul (-s) hg3)
  have hcol4 : ∀ i : Fin 5, (g4 : Matrix (Fin 5) (Fin 5) ℝ) i 4 = if i = 4 then 1 else 0 := by
    intro i; change (boostMat (-s) * (g3 : Matrix (Fin 5) (Fin 5) ℝ)) i 4 = _
    have hhyp := Real.cosh_sq_sub_sinh_sq s
    fin_cases i <;>
      simp [boostMat, Matrix.mul_apply, Fin.sum_univ_five, h3_0, h3_1, h3_2, ← hsh, ← hch] <;>
      linarith
  have hrow4 := col_unit_implies_row_unit hg4 4 hcol4
  -- Step 2: Reduce col 3 to e_3 via Givens in (0,3), (1,3), (2,3).
  obtain ⟨g5, hg5, j5, h5_0, _, h5_f, h5_z⟩ :=
    elim_entry (p := 0) (q := 3) (c := 3) (by decide) (by decide) (by decide) hg4
  obtain ⟨g6, hg6, j6, h6_1, _, h6_f, h6_z⟩ :=
    elim_entry (p := 1) (q := 3) (c := 3) (by decide) (by decide) (by decide) hg5
  obtain ⟨g7, hg7, j7, h7_2, h7_3nn, h7_f, h7_z⟩ :=
    elim_entry (p := 2) (q := 3) (c := 3) (by decide) (by decide) (by decide) hg6
  have hc4_7 : ∀ i : Fin 5, (g7 : Matrix (Fin 5) (Fin 5) ℝ) i 4 = if i = 4 then 1 else 0 := by
    have hc4_5 : ∀ i : Fin 5, (g5 : Matrix (Fin 5) (Fin 5) ℝ) i 4 = if i = 4 then 1 else 0 := by
      have hz := h5_z 4 (hcol4 0) (hcol4 3)
      intro i; by_cases h1 : i = 0; · subst h1; simpa using hz.1
      by_cases h2 : i = 3; · subst h2; simpa using hz.2
      rw [h5_f i h1 h2 4, hcol4 i]
    have hc4_6 : ∀ i : Fin 5, (g6 : Matrix (Fin 5) (Fin 5) ℝ) i 4 = if i = 4 then 1 else 0 := by
      have hz := h6_z 4 (hc4_5 1) (hc4_5 3)
      intro i; by_cases h1 : i = 1; · subst h1; simpa using hz.1
      by_cases h2 : i = 3; · subst h2; simpa using hz.2
      rw [h6_f i h1 h2 4, hc4_5 i]
    have hz := h7_z 4 (hc4_6 2) (hc4_6 3)
    intro i; by_cases h1 : i = 2; · subst h1; simpa using hz.1
    by_cases h2 : i = 3; · subst h2; simpa using hz.2
    rw [h7_f i h1 h2 4, hc4_6 i]
  have hr4_7 := col_unit_implies_row_unit hg7 4 hc4_7
  have hc3_7z : ∀ i : Fin 5, i ≠ 3 → (g7 : Matrix (Fin 5) (Fin 5) ℝ) i 3 = 0 := by
    intro i hi; fin_cases i
    · change (g7 : Matrix (Fin 5) (Fin 5) ℝ) 0 3 = 0
      rw [h7_f 0 (by decide) (by decide) 3, h6_f 0 (by decide) (by decide) 3, h5_0]
    · change (g7 : Matrix (Fin 5) (Fin 5) ℝ) 1 3 = 0
      rw [h7_f 1 (by decide) (by decide) 3, h6_1]
    · exact h7_2
    · exact (hi rfl).elim
    · exact hr4_7 3
  have hc3_7 : ∀ i : Fin 5, (g7 : Matrix (Fin 5) (Fin 5) ℝ) i 3 = if i = 3 then 1 else 0 := by
    intro i; by_cases h : i = 3
    · subst h; simp [orth_col_diag_one hg7 (by decide) hc3_7z h7_3nn]
    · simp [h, hc3_7z i h]
  have hr3_7 := col_unit_implies_row_unit hg7 3 hc3_7
  -- Step 3: Reduce col 2 to e_2 via Givens in (0,2), (1,2).
  obtain ⟨g8, hg8, j8, h8_0, _, h8_f, h8_z⟩ :=
    elim_entry (p := 0) (q := 2) (c := 2) (by decide) (by decide) (by decide) hg7
  obtain ⟨g9, hg9, j9, h9_1, h9_2nn, h9_f, h9_z⟩ :=
    elim_entry (p := 1) (q := 2) (c := 2) (by decide) (by decide) (by decide) hg8
  have hkeep9 : ∀ k : Fin 5, (k = 3 ∨ k = 4) →
      ∀ i : Fin 5, (g9 : Matrix (Fin 5) (Fin 5) ℝ) i k = if i = k then 1 else 0 := by
    intro k hk
    have h7k : ∀ i : Fin 5, (g7 : Matrix (Fin 5) (Fin 5) ℝ) i k = if i = k then 1 else 0 := by
      rcases hk with rfl | rfl; exacts [hc3_7, hc4_7]
    have h8k : ∀ i : Fin 5, (g8 : Matrix (Fin 5) (Fin 5) ℝ) i k = if i = k then 1 else 0 := by
      have hz := h8_z k (by rcases hk with rfl | rfl <;> simp [h7k])
        (by rcases hk with rfl | rfl <;> simp [h7k])
      intro i; by_cases h1 : i = 0; · subst h1; rw [hz.1, if_neg (by rcases hk with rfl | rfl <;> decide)]
      by_cases h2 : i = 2; · subst h2; rw [hz.2, if_neg (by rcases hk with rfl | rfl <;> decide)]
      rw [h8_f i h1 h2 k, h7k i]
    have hz := h9_z k (by rcases hk with rfl | rfl <;> simp [h8k])
      (by rcases hk with rfl | rfl <;> simp [h8k])
    intro i; by_cases h1 : i = 1; · subst h1; rw [hz.1, if_neg (by rcases hk with rfl | rfl <;> decide)]
    by_cases h2 : i = 2; · subst h2; rw [hz.2, if_neg (by rcases hk with rfl | rfl <;> decide)]
    rw [h9_f i h1 h2 k, h8k i]
  have hc2_9z : ∀ i : Fin 5, i ≠ 2 → (g9 : Matrix (Fin 5) (Fin 5) ℝ) i 2 = 0 := by
    intro i hi; fin_cases i
    · change (g9 : Matrix (Fin 5) (Fin 5) ℝ) 0 2 = 0
      rw [h9_f 0 (by decide) (by decide) 2, h8_0]
    · exact h9_1
    · exact (hi rfl).elim
    · exact col_unit_implies_row_unit hg9 3 (hkeep9 3 (Or.inl rfl)) 2
    · exact col_unit_implies_row_unit hg9 4 (hkeep9 4 (Or.inr rfl)) 2
  have hc2_9 : ∀ i : Fin 5, (g9 : Matrix (Fin 5) (Fin 5) ℝ) i 2 = if i = 2 then 1 else 0 := by
    intro i; by_cases h : i = 2
    · subst h; simp [orth_col_diag_one hg9 (by decide) hc2_9z h9_2nn]
    · simp [h, hc2_9z i h]
  -- Step 4: Reduce col 1 to e_1 via Givens in (0,1); then g10 = 1 since det = 1.
  obtain ⟨g10, hg10, j10, h10_0, h10_1nn, h10_f, h10_z⟩ :=
    elim_entry (p := 0) (q := 1) (c := 1) (by decide) (by decide) (by decide) hg9
  have hkeep10 : ∀ k : Fin 5, (k = 2 ∨ k = 3 ∨ k = 4) →
      ∀ i : Fin 5, (g10 : Matrix (Fin 5) (Fin 5) ℝ) i k = if i = k then 1 else 0 := by
    intro k hk
    have h9k : ∀ i : Fin 5, (g9 : Matrix (Fin 5) (Fin 5) ℝ) i k = if i = k then 1 else 0 := by
      rcases hk with rfl | rfl | rfl
      exacts [hc2_9, hkeep9 3 (Or.inl rfl), hkeep9 4 (Or.inr rfl)]
    have hz := h10_z k (by rcases hk with rfl | rfl | rfl <;> simp [h9k])
      (by rcases hk with rfl | rfl | rfl <;> simp [h9k])
    intro i; by_cases h1 : i = 0; · subst h1; rw [hz.1, if_neg (by rcases hk with rfl | rfl | rfl <;> decide)]
    by_cases h2 : i = 1; · subst h2; rw [hz.2, if_neg (by rcases hk with rfl | rfl | rfl <;> decide)]
    rw [h10_f i h1 h2 k, h9k i]
  have hc1_10z : ∀ i : Fin 5, i ≠ 1 → (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 1 = 0 := by
    intro i hi; fin_cases i
    · exact h10_0
    · exact (hi rfl).elim
    · exact col_unit_implies_row_unit hg10 2 (hkeep10 2 (Or.inl rfl)) 1
    · exact col_unit_implies_row_unit hg10 3 (hkeep10 3 (Or.inr (Or.inl rfl))) 1
    · exact col_unit_implies_row_unit hg10 4 (hkeep10 4 (Or.inr (Or.inr rfl))) 1
  have hc1_10 : ∀ i : Fin 5, (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 1 = if i = 1 then 1 else 0 := by
    intro i; by_cases h : i = 1
    · subst h; simp [orth_col_diag_one hg10 (by decide) hc1_10z h10_1nn]
    · simp [h, hc1_10z i h]
  have hdiag10 : (g10 : Matrix (Fin 5) (Fin 5) ℝ) =
      Matrix.diagonal ![(g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0, 1, 1, 1, 1] := by
    have hr1 := col_unit_implies_row_unit hg10 1 hc1_10
    have hr2 := col_unit_implies_row_unit hg10 2 (hkeep10 2 (Or.inl rfl))
    have hr3 := col_unit_implies_row_unit hg10 3 (hkeep10 3 (Or.inr (Or.inl rfl)))
    have hr4 := col_unit_implies_row_unit hg10 4 (hkeep10 4 (Or.inr (Or.inr rfl)))
    ext i j
    fin_cases j
    · fin_cases i <;> simp [hr1 0, hr2 0, hr3 0, hr4 0]
    · change (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 1 =
        Matrix.diagonal ![(g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0, 1, 1, 1, 1] i 1
      rw [hc1_10 i]; by_cases h : i = 1
      · rw [h]; rfl
      · simp only [if_neg h, Matrix.diagonal_apply_ne _ h]
    · change (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 2 =
        Matrix.diagonal ![(g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0, 1, 1, 1, 1] i 2
      rw [hkeep10 2 (Or.inl rfl) i]; by_cases h : i = 2
      · rw [h]; rfl
      · simp only [if_neg h, Matrix.diagonal_apply_ne _ h]
    · change (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 3 =
        Matrix.diagonal ![(g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0, 1, 1, 1, 1] i 3
      rw [hkeep10 3 (Or.inr (Or.inl rfl)) i]; by_cases h : i = 3
      · rw [h]; rfl
      · simp only [if_neg h, Matrix.diagonal_apply_ne _ h]
    · change (g10 : Matrix (Fin 5) (Fin 5) ℝ) i 4 =
        Matrix.diagonal ![(g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0, 1, 1, 1, 1] i 4
      rw [hkeep10 4 (Or.inr (Or.inr rfl)) i]; by_cases h : i = 4
      · rw [h]; rfl
      · simp only [if_neg h, Matrix.diagonal_apply_ne _ h]
  have h00 : (g10 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 = 1 := by
    have hd := hg10.2.1
    rw [hdiag10, Matrix.det_diagonal] at hd
    simpa [Fin.prod_univ_five] using hd
  have hg10_eq : g10 = 1 := by
    apply Units.ext; rw [hdiag10, h00]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hg10_eq]
  exact (((((j4.trans j5).trans j6).trans j7).trans j8).trans j9).trans j10

/-! ### Part 4: Lie algebra `𝔰𝔬(4, 1)`, semisimplicity, and Cartan–Iwasawa datum `(a₀, H₀)` -/

private def so41Alg : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
  {X | X.transpose * lorentzJ + lorentzJ * X = 0}

private theorem so41Alg_entries {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : X ∈ so41Alg) :
    (∀ i : Fin 5, X i i = 0) ∧
    (∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → X j i = -X i j) ∧
    (∀ i : Fin 5, i ≠ 4 → X 4 i = X i 4) := by
  refine ⟨fun i => ?_, fun i j hi hj => ?_, fun i hi => ?_⟩
  · have h := congrFun (congrFun hX i) i
    simp only [Matrix.add_apply, lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      lorentzJ_diag, Matrix.transpose_apply, Matrix.zero_apply] at h
    by_cases hi : i = 4
    · simp only [if_pos hi] at h; linarith
    · simp only [if_neg hi] at h; linarith
  · have h := congrFun (congrFun hX i) j
    simp only [Matrix.add_apply, lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      lorentzJ_diag, Matrix.transpose_apply, Matrix.zero_apply, if_neg hi, if_neg hj] at h
    linarith
  · have h := congrFun (congrFun hX i) 4
    simp only [Matrix.add_apply, lorentzJ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      lorentzJ_diag, Matrix.transpose_apply, Matrix.zero_apply, if_neg hi, reduceIte] at h
    linarith

private theorem exp_mem_so41_of_alg {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : X ∈ so41Alg) :
    IsSO41 (NormedSpace.exp X) := by
  have hJ_one : ∀ t : ℝ,
      (NormedSpace.exp (t • X)).transpose * lorentzJ * NormedSpace.exp (t • X) = lorentzJ := by
    intro t
    have htr : (t • X).transpose = lorentzJ * (-(t • X)) * lorentzJ := by
      have h1 : X.transpose = -(lorentzJ * X * lorentzJ) := by
        have h := congrArg (· * lorentzJ) hX
        simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, lorentzJ_sq,
          Matrix.mul_one] at h
        rw [← Matrix.mul_assoc lorentzJ X lorentzJ] at h
        exact eq_neg_of_add_eq_zero_left h
      simp only [Matrix.transpose_smul, h1, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_neg]
    let uJ : (Matrix (Fin 5) (Fin 5) ℝ)ˣ := ⟨lorentzJ, lorentzJ, lorentzJ_sq, lorentzJ_sq⟩
    have hconj : NormedSpace.exp (lorentzJ * (-(t • X)) * lorentzJ) =
        lorentzJ * NormedSpace.exp (-(t • X)) * lorentzJ := by
      simpa [uJ, Matrix.mul_assoc] using Matrix.exp_units_conj uJ (-(t • X))
    rw [← Matrix.exp_transpose, htr, hconj]
    have hexp_mul : NormedSpace.exp (-(t • X)) * NormedSpace.exp (t • X) = 1 := by
      rw [← Matrix.exp_add_of_commute (-(t • X)) (t • X) (Commute.neg_left (Commute.refl (t • X))),
        neg_add_cancel, NormedSpace.exp_zero]
    calc lorentzJ * NormedSpace.exp (-(t • X)) * lorentzJ * lorentzJ * NormedSpace.exp (t • X)
        = lorentzJ * (NormedSpace.exp (-(t • X)) * (lorentzJ * lorentzJ) *
            NormedSpace.exp (t • X)) := by simp only [Matrix.mul_assoc]
      _ = lorentzJ := by rw [lorentzJ_sq, Matrix.mul_one, hexp_mul, Matrix.mul_one]
  have hexp_cont : Continuous (fun t : ℝ => NormedSpace.exp (t • X)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hdet : (NormedSpace.exp X).det = 1 := by
    have hsq : ∀ t : ℝ, (NormedSpace.exp (t • X)).det ^ 2 = 1 := fun t => by
      have h := congrArg Matrix.det (hJ_one t)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, lorentzJ_det] at h; nlinarith
    have hc : Continuous (fun t : ℝ => (NormedSpace.exp (t • X)).det) := hexp_cont.matrix_det
    have h0 : (NormedSpace.exp ((0 : ℝ) • X)).det = 1 := by simp
    by_contra hne
    have hne1 : (NormedSpace.exp ((1 : ℝ) • X)).det ≠ 1 := by rwa [one_smul]
    have hm1 : (NormedSpace.exp ((1 : ℝ) • X)).det = -1 :=
      (sq_eq_one_iff.1 (hsq 1)).resolve_left hne1
    have hmem : (0 : ℝ) ∈ (fun t : ℝ => (NormedSpace.exp (t • X)).det) '' Set.Icc 0 1 :=
      intermediate_value_Icc' zero_le_one hc.continuousOn
        ⟨by rw [hm1]; norm_num, by rw [h0]; norm_num⟩
    rcases hmem with ⟨t, _, ht⟩
    have h := hsq t; dsimp only at ht; rw [ht] at h; norm_num at h
  have h44 : 0 < (NormedSpace.exp X) 4 4 := by
    have hcont : Continuous (fun t : ℝ => (NormedSpace.exp (t • X)) 4 4) :=
      (continuous_apply 4).comp ((continuous_apply 4).comp hexp_cont)
    have h0 : (NormedSpace.exp ((0 : ℝ) • X)) 4 4 = 1 := by
      rw [zero_smul, NormedSpace.exp_zero]; rfl
    by_contra hle
    push Not at hle
    have h1le : (NormedSpace.exp ((1 : ℝ) • X)) 4 4 ≤ 0 := by rwa [one_smul]
    have hmem : (0 : ℝ) ∈ (fun t : ℝ => (NormedSpace.exp (t • X)) 4 4) '' Set.Icc 0 1 :=
      intermediate_value_Icc' zero_le_one hcont.continuousOn
        ⟨h1le, by rw [h0]; exact zero_le_one⟩
    rcases hmem with ⟨t, _, ht⟩
    have hc := lorentz_col4_eq (hJ_one t)
    dsimp only at ht; rw [ht] at hc
    nlinarith [sq_nonneg ((NormedSpace.exp (t • X)) 0 4),
      sq_nonneg ((NormedSpace.exp (t • X)) 1 4),
      sq_nonneg ((NormedSpace.exp (t • X)) 2 4),
      sq_nonneg ((NormedSpace.exp (t • X)) 3 4)]
  exact ⟨by simpa using hJ_one 1, hdet, h44⟩

private theorem matLieAlgebra_so41 : matLieAlgebra so41 = so41Alg := by
  ext X; constructor
  · intro hX
    have hJ : ∀ t : ℝ,
        (NormedSpace.exp (t • X)).transpose * lorentzJ * NormedSpace.exp (t • X) = lorentzJ := by
      intro t; obtain ⟨g, hg, hge⟩ := hX t; rw [← hge]; exact hg.1
    have hdt : ∀ i j : Fin 5, HasDerivAt
        (fun t : ℝ => ((NormedSpace.exp (t • X)).transpose * lorentzJ *
          NormedSpace.exp (t • X)) i j)
        ((X.transpose * lorentzJ + lorentzJ * X) i j) 0 := fun i j => by
      have he : ∀ p q : Fin 5, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) p q) (X p q) 0 :=
        fun p q => by
          have hd := hasDerivAt_exp_smul_const X (0 : ℝ)
          rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
          let L : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] ℝ :=
            ((LinearMap.proj (R := ℝ) q).comp
              (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => Fin 5 → ℝ) p)).toContinuousLinearMap
          exact L.hasFDerivAt.comp_hasDerivAt 0 hd
      have hfn : (fun t : ℝ => ((NormedSpace.exp (t • X)).transpose * lorentzJ *
          NormedSpace.exp (t • X)) i j) =
          fun t => ∑ k : Fin 5, (lorentzJ k k * (NormedSpace.exp (t • X)) k i) *
            (NormedSpace.exp (t • X)) k j := by
        ext t
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [lorentzJ, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply_eq]
        ring
      rw [hfn]
      have hs := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) =>
        ((he k i).const_mul (lorentzJ k k)).mul (he k j)
      refine hs.congr_deriv ?_
      rw [zero_smul, NormedSpace.exp_zero, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin 5, lorentzJ k k * X k i * (1 : Matrix (Fin 5) (Fin 5) ℝ) k j) =
          (X.transpose * lorentzJ) i j := by
        rw [Finset.sum_eq_single j]
        · simp only [lorentzJ, Matrix.one_apply_eq, Matrix.mul_diagonal, Matrix.transpose_apply,
            Matrix.diagonal_apply_eq]
          ring
        · intro k _ hkj; rw [Matrix.one_apply_ne hkj, mul_zero]
        · exact fun h => (h (Finset.mem_univ j)).elim
      have hs2 : (∑ k : Fin 5, lorentzJ k k * (1 : Matrix (Fin 5) (Fin 5) ℝ) k i * X k j) =
          (lorentzJ * X) i j := by
        rw [Finset.sum_eq_single i]
        · simp only [lorentzJ, Matrix.one_apply_eq, Matrix.diagonal_mul,
            Matrix.diagonal_apply_eq, mul_one]
        · intro k _ hki; rw [Matrix.one_apply_ne hki, mul_zero, zero_mul]
        · exact fun h => (h (Finset.mem_univ i)).elim
      rw [hs1, hs2, Matrix.add_apply]
    ext i j
    have hc : HasDerivAt (fun t : ℝ =>
        ((NormedSpace.exp (t • X)).transpose * lorentzJ * NormedSpace.exp (t • X)) i j) 0 0 := by
      simpa only [hJ] using hasDerivAt_const (0 : ℝ) (lorentzJ i j)
    simpa using (hdt i j).unique hc
  · intro hX t
    have hsm : t • X ∈ so41Alg := by
      change (t • X).transpose * lorentzJ + lorentzJ * (t • X) = 0
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
    have hexp := exp_mem_so41_of_alg hsm
    exact ⟨mkGL5 (NormedSpace.exp (t • X)) hexp.1, hexp, rfl⟩

private def rotGen (p q : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.single p q 1 - Matrix.single q p 1

private def boostGen (p : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.single p 4 1 + Matrix.single 4 p 1

private theorem rotGen_mem {p q : Fin 5} (hp : p ≠ 4) (hq : q ≠ 4) : rotGen p q ∈ so41Alg := by
  change (rotGen p q).transpose * lorentzJ + lorentzJ * rotGen p q = 0
  ext i j
  simp only [rotGen, lorentzJ, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    lorentzJ_diag, Matrix.transpose_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply]
  have h1 : (if p = j ∧ q = i then (1 : ℝ) else 0) = if q = i ∧ p = j then 1 else 0 :=
    if_congr and_comm rfl rfl
  have h2 : (if q = j ∧ p = i then (1 : ℝ) else 0) = if p = i ∧ q = j then 1 else 0 :=
    if_congr and_comm rfl rfl
  rw [h1, h2]
  by_cases hi : i = 4 <;> by_cases hj : j = 4
  · rw [hi, hj]; simp only [hp, hq, false_and, if_false]; ring
  · rw [hi]; simp only [hp, hq, false_and, if_false]; ring
  · rw [hj]; simp only [hp, hq, and_false, if_false]; ring
  · simp only [if_neg hi, if_neg hj, mul_one, one_mul]; ring

private theorem boostGen_mem {p : Fin 5} (hp : p ≠ 4) : boostGen p ∈ so41Alg := by
  change (boostGen p).transpose * lorentzJ + lorentzJ * boostGen p = 0
  ext i j
  simp only [boostGen, lorentzJ, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    lorentzJ_diag, Matrix.transpose_apply, Matrix.single_apply, Matrix.zero_apply]
  have h1 : (if p = j ∧ 4 = i then (1 : ℝ) else 0) = if 4 = i ∧ p = j then 1 else 0 :=
    if_congr and_comm rfl rfl
  have h2 : (if 4 = j ∧ p = i then (1 : ℝ) else 0) = if p = i ∧ 4 = j then 1 else 0 :=
    if_congr and_comm rfl rfl
  rw [h1, h2]
  by_cases hi : i = 4 <;> by_cases hj : j = 4
  · rw [hi, hj]; simp only [hp, false_and, and_false, if_false]; ring
  · rw [hi]; simp only [if_true, if_neg hj, Ne.symm hj, and_false, if_false]; ring
  · rw [hj]; simp only [if_true, if_neg hi, Ne.symm hi, false_and, if_false]; ring
  · simp only [Ne.symm hi, Ne.symm hj, false_and, and_false, if_false]; ring

private def lieBr (A B : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  A * B - B * A

private theorem triple_bracket_isolate {p q r s : Fin 5}
    (hp : p ≠ 4) (hq : q ≠ 4) (hr : r ≠ 4) (hs : s ≠ 4)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : X ∈ so41Alg) :
    lieBr (rotGen r s) (lieBr (rotGen q r) (lieBr (rotGen p q) X)) = -(X p 4) • boostGen s := by
  obtain ⟨_, hskew, hsym⟩ := so41Alg_entries hX
  have hexh : ∀ x : Fin 5, x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = 4 := fun x => by
    have hcard : ({p, q, r, s, (4 : Fin 5)} : Finset (Fin 5)).card = 5 := by
      simp [hp, hq, hr, hs, hpq, hpr, hps, hqr, hqs, hrs]
    have huniv : ({p, q, r, s, (4 : Fin 5)} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hx : x ∈ ({p, q, r, s, (4 : Fin 5)} : Finset (Fin 5)) := by
      rw [huniv]; exact Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hsingleL : ∀ (a b i j : Fin 5) (M : Matrix (Fin 5) (Fin 5) ℝ),
      (Matrix.single a b (1 : ℝ) * M) i j = if i = a then M b j else 0 := fun a b i j M => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases h : i = a
      · rw [Matrix.single_apply, if_pos ⟨h.symm, rfl⟩, one_mul, if_pos h]
      · rw [Matrix.single_apply, if_neg (fun hc => h hc.1.symm), zero_mul, if_neg h]
    · intro k _ hkb; rw [Matrix.single_apply, if_neg (fun hc => hkb hc.2.symm), zero_mul]
    · exact fun h => (h (Finset.mem_univ b)).elim
  have hsingleR : ∀ (a b i j : Fin 5) (M : Matrix (Fin 5) (Fin 5) ℝ),
      (M * Matrix.single a b (1 : ℝ)) i j = if j = b then M i a else 0 := fun a b i j M => by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases h : j = b
      · rw [Matrix.single_apply, if_pos ⟨rfl, h.symm⟩, mul_one, if_pos h]
      · rw [Matrix.single_apply, if_neg (fun hc => h hc.2.symm), mul_zero, if_neg h]
    · intro k _ hka; rw [Matrix.single_apply, if_neg (fun hc => hka hc.1.symm), mul_zero]
    · exact fun h => (h (Finset.mem_univ a)).elim
  have hmulL : ∀ (a b i j : Fin 5) (M : Matrix (Fin 5) (Fin 5) ℝ),
      (rotGen a b * M) i j = (if i = a then M b j else 0) - (if i = b then M a j else 0) :=
    fun a b i j M => by simp only [rotGen, Matrix.sub_mul, Matrix.sub_apply, hsingleL]
  have hmulR : ∀ (a b i j : Fin 5) (M : Matrix (Fin 5) (Fin 5) ℝ),
      (M * rotGen a b) i j = (if j = b then M i a else 0) - (if j = a then M i b else 0) :=
    fun a b i j M => by simp only [rotGen, Matrix.mul_sub, Matrix.sub_apply, hsingleR]
  obtain ⟨hd, _, _⟩ := so41Alg_entries hX
  have hqpX : X q p = -X p q := hskew p q hp hq
  have hrpX : X r p = -X p r := hskew p r hp hr
  have hspX : X s p = -X p s := hskew p s hp hs
  have hrqX : X r q = -X q r := hskew q r hq hr
  have h4p : X 4 p = X p 4 := hsym p hp
  ext i j
  simp only [lieBr, Matrix.sub_apply, hmulL, hmulR, Matrix.smul_apply, smul_eq_mul,
    boostGen, Matrix.add_apply, Matrix.single_apply]
  rcases hexh i with hi | hi | hi | hi | hi <;>
    rcases hexh j with hj | hj | hj | hj | hj <;>
    simp only [hi, hj, if_true, if_false, hs, hpq, hpr, hps, hqr, hqs, hrs,
      Ne.symm hp, Ne.symm hq, Ne.symm hr, Ne.symm hs, Ne.symm hpq, Ne.symm hpr,
      Ne.symm hps, Ne.symm hqr, Ne.symm hqs, Ne.symm hrs, and_self, and_false, false_and,
      hd p, hd q, hqpX, hrpX, hspX, hrqX, h4p] <;> ring

private theorem isSemisimple_so41Alg : IsSemisimpleMatrixLieAlgebra so41Alg := by
  have hsub : IsLieSubalgebra so41Alg := by
    refine ⟨by simp [so41Alg], fun X hX Y hY => ?_, fun c X hX => ?_, fun X hX Y hY => ?_⟩
    · change (X + Y).transpose * lorentzJ + lorentzJ * (X + Y) = 0
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      calc X.transpose * lorentzJ + Y.transpose * lorentzJ + (lorentzJ * X + lorentzJ * Y)
          = (X.transpose * lorentzJ + lorentzJ * X) + (Y.transpose * lorentzJ + lorentzJ * Y) := by
            abel
        _ = 0 := by rw [hX, hY, add_zero]
    · change (c • X).transpose * lorentzJ + lorentzJ * (c • X) = 0
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
    · change (X * Y - Y * X).transpose * lorentzJ + lorentzJ * (X * Y - Y * X) = 0
      have hXt : X.transpose * lorentzJ = -(lorentzJ * X) := eq_neg_of_add_eq_zero_left hX
      have hYt : Y.transpose * lorentzJ = -(lorentzJ * Y) := eq_neg_of_add_eq_zero_left hY
      have h1 : Y.transpose * (X.transpose * lorentzJ) = lorentzJ * Y * X := by
        rw [hXt, Matrix.mul_neg, ← Matrix.mul_assoc, hYt, Matrix.neg_mul, neg_neg]
      have h2 : X.transpose * (Y.transpose * lorentzJ) = lorentzJ * X * Y := by
        rw [hYt, Matrix.mul_neg, ← Matrix.mul_assoc, hXt, Matrix.neg_mul, neg_neg]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc lorentzJ] at h1 h2 ⊢
      rw [h1, h2]; abel
  refine ⟨hsub, ⟨boostGen 3, boostGen_mem (by decide), fun h => by
    have := congrFun (congrFun h 3) 4; simp [boostGen, Matrix.single] at this⟩,
    fun I hI hab X hXI => ?_⟩
  have hboost0 : ∀ Y ∈ I, ∀ p : Fin 5, p ≠ 4 → Y p 4 = 0 := by
    intro Y hYI p hp
    have h4 : ∃ q r s : Fin 5, q ≠ 4 ∧ r ≠ 4 ∧ s ≠ 4 ∧
        p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
      fin_cases p
      · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩
      · exact (hp rfl).elim
    obtain ⟨q, r, s, hq, hr, hs, hpq, hpr, hps, hqr, hqs, hrs⟩ := h4
    have hW : -(Y p 4) • boostGen s ∈ I := by
      rw [← triple_bracket_isolate hp hq hr hs hpq hpr hps hqr hqs hrs (hI.1 hYI)]
      exact hI.2.2.2.2 _ (rotGen_mem hr hs) _
        (hI.2.2.2.2 _ (rotGen_mem hq hr) _ (hI.2.2.2.2 _ (rotGen_mem hp hq) _ hYI))
    have hW' : lieBr (boostGen r) (-(Y p 4) • boostGen s) ∈ I :=
      hI.2.2.2.2 _ (boostGen_mem hr) _ hW
    have hcomm := congrFun (congrFun (hab _ hW' _ hW) r) 4
    have hval : (lieBr (boostGen r) (-(Y p 4) • boostGen s) * (-(Y p 4) • boostGen s) -
        (-(Y p 4) • boostGen s) * lieBr (boostGen r) (-(Y p 4) • boostGen s)) r 4 =
        Y p 4 ^ 2 := by
      let c : ℝ := -(Y p 4)
      have hpull : lieBr (boostGen r) (c • boostGen s) * (c • boostGen s) -
          (c • boostGen s) * lieBr (boostGen r) (c • boostGen s) =
          (c * c) • ((boostGen r * boostGen s - boostGen s * boostGen r) * boostGen s -
            boostGen s * (boostGen r * boostGen s - boostGen s * boostGen r)) := by
        simp only [lieBr, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
      have hbr : ((boostGen r * boostGen s - boostGen s * boostGen r) * boostGen s -
          boostGen s * (boostGen r * boostGen s - boostGen s * boostGen r)) r 4 = 1 := by
        fin_cases r <;> fin_cases s <;> (try contradiction) <;>
          simp [boostGen, Matrix.single, Matrix.mul_apply]
      change (lieBr (boostGen r) (c • boostGen s) * (c • boostGen s) -
        (c • boostGen s) * lieBr (boostGen r) (c • boostGen s)) r 4 = Y p 4 ^ 2
      rw [hpull, Matrix.smul_apply, hbr, smul_eq_mul, mul_one]
      dsimp [c]; ring
    rw [hval] at hcomm
    exact sq_eq_zero_iff.1 hcomm
  have hrot0 : ∀ p q : Fin 5, p ≠ 4 → q ≠ 4 → p ≠ q → X p q = 0 := by
    intro p q hp hq hpq
    have hZ : lieBr (boostGen q) X ∈ I := hI.2.2.2.2 _ (boostGen_mem hq) _ hXI
    have hz0 := hboost0 _ hZ p hp
    have hev : (lieBr (boostGen q) X) p 4 = -X p q := by
      have hd4 := (so41Alg_entries (hI.1 hXI)).1 4
      fin_cases p <;> fin_cases q <;> (try contradiction) <;>
        simp [lieBr, boostGen, Matrix.single, Matrix.mul_apply]
    linarith
  obtain ⟨hdiag, _, hsym⟩ := so41Alg_entries (hI.1 hXI)
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · by_cases hi4 : i = 4
    · subst hi4; simp [hsym j (Ne.symm hij), hboost0 X hXI j (Ne.symm hij)]
    · by_cases hj4 : j = 4
      · subst hj4; simp [hboost0 X hXI i hi4]
      · simp [hrot0 i j hi4 hj4 hij]

private theorem isRealSemisimple_so41 : IsRealSemisimpleMatrixLieGroup so41 := by
  refine ⟨isClosed_so41, isConnected_so41, ?_, fun g hg => ?_⟩
  · rw [matLieAlgebra_so41]; exact isSemisimple_so41Alg
  · have htr : IsSO41 (g : Matrix (Fin 5) (Fin 5) ℝ).transpose :=
      ⟨by simpa using (lorentz_inv_form hg.1).2.2,
       by rw [Matrix.det_transpose, hg.2.1], hg.2.2⟩
    exact ⟨mkGL5 _ htr.1, htr, rfl⟩

private def H0 : Matrix (Fin 5) (Fin 5) ℝ := boostGen 3

private def a0 : Set (Matrix (Fin 5) (Fin 5) ℝ) := {H | ∃ c : ℝ, H = c • H0}

private theorem isCartanIwasawa_so41 : IsCartanIwasawaDatum so41 a0 H0 := by
  have hH0 : H0 ∈ so41Alg := boostGen_mem (by decide)
  have hH0t : H0.transpose = H0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H0, boostGen, Matrix.single]
  have hH0ne : H0 ≠ 0 := fun h => by
    have := congrFun (congrFun h 3) 4; simp [H0, boostGen, Matrix.single] at this
  refine ⟨⟨⟨0, by simp⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨H0, ⟨1, by simp⟩, hH0ne⟩, ⟨1, by simp⟩, ?_⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, (add_smul c₁ c₂ H0).symm⟩
  · rintro c _ ⟨c₁, rfl⟩; exact ⟨c * c₁, (mul_smul c c₁ H0).symm⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    exact ⟨0, by simp [smul_smul, mul_comm c₁ c₂]⟩
  · rintro _ ⟨c, rfl⟩
    rw [matLieAlgebra_so41]
    refine ⟨?_, by rw [Matrix.transpose_smul, hH0t]⟩
    change (c • H0).transpose * lorentzJ + lorentzJ * (c • H0) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hH0, smul_zero]
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    simp [smul_smul, mul_comm c₁ c₂]
  · intro Y hY hYt hcomm
    rw [matLieAlgebra_so41] at hY
    obtain ⟨hdiag, hskew, hsym⟩ := so41Alg_entries hY
    have hskew0 : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → Y i j = 0 := fun i j hi hj => by
      have h1 := hskew i j hi hj
      have h2 := congrFun (congrFun hYt i) j
      simp only [Matrix.transpose_apply] at h2; linarith
    have hc0 : ∀ i : Fin 5, i ≠ 3 → i ≠ 4 → Y i 4 = 0 := fun i hi3 hi4 => by
      have h := congrFun (congrFun (hcomm H0 ⟨1, by simp⟩) 3) i
      have hs := hsym i hi4
      simp only [Matrix.sub_apply, Matrix.mul_apply, H0, boostGen, Matrix.add_apply,
        Matrix.single_apply, Fin.sum_univ_five, Matrix.zero_apply] at h
      fin_cases i <;> (try contradiction) <;> simp at h hs ⊢ <;> linarith
    refine ⟨Y 3 4, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H0, boostGen, Matrix.single, hdiag, hskew0, hc0, hsym]
  · rintro α ⟨_, ⟨c, rfl⟩, hαc⟩ ⟨X, _, hXne, heig⟩ hα0
    have h1 := heig H0 ⟨1, by simp⟩
    rw [hα0, zero_smul] at h1
    have h2 := heig (c • H0) ⟨c, rfl⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h1, smul_zero] at h2
    exact (smul_eq_zero.1 h2.symm).elim hαc hXne

/-! ### Part 5: Non-solvable `SO(3)` subgroup inside `P` vs solvability of `SL(n, 𝕜)` Borels -/

private theorem givens_mem_P {p q : Fin 5} (hpq : p ≠ q)
    (hp3 : p ≠ 3) (hp4 : p ≠ 4) (hq3 : q ≠ 3) (hq4 : q ≠ 4) (θ : ℝ) :
    givens p q hpq hp4 hq4 θ ∈ minimalParabolic so41 a0 H0 := by
  refine Subgroup.subset_closure (Or.inl (Or.inl ⟨givensMat_orth hpq θ, ?_⟩))
  rintro _ ⟨c, rfl⟩
  change givensMat p q θ * (c • H0) = c • H0 * givensMat p q θ
  rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  ext i j
  fin_cases p <;> fin_cases q <;> (try contradiction) <;>
    fin_cases i <;> fin_cases j <;>
    simp [givensMat, H0, boostGen, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five]

private noncomputable def rx (θ : ℝ) : minimalParabolic so41 a0 H0 :=
  ⟨givens 1 2 (by decide) (by decide) (by decide) θ,
   givens_mem_P (by decide) (by decide) (by decide) (by decide) (by decide) θ⟩

private noncomputable def ry (θ : ℝ) : minimalParabolic so41 a0 H0 :=
  ⟨givens 2 0 (by decide) (by decide) (by decide) θ,
   givens_mem_P (by decide) (by decide) (by decide) (by decide) (by decide) θ⟩

private noncomputable def rz (θ : ℝ) : minimalParabolic so41 a0 H0 :=
  ⟨givens 0 1 (by decide) (by decide) (by decide) θ,
   givens_mem_P (by decide) (by decide) (by decide) (by decide) (by decide) θ⟩

private theorem givens_inv_mat {p q : Fin 5} (hpq : p ≠ q) (hp : p ≠ 4) (hq : q ≠ 4) (θ : ℝ) :
    ((↑(givens p q hpq hp hq θ)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) = givensMat p q (-θ) := by
  have h1 : (givensMat p q θ) * ((↑(givens p q hpq hp hq θ)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) = 1 := by
    exact Units.mul_inv (givens p q hpq hp hq θ).1
  calc ((↑(givens p q hpq hp hq θ)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ))
      = givensMat p q (-θ) * (givensMat p q θ *
          ((↑(givens p q hpq hp hq θ)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ))) := by
        rw [← Matrix.mul_assoc, givensMat_add hpq, neg_add_cancel, givensMat_zero hpq, Matrix.one_mul]
    _ = givensMat p q (-θ) := by rw [h1, Matrix.mul_one]

private theorem comm_rx (θ : ℝ) :
    rx (θ / 2) * ry Real.pi * (rx (θ / 2))⁻¹ * (ry Real.pi)⁻¹ = rx θ := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change givensMat 1 2 (θ / 2) * givensMat 2 0 Real.pi *
    ((↑(givens 1 2 (by decide) (by decide) (by decide) (θ / 2))⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) *
    ((↑(givens 2 0 (by decide) (by decide) (by decide) Real.pi)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) =
    givensMat 1 2 θ
  rw [givens_inv_mat, givens_inv_mat]
  have hconj : givensMat 2 0 Real.pi * givensMat 1 2 (-(θ / 2)) * givensMat 2 0 (-Real.pi) =
      givensMat 1 2 (θ / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [givensMat, Matrix.mul_apply, Fin.sum_univ_five]
  calc givensMat 1 2 (θ / 2) * givensMat 2 0 Real.pi *
        givensMat 1 2 (-(θ / 2)) * givensMat 2 0 (-Real.pi)
      = givensMat 1 2 (θ / 2) *
          (givensMat 2 0 Real.pi * givensMat 1 2 (-(θ / 2)) * givensMat 2 0 (-Real.pi)) := by
        simp [Matrix.mul_assoc]
    _ = givensMat 1 2 θ := by rw [hconj, givensMat_add (by decide), add_halves]

private theorem comm_ry (θ : ℝ) :
    ry (θ / 2) * rz Real.pi * (ry (θ / 2))⁻¹ * (rz Real.pi)⁻¹ = ry θ := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change givensMat 2 0 (θ / 2) * givensMat 0 1 Real.pi *
    ((↑(givens 2 0 (by decide) (by decide) (by decide) (θ / 2))⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) *
    ((↑(givens 0 1 (by decide) (by decide) (by decide) Real.pi)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) =
    givensMat 2 0 θ
  rw [givens_inv_mat, givens_inv_mat]
  have hconj : givensMat 0 1 Real.pi * givensMat 2 0 (-(θ / 2)) * givensMat 0 1 (-Real.pi) =
      givensMat 2 0 (θ / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [givensMat, Matrix.mul_apply, Fin.sum_univ_five]
  calc givensMat 2 0 (θ / 2) * givensMat 0 1 Real.pi *
        givensMat 2 0 (-(θ / 2)) * givensMat 0 1 (-Real.pi)
      = givensMat 2 0 (θ / 2) *
          (givensMat 0 1 Real.pi * givensMat 2 0 (-(θ / 2)) * givensMat 0 1 (-Real.pi)) := by
        simp [Matrix.mul_assoc]
    _ = givensMat 2 0 θ := by rw [hconj, givensMat_add (by decide), add_halves]

private theorem comm_rz (θ : ℝ) :
    rz (θ / 2) * rx Real.pi * (rz (θ / 2))⁻¹ * (rx Real.pi)⁻¹ = rz θ := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change givensMat 0 1 (θ / 2) * givensMat 1 2 Real.pi *
    ((↑(givens 0 1 (by decide) (by decide) (by decide) (θ / 2))⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) *
    ((↑(givens 1 2 (by decide) (by decide) (by decide) Real.pi)⁻¹.1 : Matrix (Fin 5) (Fin 5) ℝ)) =
    givensMat 0 1 θ
  rw [givens_inv_mat, givens_inv_mat]
  have hconj : givensMat 1 2 Real.pi * givensMat 0 1 (-(θ / 2)) * givensMat 1 2 (-Real.pi) =
      givensMat 0 1 (θ / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [givensMat, Matrix.mul_apply, Fin.sum_univ_five]
  calc givensMat 0 1 (θ / 2) * givensMat 1 2 Real.pi *
        givensMat 0 1 (-(θ / 2)) * givensMat 1 2 (-Real.pi)
      = givensMat 0 1 (θ / 2) *
          (givensMat 1 2 Real.pi * givensMat 0 1 (-(θ / 2)) * givensMat 1 2 (-Real.pi)) := by
        simp [Matrix.mul_assoc]
    _ = givensMat 0 1 θ := by rw [hconj, givensMat_add (by decide), add_halves]

private theorem rotations_mem_derivedSeries (r : ℕ) :
    ∀ θ : ℝ, rx θ ∈ derivedSeries (minimalParabolic so41 a0 H0) r ∧
      ry θ ∈ derivedSeries (minimalParabolic so41 a0 H0) r ∧
      rz θ ∈ derivedSeries (minimalParabolic so41 a0 H0) r := by
  induction r with
  | zero => intro _; simp [derivedSeries_zero]
  | succ r ih =>
    intro θ; rw [derivedSeries_succ]
    have h1 := Subgroup.commutator_mem_commutator (ih (θ / 2)).1 (ih Real.pi).2.1
    have h2 := Subgroup.commutator_mem_commutator (ih (θ / 2)).2.1 (ih Real.pi).2.2
    have h3 := Subgroup.commutator_mem_commutator (ih (θ / 2)).2.2 (ih Real.pi).1
    rw [commutatorElement_def, comm_rx θ] at h1
    rw [commutatorElement_def, comm_ry θ] at h2
    rw [commutatorElement_def, comm_rz θ] at h3
    exact ⟨h1, h2, h3⟩

private theorem map_derivedSeries_mem {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : G₁ →* G₂) (r : ℕ) {x : G₁} (hx : x ∈ derivedSeries G₁ r) :
    ψ x ∈ derivedSeries G₂ r := by
  induction r generalizing x with
  | zero => simp [derivedSeries_zero]
  | succ r ih =>
    rw [derivedSeries_succ] at hx ⊢
    refine Subgroup.closure_induction ?_ (by rw [map_one]; exact one_mem _)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact mul_mem ha hb)
      (fun _ _ ha => by rw [map_inv]; exact inv_mem ha) hx
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (ih ha) (ih hb)

private theorem no_bruhat_embedding {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (φ : so41 →* Matrix.SpecialLinearGroup (Fin n) 𝕜)
    (h : Matrix.GeneralLinearGroup (Fin n) 𝕜)
    (hinj : Function.Injective φ) (hind : InducesBruhatCells a0 H0 φ h) : False := by
  let P := minimalParabolic so41 a0 H0
  have hPcell : (P : Set so41) ∈ bruhatCells so41 a0 H0 := by
    refine ⟨1, ⟨by simp [IsOrthogonalElem], fun H hH => by simpa using hH⟩, ?_⟩
    ext g; refine ⟨fun hg => ⟨g, hg, 1, P.one_mem, by simp⟩, ?_⟩
    rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    simpa using P.mul_mem hp₁ hp₂
  rw [hind] at hPcell
  rcases hPcell with ⟨_, C, hC, hPeq⟩
  have h1C : (1 : Matrix.SpecialLinearGroup (Fin n) 𝕜) ∈ C := by
    have h1P : (1 : so41) ∈ (P : Set so41) := P.one_mem
    rw [hPeq] at h1P; simpa using h1P
  have hh1 : (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (h : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Units.inv_mul h
  have hh2 : (h : Matrix (Fin n) (Fin n) 𝕜) * (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Units.mul_inv h
  let conjSL : Matrix.SpecialLinearGroup (Fin n) 𝕜 →* Matrix.SpecialLinearGroup (Fin n) 𝕜 :=
    { toFun := fun x =>
        ⟨(↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (x : Matrix (Fin n) (Fin n) 𝕜) *
          (h : Matrix (Fin n) (Fin n) 𝕜), by
          rw [Matrix.det_mul, Matrix.det_mul, x.2, mul_one, ← Matrix.det_mul, hh1, Matrix.det_one]⟩
      map_one' := by
        apply Subtype.ext
        change (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * 1 * (h : Matrix (Fin n) (Fin n) 𝕜) = 1
        rw [Matrix.mul_one, hh1]
      map_mul' := fun x y => by
        apply Subtype.ext
        change (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * ((x : Matrix (Fin n) (Fin n) 𝕜) *
            (y : Matrix (Fin n) (Fin n) 𝕜)) * (h : Matrix (Fin n) (Fin n) 𝕜) =
          (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (x : Matrix (Fin n) (Fin n) 𝕜) *
            (h : Matrix (Fin n) (Fin n) 𝕜) *
            ((↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * (y : Matrix (Fin n) (Fin n) 𝕜) *
              (h : Matrix (Fin n) (Fin n) 𝕜))
        calc (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * ((x : Matrix (Fin n) (Fin n) 𝕜) *
                (y : Matrix (Fin n) (Fin n) 𝕜)) * (h : Matrix (Fin n) (Fin n) 𝕜)
            = (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * ((x : Matrix (Fin n) (Fin n) 𝕜) *
                ((h : Matrix (Fin n) (Fin n) 𝕜) * (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜)) *
                (y : Matrix (Fin n) (Fin n) 𝕜)) * (h : Matrix (Fin n) (Fin n) 𝕜) := by
              rw [hh2, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc] }
  let ψ : P →* upperTriSubgroup n 𝕜 :=
    { toFun := fun p => ⟨conjSL (φ p.1), by
        have hp : p.1 ∈ φ ⁻¹' C := hPeq ▸ p.2
        exact sln_id_cell_subset_upper h hC h1C hp⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun p q => by apply Subtype.ext; simp [map_mul] }
  have hmem : ψ (rx Real.pi) ∈ derivedSeries (upperTriSubgroup n 𝕜) (n + 1) :=
    map_derivedSeries_mem ψ (n + 1) (rotations_mem_derivedSeries (n + 1) Real.pi).1
  rw [derivedSeries_upperTri_eq_bot] at hmem
  have hpsi1 : ψ (rx Real.pi) = 1 := Subgroup.mem_bot.1 hmem
  have hconj1 : ((conjSL (φ (rx Real.pi).1) : Matrix.SpecialLinearGroup (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜) = 1 := congrArg (fun u : upperTriSubgroup n 𝕜 =>
    (u.1 : Matrix (Fin n) (Fin n) 𝕜)) hpsi1
  have hphi1 : φ (rx Real.pi).1 = 1 := by
    let M : Matrix (Fin n) (Fin n) 𝕜 := φ (rx Real.pi).1
    have hconjm : (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * M * (h : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      hconj1
    apply Subtype.ext
    change M = 1
    calc M = ((h : Matrix (Fin n) (Fin n) 𝕜) * (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜)) * M *
              ((h : Matrix (Fin n) (Fin n) 𝕜) * (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜)) := by
            rw [hh2, Matrix.one_mul, Matrix.mul_one]
      _ = (h : Matrix (Fin n) (Fin n) 𝕜) *
            ((↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * M * (h : Matrix (Fin n) (Fin n) 𝕜)) *
            (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hconjm, Matrix.mul_one, hh2]
  have hrx1 : (rx Real.pi).1 = 1 := hinj (hphi1.trans (map_one φ).symm)
  have h11 : givensMat 1 2 Real.pi 1 1 = (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 1 :=
    congrFun (congrFun (congrArg (fun g : so41 => (g.1 : Matrix (Fin 5) (Fin 5) ℝ)) hrx1) 1) 1
  simp [givensMat] at h11
  linarith

end Mo183064Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183064.main) := fun hmain =>
  match hmain 5 Mo183064Disproof.so41 Mo183064Disproof.a0 Mo183064Disproof.H0
      Mo183064Disproof.isRealSemisimple_so41 Mo183064Disproof.isCartanIwasawa_so41 with
  | Or.inl ⟨_, φ, h, _, hinj, hind⟩ => Mo183064Disproof.no_bruhat_embedding φ h hinj hind
  | Or.inr ⟨_, φ, h, _, hinj, hind⟩ => Mo183064Disproof.no_bruhat_embedding φ h hinj hind
