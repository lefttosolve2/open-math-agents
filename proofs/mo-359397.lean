import OMAStatements.S_mo_359397
import Mathlib

namespace OMA.P_mo_359397

open DirectSum

private def shift (d : ℕ) (c : ℕ → ℤ) : Module.End ℤ (ℕ → ℤ) where
  toFun f n := c n * f (n + d)
  map_add' f g := by
    ext n
    simp [mul_add]
  map_smul' r f := by
    ext n
    simp [mul_left_comm]

@[simp]
private lemma shift_apply (d : ℕ) (c f : ℕ → ℤ) (n : ℕ) :
    shift d c f n = c n * f (n + d) := rfl

private lemma shift_zero_coeff (d : ℕ) : shift d 0 = 0 := by
  ext f n
  simp

private lemma shift_add (d : ℕ) (c₁ c₂ : ℕ → ℤ) :
    shift d (c₁ + c₂) = shift d c₁ + shift d c₂ := by
  ext f n
  simp [add_mul]

private lemma shift_neg (d : ℕ) (c : ℕ → ℤ) :
    shift d (-c) = -shift d c := by
  ext f n
  simp

private lemma shift_one : shift 0 (fun _ => 1) = 1 := by
  ext f n
  simp

private lemma shift_mul (d₁ d₂ : ℕ) (c₁ c₂ : ℕ → ℤ) :
    shift d₁ c₁ * shift d₂ c₂ = shift (d₁ + d₂) (fun n => c₁ n * c₂ (n + d₁)) := by
  ext f n
  change shift d₁ c₁ (shift d₂ c₂ f) n = _
  simp [mul_assoc, add_assoc]

private lemma shift_pow (d : ℕ) (c : ℕ → ℤ) (N : ℕ) :
    shift d c ^ N = shift (N * d) (fun n => ∏ j ∈ Finset.range N, c (n + j * d)) := by
  induction N with
  | zero =>
    simp [shift_one]
  | succ N ih =>
    rw [pow_succ, ih, shift_mul]
    congr 1
    · ring
    · ext n
      rw [Finset.prod_range_succ]

private noncomputable def evalShift : (ℕ →₀ (ℕ → ℤ)) →+ Module.End ℤ (ℕ → ℤ) :=
  Finsupp.liftAddHom fun d =>
    { toFun := shift d
      map_zero' := shift_zero_coeff d
      map_add' := shift_add d }

private lemma evalShift_single (d : ℕ) (c : ℕ → ℤ) :
    evalShift (Finsupp.single d c) = shift d c := by
  simp [evalShift, shift_zero_coeff]

private lemma evalShift_apply (s : ℕ →₀ (ℕ → ℤ)) (f : ℕ → ℤ) (n : ℕ) :
    evalShift s f n = s.sum fun d c => c n * f (n + d) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s₁ s₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂, Finsupp.sum_add_index']
    · intro d; simp
    · intro d c₁ c₂; simp [add_mul]
  | single d c =>
    rw [evalShift_single, shift_apply, Finsupp.sum_single_index]
    simp

private lemma evalShift_injective : Function.Injective evalShift := by
  intro s t hst
  ext d n
  let δ : ℕ → ℤ := fun k => if k = n + d then 1 else 0
  have h := congr_arg (fun T : Module.End ℤ (ℕ → ℤ) => T δ n) hst
  rw [evalShift_apply, evalShift_apply] at h
  have hsum : ∀ u : ℕ →₀ (ℕ → ℤ),
      u.sum (fun d' c => c n * δ (n + d')) = u d n := by
    intro u
    rw [Finsupp.sum]
    by_cases hd : d ∈ u.support
    · rw [Finset.sum_eq_single d]
      · simp [δ]
      · intro d' _ hne
        simp [δ, hne]
      · intro hnot; exact absurd hd hnot
    · rw [Finsupp.notMem_support_iff.mp hd, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro d' hd'
      have hne : d' ≠ d := fun heq => hd (heq ▸ hd')
      simp [δ, hne]
  rw [hsum s, hsum t] at h
  exact h

private lemma evalShift_mul (s t : ℕ →₀ (ℕ → ℤ)) :
    evalShift s * evalShift t =
      evalShift (s.sum fun d₁ c₁ => t.sum fun d₂ c₂ =>
        Finsupp.single (d₁ + d₂) (fun n => c₁ n * c₂ (n + d₁))) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s₁ s₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ih₁, ih₂, ← map_add]
    congr 1
    rw [Finsupp.sum_add_index']
    · intro d₁
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro d₂ _
      have : (fun n => (0 : ℕ → ℤ) n * t d₂ (n + d₁)) = 0 := by ext n; simp
      rw [this, Finsupp.single_zero]
    · intro d₁ c₁ c₂
      rw [← Finsupp.sum_add]
      apply Finsupp.sum_congr
      intro d₂ _
      rw [← Finsupp.single_add]
      congr 1
      ext n
      simp [add_mul]
  | single d₁ c₁ =>
    rw [Finsupp.sum_single_index]
    · induction t using Finsupp.induction_linear with
      | zero => simp
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, mul_add, ih₁, ih₂, ← map_add]
        congr 1
        rw [Finsupp.sum_add_index']
        · intro d₂
          have : (fun n => c₁ n * (0 : ℕ → ℤ) (n + d₁)) = 0 := by ext n; simp
          rw [this, Finsupp.single_zero]
        · intro d₂ g₁ g₂
          rw [← Finsupp.single_add]
          congr 1
          ext n
          simp [mul_add]
      | single d₂ c₂ =>
        rw [Finsupp.sum_single_index]
        · simp [evalShift_single, shift_mul]
        · have : (fun n => c₁ n * (0 : ℕ → ℤ) (n + d₁)) = 0 := by ext n; simp
          rw [this, Finsupp.single_zero]
    · rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro d₂ _
      have : (fun n => (0 : ℕ → ℤ) n * t d₂ (n + d₁)) = 0 := by ext n; simp
      rw [this, Finsupp.single_zero]

private def ShiftRing : Subring (Module.End ℤ (ℕ → ℤ)) where
  carrier := Set.range evalShift
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨_, (evalShift_mul s t).symm⟩
  one_mem' := ⟨Finsupp.single 0 (fun _ => 1), by rw [evalShift_single, shift_one]⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, map_add evalShift s t⟩
  zero_mem' := ⟨0, map_zero evalShift⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, map_neg evalShift s⟩

private def mkShift (d : ℕ) (c : ℕ → ℤ) : ShiftRing :=
  ⟨shift d c, ⟨Finsupp.single d c, evalShift_single d c⟩⟩

private lemma mkShift_add (d : ℕ) (c₁ c₂ : ℕ → ℤ) :
    mkShift d (c₁ + c₂) = mkShift d c₁ + mkShift d c₂ :=
  Subtype.ext (shift_add d c₁ c₂)

private lemma mkShift_zero (d : ℕ) : mkShift d 0 = 0 :=
  Subtype.ext (shift_zero_coeff d)

private lemma mkShift_mul (d₁ d₂ : ℕ) (c₁ c₂ : ℕ → ℤ) :
    mkShift d₁ c₁ * mkShift d₂ c₂ = mkShift (d₁ + d₂) (fun n => c₁ n * c₂ (n + d₁)) :=
  Subtype.ext (shift_mul d₁ d₂ c₁ c₂)

private def grade (d : ℕ) : AddSubgroup ShiftRing where
  carrier := { r : ShiftRing | ∃ c : ℕ → ℤ, r = mkShift d c }
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (mkShift_add d c₁ c₂).symm⟩
  zero_mem' := ⟨0, (mkShift_zero d).symm⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, Subtype.ext (shift_neg d c).symm⟩

private noncomputable def unEval (r : ShiftRing) : ℕ →₀ (ℕ → ℤ) :=
  Classical.choose r.2

private lemma evalShift_unEval (r : ShiftRing) : evalShift (unEval r) = r.1 :=
  Classical.choose_spec r.2

private lemma unEval_mkShift (d : ℕ) (c : ℕ → ℤ) :
    unEval (mkShift d c) = Finsupp.single d c :=
  evalShift_injective (by rw [evalShift_unEval, evalShift_single]; rfl)

private lemma unEval_zero : unEval 0 = 0 :=
  evalShift_injective (by rw [evalShift_unEval, map_zero]; rfl)

private lemma unEval_add (r₁ r₂ : ShiftRing) :
    unEval (r₁ + r₂) = unEval r₁ + unEval r₂ :=
  evalShift_injective (by rw [evalShift_unEval, map_add, evalShift_unEval, evalShift_unEval]; rfl)

private noncomputable def decomposeShift (r : ShiftRing) : ⨁ d : ℕ, grade d :=
  (unEval r).sum fun d c => DirectSum.of (fun i => grade i) d ⟨mkShift d c, c, rfl⟩

private lemma decomposeShift_zero : decomposeShift 0 = 0 := by
  simp [decomposeShift, unEval_zero]

private lemma decomposeShift_add (r₁ r₂ : ShiftRing) :
    decomposeShift (r₁ + r₂) = decomposeShift r₁ + decomposeShift r₂ := by
  simp only [decomposeShift, unEval_add]
  rw [Finsupp.sum_add_index']
  · intro d
    have h0 : (⟨mkShift d 0, 0, rfl⟩ : grade d) = 0 := Subtype.ext (mkShift_zero d)
    rw [h0, map_zero]
  · intro d c₁ c₂
    have ha : (⟨mkShift d (c₁ + c₂), c₁ + c₂, rfl⟩ : grade d) =
        ⟨mkShift d c₁, c₁, rfl⟩ + ⟨mkShift d c₂, c₂, rfl⟩ :=
      Subtype.ext (mkShift_add d c₁ c₂)
    rw [ha, map_add]

private lemma coe_decomposeShift (r : ShiftRing) :
    DirectSum.coeAddMonoidHom grade (decomposeShift r) = r := by
  apply Subtype.ext
  rw [← evalShift_unEval r]
  unfold decomposeShift
  set s := unEval r
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s₁ s₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index', map_add, Subring.coe_add, ih₁, ih₂, map_add]
    · intro d
      have h0 : (⟨mkShift d 0, 0, rfl⟩ : grade d) = 0 := Subtype.ext (mkShift_zero d)
      rw [h0, map_zero]
    · intro d c₁ c₂
      have ha : (⟨mkShift d (c₁ + c₂), c₁ + c₂, rfl⟩ : grade d) =
          ⟨mkShift d c₁, c₁, rfl⟩ + ⟨mkShift d c₂, c₂, rfl⟩ :=
        Subtype.ext (mkShift_add d c₁ c₂)
      rw [ha, map_add]
  | single d c =>
    rw [Finsupp.sum_single_index]
    · rw [DirectSum.coeAddMonoidHom_of, evalShift_single]
      rfl
    · have h0 : (⟨mkShift d 0, 0, rfl⟩ : grade d) = 0 := Subtype.ext (mkShift_zero d)
      rw [h0, map_zero]

private noncomputable instance : GradedRing grade where
  one_mem := ⟨fun _ => 1, Subtype.ext shift_one.symm⟩
  mul_mem := by
    rintro d₁ d₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨fun n => c₁ n * c₂ (n + d₁), (mkShift_mul d₁ d₂ c₁ c₂)⟩
  decompose' := decomposeShift
  left_inv := coe_decomposeShift
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp [decomposeShift_zero]
    | of d x =>
      rcases x with ⟨r, c, rfl⟩
      simp only [DirectSum.coeAddMonoidHom_of, decomposeShift, unEval_mkShift]
      rw [Finsupp.sum_single_index]
      have h0 : (⟨mkShift d 0, 0, rfl⟩ : grade d) = 0 := Subtype.ext (mkShift_zero d)
      rw [h0, map_zero]
    | add x y ihx ihy =>
      rw [map_add, decomposeShift_add, ihx, ihy]

private def sturmian (n : ℕ) : Prop :=
  Int.fract ((n : ℝ) * Real.sqrt 2) < 1 / 2

private lemma fract_step (i j d : ℕ) :
    Int.fract (((i + (j + 1) * d : ℕ) : ℝ) * Real.sqrt 2) =
      Int.fract (Int.fract (((i + j * d : ℕ) : ℝ) * Real.sqrt 2) +
        Int.fract ((d : ℝ) * Real.sqrt 2)) := by
  set a : ℝ := ((i + j * d : ℕ) : ℝ) * Real.sqrt 2
  set b : ℝ := (d : ℝ) * Real.sqrt 2
  have h1 : (((i + (j + 1) * d : ℕ) : ℝ) * Real.sqrt 2) =
      (Int.fract a + Int.fract b) + ((⌊a⌋ + ⌊b⌋ : ℤ) : ℝ) := by
    have ha := Int.fract_add_floor a
    have hb := Int.fract_add_floor b
    have hab : (((i + (j + 1) * d : ℕ) : ℝ) * Real.sqrt 2) = a + b := by
      simp only [a, b]
      push_cast
      ring
    rw [hab]
    push_cast
    linarith
  rw [h1, Int.fract_add_intCast]

private lemma fract_nat_mul_sqrt_two_ne (d : ℕ) (hd : 0 < d) :
    Int.fract ((d : ℝ) * Real.sqrt 2) ≠ 0 ∧ Int.fract ((d : ℝ) * Real.sqrt 2) ≠ 1 / 2 := by
  have hirr : Irrational ((d : ℝ) * Real.sqrt 2) := by
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa using irrational_sqrt_two.ratCast_mul hd'
  constructor
  · intro h0
    have hfl : (d : ℝ) * Real.sqrt 2 = (⌊(d : ℝ) * Real.sqrt 2⌋ : ℤ) := by
      have := Int.fract_add_floor ((d : ℝ) * Real.sqrt 2)
      linarith
    exact hirr ⟨⌊(d : ℝ) * Real.sqrt 2⌋, by exact_mod_cast hfl.symm⟩
  · intro hhalf
    have hfl : (d : ℝ) * Real.sqrt 2 = (⌊(d : ℝ) * Real.sqrt 2⌋ : ℝ) + 1 / 2 := by
      have := Int.fract_add_floor ((d : ℝ) * Real.sqrt 2)
      linarith
    refine hirr ⟨(⌊(d : ℝ) * Real.sqrt 2⌋ : ℚ) + 1 / 2, ?_⟩
    push_cast
    linarith

private lemma no_long_ap_true (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ i : ℕ, ∃ j < N, ¬ sturmian (i + j * d) := by
  set θ := Int.fract ((d : ℝ) * Real.sqrt 2)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  obtain ⟨hne0, hneh⟩ := fract_nat_mul_sqrt_two_ne d hd
  by_cases hlt : θ < 1 / 2
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hne0)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * θ))
    refine ⟨M + 1, fun i => ?_⟩
    by_contra hall
    push Not at hall
    let x : ℕ → ℝ := fun j => Int.fract (((i + j * d : ℕ) : ℝ) * Real.sqrt 2)
    have hx : ∀ j < M + 1, x j = x 0 + (j : ℝ) * θ := by
      intro j hj
      induction j with
      | zero => simp [x]
      | succ j ih =>
        have hj' : j < M + 1 := by omega
        have hxj : x j < 1 / 2 := hall j hj'
        have hstep : x (j + 1) = Int.fract (x j + θ) := fract_step i j d
        have hge : 0 ≤ x j + θ := add_nonneg (Int.fract_nonneg _) hθ0
        have hlt1 : x j + θ < 1 := by linarith
        rw [hstep, Int.fract_eq_self.mpr ⟨hge, hlt1⟩, ih hj']
        push_cast
        ring
    have hxM : x M = x 0 + (M : ℝ) * θ := hx M (by omega)
    have hx0 : 0 ≤ x 0 := Int.fract_nonneg _
    have hMθ : 1 / 2 < (M : ℝ) * θ := by
      have h2θ : 0 < 2 * θ := by linarith
      have := (div_lt_iff₀ h2θ).mp hM
      linarith
    have hxMlt : x M < 1 / 2 := hall M (by omega)
    linarith
  · have hθgt : 1 / 2 < θ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hneh)
    set η := 1 - θ
    have hηpos : 0 < η := by linarith
    have hηlt : η < 1 / 2 := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * η))
    refine ⟨M + 1, fun i => ?_⟩
    by_contra hall
    push Not at hall
    let x : ℕ → ℝ := fun j => Int.fract (((i + j * d : ℕ) : ℝ) * Real.sqrt 2)
    have hx : ∀ j < M + 1, x j = x 0 - (j : ℝ) * η := by
      intro j hj
      induction j with
      | zero => simp [x]
      | succ j ih =>
        have hj' : j < M + 1 := by omega
        have hxj0 : 0 ≤ x j := Int.fract_nonneg _
        have hxj1 : x j < 1 / 2 := hall j hj'
        have hxj1' : x (j + 1) < 1 / 2 := hall (j + 1) hj
        have hstep : x (j + 1) = Int.fract (x j + θ) := fract_step i j d
        have hsub : 0 ≤ x j - η := by
          by_contra hneg
          push Not at hneg
          have hge : 0 ≤ x j + θ := by linarith
          have hlt1 : x j + θ < 1 := by linarith
          rw [Int.fract_eq_self.mpr ⟨hge, hlt1⟩] at hstep
          linarith
        have hlt1 : x j - η < 1 := by linarith
        have hrew : x j + θ = (x j - η) + (1 : ℤ) := by push_cast; ring
        rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hsub, hlt1⟩] at hstep
        rw [hstep, ih hj']
        push_cast
        ring
    have hxM : x M = x 0 - (M : ℝ) * η := hx M (by omega)
    have hxM0 : 0 ≤ x M := Int.fract_nonneg _
    have hx0lt : x 0 < 1 / 2 := hall 0 (by omega)
    have hMη : 1 / 2 < (M : ℝ) * η := by
      have h2η : 0 < 2 * η := by linarith
      have := (div_lt_iff₀ h2η).mp hM
      linarith
    linarith

private lemma no_long_ap_false (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ i : ℕ, ∃ j < N, sturmian (i + j * d) := by
  set θ := Int.fract ((d : ℝ) * Real.sqrt 2)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  obtain ⟨hne0, hneh⟩ := fract_nat_mul_sqrt_two_ne d hd
  by_cases hlt : θ < 1 / 2
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hne0)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * θ))
    refine ⟨M + 1, fun i => ?_⟩
    by_contra hall
    push Not at hall
    let x : ℕ → ℝ := fun j => Int.fract (((i + j * d : ℕ) : ℝ) * Real.sqrt 2)
    have hge_half : ∀ j < M + 1, 1 / 2 ≤ x j := fun j hj => not_lt.mp (hall j hj)
    have hx : ∀ j < M + 1, x j = x 0 + (j : ℝ) * θ := by
      intro j hj
      induction j with
      | zero => simp [x]
      | succ j ih =>
        have hj' : j < M + 1 := by omega
        have hxj0 : 0 ≤ x j := Int.fract_nonneg _
        have hxj1 : x j < 1 := Int.fract_lt_one _
        have hstep : x (j + 1) = Int.fract (x j + θ) := fract_step i j d
        have hlt1 : x j + θ < 1 := by
          by_contra hge1
          push Not at hge1
          have hsub0 : 0 ≤ x j + θ - 1 := by linarith
          have hsub1 : x j + θ - 1 < 1 := by linarith
          have hrew : x j + θ = (x j + θ - 1) + (1 : ℤ) := by push_cast; ring
          rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hsub0, hsub1⟩] at hstep
          have := hge_half (j + 1) hj
          linarith
        have hge0 : 0 ≤ x j + θ := by linarith
        rw [hstep, Int.fract_eq_self.mpr ⟨hge0, hlt1⟩, ih hj']
        push_cast
        ring
    have hxM : x M = x 0 + (M : ℝ) * θ := hx M (by omega)
    have hx0 : 1 / 2 ≤ x 0 := hge_half 0 (by omega)
    have hxM1 : x M < 1 := Int.fract_lt_one _
    have hMθ : 1 / 2 < (M : ℝ) * θ := by
      have h2θ : 0 < 2 * θ := by linarith
      have := (div_lt_iff₀ h2θ).mp hM
      linarith
    linarith
  · have hθgt : 1 / 2 < θ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hneh)
    set η := 1 - θ
    have hηpos : 0 < η := by linarith
    have hηlt : η < 1 / 2 := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * η))
    refine ⟨M + 1, fun i => ?_⟩
    by_contra hall
    push Not at hall
    let x : ℕ → ℝ := fun j => Int.fract (((i + j * d : ℕ) : ℝ) * Real.sqrt 2)
    have hge_half : ∀ j < M + 1, 1 / 2 ≤ x j := fun j hj => not_lt.mp (hall j hj)
    have hx : ∀ j < M + 1, x j = x 0 - (j : ℝ) * η := by
      intro j hj
      induction j with
      | zero => simp [x]
      | succ j ih =>
        have hj' : j < M + 1 := by omega
        have hxj_half : 1 / 2 ≤ x j := hge_half j hj'
        have hxj1 : x j < 1 := Int.fract_lt_one _
        have hstep : x (j + 1) = Int.fract (x j + θ) := fract_step i j d
        have hsub0 : 0 ≤ x j - η := by linarith
        have hsub1 : x j - η < 1 := by linarith
        have hrew : x j + θ = (x j - η) + (1 : ℤ) := by push_cast; ring
        rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hsub0, hsub1⟩] at hstep
        rw [hstep, ih hj']
        push_cast
        ring
    have hxM : x M = x 0 - (M : ℝ) * η := hx M (by omega)
    have hx01 : x 0 < 1 := Int.fract_lt_one _
    have hxM_half : 1 / 2 ≤ x M := hge_half M (by omega)
    have hMη : 1 / 2 < (M : ℝ) * η := by
      have h2η : 0 < 2 * η := by linarith
      have := (div_lt_iff₀ h2η).mp hM
      linarith
    linarith

private lemma mul_mkShift_one_eq_mkShift (r : ShiftRing) (p c : ℕ → ℤ) (d : ℕ)
    (heq : r * mkShift 1 p = mkShift d c) :
    d = 0 ∧ c = 0 ∨ ∃ d', d = d' + 1 ∧ ∀ n, c n = unEval r d' n * p (n + d') := by
  have h1 : evalShift (unEval r) * evalShift (Finsupp.single 1 p) =
      evalShift (Finsupp.single d c) := by
    rw [evalShift_unEval, evalShift_single, evalShift_single]
    exact congr_arg Subtype.val heq
  rw [evalShift_mul] at h1
  have h2 := evalShift_injective h1
  have hsimp : (unEval r).sum (fun d₁ c₁ =>
      (Finsupp.single 1 p).sum fun d₂ c₂ =>
        Finsupp.single (d₁ + d₂) (fun n => c₁ n * c₂ (n + d₁))) =
      (unEval r).sum (fun d₁ c₁ =>
        Finsupp.single (d₁ + 1) (fun n => c₁ n * p (n + d₁))) := by
    apply Finsupp.sum_congr
    intro d₁ _
    rw [Finsupp.sum_single_index]
    have : (fun n => unEval r d₁ n * (0 : ℕ → ℤ) (n + d₁)) = 0 := by ext n; simp
    rw [this, Finsupp.single_zero]
  rw [hsimp] at h2
  cases d with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    have h0 := congr_arg (fun u : ℕ →₀ (ℕ → ℤ) => u 0) h2
    simp only [Finsupp.single_eq_same] at h0
    rw [← h0, Finsupp.sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro d₁ _
    rw [Finsupp.single_eq_of_ne (by omega)]
  | succ d' =>
    right
    refine ⟨d', rfl, fun n => ?_⟩
    have hd := congr_arg (fun u : ℕ →₀ (ℕ → ℤ) => u (d' + 1) n) h2
    simp only [Finsupp.single_eq_same] at hd
    rw [← hd, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_apply]
    by_cases hmem : d' ∈ (unEval r).support
    · rw [Finset.sum_eq_single d']
      · simp
      · intro d₁ _ hne
        have : d' + 1 ≠ d₁ + 1 := by omega
        rw [Finsupp.single_eq_of_ne this]
        rfl
      · intro hnot; exact absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem, Pi.zero_apply, zero_mul]
      apply Finset.sum_eq_zero
      intro d₁ hd₁
      have hne : d₁ ≠ d' := fun h => hmem (h ▸ hd₁)
      have : d' + 1 ≠ d₁ + 1 := by omega
      rw [Finsupp.single_eq_of_ne this]
      rfl

private lemma nilpotent_of_mem_span_mkShift_one (p : ℕ → ℤ) (Q : ℕ → Prop)
    (hp : ∀ m, ¬ Q m → p m = 0)
    (hQ : ∀ d, 0 < d → ∃ N, ∀ i, ∃ j < N, ¬ Q (i + j * d)) :
    ∀ x ∈ Ideal.span ({mkShift 1 p} : Set ShiftRing),
      SetLike.IsHomogeneousElem grade x → IsNilpotent x := by
  intro x hx hhom
  rw [Ideal.span, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨r, rfl⟩
  rcases hhom with ⟨d, c, heq⟩
  change r * mkShift 1 p = mkShift d c at heq
  rcases mul_mkShift_one_eq_mkShift r p c d heq with ⟨rfl, rfl⟩ | ⟨d', rfl, hc⟩
  · refine ⟨1, ?_⟩
    change (r * mkShift 1 p) ^ 1 = 0
    rw [heq, pow_one, mkShift_zero]
  · obtain ⟨N, hN⟩ := hQ (d' + 1) (by omega)
    refine ⟨N, ?_⟩
    change (r * mkShift 1 p) ^ N = 0
    rw [heq]
    apply Subtype.ext
    change shift (d' + 1) c ^ N = 0
    rw [shift_pow]
    ext f n
    simp only [shift_apply, LinearMap.zero_apply, Pi.zero_apply]
    obtain ⟨j, hj, hnotQ⟩ := hN (n + d')
    have hprod : ∏ k ∈ Finset.range N, c (n + k * (d' + 1)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
      rw [hc]
      have hidx : n + j * (d' + 1) + d' = n + d' + j * (d' + 1) := by ring
      rw [hidx, hp _ hnotQ, mul_zero]
    rw [hprod, zero_mul]

end OMA.P_mo_359397

theorem OMA.solution : type_of% @OMA.S_mo_359397.main := by
  classical
  open OMA.P_mo_359397 in
  intro H
  let p : ℕ → ℤ := fun n => if sturmian n then 1 else 0
  let q : ℕ → ℤ := fun n => if sturmian n then 0 else 1
  let a : ShiftRing := mkShift 1 p
  let b : ShiftRing := mkShift 1 q
  let I : Ideal ShiftRing := Ideal.span {a}
  let J : Ideal ShiftRing := Ideal.span {b}
  have hI_hom : I.IsHomogeneous grade := by
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, p, rfl⟩
  have hJ_hom : J.IsHomogeneous grade := by
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, q, rfl⟩
  have hI_nil : ∀ x ∈ I, SetLike.IsHomogeneousElem grade x → IsNilpotent x :=
    nilpotent_of_mem_span_mkShift_one p sturmian (fun m hm => if_neg hm) no_long_ap_true
  have hJ_nil : ∀ x ∈ J, SetLike.IsHomogeneousElem grade x → IsNilpotent x :=
    nilpotent_of_mem_span_mkShift_one q (fun m => ¬ sturmian m)
      (fun m hm => if_pos (not_not.mp hm))
      (fun d hd => by
        obtain ⟨N, hN⟩ := no_long_ap_false d hd
        exact ⟨N, fun i => by
          obtain ⟨j, hj, hst⟩ := hN i
          exact ⟨j, hj, not_not.mpr hst⟩⟩)
  have hab_mem : a + b ∈ I ⊔ J :=
    Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  have hab_eq : a + b = mkShift 1 (fun _ => 1) := by
    rw [← mkShift_add]
    congr 1
    ext n
    by_cases h : sturmian n <;> simp [p, q, h]
  have hab_hom : SetLike.IsHomogeneousElem grade (a + b) :=
    ⟨1, fun _ => 1, hab_eq⟩
  have hnil : IsNilpotent (a + b) := H ShiftRing grade I J hI_hom hJ_hom hI_nil hJ_nil (a + b) hab_mem hab_hom
  rcases hnil with ⟨N, hN⟩
  rw [hab_eq] at hN
  have hval : shift 1 (fun _ => 1) ^ N = 0 := congr_arg Subtype.val hN
  rw [shift_pow] at hval
  have h1 := congr_arg (fun T : Module.End ℤ (ℕ → ℤ) => T (fun _ => 1) 0) hval
  simp at h1
