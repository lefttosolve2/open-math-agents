import OMAStatements.S_mo_334897

namespace Mo334897Proof

open OMA.S_mo_334897 Polynomial

section BasicOps

variable {k : Type*} [CommRing k]

lemma xOp_apply (p : Polynomial k) : xOp k p = X * p := rfl

lemma yOp_apply (p : Polynomial k) : yOp k p = derivative p := rfl

lemma xOp_pow_apply (i : ℕ) (p : Polynomial k) : (xOp k ^ i) p = X ^ i * p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, xOp_apply, ih, pow_succ', mul_assoc]

lemma yOp_pow_X_pow (j n : ℕ) :
    (yOp k ^ j) (X ^ n) = ((n.descFactorial j : ℕ) : k) • X ^ (n - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, yOp_apply, derivative_X_pow]
    by_cases h : j < n
    · have h1 : n - j - 1 = n - (j + 1) := by omega
      rw [h1, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      congr 1
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    · have h0 : n - j = 0 := by omega
      have hd : n.descFactorial (j + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

lemma mon_val_apply_X_pow (i j n : ℕ) :
    ((xGen k ^ i * yGen k ^ j : WeylAlg k) : Module.End k (Polynomial k)) (X ^ n) =
      ((n.descFactorial j : ℕ) : k) • X ^ (n - j + i) := by
  change (xOp k ^ i * yOp k ^ j) (X ^ n) = _
  rw [Module.End.mul_apply, yOp_pow_X_pow, map_smul, xOp_pow_apply]
  by_cases h : j ≤ n
  · rw [← pow_add, add_comm i (n - j)]
  · have hd : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [hd]

lemma yOp_mul_xOp_pow (i : ℕ) :
    yOp k * xOp k ^ i = xOp k ^ i * yOp k + (i : k) • xOp k ^ (i - 1) := by
  apply LinearMap.ext
  intro p
  change yOp k ((xOp k ^ i) p) = (xOp k ^ i) (yOp k p) + (i : k) • (xOp k ^ (i - 1)) p
  rw [yOp_apply, yOp_apply, xOp_pow_apply, xOp_pow_apply, xOp_pow_apply,
    derivative_mul, derivative_X_pow, smul_eq_C_mul, mul_assoc, add_comm]

lemma yOp_pow_mul_xOp_pow (j i : ℕ) :
    yOp k ^ j * xOp k ^ i =
      ∑ m ∈ Finset.range (min i j + 1),
        ((m.factorial * i.choose m * j.choose m : ℕ) : k) •
          (xOp k ^ (i - m) * yOp k ^ (j - m)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep :
        ∀ m ∈ Finset.range (min i j + 1),
          yOp k * (((m.factorial * i.choose m * j.choose m : ℕ) : k) •
            (xOp k ^ (i - m) * yOp k ^ (j - m))) =
          ((m.factorial * i.choose m * j.choose m : ℕ) : k) •
            (xOp k ^ (i - m) * yOp k ^ (j + 1 - m)) +
          (((m + 1).factorial * i.choose (m + 1) * j.choose m : ℕ) : k) •
            (xOp k ^ (i - (m + 1)) * yOp k ^ (j + 1 - (m + 1))) := by
      intro m hm
      have hmj : m ≤ j := by have := Finset.mem_range.mp hm; omega
      have hmi : m ≤ i := by have := Finset.mem_range.mp hm; omega
      rw [mul_smul_comm, ← mul_assoc, yOp_mul_xOp_pow (i - m), add_mul, smul_add,
        mul_assoc (xOp k ^ (i - m)), ← pow_succ', smul_mul_assoc, smul_smul]
      have hj1 : j - m + 1 = j + 1 - m := by omega
      have hj2 : j - m = j + 1 - (m + 1) := by omega
      have hi2 : i - m - 1 = i - (m + 1) := by omega
      rw [hj1, hj2, hi2]
      congr 2
      have hcomb : m.factorial * i.choose m * (i - m) = (m + 1).factorial * i.choose (m + 1) := by
        have h1 := Nat.choose_succ_right_eq i m
        rw [Nat.factorial_succ]
        calc m.factorial * i.choose m * (i - m)
            = m.factorial * (i.choose m * (i - m)) := by ring
          _ = m.factorial * (i.choose (m + 1) * (m + 1)) := by rw [h1]
          _ = (m + 1) * m.factorial * i.choose (m + 1) := by ring
      have hnat :
          m.factorial * i.choose m * j.choose m * (i - m) =
            (m + 1).factorial * i.choose (m + 1) * j.choose m := by
        calc m.factorial * i.choose m * j.choose m * (i - m)
            = (m.factorial * i.choose m * (i - m)) * j.choose m := by ring
          _ = (m + 1).factorial * i.choose (m + 1) * j.choose m := by rw [hcomb]
      rw [← Nat.cast_mul, hnat]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    set N := min i (j + 1)
    have hsum1 :
        ∑ m ∈ Finset.range (min i j + 1),
          ((m.factorial * i.choose m * j.choose m : ℕ) : k) •
            (xOp k ^ (i - m) * yOp k ^ (j + 1 - m)) =
        ∑ m ∈ Finset.range (N + 1),
          ((m.factorial * i.choose m * j.choose m : ℕ) : k) •
            (xOp k ^ (i - m) * yOp k ^ (j + 1 - m)) := by
      apply Finset.sum_subset
      · apply Finset.range_mono; omega
      · intro m hm1 hm2
        have hlt : j < m := by simp only [Finset.mem_range] at hm1 hm2; omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    have hsum2 :
        ∑ m ∈ Finset.range (min i j + 1),
          (((m + 1).factorial * i.choose (m + 1) * j.choose m : ℕ) : k) •
            (xOp k ^ (i - (m + 1)) * yOp k ^ (j + 1 - (m + 1))) =
        ∑ m ∈ Finset.range (N + 1),
          (if m = 0 then (0 : Module.End k (Polynomial k))
           else ((m.factorial * i.choose m * j.choose (m - 1) : ℕ) : k) •
             (xOp k ^ (i - m) * yOp k ^ (j + 1 - m))) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      by_cases h : min i j + 1 = N
      · rw [h]
      · have hN : N = min i j := by omega
        have hi : i ≤ j := by omega
        rw [hN, Finset.sum_range_succ]
        have hlast : i.choose (min i j + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [hlast]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul]
      congr 1
      rw [Nat.choose_succ_succ]
      push_cast
      ring

lemma yGen_pow_mul_xGen_pow (j i : ℕ) :
    yGen k ^ j * xGen k ^ i =
      ∑ m ∈ Finset.range (min i j + 1),
        ((m.factorial * i.choose m * j.choose m : ℕ) : k) •
          (xGen k ^ (i - m) * yGen k ^ (j - m)) := by
  apply Subtype.ext
  simpa [xGen, yGen] using yOp_pow_mul_xOp_pow (k := k) j i

lemma pbwEval_zero : pbwEval (0 : ℕ × ℕ →₀ k) = 0 := by
  simp [pbwEval]

lemma pbwEval_single (p : ℕ × ℕ) (a : k) :
    pbwEval (Finsupp.single p a) = a • (xGen k ^ p.1 * yGen k ^ p.2) := by
  simp [pbwEval]

lemma pbwEval_add (a b : ℕ × ℕ →₀ k) :
    pbwEval (a + b) = pbwEval a + pbwEval b := by
  unfold pbwEval
  exact Finsupp.sum_add_index' (f := a) (g := b)
    (h := fun p (r : k) => r • (xGen k ^ p.1 * yGen k ^ p.2))
    (fun p => zero_smul k _) (fun p r₁ r₂ => add_smul r₁ r₂ _)

lemma pbwEval_sub (a b : ℕ × ℕ →₀ k) :
    pbwEval (a - b) = pbwEval a - pbwEval b := by
  apply Subtype.ext
  have h := congrArg Subtype.val (pbwEval_add (a - b) b)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma pbwEval_smul (r : k) (a : ℕ × ℕ →₀ k) :
    pbwEval (r • a) = r • pbwEval a := by
  unfold pbwEval
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  calc
    ∑ p ∈ (r • a).support, (r • a) p • (xGen k ^ p.1 * yGen k ^ p.2)
      = ∑ p ∈ a.support, (r • a) p • (xGen k ^ p.1 * yGen k ^ p.2) := by
        apply Finset.sum_subset Finsupp.support_smul
        intro p _ hp
        rw [Finsupp.notMem_support_iff.mp hp, zero_smul]
    _ = ∑ p ∈ a.support, r • a p • (xGen k ^ p.1 * yGen k ^ p.2) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma pbwEval_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ × ℕ →₀ k) :
    pbwEval (∑ i ∈ s, f i) = ∑ i ∈ s, pbwEval (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pbwEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, pbwEval_add, ih, Finset.sum_insert ha]

lemma pbwEval_algebraMap (r : k) :
    pbwEval (Finsupp.single (0, 0) r) = algebraMap k (WeylAlg k) r := by
  rw [pbwEval_single, pow_zero, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one]

/-- Explicit PBW multiplication on `ℕ × ℕ →₀ k`. -/
noncomputable def pbwMul (a b : ℕ × ℕ →₀ k) : ℕ × ℕ →₀ k :=
  a.sum fun p₁ v₁ => b.sum fun p₂ v₂ =>
    ∑ m ∈ Finset.range (min p₁.2 p₂.1 + 1),
      Finsupp.single (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m)
        (v₁ * v₂ * ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k))

lemma pbwMul_apply (a b : ℕ × ℕ →₀ k) (q : ℕ × ℕ) :
    pbwMul a b q =
      ∑ p₁ ∈ a.support, ∑ p₂ ∈ b.support,
        ∑ m ∈ Finset.range (min p₁.2 p₂.1 + 1),
          if (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = q then
            a p₁ * b p₂ * ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)
          else 0 := by
  unfold pbwMul
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

lemma pbwComm_apply (a b : ℕ × ℕ →₀ k) (q : ℕ × ℕ) :
    (pbwMul b a - pbwMul a b) q =
      ∑ p₂ ∈ b.support, ∑ p₁ ∈ a.support,
        ((∑ m ∈ (Finset.range (min p₂.2 p₁.1 + 1)).erase 0,
            if (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = q then
              b p₂ * a p₁ * ((m.factorial * p₁.1.choose m * p₂.2.choose m : ℕ) : k)
            else 0) -
         (∑ m ∈ (Finset.range (min p₁.2 p₂.1 + 1)).erase 0,
            if (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = q then
              a p₁ * b p₂ * ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)
            else 0)) := by
  rw [Finsupp.sub_apply, pbwMul_apply, pbwMul_apply]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p₂ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p₁ _
  have h0_1 : (0 : ℕ) ∈ Finset.range (min p₂.2 p₁.1 + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have h0_2 : (0 : ℕ) ∈ Finset.range (min p₁.2 p₂.1 + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  rw [← Finset.add_sum_erase _ _ h0_1, ← Finset.add_sum_erase _ _ h0_2]
  have hcancel :
      (if (p₂.1 + p₁.1 - 0, p₂.2 + p₁.2 - 0) = q then
        b p₂ * a p₁ * (((0 : ℕ).factorial * p₁.1.choose 0 * p₂.2.choose 0 : ℕ) : k) else 0) =
      (if (p₁.1 + p₂.1 - 0, p₁.2 + p₂.2 - 0) = q then
        a p₁ * b p₂ * (((0 : ℕ).factorial * p₂.1.choose 0 * p₁.2.choose 0 : ℕ) : k) else 0) := by
    simp [add_comm, mul_comm]
  rw [hcancel]
  ring

lemma pbwEval_pbwMul (a b : ℕ × ℕ →₀ k) :
    pbwEval (pbwMul a b) = pbwEval a * pbwEval b := by
  classical
  unfold pbwMul
  rw [Finsupp.sum, pbwEval_sum]
  conv_rhs =>
    unfold pbwEval
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p₁ _
  rw [Finsupp.sum, pbwEval_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p₂ _
  rw [pbwEval_sum]
  calc
    ∑ m ∈ Finset.range (min p₁.2 p₂.1 + 1),
        pbwEval (Finsupp.single (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m)
          (a p₁ * b p₂ * ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)))
      = ∑ m ∈ Finset.range (min p₁.2 p₂.1 + 1),
          (a p₁ * b p₂ * ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)) •
            (xGen k ^ (p₁.1 + p₂.1 - m) * yGen k ^ (p₁.2 + p₂.2 - m)) := by
        apply Finset.sum_congr rfl; intro m _; rw [pbwEval_single]
    _ = (a p₁ * b p₂) • (xGen k ^ p₁.1 * (yGen k ^ p₁.2 * xGen k ^ p₂.1) * yGen k ^ p₂.2) := by
        rw [yGen_pow_mul_xGen_pow p₁.2 p₂.1, min_comm p₂.1 p₁.2,
          Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hmp1 : m ≤ p₁.2 := by have := Finset.mem_range.mp hm; omega
        have hmp2 : m ≤ p₂.1 := by have := Finset.mem_range.mp hm; omega
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_assoc, ← pow_add,
          mul_assoc (xGen k ^ (p₁.1 + (p₂.1 - m))), ← pow_add]
        have h1 : p₁.1 + (p₂.1 - m) = p₁.1 + p₂.1 - m := by omega
        have h2 : p₁.2 - m + p₂.2 = p₁.2 + p₂.2 - m := by omega
        rw [h1, h2]
    _ = a p₁ • (xGen k ^ p₁.1 * yGen k ^ p₁.2) * (b p₂ • (xGen k ^ p₂.1 * yGen k ^ p₂.2)) := by
        rw [smul_mul_smul_comm]
        congr 1

lemma pbwEval_surjective : Function.Surjective (pbwEval (k := k)) := by
  let S : Subalgebra k (Module.End k (Polynomial k)) :=
    { carrier := {f | ∃ c : ℕ × ℕ →₀ k, (pbwEval c : Module.End k (Polynomial k)) = f}
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨pbwMul a b, by rw [pbwEval_pbwMul]; rfl⟩
      one_mem' := ⟨Finsupp.single (0, 0) 1, by simp [pbwEval_single]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by rw [pbwEval_add]; rfl⟩
      zero_mem' := ⟨0, by rw [pbwEval_zero]; rfl⟩
      algebraMap_mem' := fun r => ⟨Finsupp.single (0, 0) r, by rw [pbwEval_algebraMap]; rfl⟩ }
  have hle : WeylAlg k ≤ S := by
    apply Algebra.adjoin_le
    rintro f (rfl | rfl)
    · exact ⟨Finsupp.single (1, 0) 1, by simp [pbwEval_single, xGen]⟩
    · exact ⟨Finsupp.single (0, 1) 1, by simp [pbwEval_single, yGen]⟩
  intro E
  obtain ⟨c, hc⟩ := hle E.property
  exact ⟨c, Subtype.ext hc⟩

lemma pbwEval_val_apply_X_pow (c : ℕ × ℕ →₀ k) (n : ℕ) :
    ((pbwEval c : WeylAlg k) : Module.End k (Polynomial k)) (X ^ n) =
      ∑ p ∈ c.support, (c p * ((n.descFactorial p.2 : ℕ) : k)) • X ^ (n - p.2 + p.1) := by
  unfold pbwEval
  rw [Finsupp.sum]
  have hval :
      ((∑ p ∈ c.support, c p • (xGen k ^ p.1 * yGen k ^ p.2) : WeylAlg k) :
        Module.End k (Polynomial k)) =
      ∑ p ∈ c.support, c p • ((xGen k ^ p.1 * yGen k ^ p.2 : WeylAlg k) :
        Module.End k (Polynomial k)) := by
    simp
  rw [hval, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [LinearMap.smul_apply, mon_val_apply_X_pow, smul_smul]

/-- Coordinate swap on PBW coefficient tables. -/
noncomputable def pbwSwap (c : ℕ × ℕ →₀ k) : ℕ × ℕ →₀ k :=
  c.mapDomain Prod.swap

lemma pbwSwap_apply (c : ℕ × ℕ →₀ k) (p : ℕ × ℕ) :
    pbwSwap c p = c p.swap := by
  unfold pbwSwap
  have h := Finsupp.mapDomain_apply (f := Prod.swap) Prod.swap_injective c p.swap
  simpa using h

lemma pbwSwap_support (c : ℕ × ℕ →₀ k) :
    (pbwSwap c).support = c.support.image Prod.swap := by
  ext p
  simp only [Finsupp.mem_support_iff, pbwSwap_apply, Finset.mem_image]
  constructor
  · intro h; exact ⟨p.swap, h, Prod.swap_swap p⟩
  · rintro ⟨q, hq, rfl⟩; simpa using hq

lemma pbwSwap_pbwMul (a b : ℕ × ℕ →₀ k) :
    pbwSwap (pbwMul a b) = pbwMul (pbwSwap b) (pbwSwap a) := by
  classical
  unfold pbwMul pbwSwap
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_support_of_injective Prod.swap_injective]
  conv_rhs =>
    rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
    arg 2; ext p₂
    rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p₂ _
  apply Finset.sum_congr rfl
  intro p₁ _
  simp only [Finsupp.mapDomain_single, Prod.swap_prod_mk]
  have ha := Finsupp.mapDomain_apply (f := Prod.swap) Prod.swap_injective a p₁
  have hb := Finsupp.mapDomain_apply (f := Prod.swap) Prod.swap_injective b p₂
  simp only [ha, hb, min_comm p₁.2 p₂.1]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  · ext <;> dsimp <;> omega
  · dsimp [Prod.swap]
    have hnat :
        m.factorial * p₂.1.choose m * p₁.2.choose m =
          m.factorial * p₁.2.choose m * p₂.1.choose m := by ring
    rw [hnat, mul_comm (a p₁) (b p₂)]

end BasicOps

section PBWField

variable {k : Type*} [Field k] [CharZero k]

lemma pbwEval_injective : Function.Injective (pbwEval (k := k)) := by
  intro a b hab
  suffices h : a - b = 0 from sub_eq_zero.mp h
  by_contra hne
  set c := a - b
  have hc0 : pbwEval c = 0 := by
    rw [pbwEval_sub, hab]
    apply Subtype.ext
    exact sub_self _
  have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨p₀, hp₀, hmin⟩ := c.support.exists_min_image Prod.snd hsupp
  have happ : ((pbwEval c : WeylAlg k) : Module.End k (Polynomial k)) (X ^ p₀.2) = 0 := by
    rw [hc0]; rfl
  rw [pbwEval_val_apply_X_pow] at happ
  have hcoeff := congrArg (fun q : Polynomial k => q.coeff p₀.1) happ
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  have hterm :
      ∀ p ∈ c.support,
        ((c p * ((p₀.2.descFactorial p.2 : ℕ) : k)) • X ^ (p₀.2 - p.2 + p.1)).coeff p₀.1 =
          if p = p₀ then c p₀ * ((p₀.2.factorial : ℕ) : k) else 0 := by
    intro p hp
    have hle : p₀.2 ≤ p.2 := hmin p hp
    by_cases hlt : p₀.2 < p.2
    · have hne_p : p ≠ p₀ := fun heq => by subst heq; omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_smul,
        Polynomial.coeff_zero, if_neg hne_p]
    · have heq2 : p.2 = p₀.2 := by omega
      rw [heq2, Nat.descFactorial_self, Nat.sub_self, zero_add, Polynomial.coeff_smul,
        Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases heq1 : p.1 = p₀.1
      · have hp_eq : p = p₀ := Prod.ext heq1 heq2
        rw [if_pos heq1.symm, if_pos hp_eq, hp_eq]
      · have hp_ne : p ≠ p₀ := fun h => heq1 (congrArg Prod.fst h)
        rw [if_neg (Ne.symm heq1), if_neg hp_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support p₀, if_pos hp₀] at hcoeff
  have hfac : ((p₀.2.factorial : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p₀.2)
  have hcp0 : c p₀ = 0 := (mul_eq_zero.mp hcoeff).resolve_right hfac
  exact (Finsupp.mem_support_iff.mp hp₀) hcp0

/-- The unique PBW coefficient table of an element of `WeylAlg k`. -/
noncomputable def pbwCoeff (E : WeylAlg k) : ℕ × ℕ →₀ k :=
  Classical.choose (pbwEval_surjective (k := k) E)

omit [CharZero k] in
@[simp] lemma pbwEval_pbwCoeff (E : WeylAlg k) : pbwEval (pbwCoeff E) = E :=
  Classical.choose_spec (pbwEval_surjective (k := k) E)

@[simp] lemma pbwCoeff_pbwEval (c : ℕ × ℕ →₀ k) : pbwCoeff (pbwEval c) = c :=
  pbwEval_injective (pbwEval_pbwCoeff (pbwEval c))

lemma pbwCoeff_zero : pbwCoeff (0 : WeylAlg k) = 0 := by
  rw [← pbwEval_zero, pbwCoeff_pbwEval]

lemma pbwCoeff_one : pbwCoeff (1 : WeylAlg k) = Finsupp.single (0, 0) 1 := by
  have h : pbwEval (Finsupp.single (0, 0) (1 : k)) = 1 := by
    rw [pbwEval_algebraMap, map_one]
  rw [← h, pbwCoeff_pbwEval]

lemma pbwCoeff_algebraMap (r : k) :
    pbwCoeff (algebraMap k (WeylAlg k) r) = Finsupp.single (0, 0) r := by
  rw [← pbwEval_algebraMap, pbwCoeff_pbwEval]

lemma pbwCoeff_add (A B : WeylAlg k) : pbwCoeff (A + B) = pbwCoeff A + pbwCoeff B := by
  apply pbwEval_injective
  rw [pbwEval_add, pbwEval_pbwCoeff, pbwEval_pbwCoeff, pbwEval_pbwCoeff]

lemma pbwCoeff_sub (A B : WeylAlg k) : pbwCoeff (A - B) = pbwCoeff A - pbwCoeff B := by
  apply pbwEval_injective
  rw [pbwEval_sub, pbwEval_pbwCoeff, pbwEval_pbwCoeff, pbwEval_pbwCoeff]

lemma pbwCoeff_smul (r : k) (A : WeylAlg k) : pbwCoeff (r • A) = r • pbwCoeff A := by
  apply pbwEval_injective
  rw [pbwEval_smul, pbwEval_pbwCoeff, pbwEval_pbwCoeff]

lemma pbwCoeff_mul (A B : WeylAlg k) :
    pbwCoeff (A * B) = pbwMul (pbwCoeff A) (pbwCoeff B) := by
  apply pbwEval_injective
  rw [pbwEval_pbwMul, pbwEval_pbwCoeff, pbwEval_pbwCoeff, pbwEval_pbwCoeff]

lemma pbwCoeff_eq_zero_iff (E : WeylAlg k) : pbwCoeff E = 0 ↔ E = 0 := by
  constructor
  · intro h; rw [← pbwEval_pbwCoeff E, h, pbwEval_zero]
  · intro h; rw [h, pbwCoeff_zero]

lemma weylDeg_eq_sup (E : WeylAlg k) :
    weylDeg E = (pbwCoeff E).support.sup (fun p => p.1 + p.2) := by
  unfold weylDeg
  have hset :
      {d : ℕ | ∃ c : ℕ × ℕ →₀ k, E = pbwEval c ∧ ∀ p ∈ c.support, p.1 + p.2 ≤ d} =
        {d : ℕ | (pbwCoeff E).support.sup (fun p => p.1 + p.2) ≤ d} := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.sup_le_iff]
    constructor
    · rintro ⟨c, rfl, hc⟩; rw [pbwCoeff_pbwEval]; exact hc
    · intro h; exact ⟨pbwCoeff E, (pbwEval_pbwCoeff E).symm, h⟩
  rw [hset]
  exact csInf_Ici

lemma tx_eq_sup (E : WeylAlg k) :
    tx E = (pbwCoeff E).support.sup (fun p => if p.2 = 0 then p.1 else 0) := by
  unfold tx
  have hset :
      {d : ℕ | ∃ c : ℕ × ℕ →₀ k, E = pbwEval c ∧ ∀ i : ℕ, (i, 0) ∈ c.support → i ≤ d} =
        {d : ℕ | (pbwCoeff E).support.sup (fun p => if p.2 = 0 then p.1 else 0) ≤ d} := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.sup_le_iff]
    constructor
    · rintro ⟨c, rfl, hc⟩
      rw [pbwCoeff_pbwEval]
      intro p hp
      split_ifs with hp2
      · exact hc p.1 (by rwa [← hp2])
      · exact Nat.zero_le d
    · intro h
      refine ⟨pbwCoeff E, (pbwEval_pbwCoeff E).symm, ?_⟩
      intro i hi
      simpa using h (i, 0) hi
  rw [hset]
  exact csInf_Ici

lemma ty_eq_sup (E : WeylAlg k) :
    ty E = (pbwCoeff E).support.sup (fun p => if p.1 = 0 then p.2 else 0) := by
  unfold ty
  have hset :
      {d : ℕ | ∃ c : ℕ × ℕ →₀ k, E = pbwEval c ∧ ∀ j : ℕ, (0, j) ∈ c.support → j ≤ d} =
        {d : ℕ | (pbwCoeff E).support.sup (fun p => if p.1 = 0 then p.2 else 0) ≤ d} := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.sup_le_iff]
    constructor
    · rintro ⟨c, rfl, hc⟩
      rw [pbwCoeff_pbwEval]
      intro p hp
      split_ifs with hp1
      · exact hc p.2 (by rwa [← hp1])
      · exact Nat.zero_le d
    · intro h
      refine ⟨pbwCoeff E, (pbwEval_pbwCoeff E).symm, ?_⟩
      intro j hj
      simpa using h (0, j) hj
  rw [hset]
  exact csInf_Ici

lemma weylDeg_smul {r : k} (hr : r ≠ 0) (E : WeylAlg k) :
    weylDeg (r • E) = weylDeg E := by
  rw [weylDeg_eq_sup, weylDeg_eq_sup, pbwCoeff_smul, Finsupp.support_smul_eq hr]

/-- The `k`-linear anti-automorphism `τ` of `WeylAlg k` swapping `x^i y^j ↦ x^j y^i`. -/
noncomputable def tau (E : WeylAlg k) : WeylAlg k :=
  pbwEval (pbwSwap (pbwCoeff E))

lemma pbwCoeff_tau (E : WeylAlg k) : pbwCoeff (tau E) = pbwSwap (pbwCoeff E) :=
  pbwCoeff_pbwEval _

lemma tau_mul (A B : WeylAlg k) : tau (A * B) = tau B * tau A := by
  unfold tau
  rw [pbwCoeff_mul, pbwSwap_pbwMul, pbwEval_pbwMul]

lemma tau_sub (A B : WeylAlg k) : tau (A - B) = tau A - tau B := by
  unfold tau
  rw [pbwCoeff_sub, ← pbwEval_sub]
  congr 1
  ext p
  simp [pbwSwap_apply]

lemma tau_algebraMap (r : k) :
    tau (algebraMap k (WeylAlg k) r) = algebraMap k (WeylAlg k) r := by
  unfold tau
  rw [pbwCoeff_algebraMap, pbwSwap, Finsupp.mapDomain_single, Prod.swap_prod_mk,
    pbwEval_algebraMap]

lemma weylDeg_tau (E : WeylAlg k) : weylDeg (tau E) = weylDeg E := by
  rw [weylDeg_eq_sup, weylDeg_eq_sup, pbwCoeff_tau, pbwSwap_support, Finset.sup_image]
  apply Finset.sup_congr rfl
  intro p _
  simp [add_comm]

lemma tx_tau (E : WeylAlg k) : tx (tau E) = ty E := by
  rw [tx_eq_sup, ty_eq_sup, pbwCoeff_tau, pbwSwap_support, Finset.sup_image]
  apply Finset.sup_congr rfl
  intro p _
  simp

end PBWField

section DegreeAnalysis

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
lemma natDegree_le_of_coeff_gt_zero {q : Polynomial k} {N : ℕ}
    (h : ∀ r : ℕ, N < r → q.coeff r = 0) : q.natDegree ≤ N := by
  by_contra hgt
  have hq0 : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
  exact Polynomial.leadingCoeff_ne_zero.mpr hq0 (h q.natDegree (by omega))

omit [CharZero k] in
lemma descPochhammer_eval_nat (j n : ℕ) :
    (descPochhammer k j).eval (n : k) = ((n.descFactorial j : ℕ) : k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
    by_cases h : j ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
    · have h0 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

omit [CharZero k] in
lemma descPochhammer_monic_and_natDegree (j : ℕ) :
    (descPochhammer k j).Monic ∧ (descPochhammer k j).natDegree = j := by
  induction j with
  | zero => simp [Polynomial.monic_one]
  | succ j ih =>
    have hX : (X - (j : Polynomial k)).Monic := by
      rw [← C_eq_natCast]; exact Polynomial.monic_X_sub_C (j : k)
    have hXd : (X - (j : Polynomial k)).natDegree = 1 := by
      rw [← C_eq_natCast]; exact Polynomial.natDegree_X_sub_C (j : k)
    rw [descPochhammer_succ_right]
    refine ⟨ih.1.mul hX, ?_⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hX.ne_zero, ih.2, hXd]

omit [CharZero k] in
lemma descPochhammer_natDegree (j : ℕ) : (descPochhammer k j).natDegree = j :=
  (descPochhammer_monic_and_natDegree (k := k) j).2

omit [CharZero k] in
lemma descPochhammer_coeff_self (j : ℕ) : (descPochhammer k j).coeff j = 1 := by
  have hm := (descPochhammer_monic_and_natDegree (k := k) j).1
  rw [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree (k := k)] at hm
  exact hm

/-- Maximum `(1, -1)`-degree `i - j` over the PBW support of a nonzero element `E`. -/
noncomputable def maxDiag (E : WeylAlg k) (hE : E ≠ 0) : ℤ :=
  (pbwCoeff E).support.sup'
    (Finsupp.support_nonempty_iff.mpr ((pbwCoeff_eq_zero_iff E).not.mpr hE))
    (fun p => (p.1 : ℤ) - (p.2 : ℤ))

/-- Univariate leading polynomial `P_E(t)` of the top `(1, -1)`-degree component of `E`. -/
noncomputable def leadPoly (E : WeylAlg k) (hE : E ≠ 0) : Polynomial k :=
  ∑ p ∈ (pbwCoeff E).support.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE),
    Polynomial.C (pbwCoeff E p) * descPochhammer k p.2

lemma diag_le_maxDiag (E : WeylAlg k) (hE : E ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ (pbwCoeff E).support) :
    (p.1 : ℤ) - (p.2 : ℤ) ≤ maxDiag E hE :=
  Finset.le_sup' (f := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) hp

lemma leadFilter_nonempty (E : WeylAlg k) (hE : E ≠ 0) :
    ((pbwCoeff E).support.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE)).Nonempty := by
  have hne : (pbwCoeff E).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((pbwCoeff_eq_zero_iff E).not.mpr hE)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hmax.symm⟩⟩

lemma leadPoly_ne_zero_and_natDegree (E : WeylAlg k) (hE : E ≠ 0) :
    leadPoly E hE ≠ 0 ∧
      ∃ p₀ ∈ (pbwCoeff E).support.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE),
        (leadPoly E hE).natDegree = p₀.2 ∧
        ∀ p ∈ (pbwCoeff E).support.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE),
          p.2 ≤ p₀.2 := by
  set S := (pbwCoeff E).support.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE)
  have hSne : S.Nonempty := leadFilter_nonempty E hE
  obtain ⟨p₀, hp₀, hmax⟩ := S.exists_max_image Prod.snd hSne
  have hcoeff : (leadPoly E hE).coeff p₀.2 = pbwCoeff E p₀ := by
    unfold leadPoly
    rw [Polynomial.finsetSum_coeff]
    have hterm :
        ∀ p ∈ S, (Polynomial.C (pbwCoeff E p) * descPochhammer k p.2).coeff p₀.2 =
          if p = p₀ then pbwCoeff E p₀ else 0 := by
      intro p hp
      rw [Polynomial.coeff_C_mul]
      by_cases heq2 : p.2 = p₀.2
      · have hp1 : (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE := (Finset.mem_filter.mp hp).2
        have hp01 : (p₀.1 : ℤ) - (p₀.2 : ℤ) = maxDiag E hE := (Finset.mem_filter.mp hp₀).2
        have heq1 : p.1 = p₀.1 := by omega
        have hp_eq : p = p₀ := Prod.ext heq1 heq2
        rw [hp_eq, descPochhammer_coeff_self, mul_one, if_pos rfl]
      · have hlt : p.2 < p₀.2 := lt_of_le_of_ne (hmax p hp) heq2
        have hne : p ≠ p₀ := fun h => heq2 (congrArg Prod.snd h)
        have hdeg : (descPochhammer k p.2).natDegree < p₀.2 := by
          rw [descPochhammer_natDegree]; exact hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, if_neg hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S p₀, if_pos hp₀]
  have hc_ne : pbwCoeff E p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp₀).1
  have hlp_ne : leadPoly E hE ≠ 0 := fun h0 => hc_ne (by rw [← hcoeff, h0, Polynomial.coeff_zero])
  have hdeg_le : (leadPoly E hE).natDegree ≤ p₀.2 := by
    unfold leadPoly
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p hp
    calc (Polynomial.C (pbwCoeff E p) * descPochhammer k p.2).natDegree
        ≤ (Polynomial.C (pbwCoeff E p)).natDegree + (descPochhammer k p.2).natDegree :=
          Polynomial.natDegree_mul_le
      _ = p.2 := by rw [Polynomial.natDegree_C, zero_add, descPochhammer_natDegree]
      _ ≤ p₀.2 := hmax p hp
  have hdeg_ge : p₀.2 ≤ (leadPoly E hE).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc_ne)
  exact ⟨hlp_ne, p₀, hp₀, le_antisymm hdeg_le hdeg_ge, hmax⟩

lemma apply_X_pow_coeff_gt (E : WeylAlg k) (hE : E ≠ 0) (n r : ℕ)
    (hr : (n : ℤ) + maxDiag E hE < (r : ℤ)) :
    ((E : Module.End k (Polynomial k)) (X ^ n)).coeff r = 0 := by
  conv_lhs => rw [← pbwEval_pbwCoeff E]
  rw [pbwEval_val_apply_X_pow, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
  by_cases hle : p.2 ≤ n
  · have hne : n - p.2 + p.1 ≠ r := by
      have hm := diag_le_maxDiag E hE hp
      omega
    rw [if_neg (Ne.symm hne), mul_zero]
  · have hlt : n < p.2 := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_mul]

lemma apply_X_pow_coeff_eq (E : WeylAlg k) (hE : E ≠ 0) (n K : ℕ)
    (hK : (K : ℤ) = (n : ℤ) + maxDiag E hE) :
    ((E : Module.End k (Polynomial k)) (X ^ n)).coeff K = (leadPoly E hE).eval (n : k) := by
  conv_lhs => rw [← pbwEval_pbwCoeff E]
  rw [pbwEval_val_apply_X_pow, Polynomial.finsetSum_coeff]
  unfold leadPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_C, descPochhammer_eval_nat]
  by_cases hdiag : (p.1 : ℤ) - (p.2 : ℤ) = maxDiag E hE
  · rw [if_pos hdiag]
    by_cases hle : p.2 ≤ n
    · have heq : n - p.2 + p.1 = K := by omega
      rw [if_pos heq.symm, mul_one]
    · have hlt : n < p.2 := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_mul]
  · rw [if_neg hdiag]
    by_cases hle : p.2 ≤ n
    · have hm := diag_le_maxDiag E hE hp
      have hne : n - p.2 + p.1 ≠ K := by omega
      rw [if_neg (Ne.symm hne), mul_zero]
    · have hlt : n < p.2 := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_mul]

lemma apply_poly_coeff_gt (E : WeylAlg k) (hE : E ≠ 0) (q : Polynomial k) (N r : ℕ)
    (hq : q.natDegree ≤ N) (hr : (N : ℤ) + maxDiag E hE < (r : ℤ)) :
    ((E : Module.End k (Polynomial k)) q).coeff r = 0 := by
  rw [q.as_sum_range_C_mul_X_pow, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have hlt : n < q.natDegree + 1 := Finset.mem_range.mp hn
  rw [← smul_eq_C_mul, map_smul, Polynomial.coeff_smul, smul_eq_mul]
  rw [apply_X_pow_coeff_gt E hE n r (by omega), mul_zero]

lemma apply_poly_coeff_eq (E : WeylAlg k) (hE : E ≠ 0) (q : Polynomial k) (N K : ℕ)
    (hq : q.natDegree ≤ N) (hK : (K : ℤ) = (N : ℤ) + maxDiag E hE) :
    ((E : Module.End k (Polynomial k)) q).coeff K = q.coeff N * (leadPoly E hE).eval (N : k) := by
  have hsum : q = ∑ n ∈ Finset.range (N + 1), Polynomial.C (q.coeff n) * X ^ n :=
    Polynomial.as_sum_range_C_mul_X_pow' q (by omega : q.natDegree < N + 1)
  conv_lhs => rw [hsum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range_succ]
  have hlow :
      ∑ n ∈ Finset.range N,
        ((E : Module.End k (Polynomial k)) (Polynomial.C (q.coeff n) * X ^ n)).coeff K = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hlt : n < N := Finset.mem_range.mp hn
    rw [← smul_eq_C_mul, map_smul, Polynomial.coeff_smul, smul_eq_mul]
    rw [apply_X_pow_coeff_gt E hE n K (by omega), mul_zero]
  rw [hlow, zero_add, ← smul_eq_C_mul, map_smul, Polynomial.coeff_smul, smul_eq_mul,
    apply_X_pow_coeff_eq E hE N K hK]

lemma natDegree_apply_le_of_maxDiag_nonpos (E : WeylAlg k) (hE : E ≠ 0)
    (hm : maxDiag E hE ≤ 0) (q : Polynomial k) :
    ((E : Module.End k (Polynomial k)) q).natDegree ≤ q.natDegree := by
  apply natDegree_le_of_coeff_gt_zero
  intro r hr
  exact apply_poly_coeff_gt E hE q q.natDegree r le_rfl (by omega)

lemma natDegree_apply_eq (E : WeylAlg k) (hE : E ≠ 0) (q : Polynomial k) (K : ℕ)
    (hq : q ≠ 0) (hK : (K : ℤ) = (q.natDegree : ℤ) + maxDiag E hE)
    (heval : (leadPoly E hE).eval (q.natDegree : k) ≠ 0) :
    ((E : Module.End k (Polynomial k)) q).natDegree = K := by
  apply le_antisymm
  · apply natDegree_le_of_coeff_gt_zero
    intro r hr
    exact apply_poly_coeff_gt E hE q q.natDegree r le_rfl (by omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [apply_poly_coeff_eq E hE q q.natDegree K le_rfl hK]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq) heval

lemma exists_nat_bound_eval_ne_zero (P : Polynomial k) (hP : P ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → P.eval (n : k) ≠ 0 := by
  classical
  let f : k → ℕ := fun x => if h : ∃ n : ℕ, (n : k) = x then Classical.choose h else 0
  refine ⟨(P.roots.toFinset.image f).sup id, fun n hn hzero => ?_⟩
  have hmem : (n : k) ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hzero)
  have hf : f (n : k) = n := by
    have hex : ∃ m : ℕ, (m : k) = (n : k) := ⟨n, rfl⟩
    simp only [f, dif_pos hex]
    exact Nat.cast_injective (Classical.choose_spec hex)
  have hle : n ≤ (P.roots.toFinset.image f).sup id := by
    have : f (n : k) ∈ P.roots.toFinset.image f := Finset.mem_image_of_mem f hmem
    rw [← hf]
    exact Finset.le_sup (f := id) this
  omega

lemma poly_shift_diff_natDegree_eq_one (Q : Polynomial k) (e₀ : ℕ) (he : 0 < e₀)
    (hQ : Q - Q.comp (X + C (e₀ : k)) = 1) :
    Q.natDegree = 1 := by
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, Polynomial.zero_comp, sub_zero] at hQ; exact zero_ne_one hQ
  by_cases hdeg0 : Q.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hQ
    simp at hQ
  · by_contra hne1
    have hm : 2 ≤ Q.natDegree := by omega
    set m := Q.natDegree
    have hcoeff_one : (1 : Polynomial k).coeff (m - 1) = 0 := by
      rw [Polynomial.coeff_one, if_neg (by omega)]
    have hcoeff_lhs := congrArg (fun p : Polynomial k => p.coeff (m - 1)) hQ
    rw [hcoeff_one, Polynomial.coeff_sub] at hcoeff_lhs
    have hcomp :
        (Q.comp (X + C (e₀ : k))).coeff (m - 1) =
          Q.coeff (m - 1) + Q.coeff m * (m : k) * (e₀ : k) := by
      conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.finsetSum_coeff]
      have hm_eq : Q.natDegree + 1 = (m - 1) + 1 + 1 := by omega
      rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hlow :
          ∑ i ∈ Finset.range (m - 1),
            (C (Q.coeff i) * (X + C (e₀ : k)) ^ i).coeff (m - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hlt : i < m - 1 := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul]
        have hd : ((X + C (e₀ : k)) ^ i).natDegree < m - 1 := by
          calc ((X + C (e₀ : k)) ^ i).natDegree
              ≤ i * (X + C (e₀ : k)).natDegree := Polynomial.natDegree_pow_le
            _ = i := by rw [Polynomial.natDegree_X_add_C, mul_one]
            _ < m - 1 := hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
      have hmid :
          (C (Q.coeff (m - 1)) * (X + C (e₀ : k)) ^ (m - 1)).coeff (m - 1) =
            Q.coeff (m - 1) := by
        rw [Polynomial.coeff_C_mul]
        have hmon : ((X + C (e₀ : k)) ^ (m - 1)).Monic :=
          (Polynomial.monic_X_add_C (e₀ : k)).pow (m - 1)
        have hdeg : ((X + C (e₀ : k)) ^ (m - 1)).natDegree = m - 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have hc1 : ((X + C (e₀ : k)) ^ (m - 1)).coeff (m - 1) = 1 := by
          have hlc : ((X + C (e₀ : k)) ^ (m - 1)).coeff
              (((X + C (e₀ : k)) ^ (m - 1)).natDegree) = 1 := hmon.leadingCoeff
          rwa [hdeg] at hlc
        rw [hc1, mul_one]
      have htop :
          (C (Q.coeff (m - 1 + 1)) * (X + C (e₀ : k)) ^ (m - 1 + 1)).coeff (m - 1) =
            Q.coeff m * (m : k) * (e₀ : k) := by
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
        have hterm :
            ∀ j ∈ Finset.range (m + 1),
              (X ^ j * C (e₀ : k) ^ (m - j) * (m.choose j : Polynomial k)).coeff (m - 1) =
                if j = m - 1 then (m : k) * (e₀ : k) else 0 := by
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ j),
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hjeq : j = m - 1
          · subst hjeq
            have hsub : m - (m - 1) = 1 := by omega
            rw [if_pos rfl, if_pos rfl, hsub, pow_one, mul_one,
              show m.choose (m - 1) = m by
                rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub, Nat.choose_one_right],
              mul_comm]
          · rw [if_neg (Ne.symm hjeq), if_neg hjeq, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) (m - 1),
          if_pos (Finset.mem_range.mpr (by omega))]
        ring
      rw [hlow, zero_add, hmid, htop]
    rw [hcomp] at hcoeff_lhs
    have hprod : Q.coeff m * (m : k) * (e₀ : k) = 0 := by
      have : -(Q.coeff m * (m : k) * (e₀ : k)) = 0 := by
        calc -(Q.coeff m * (m : k) * (e₀ : k))
            = Q.coeff (m - 1) - (Q.coeff (m - 1) + Q.coeff m * (m : k) * (e₀ : k)) := by ring
          _ = 0 := hcoeff_lhs
      exact neg_eq_zero.mp this
    have hlc : Q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_ne : (e₀ : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hlc hm_ne) he_ne hprod

end DegreeAnalysis

section MainProof

variable {k : Type*} [Field k] [CharZero k]

lemma seq_unbounded_of_kill_one (A' B : WeylAlg k) (hcomm' : B * A' - A' * B = 1)
    (hA'_one : (A' : Module.End k (Polynomial k)) 1 = 0) :
    (∀ n : ℕ, ((B ^ (n + 1) : WeylAlg k) : Module.End k (Polynomial k)) 1 =
      (B : Module.End k (Polynomial k)) (((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1)) ∧
    (∀ n : ℕ, (A' : Module.End k (Polynomial k))
        (((B ^ (n + 1) : WeylAlg k) : Module.End k (Polynomial k)) 1) =
      -((n + 1 : k) • ((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1)) ∧
    (∀ n : ℕ, ((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1 ≠ 0) ∧
    (∀ D : ℕ, ∃ n : ℕ, D < (((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1).natDegree) := by
  let v : ℕ → Polynomial k := fun n => ((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1
  have hv0 : v 0 = 1 := by simp [v]
  have hv_succ : ∀ n : ℕ, v (n + 1) = (B : Module.End k (Polynomial k)) (v n) := by
    intro n; simp only [v, pow_succ']; rfl
  have hA'_v : ∀ n : ℕ, (A' : Module.End k (Polynomial k)) (v (n + 1)) = -((n + 1 : k) • v n) := by
    intro n
    induction n with
    | zero =>
      rw [hv_succ, hv0]
      have hact : ((B * A' - A' * B : WeylAlg k) : Module.End k (Polynomial k)) 1 = 1 := by
        rw [hcomm']; rfl
      change (B : Module.End k (Polynomial k)) ((A' : Module.End k (Polynomial k)) 1) -
          (A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) 1) = 1 at hact
      rw [hA'_one, map_zero, zero_sub] at hact
      simp only [Nat.cast_zero, zero_add, one_smul]
      exact neg_eq_iff_eq_neg.mp hact
    | succ n ih =>
      rw [hv_succ (n + 1)]
      have hact : ((B * A' - A' * B : WeylAlg k) : Module.End k (Polynomial k)) (v (n + 1)) =
          v (n + 1) := by rw [hcomm']; rfl
      change (B : Module.End k (Polynomial k)) ((A' : Module.End k (Polynomial k)) (v (n + 1))) -
          (A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) (v (n + 1))) =
          v (n + 1) at hact
      rw [ih, map_neg, map_smul, ← hv_succ] at hact
      have hsub :
          (A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) (v (n + 1))) =
            -(((n : k) + 1) • v (n + 1)) - v (n + 1) := by
        have := eq_add_of_sub_eq hact
        have h2 :
            (A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) (v (n + 1))) +
              v (n + 1) = -(((n : k) + 1) • v (n + 1)) := by
          rw [add_comm, ← this]
        exact eq_sub_of_add_eq h2
      rw [hsub]
      push_cast
      simp only [add_smul, one_smul]
      abel
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hv0]; exact one_ne_zero
    | succ n ih =>
      intro h0
      have h := hA'_v n
      rw [h0, map_zero] at h
      have hpos : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast at hpos
      have hsm : ((n : k) + 1) • v n = 0 := neg_eq_zero.mp h.symm
      exact ih ((smul_eq_zero.mp hsm).resolve_left hpos)
  have hA'_pow_v_lt : ∀ r i : ℕ, i < r →
      ((A' ^ r : WeylAlg k) : Module.End k (Polynomial k)) (v i) = 0 := by
    intro r
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      intro i hi
      cases i with
      | zero =>
        rw [pow_succ, Subalgebra.coe_mul, Module.End.mul_apply, hv0, hA'_one, map_zero]
      | succ i =>
        rw [pow_succ, Subalgebra.coe_mul, Module.End.mul_apply, hA'_v, map_neg, map_smul,
          ih i (by omega), smul_zero, neg_zero]
  have hA'_pow_v_self : ∀ m : ℕ,
      ((A' ^ m : WeylAlg k) : Module.End k (Polynomial k)) (v m) =
        ((-1 : k) ^ m * ((m.factorial : ℕ) : k)) • (1 : Polynomial k) := by
    intro m
    induction m with
    | zero => simp [hv0]
    | succ m ih =>
      rw [pow_succ, Subalgebra.coe_mul, Module.End.mul_apply, hA'_v, map_neg, map_smul, ih,
        smul_smul, ← neg_smul]
      congr 1
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
  have hv_linIndep : LinearIndependent k v := by
    classical
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra hnot
    push Not at hnot
    let t := s.filter (fun i => g i ≠ 0)
    have htne : t.Nonempty := by
      obtain ⟨i, hi, hgi⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    let m := t.max' htne
    have hm_mem : m ∈ t := Finset.max'_mem t htne
    have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum_t : ∑ i ∈ t, g i • v i = 0 := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.filter_subset _ s)
      intro i hi hni
      have : g i = 0 := by
        by_contra h; exact hni (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp [this]
    have happ := congrArg ((A' ^ m : WeylAlg k) : Module.End k (Polynomial k)) hsum_t
    rw [map_zero, map_sum] at happ
    have hterm :
        ∀ i ∈ t,
          ((A' ^ m : WeylAlg k) : Module.End k (Polynomial k)) (g i • v i) =
            if i = m then (g m * ((-1 : k) ^ m * ((m.factorial : ℕ) : k))) • 1 else 0 := by
      intro i hi
      rw [map_smul]
      by_cases him : i = m
      · subst him; rw [if_pos rfl, hA'_pow_v_self, smul_smul]
      · have hlt : i < m := lt_of_le_of_ne (Finset.le_max' t i hi) him
        rw [if_neg him, hA'_pow_v_lt m i hlt, smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' t m, if_pos hm_mem] at happ
    have hfac : ((m.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hcoeff_ne : g m * ((-1 : k) ^ m * ((m.factorial : ℕ) : k)) ≠ 0 :=
      mul_ne_zero hgm (mul_ne_zero (pow_ne_zero m (by norm_num)) hfac)
    have h10 : (1 : Polynomial k) = 0 := (smul_eq_zero.mp happ).resolve_left hcoeff_ne
    exact one_ne_zero h10
  have hv_unbounded : ∀ D : ℕ, ∃ n : ℕ, D < (v n).natDegree := by
    intro D
    by_contra hall
    push Not at hall
    let g : Fin (D + 2) → (Fin (D + 1) → k) := fun i j => (v i.1).coeff j.1
    have hg_li : LinearIndependent k g := by
      rw [linearIndependent_iff']
      intro s c hsum
      have hpoly : ∑ i ∈ s, c i • v i.1 = 0 := by
        ext r
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
        by_cases hr : r < D + 1
        · have h := congrFun hsum ⟨r, hr⟩
          simpa [g] using h
        · apply Finset.sum_eq_zero
          intro i _
          rw [Polynomial.coeff_smul, smul_eq_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hall i.1) (by omega)),
            mul_zero]
      have hli_fin : LinearIndependent k (fun i : Fin (D + 2) => v i.1) :=
        hv_linIndep.comp Fin.val Fin.val_injective
      exact linearIndependent_iff'.mp hli_fin s c hpoly
    have hcard := hg_li.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  exact ⟨hv_succ, hA'_v, hv_ne, hv_unbounded⟩

lemma maxDiag_pin_down (A' B : WeylAlg k) (hA'_ne : A' ≠ 0) (hB_ne : B ≠ 0)
    (hcomm' : B * A' - A' * B = 1) (hA'_one : (A' : Module.End k (Polynomial k)) 1 = 0) :
    maxDiag A' hA'_ne = -1 ∧ maxDiag B hB_ne = 1 ∧
      (∀ p ∈ (pbwCoeff A').support, (p.1 : ℤ) - (p.2 : ℤ) = -1 → p = (0, 1)) ∧
      (1, 0) ∈ (pbwCoeff B).support := by
  let v : ℕ → Polynomial k := fun n => ((B ^ n : WeylAlg k) : Module.End k (Polynomial k)) 1
  obtain ⟨hv_succ0, hA'_v0, hv_ne0, hv_unbounded0⟩ :=
    seq_unbounded_of_kill_one A' B hcomm' hA'_one
  have hv_succ : ∀ n, v (n + 1) = (B : Module.End k (Polynomial k)) (v n) := hv_succ0
  have hA'_v : ∀ n, (A' : Module.End k (Polynomial k)) (v (n + 1)) = -((n + 1 : k) • v n) := hA'_v0
  have hv_ne : ∀ n, v n ≠ 0 := hv_ne0
  have hv_unbounded : ∀ D : ℕ, ∃ n : ℕ, D < (v n).natDegree := hv_unbounded0
  have hv0 : v 0 = 1 := by simp [v]
  set d := maxDiag A' hA'_ne
  set e := maxDiag B hB_ne
  have he_pos : 1 ≤ e := by
    by_contra hle
    have he0 : e ≤ 0 := by omega
    have hbdd : ∀ n : ℕ, (v n).natDegree ≤ 0 := by
      intro n
      induction n with
      | zero => simp [hv0]
      | succ n ih =>
        rw [hv_succ]
        exact le_trans (natDegree_apply_le_of_maxDiag_nonpos B hB_ne he0 (v n)) ih
    obtain ⟨n, hn⟩ := hv_unbounded 0
    have := hbdd n
    omega
  have hPA_ne : leadPoly A' hA'_ne ≠ 0 := (leadPoly_ne_zero_and_natDegree A' hA'_ne).1
  have hPB_ne : leadPoly B hB_ne ≠ 0 := (leadPoly_ne_zero_and_natDegree B hB_ne).1
  obtain ⟨NA, hNA⟩ := exists_nat_bound_eval_ne_zero (leadPoly A' hA'_ne) hPA_ne
  obtain ⟨NB, hNB⟩ := exists_nat_bound_eval_ne_zero (leadPoly B hB_ne) hPB_ne
  let N₀ : ℕ := max (max NA NB) (max d.natAbs e.natAbs)
  obtain ⟨n₀, hn₀⟩ := hv_unbounded N₀
  set N := (v n₀).natDegree
  have hN_gt_NB : NB < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn₀
  have hN_gt_NA : NA < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn₀
  have hN_gt_d : d.natAbs < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn₀
  let e₀ : ℕ := e.toNat
  have he₀_eq : (e₀ : ℤ) = e := Int.toNat_of_nonneg (by omega)
  have he₀_pos : 1 ≤ e₀ := by omega
  have hdeg_vn1 : (v (n₀ + 1)).natDegree = N + e₀ := by
    rw [hv_succ]
    exact natDegree_apply_eq B hB_ne (v n₀) (N + e₀) (hv_ne n₀) (by omega) (hNB N hN_gt_NB)
  have hN1_gt_NA : NA < (v (n₀ + 1)).natDegree := by omega
  have hN1_add_d : 0 ≤ ((v (n₀ + 1)).natDegree : ℤ) + d := by omega
  let K₁ : ℕ := (((v (n₀ + 1)).natDegree : ℤ) + d).toNat
  have hK₁_eq : (K₁ : ℤ) = ((v (n₀ + 1)).natDegree : ℤ) + d := Int.toNat_of_nonneg hN1_add_d
  have hdeg_A'vn1 : ((A' : Module.End k (Polynomial k)) (v (n₀ + 1))).natDegree = K₁ :=
    natDegree_apply_eq A' hA'_ne (v (n₀ + 1)) K₁ (hv_ne (n₀ + 1)) hK₁_eq (hNA _ hN1_gt_NA)
  have hdeg_A'vn1' : ((A' : Module.End k (Polynomial k)) (v (n₀ + 1))).natDegree = N := by
    rw [hA'_v, Polynomial.natDegree_neg, Polynomial.natDegree_smul_of_smul_regular _
      (IsSMulRegular.of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n₀))]
  have hd_eq : d = -e := by
    have hKN : K₁ = N := hdeg_A'vn1.symm.trans hdeg_A'vn1'
    omega
  let Q : Polynomial k := (leadPoly A' hA'_ne).comp (X + C (e₀ : k)) * leadPoly B hB_ne
  have hQ_eval : ∀ M : ℕ, (Q - Q.comp (X + C (e₀ : k)) - 1).eval (M : k) = 0 := by
    intro M
    set N' := M + e₀
    have hact :
        ((B * A' - A' * B : WeylAlg k) : Module.End k (Polynomial k)) (X ^ N') = X ^ N' := by
      rw [hcomm']; rfl
    have hc := congrArg (fun p : Polynomial k => p.coeff N') hact
    rw [Polynomial.coeff_X_pow_self] at hc
    change ((B : Module.End k (Polynomial k)) ((A' : Module.End k (Polynomial k)) (X ^ N')) -
      (A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) (X ^ N'))).coeff N' =
      1 at hc
    rw [Polynomial.coeff_sub] at hc
    have hA'_deg : ((A' : Module.End k (Polynomial k)) (X ^ N')).natDegree ≤ M := by
      apply natDegree_le_of_coeff_gt_zero
      intro r hr
      exact apply_X_pow_coeff_gt A' hA'_ne N' r (by omega)
    have hBA' :
        ((B : Module.End k (Polynomial k)) ((A' : Module.End k (Polynomial k)) (X ^ N'))).coeff N' =
          (leadPoly A' hA'_ne).eval (N' : k) * (leadPoly B hB_ne).eval (M : k) := by
      rw [apply_poly_coeff_eq B hB_ne _ M N' hA'_deg (by omega),
        apply_X_pow_coeff_eq A' hA'_ne N' M (by omega)]
    have hB_deg : ((B : Module.End k (Polynomial k)) (X ^ N')).natDegree ≤ N' + e₀ := by
      apply natDegree_le_of_coeff_gt_zero
      intro r hr
      exact apply_X_pow_coeff_gt B hB_ne N' r (by omega)
    have hA'B :
        ((A' : Module.End k (Polynomial k)) ((B : Module.End k (Polynomial k)) (X ^ N'))).coeff N' =
          (leadPoly B hB_ne).eval (N' : k) * (leadPoly A' hA'_ne).eval ((N' + e₀ : ℕ) : k) := by
      rw [apply_poly_coeff_eq A' hA'_ne _ (N' + e₀) N' hB_deg (by omega),
        apply_X_pow_coeff_eq B hB_ne N' (N' + e₀) (by omega)]
    rw [hBA', hA'B] at hc
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hN'_cast : ((M : k) + (e₀ : k)) = (N' : k) := by simp [N']
    have hN'2_cast : ((N' : k) + (e₀ : k)) = ((N' + e₀ : ℕ) : k) := by push_cast; rfl
    rw [hN'_cast, hN'2_cast, mul_comm ((leadPoly A' hA'_ne).eval ((N' + e₀ : ℕ) : k)), hc, sub_self]
  have hQ_eq : Q - Q.comp (X + C (e₀ : k)) = 1 := by
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨M₀, hM₀⟩ := exists_nat_bound_eval_ne_zero _ hne
    exact hM₀ (M₀ + 1) (Nat.lt_succ_self M₀) (hQ_eval (M₀ + 1))
  have hQ_deg : Q.natDegree = 1 := poly_shift_diff_natDegree_eq_one Q e₀ (by omega) hQ_eq
  obtain ⟨_, pA₀, hpA₀, hdegPA, hmaxPA⟩ := leadPoly_ne_zero_and_natDegree A' hA'_ne
  obtain ⟨_, pB₀, hpB₀, hdegPB, _⟩ := leadPoly_ne_zero_and_natDegree B hB_ne
  have hQ_deg_sum : (leadPoly A' hA'_ne).natDegree + (leadPoly B hB_ne).natDegree = 1 := by
    have hcomp_ne : (leadPoly A' hA'_ne).comp (X + C (e₀ : k)) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial k => p.comp (X - C (e₀ : k))) h0
      rw [Polynomial.comp_assoc, Polynomial.zero_comp] at this
      have hcancel : (X + C (e₀ : k)).comp (X - C (e₀ : k)) = X := by
        simp [Polynomial.add_comp, Polynomial.X_comp]
      rw [hcancel, Polynomial.comp_X] at this
      exact hPA_ne this
    have hcomp_deg : ((leadPoly A' hA'_ne).comp (X + C (e₀ : k))).natDegree =
        (leadPoly A' hA'_ne).natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    rw [← hcomp_deg, ← Polynomial.natDegree_mul hcomp_ne hPB_ne]
    exact hQ_deg
  have hpA₀_diag : (pA₀.1 : ℤ) - (pA₀.2 : ℤ) = -(e₀ : ℤ) := by
    have := (Finset.mem_filter.mp hpA₀).2; omega
  have he₀_le_degPA : e₀ ≤ (leadPoly A' hA'_ne).natDegree := by
    rw [hdegPA]; omega
  have he₀_eq_one : e₀ = 1 := by omega
  have hdegPA_one : (leadPoly A' hA'_ne).natDegree = 1 := by omega
  have hdegPB_zero : (leadPoly B hB_ne).natDegree = 0 := by omega
  have hd_neg_one : d = -1 := by omega
  have he_one : e = 1 := by omega
  refine ⟨hd_neg_one, he_one, ?_, ?_⟩
  · intro p hp hdp
    have hmem : p ∈ (pbwCoeff A').support.filter
        (fun q => (q.1 : ℤ) - (q.2 : ℤ) = maxDiag A' hA'_ne) :=
      Finset.mem_filter.mpr ⟨hp, by omega⟩
    have hle : p.2 ≤ pA₀.2 := hmaxPA p hmem
    have : p.2 ≤ 1 := by omega
    exact Prod.ext (by omega) (by omega)
  · have hpB₀_supp : pB₀ ∈ (pbwCoeff B).support := (Finset.mem_filter.mp hpB₀).1
    have hpB₀_diag : (pB₀.1 : ℤ) - (pB₀.2 : ℤ) = 1 := by
      have := (Finset.mem_filter.mp hpB₀).2; omega
    have hpB₀_eq : pB₀ = (1, 0) := Prod.ext (by omega) (by omega)
    rwa [← hpB₀_eq]

lemma contradiction_of_hasX (A' B : WeylAlg k) (hA'_ne : A' ≠ 0)
    (hcomm' : B * A' - A' * B = 1)
    (hsuppA'_pos : ∀ p ∈ (pbwCoeff A').support, 1 ≤ p.2)
    (hd_neg_one : maxDiag A' hA'_ne = -1)
    (hA'_diag_neg1 : ∀ p ∈ (pbwCoeff A').support, (p.1 : ℤ) - (p.2 : ℤ) = -1 → p = (0, 1))
    (h10_in_B : (1, 0) ∈ (pbwCoeff B).support)
    (hhasX : ∃ p ∈ (pbwCoeff A').support, 1 ≤ p.1) : False := by
  have hstrict : ∀ p ∈ (pbwCoeff A').support, 1 ≤ p.1 → p.1 + 2 ≤ p.2 := by
    intro p hp hp1
    have hle := diag_le_maxDiag A' hA'_ne hp
    have hne : (p.1 : ℤ) - (p.2 : ℤ) ≠ -1 := by
      intro heq
      have := hA'_diag_neg1 p hp heq
      rw [this] at hp1
      omega
    omega
  let SX := (pbwCoeff A').support.filter (fun p => 1 ≤ p.1)
  have hSXne : SX.Nonempty := by
    obtain ⟨p, hp, hp1⟩ := hhasX
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
  obtain ⟨p₀, hp₀_mem, hmin_ratio⟩ :=
    SX.exists_min_image (fun p : ℕ × ℕ => (p.2 : ℚ) / (p.1 : ℚ)) hSXne
  have hp₀_supp : p₀ ∈ (pbwCoeff A').support := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀_1 : 1 ≤ p₀.1 := (Finset.mem_filter.mp hp₀_mem).2
  let pW : ℕ := p₀.2
  let rW : ℕ := p₀.1
  have hrW_pos : 1 ≤ rW := hp₀_1
  have hpW_gt : rW + 2 ≤ pW := hstrict p₀ hp₀_supp hp₀_1
  let w : ℕ × ℕ → ℤ := fun q => (pW : ℤ) * (q.1 : ℤ) - (rW : ℤ) * (q.2 : ℤ)
  have hwA'_le : ∀ q ∈ (pbwCoeff A').support, w q ≤ 0 := by
    intro q hq
    by_cases hq1 : 1 ≤ q.1
    · have hq_mem : q ∈ SX := Finset.mem_filter.mpr ⟨hq, hq1⟩
      have hrat : (pW : ℚ) / (rW : ℚ) ≤ (q.2 : ℚ) / (q.1 : ℚ) := hmin_ratio q hq_mem
      have hr_pos_q : (0 : ℚ) < (rW : ℚ) := by exact_mod_cast (by omega : 0 < rW)
      have hq_pos_q : (0 : ℚ) < (q.1 : ℚ) := by exact_mod_cast (by omega : 0 < q.1)
      have hmul_q : (pW : ℚ) * (q.1 : ℚ) ≤ (q.2 : ℚ) * (rW : ℚ) :=
        (div_le_div_iff₀ hr_pos_q hq_pos_q).mp hrat
      have hmul_z : (pW : ℤ) * (q.1 : ℤ) ≤ (rW : ℤ) * (q.2 : ℤ) := by
        have : ((pW : ℤ) * (q.1 : ℤ) : ℚ) ≤ ((rW : ℤ) * (q.2 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast this
      simp only [w]; omega
    · have hq0 : q.1 = 0 := by omega
      have hq2 := hsuppA'_pos q hq
      simp only [w, hq0, Nat.cast_zero, mul_zero, zero_sub]
      have : (1 : ℤ) ≤ (rW : ℤ) * (q.2 : ℤ) := by nlinarith
      omega
  have hwA'_p0 : w p₀ = 0 := by simp [w, pW, rW, mul_comm]
  let SA0 := (pbwCoeff A').support.filter (fun q => w q = 0)
  have hSA0_ne : SA0.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_supp, hwA'_p0⟩⟩
  obtain ⟨qA, hqA_mem, hqA_max⟩ := SA0.exists_max_image Prod.fst hSA0_ne
  have hqA_supp : qA ∈ (pbwCoeff A').support := (Finset.mem_filter.mp hqA_mem).1
  have hqA_w : w qA = 0 := (Finset.mem_filter.mp hqA_mem).2
  have hqA_1 : 1 ≤ qA.1 := le_trans hp₀_1 (hqA_max p₀ (Finset.mem_filter.mpr ⟨hp₀_supp, hwA'_p0⟩))
  have hqA_2 : 1 ≤ qA.2 := hsuppA'_pos qA hqA_supp
  have hB_supp_ne : (pbwCoeff B).support.Nonempty := ⟨(1, 0), h10_in_B⟩
  let WB : ℤ := (pbwCoeff B).support.sup' hB_supp_ne w
  have hWB_ge : (pW : ℤ) ≤ WB := by
    have h := Finset.le_sup' w h10_in_B
    simpa [w] using h
  have hwB_le : ∀ q ∈ (pbwCoeff B).support, w q ≤ WB := fun q hq => Finset.le_sup' w hq
  let SBmax := (pbwCoeff B).support.filter (fun q => w q = WB)
  have hSBmax_ne : SBmax.Nonempty := by
    obtain ⟨q, hq, hqw⟩ := Finset.exists_mem_eq_sup' hB_supp_ne w
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqw.symm⟩⟩
  obtain ⟨qB, hqB_mem, hqB_max⟩ := SBmax.exists_max_image Prod.fst hSBmax_ne
  have hqB_supp : qB ∈ (pbwCoeff B).support := (Finset.mem_filter.mp hqB_mem).1
  have hqB_w : w qB = WB := (Finset.mem_filter.mp hqB_mem).2
  have hqB_1 : 1 ≤ qB.1 := by
    by_contra h0
    have : qB.1 = 0 := by omega
    simp only [w, this, Nat.cast_zero, mul_zero, zero_sub] at hqB_w
    have : (0 : ℤ) ≤ (rW : ℤ) * (qB.2 : ℤ) := by positivity
    omega
  let target : ℕ × ℕ := (qB.1 + qA.1 - 1, qB.2 + qA.2 - 1)
  have htarget_ne : target ≠ (0, 0) := by
    intro h; have := congrArg Prod.fst h; dsimp [target] at this; omega
  have htarget_w : w target = WB - ((pW : ℤ) - (rW : ℤ)) := by
    simp only [w, target]
    have h1 : ((qB.1 + qA.1 - 1 : ℕ) : ℤ) = (qB.1 : ℤ) + (qA.1 : ℤ) - 1 := by omega
    have h2 : ((qB.2 + qA.2 - 1 : ℕ) : ℤ) = (qB.2 : ℤ) + (qA.2 : ℤ) - 1 := by omega
    rw [h1, h2]
    simp only [w] at hqA_w hqB_w
    linarith
  have hcomm_target : (pbwCoeff (B * A' - A' * B)) target = 0 := by
    rw [hcomm', pbwCoeff_one, Finsupp.single_apply, if_neg (Ne.symm htarget_ne)]
  rw [pbwCoeff_sub, pbwCoeff_mul, pbwCoeff_mul, pbwComm_apply] at hcomm_target
  have huniq :
      ∀ p₂ ∈ (pbwCoeff B).support, ∀ p₁ ∈ (pbwCoeff A').support,
        ∀ m : ℕ, 1 ≤ m → m ≤ p₂.1 + p₁.1 → m ≤ p₂.2 + p₁.2 →
          (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target →
          m = 1 ∧ p₂ = qB ∧ p₁ = qA := by
    intro p₂ hp₂ p₁ hp₁ m hm1 hle1 hle2 heq
    have hw_eq : w (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = WB - ((pW : ℤ) - (rW : ℤ)) := by
      rw [heq, htarget_w]
    have hw_calc :
        w (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = w p₂ + w p₁ - (m : ℤ) * ((pW : ℤ) - (rW : ℤ)) := by
      simp only [w]
      have h1 : ((p₂.1 + p₁.1 - m : ℕ) : ℤ) = (p₂.1 : ℤ) + (p₁.1 : ℤ) - (m : ℤ) := by omega
      have h2 : ((p₂.2 + p₁.2 - m : ℕ) : ℤ) = (p₂.2 : ℤ) + (p₁.2 : ℤ) - (m : ℤ) := by omega
      rw [h1, h2]; ring
    have hwp2 := hwB_le p₂ hp₂
    have hwp1 := hwA'_le p₁ hp₁
    have hdiff_pos : (2 : ℤ) ≤ (pW : ℤ) - (rW : ℤ) := by omega
    have hm_eq : m = 1 := by
      have hm_le : (m : ℤ) ≤ 1 := by
        nlinarith only [hw_eq, hw_calc, hwp2, hwp1, hdiff_pos]
      omega
    have hwp2_eq : w p₂ = WB := by
      have hm1z : (m : ℤ) = 1 := by exact_mod_cast hm_eq
      rw [hm1z, one_mul] at hw_calc
      linarith only [hw_eq, hw_calc, hwp2, hwp1]
    have hwp1_eq : w p₁ = 0 := by
      have hm1z : (m : ℤ) = 1 := by exact_mod_cast hm_eq
      rw [hm1z, one_mul] at hw_calc
      linarith only [hw_eq, hw_calc, hwp2, hwp1, hwp2_eq]
    have hp2_le : p₂.1 ≤ qB.1 := hqB_max p₂ (Finset.mem_filter.mpr ⟨hp₂, hwp2_eq⟩)
    have hp1_le : p₁.1 ≤ qA.1 := hqA_max p₁ (Finset.mem_filter.mpr ⟨hp₁, hwp1_eq⟩)
    have hfst : p₂.1 + p₁.1 - 1 = qB.1 + qA.1 - 1 := by
      have := congrArg Prod.fst heq; dsimp [target] at this; rwa [hm_eq] at this
    have hp2_1 : p₂.1 = qB.1 := by omega
    have hp1_1 : p₁.1 = qA.1 := by omega
    have hp2_2 : p₂.2 = qB.2 := by
      simp only [w] at hwp2_eq hqB_w
      have : (rW : ℤ) * (p₂.2 : ℤ) = (rW : ℤ) * (qB.2 : ℤ) := by
        rw [hp2_1] at hwp2_eq; linarith
      exact_mod_cast mul_left_cancel₀ (by omega : (rW : ℤ) ≠ 0) this
    have hp1_2 : p₁.2 = qA.2 := by
      simp only [w] at hwp1_eq hqA_w
      have : (rW : ℤ) * (p₁.2 : ℤ) = (rW : ℤ) * (qA.2 : ℤ) := by
        rw [hp1_1] at hwp1_eq; linarith
      exact_mod_cast mul_left_cancel₀ (by omega : (rW : ℤ) ≠ 0) this
    exact ⟨hm_eq, Prod.ext hp2_1 hp2_2, Prod.ext hp1_1 hp1_2⟩
  have hpair_zero :
      ∀ p₂ ∈ (pbwCoeff B).support, ∀ p₁ ∈ (pbwCoeff A').support,
        ((∑ m ∈ (Finset.range (min p₂.2 p₁.1 + 1)).erase 0,
            if (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target then
              pbwCoeff B p₂ * pbwCoeff A' p₁ *
                ((m.factorial * p₁.1.choose m * p₂.2.choose m : ℕ) : k)
            else 0) -
         (∑ m ∈ (Finset.range (min p₁.2 p₂.1 + 1)).erase 0,
            if (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = target then
              pbwCoeff A' p₁ * pbwCoeff B p₂ *
                ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)
            else 0)) =
        if p₂ = qB ∧ p₁ = qA then
          pbwCoeff B qB * pbwCoeff A' qA *
            (((qA.1 * qB.2 : ℕ) : k) - ((qB.1 * qA.2 : ℕ) : k))
        else 0 := by
    intro p₂ hp₂ p₁ hp₁
    by_cases hpair : p₂ = qB ∧ p₁ = qA
    · rw [if_pos hpair]
      rcases hpair with ⟨hp2_eq, hp1_eq⟩
      subst p₂; subst p₁
      have hsumA :
          (∑ m ∈ (Finset.range (min qB.2 qA.1 + 1)).erase 0,
            if (qB.1 + qA.1 - m, qB.2 + qA.2 - m) = target then
              pbwCoeff B qB * pbwCoeff A' qA *
                ((m.factorial * qA.1.choose m * qB.2.choose m : ℕ) : k)
            else 0) = pbwCoeff B qB * pbwCoeff A' qA * ((qA.1 * qB.2 : ℕ) : k) := by
        by_cases hqB2 : qB.2 = 0
        · simp [hqB2]
        · have h1mem : (1 : ℕ) ∈ (Finset.range (min qB.2 qA.1 + 1)).erase 0 := by
            simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [Finset.sum_eq_single 1]
          · simp [target]
          · intro m hm hm1
            have hlt : m ≤ min qB.2 qA.1 :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
            have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
            rw [if_neg]
            intro heq
            exact hm1 (huniq qB hqB_supp qA hqA_supp m (by omega) (by omega) (by omega) heq).1
          · intro h; exact absurd h1mem h
      have hsumB :
          (∑ m ∈ (Finset.range (min qA.2 qB.1 + 1)).erase 0,
            if (qA.1 + qB.1 - m, qA.2 + qB.2 - m) = target then
              pbwCoeff A' qA * pbwCoeff B qB *
                ((m.factorial * qB.1.choose m * qA.2.choose m : ℕ) : k)
            else 0) = pbwCoeff B qB * pbwCoeff A' qA * ((qB.1 * qA.2 : ℕ) : k) := by
        have h1mem : (1 : ℕ) ∈ (Finset.range (min qA.2 qB.1 + 1)).erase 0 := by
          simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [Finset.sum_eq_single 1]
        · simp [target, add_comm, mul_comm]
        · intro m hm hm1
          have hlt : m ≤ min qA.2 qB.1 :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
          have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [if_neg]
          intro heq
          have heq' : (qB.1 + qA.1 - m, qB.2 + qA.2 - m) = target := by
            simpa [add_comm] using heq
          exact hm1 (huniq qB hqB_supp qA hqA_supp m (by omega) (by omega) (by omega) heq').1
        · intro h; exact absurd h1mem h
      rw [hsumA, hsumB, mul_sub]
    · rw [if_neg hpair]
      have h1 :
          (∑ m ∈ (Finset.range (min p₂.2 p₁.1 + 1)).erase 0,
            if (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target then
              pbwCoeff B p₂ * pbwCoeff A' p₁ *
                ((m.factorial * p₁.1.choose m * p₂.2.choose m : ℕ) : k)
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hlt : m ≤ min p₂.2 p₁.1 :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
        have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        rw [if_neg]
        intro heq
        exact hpair (huniq p₂ hp₂ p₁ hp₁ m (by omega) (by omega) (by omega) heq).2
      have h2 :
          (∑ m ∈ (Finset.range (min p₁.2 p₂.1 + 1)).erase 0,
            if (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = target then
              pbwCoeff A' p₁ * pbwCoeff B p₂ *
                ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hlt : m ≤ min p₁.2 p₂.1 :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
        have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        rw [if_neg]
        intro heq
        have heq' : (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target := by
          simpa [add_comm] using heq
        exact hpair (huniq p₂ hp₂ p₁ hp₁ m (by omega) (by omega) (by omega) heq').2
      rw [h1, h2, sub_self]
  have hcollapse :
      pbwCoeff B qB * pbwCoeff A' qA *
        (((qA.1 * qB.2 : ℕ) : k) - ((qB.1 * qA.2 : ℕ) : k)) = 0 := by
    rw [← hcomm_target]
    symm
    calc
      ∑ p₂ ∈ (pbwCoeff B).support, ∑ p₁ ∈ (pbwCoeff A').support, _
        = ∑ p₂ ∈ (pbwCoeff B).support, ∑ p₁ ∈ (pbwCoeff A').support,
            if p₂ = qB ∧ p₁ = qA then
              pbwCoeff B qB * pbwCoeff A' qA *
                (((qA.1 * qB.2 : ℕ) : k) - ((qB.1 * qA.2 : ℕ) : k))
            else 0 := by
          apply Finset.sum_congr rfl; intro p₂ hp₂
          apply Finset.sum_congr rfl; intro p₁ hp₁
          exact hpair_zero p₂ hp₂ p₁ hp₁
      _ = pbwCoeff B qB * pbwCoeff A' qA *
            (((qA.1 * qB.2 : ℕ) : k) - ((qB.1 * qA.2 : ℕ) : k)) := by
          rw [Finset.sum_eq_single qB]
          · rw [Finset.sum_eq_single qA]
            · simp
            · intro p₁ _ hp₁; simp [hp₁]
            · intro h; exact absurd hqA_supp h
          · intro p₂ _ hp₂
            apply Finset.sum_eq_zero; intro p₁ _; simp [hp₂]
          · intro h; exact absurd hqB_supp h
  have hcB_ne : pbwCoeff B qB ≠ 0 := Finsupp.mem_support_iff.mp hqB_supp
  have hcA_ne : pbwCoeff A' qA ≠ 0 := Finsupp.mem_support_iff.mp hqA_supp
  have hdet_ne : ((qA.1 * qB.2 : ℕ) : k) - ((qB.1 * qA.2 : ℕ) : k) ≠ 0 := by
    intro h0
    have hz : (((qA.1 : ℤ) * (qB.2 : ℤ) - (qB.1 : ℤ) * (qA.2 : ℤ)) : k) = 0 := by
      simpa using h0
    have hint : (qA.1 : ℤ) * (qB.2 : ℤ) - (qB.1 : ℤ) * (qA.2 : ℤ) = 0 := by
      exact_mod_cast hz
    simp only [w] at hqA_w hqB_w
    have hmul : (rW : ℤ) * ((qA.1 : ℤ) * (qB.2 : ℤ) - (qB.1 : ℤ) * (qA.2 : ℤ)) =
        -(qA.1 : ℤ) * WB := by nlinarith
    rw [hint, mul_zero] at hmul
    nlinarith
  exact mul_ne_zero (mul_ne_zero hcB_ne hcA_ne) hdet_ne hcollapse

lemma contradiction_of_noX (A' B : WeylAlg k) (hA'_ne : A' ≠ 0)
    (hcomm' : B * A' - A' * B = 1) (hdegA' : 1 < weylDeg A')
    (h10_in_B : (1, 0) ∈ (pbwCoeff B).support)
    (hA'_fst : ∀ p ∈ (pbwCoeff A').support, p.1 = 0) : False := by
  have hA'_supp_ne : (pbwCoeff A').support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((pbwCoeff_eq_zero_iff A').not.mpr hA'_ne)
  obtain ⟨qA, hqA_supp, hqA_max⟩ := (pbwCoeff A').support.exists_max_image Prod.snd hA'_supp_ne
  have hqA_1 : qA.1 = 0 := hA'_fst qA hqA_supp
  have hqA_2 : 2 ≤ qA.2 := by
    rw [weylDeg_eq_sup] at hdegA'
    have hle : (pbwCoeff A').support.sup (fun p => p.1 + p.2) ≤ qA.2 := by
      apply Finset.sup_le
      intro p hp
      rw [hA'_fst p hp, zero_add]
      exact hqA_max p hp
    omega
  have hB_supp_ne : (pbwCoeff B).support.Nonempty := ⟨(1, 0), h10_in_B⟩
  let iB : ℕ := (pbwCoeff B).support.sup' hB_supp_ne Prod.fst
  have hiB_ge : 1 ≤ iB := by
    have := Finset.le_sup' Prod.fst h10_in_B
    simpa using this
  let SBtop := (pbwCoeff B).support.filter (fun p => p.1 = iB)
  have hSBtop_ne : SBtop.Nonempty := by
    obtain ⟨p, hp, hpi⟩ := Finset.exists_mem_eq_sup' hB_supp_ne Prod.fst
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpi.symm⟩⟩
  obtain ⟨qB, hqB_mem, hqB_max⟩ := SBtop.exists_max_image Prod.snd hSBtop_ne
  have hqB_supp : qB ∈ (pbwCoeff B).support := (Finset.mem_filter.mp hqB_mem).1
  have hqB_1 : qB.1 = iB := (Finset.mem_filter.mp hqB_mem).2
  let target : ℕ × ℕ := (qB.1 - 1, qB.2 + qA.2 - 1)
  have htarget_ne : target ≠ (0, 0) := by
    intro h; have := congrArg Prod.snd h; dsimp [target] at this; omega
  have hcomm_target : (pbwCoeff (B * A' - A' * B)) target = 0 := by
    rw [hcomm', pbwCoeff_one, Finsupp.single_apply, if_neg (Ne.symm htarget_ne)]
  rw [pbwCoeff_sub, pbwCoeff_mul, pbwCoeff_mul, pbwComm_apply] at hcomm_target
  have hpair_zero :
      ∀ p₂ ∈ (pbwCoeff B).support, ∀ p₁ ∈ (pbwCoeff A').support,
        ((∑ m ∈ (Finset.range (min p₂.2 p₁.1 + 1)).erase 0,
            if (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target then
              pbwCoeff B p₂ * pbwCoeff A' p₁ *
                ((m.factorial * p₁.1.choose m * p₂.2.choose m : ℕ) : k)
            else 0) -
         (∑ m ∈ (Finset.range (min p₁.2 p₂.1 + 1)).erase 0,
            if (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = target then
              pbwCoeff A' p₁ * pbwCoeff B p₂ *
                ((m.factorial * p₂.1.choose m * p₁.2.choose m : ℕ) : k)
            else 0)) =
        if p₂ = qB ∧ p₁ = qA then
          -(pbwCoeff A' qA * pbwCoeff B qB * ((qB.1 * qA.2 : ℕ) : k))
        else 0 := by
    intro p₂ hp₂ p₁ hp₁
    have hp1_0 : p₁.1 = 0 := hA'_fst p₁ hp₁
    have hfirst_zero :
        (∑ m ∈ (Finset.range (min p₂.2 p₁.1 + 1)).erase 0,
          if (p₂.1 + p₁.1 - m, p₂.2 + p₁.2 - m) = target then
            pbwCoeff B p₂ * pbwCoeff A' p₁ *
              ((m.factorial * p₁.1.choose m * p₂.2.choose m : ℕ) : k)
          else 0) = 0 := by
      simp [hp1_0]
    rw [hfirst_zero, zero_sub]
    have huniq :
        ∀ m : ℕ, 1 ≤ m → m ≤ min p₁.2 p₂.1 →
          (p₁.1 + p₂.1 - m, p₁.2 + p₂.2 - m) = target →
          m = 1 ∧ p₂ = qB ∧ p₁ = qA := by
      intro m hm1 hmle heq
      have hp2_le : p₂.1 ≤ iB := Finset.le_sup' Prod.fst hp₂
      have hfst : p₂.1 - m = qB.1 - 1 := by
        have := congrArg Prod.fst heq; dsimp [target] at this; rwa [hp1_0, zero_add] at this
      have hm_eq : m = 1 := by omega
      have hp2_1 : p₂.1 = iB := by omega
      have hp2_2_le : p₂.2 ≤ qB.2 := hqB_max p₂ (Finset.mem_filter.mpr ⟨hp₂, hp2_1⟩)
      have hp1_2_le : p₁.2 ≤ qA.2 := hqA_max p₁ hp₁
      have hsnd : p₁.2 + p₂.2 - 1 = qB.2 + qA.2 - 1 := by
        have := congrArg Prod.snd heq; dsimp [target] at this; rwa [hm_eq] at this
      exact ⟨hm_eq, Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
    by_cases hpair : p₂ = qB ∧ p₁ = qA
    · rw [if_pos hpair]
      rcases hpair with ⟨hp2_eq, hp1_eq⟩
      subst p₂; subst p₁
      congr 1
      have h1mem : (1 : ℕ) ∈ (Finset.range (min qA.2 qB.1 + 1)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [Finset.sum_eq_single 1]
      · simp [target, hqA_1, add_comm]
      · intro m hm hm1
        have hlt : m ≤ min qA.2 qB.1 :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
        have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        rw [if_neg]
        intro heq
        exact hm1 (huniq m (by omega) hlt heq).1
      · intro h; exact absurd h1mem h
    · rw [if_neg hpair, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro m hm
      have hlt : m ≤ min p₁.2 p₂.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
      have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      rw [if_neg]
      intro heq
      exact hpair (huniq m (by omega) hlt heq).2
  have hcollapse : -(pbwCoeff A' qA * pbwCoeff B qB * ((qB.1 * qA.2 : ℕ) : k)) = 0 := by
    rw [← hcomm_target]
    symm
    calc
      ∑ p₂ ∈ (pbwCoeff B).support, ∑ p₁ ∈ (pbwCoeff A').support, _
        = ∑ p₂ ∈ (pbwCoeff B).support, ∑ p₁ ∈ (pbwCoeff A').support,
            if p₂ = qB ∧ p₁ = qA then
              -(pbwCoeff A' qA * pbwCoeff B qB * ((qB.1 * qA.2 : ℕ) : k))
            else 0 := by
          apply Finset.sum_congr rfl; intro p₂ hp₂
          apply Finset.sum_congr rfl; intro p₁ hp₁
          exact hpair_zero p₂ hp₂ p₁ hp₁
      _ = -(pbwCoeff A' qA * pbwCoeff B qB * ((qB.1 * qA.2 : ℕ) : k)) := by
          rw [Finset.sum_eq_single qB]
          · rw [Finset.sum_eq_single qA]
            · simp
            · intro p₁ _ hp₁; simp [hp₁]
            · intro h; exact absurd hqA_supp h
          · intro p₂ _ hp₂
            apply Finset.sum_eq_zero; intro p₁ _; simp [hp₂]
          · intro h; exact absurd hqB_supp h
  have hcA_ne : pbwCoeff A' qA ≠ 0 := Finsupp.mem_support_iff.mp hqA_supp
  have hcB_ne : pbwCoeff B qB ≠ 0 := Finsupp.mem_support_iff.mp hqB_supp
  have hprod_ne : ((qB.1 * qA.2 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact mul_ne_zero (mul_ne_zero hcA_ne hcB_ne) hprod_ne (neg_eq_zero.mp hcollapse)

lemma tx_pos_of_comm_eq_one (A B : WeylAlg k) (hcomm : B * A - A * B = 1)
    (hdegA : 1 < weylDeg A) (hdegB : 1 < weylDeg B) : 0 < tx A := by
  by_contra htx0
  have htx : tx A = 0 := by omega
  let a₀ : k := pbwCoeff A (0, 0)
  let A' : WeylAlg k := A - algebraMap k (WeylAlg k) a₀
  have hcomm' : B * A' - A' * B = 1 := by
    apply Subtype.ext
    have hcent :
        (B : Module.End k (Polynomial k)) *
          (algebraMap k (WeylAlg k) a₀ : Module.End k (Polynomial k)) =
        (algebraMap k (WeylAlg k) a₀ : Module.End k (Polynomial k)) *
          (B : Module.End k (Polynomial k)) :=
      congrArg Subtype.val (Algebra.commutes a₀ B).symm
    have hcomm_v : (B : Module.End k (Polynomial k)) * (A : Module.End k (Polynomial k)) -
        (A : Module.End k (Polynomial k)) * (B : Module.End k (Polynomial k)) = 1 :=
      congrArg Subtype.val hcomm
    change (B : Module.End k (Polynomial k)) * ((A : Module.End k (Polynomial k)) -
        (algebraMap k (WeylAlg k) a₀ : Module.End k (Polynomial k))) -
      ((A : Module.End k (Polynomial k)) -
        (algebraMap k (WeylAlg k) a₀ : Module.End k (Polynomial k))) *
      (B : Module.End k (Polynomial k)) = 1
    rw [mul_sub, sub_mul, hcent, ← hcomm_v]
    abel
  have hcA' : ∀ p : ℕ × ℕ, pbwCoeff A' p = if p = (0, 0) then 0 else pbwCoeff A p := by
    intro p
    simp only [A', pbwCoeff_sub, pbwCoeff_algebraMap, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hp : p = (0, 0)
    · subst hp; simp [a₀]
    · rw [if_neg (Ne.symm hp), if_neg hp, sub_zero]
  have hsuppA'_pos : ∀ p ∈ (pbwCoeff A').support, 1 ≤ p.2 := by
    intro p hp
    have hne : pbwCoeff A' p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [hcA'] at hne
    by_cases hp0 : p = (0, 0)
    · simp [hp0] at hne
    · rw [if_neg hp0] at hne
      have hpA : p ∈ (pbwCoeff A).support := Finsupp.mem_support_iff.mpr hne
      by_contra hlt
      have hp2 : p.2 = 0 := by omega
      have hle : p.1 ≤ tx A := by
        rw [tx_eq_sup]
        have := Finset.le_sup (f := fun q : ℕ × ℕ => if q.2 = 0 then q.1 else 0) hpA
        simpa [hp2] using this
      rw [htx] at hle
      exact hp0 (Prod.ext (by omega) hp2)
  have hdegA' : 1 < weylDeg A' := by
    rw [weylDeg_eq_sup] at hdegA ⊢
    obtain ⟨p, hp, hgt⟩ : ∃ p ∈ (pbwCoeff A).support, 1 < p.1 + p.2 := by
      by_contra hall
      push Not at hall
      have : (pbwCoeff A).support.sup (fun p => p.1 + p.2) ≤ 1 := Finset.sup_le hall
      omega
    have hp0 : p ≠ (0, 0) := by intro h; subst h; omega
    have hp' : p ∈ (pbwCoeff A').support := by
      rw [Finsupp.mem_support_iff, hcA', if_neg hp0]
      exact Finsupp.mem_support_iff.mp hp
    have hle : p.1 + p.2 ≤ (pbwCoeff A').support.sup (fun q => q.1 + q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp'
    omega
  have hA'_ne : A' ≠ 0 := by
    intro h; rw [h, weylDeg_eq_sup, pbwCoeff_zero] at hdegA'; simp at hdegA'
  have hB_ne : B ≠ 0 := by
    intro h; rw [h, weylDeg_eq_sup, pbwCoeff_zero] at hdegB; simp at hdegB
  have hA'_one : (A' : Module.End k (Polynomial k)) 1 = 0 := by
    have h1 : (1 : Polynomial k) = X ^ 0 := (pow_zero X).symm
    rw [h1, ← pbwEval_pbwCoeff A', pbwEval_val_apply_X_pow]
    apply Finset.sum_eq_zero
    intro p hp
    have hp2 : 0 < p.2 := by have := hsuppA'_pos p hp; omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hp2, Nat.cast_zero, mul_zero, zero_smul]
  obtain ⟨hd_neg_one, _, hA'_diag_neg1, h10_in_B⟩ :=
    maxDiag_pin_down A' B hA'_ne hB_ne hcomm' hA'_one
  by_cases hhasX : ∃ p ∈ (pbwCoeff A').support, 1 ≤ p.1
  · exact contradiction_of_hasX A' B hA'_ne hcomm' hsuppA'_pos
      hd_neg_one hA'_diag_neg1 h10_in_B hhasX
  · push Not at hhasX
    exact contradiction_of_noX A' B hA'_ne hcomm' hdegA' h10_in_B
      (fun p hp => by have := hhasX p hp; omega)

omit [CharZero k] in
lemma comm_scale_eq_one {X Y : WeylAlg k} {r : k}
    (h : X * Y - Y * X = algebraMap k (WeylAlg k) r) (hr : r ≠ 0) :
    (r⁻¹ • X) * Y - Y * (r⁻¹ • X) = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  have hp := congrArg (fun f : WeylAlg k => (f : Module.End k (Polynomial k)) p) h
  change (X : Module.End k (Polynomial k)) ((Y : Module.End k (Polynomial k)) p) -
    (Y : Module.End k (Polynomial k)) ((X : Module.End k (Polynomial k)) p) = r • p at hp
  change r⁻¹ • (X : Module.End k (Polynomial k)) ((Y : Module.End k (Polynomial k)) p) -
    (Y : Module.End k (Polynomial k)) (r⁻¹ • (X : Module.End k (Polynomial k)) p) = p
  rw [map_smul, ← smul_sub, hp, smul_smul, inv_mul_cancel₀ hr, one_smul]

omit [CharZero k] in
lemma comm_neg_eq {X Y : WeylAlg k} {r : k}
    (h : X * Y - Y * X = algebraMap k (WeylAlg k) r) :
    Y * X - X * Y = algebraMap k (WeylAlg k) (-r) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  have hp := congrArg (fun f : WeylAlg k => (f : Module.End k (Polynomial k)) p) h
  change (X : Module.End k (Polynomial k)) ((Y : Module.End k (Polynomial k)) p) -
    (Y : Module.End k (Polynomial k)) ((X : Module.End k (Polynomial k)) p) = r • p at hp
  change (Y : Module.End k (Polynomial k)) ((X : Module.End k (Polynomial k)) p) -
    (X : Module.End k (Polynomial k)) ((Y : Module.End k (Polynomial k)) p) = (-r) • p
  rw [neg_smul, ← hp, neg_sub]

lemma main_proof :
    ∀ (k : Type*) [Field k] [CharZero k] (A B : WeylAlg k),
      (∃ c : k, c ≠ 0 ∧ A * B - B * A = algebraMap k (WeylAlg k) c) →
      1 < weylDeg A → 1 < weylDeg B →
      0 < tx A ∧ 0 < ty A ∧ 0 < tx B ∧ 0 < ty B := by
  intro k _ _ A B ⟨c, hc, hcomm⟩ hdegA hdegB
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  have htxA : 0 < tx A :=
    tx_pos_of_comm_eq_one A ((-c)⁻¹ • B)
      (comm_scale_eq_one (comm_neg_eq hcomm) hnc) hdegA
      (by rwa [weylDeg_smul (inv_ne_zero hnc)])
  have htxB : 0 < tx B :=
    tx_pos_of_comm_eq_one B (c⁻¹ • A)
      (comm_scale_eq_one hcomm hc) hdegB
      (by rwa [weylDeg_smul (inv_ne_zero hc)])
  have htau_comm : tau B * tau A - tau A * tau B = algebraMap k (WeylAlg k) c := by
    rw [← tau_mul, ← tau_mul, ← tau_sub, hcomm, tau_algebraMap]
  have htyA : 0 < ty A := by
    rw [← tx_tau A]
    exact tx_pos_of_comm_eq_one (tau A) (c⁻¹ • tau B)
      (comm_scale_eq_one htau_comm hc)
      (by rwa [weylDeg_tau]) (by rw [weylDeg_smul (inv_ne_zero hc), weylDeg_tau]; exact hdegB)
  have htyB : 0 < ty B := by
    rw [← tx_tau B]
    exact tx_pos_of_comm_eq_one (tau B) ((-c)⁻¹ • tau A)
      (comm_scale_eq_one (comm_neg_eq htau_comm) hnc)
      (by rwa [weylDeg_tau]) (by rw [weylDeg_smul (inv_ne_zero hnc), weylDeg_tau]; exact hdegA)
  exact ⟨htxA, htyA, htxB, htyB⟩

end MainProof

end Mo334897Proof

theorem OMA.solution : type_of% @OMA.S_mo_334897.main :=
  Mo334897Proof.main_proof
