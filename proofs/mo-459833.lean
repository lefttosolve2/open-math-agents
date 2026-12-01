import OMAStatements.S_mo_459833

-- Problem: Repeated values of a monomial
-- Upstream: formal-conjectures statements/mo-459833.lean:0 (declaration OMA.S_mo_459833.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)

open scoped BigOperators
open Finset

private lemma exp_sum_eq_zero {n : ℕ} (a c x : Fin n → ℝ)
    (ha : Function.Injective a) (hx : StrictMono x)
    (hz : ∀ i, ∑ j, c j * Real.exp (a j * x i) = 0) :
    ∀ i, c i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    let b : Fin n → ℝ := fun j => a j.succ - a 0
    let f : ℝ → ℝ := fun t => c 0 + ∑ j : Fin n, c j.succ * Real.exp (b j * t)
    let g : ℝ → ℝ := fun t => ∑ j : Fin n, (c j.succ * b j) * Real.exp (b j * t)
    have hf (i : Fin (n + 1)) : f (x i) = 0 := by
      have h := congrArg (fun r : ℝ => r * Real.exp (-a 0 * x i)) (hz i)
      simp only [zero_mul, Fin.sum_univ_succ, add_mul, Finset.sum_mul, mul_assoc,
        ← Real.exp_add] at h
      simp only [f, b]
      convert h using 2
      · rw [show a 0 * x i + -a 0 * x i = 0 by ring, Real.exp_zero, mul_one]
      · congr 1
        funext j
        rw [show (a j.succ - a 0) * x i =
          a j.succ * x i + -a 0 * x i by ring]
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      unfold f g
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro j _
      have h₁ := (hasDerivAt_id t).const_mul (b j)
      have h₂ := h₁.exp.const_mul (c j.succ)
      simpa only [id_eq, mul_one, mul_assoc, mul_comm (Real.exp (b j * t)) (b j)] using h₂
    have hr (i : Fin n) :
        ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), g y = 0 :=
      exists_hasDerivAt_eq_zero (hx i.castSucc_lt_succ)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        ((hf _).trans (hf _).symm) (fun t _ => hd t)
    choose y hy hyz using hr
    have hym : StrictMono y := by
      intro i j hij
      have h : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      exact (hy i).2.trans_le ((hx.monotone h).trans (hy j).1.le)
    have hb : Function.Injective b := by
      intro i j hij
      exact Fin.succ_injective _ (ha (sub_left_inj.mp hij))
    have hc := ih b (fun j => c j.succ * b j) y hb hym hyz
    have hs (i : Fin n) : c i.succ = 0 := by
      refine (mul_eq_zero.mp (hc i)).resolve_right ?_
      intro h
      exact Fin.succ_ne_zero i (ha (sub_eq_zero.mp h))
    have h₀ : c 0 = 0 := by simpa [f, hs] using hf 0
    exact Fin.cases h₀ hs

private lemma det_exp_ne_zero {n : ℕ} (a x : Fin n → ℝ)
    (ha : Function.Injective a) (hx : StrictMono x) :
    (Matrix.of (fun i j => Real.exp (a j * x i))).det ≠ 0 := by
  intro hz
  obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have h (i : Fin n) := congrFun he i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
  exact hc (funext (exp_sum_eq_zero a c x ha hx (by simpa only [mul_comm] using h)))

private lemma abs_det_le_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ}
    (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (n.factorial : ℝ) * B ^ n := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), B ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      simpa using (Finset.prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
        abs_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

set_option maxHeartbeats 400000 in
private lemma abs_det_taylor {n k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x : Fin n → ℝ) (δ : ℝ),
      0 < δ → δ ≤ 1 → (∀ j, |a j| ≤ 1) → (∀ i, |x i| ≤ δ) →
      |(Matrix.of (fun i j => Real.exp (a j * x i))).det| ≤ C * δ ^ (k * (n - k)) := by
  classical
  let L : ℝ := (k.succ : ℝ) / ((k.factorial : ℝ) * k)
  let B : ℝ := 1 + L
  have hL : 0 ≤ L := by positivity
  have hB : 0 < B := by dsimp [B]; linarith
  let P : ℝ := (n.factorial : ℝ) * B ^ n
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨(Fintype.card (Fin n → Option (Fin k)) : ℝ) * P, by positivity, ?_⟩
  intro a x δ hδ hδ₁ ha hx
  let T (l : Fin k) (j : Fin n) : ℝ := a j ^ l.val / (l.val.factorial : ℝ)
  let E (i j : Fin n) : ℝ :=
    (Real.exp (a j * x i) - ∑ l : Fin k, x i ^ l.val * T l j) / δ ^ k
  let v (i : Fin n) (o : Option (Fin k)) : Fin n → ℝ := o.elim (E i) T
  let w (i : Fin n) (o : Option (Fin k)) : ℝ := o.elim (δ ^ k) (fun l => x i ^ l.val)
  let D := Matrix.detRowAlternating (n := Fin n) (R := ℝ)
  have hδk : 0 < δ ^ k := pow_pos hδ _
  have hp (i j : Fin n) :
      (∑ l : Fin k, x i ^ l.val * T l j) =
        ∑ m ∈ range k, (a j * x i) ^ m / (m.factorial : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [T]
    rw [mul_pow, mul_div_assoc', mul_comm ((x i) ^ l.val)]
  have hv (i j : Fin n) (o : Option (Fin k)) : |v i o j| ≤ B := by
    cases o with
    | none =>
      have ht : |a j * x i| ≤ δ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)).trans (by simpa using hx i)
      have he := Real.exp_bound (ht.trans hδ₁) hk
      change |Real.exp (a j * x i) - _| ≤ |a j * x i| ^ k * L at he
      change |E i j| ≤ B
      dsimp only [E]
      rw [hp, abs_div, abs_of_pos hδk]
      apply (div_le_iff₀ hδk).2
      refine he.trans ?_
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht k) hL
      exact hh.trans (by rw [mul_comm (δ ^ k)]; exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hδk.le)
    | some l =>
      change |T l j| ≤ B
      dsimp only [T]
      rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (l.val.factorial : ℝ))]
      have hl : (1 : ℝ) ≤ l.val.factorial := by exact_mod_cast Nat.factorial_pos l.val
      have h₁ : |a j| ^ l.val ≤ 1 := by
        simpa using
          (pow_le_pow_left₀ (abs_nonneg (a j)) (ha j) l.val)
      have hh := (div_le_iff₀ (show 0 < (l.val.factorial : ℝ) by positivity)).2
        (show |a j| ^ l.val ≤ 1 * (l.val.factorial : ℝ) by simpa only [one_mul] using h₁.trans hl)
      exact hh.trans (by dsimp [B]; linarith)
  have hrow (i : Fin n) :
      (∑ o : Option (Fin k), w i o • v i o) = fun j => Real.exp (a j * x i) := by
    ext j
    rw [Fintype.sum_option]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change δ ^ k * E i j + (∑ l : Fin k, x i ^ l.val * T l j) = _
    dsimp only [E]
    field_simp [hδk.ne'] <;> ring
  have hterm (f : Fin n → Option (Fin k)) :
      |D (fun i => w i (f i) • v i (f i))| ≤ P * δ ^ (k * (n - k)) := by
    rw [AlternatingMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
    let s : Finset (Fin n) := univ.filter (fun i => f i ≠ none)
    by_cases hi : Set.InjOn f (s : Set (Fin n))
    · have hs : s.card ≤ k := by
        have hm : Set.MapsTo f (s : Set (Fin n)) ((univ.erase none : Finset (Option (Fin k))) : Set _) := by
          intro i hi
          simpa [s] using hi
        simpa using Finset.card_le_card_of_injOn f hm hi
      have hc : n - k ≤ (univ.filter (fun i => f i = none)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => f i = none)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        change _ + s.card = _ at h
        omega
      have hw : (∏ i, |w i (f i)|) ≤ δ ^ (k * (n - k)) := by
        calc
          _ ≤ ∏ i, if f i = none then δ ^ k else 1 := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
            cases h : f i with
            | none => simp [w, abs_of_pos hδk]
            | some l =>
              simp only [w, Option.elim_some, Option.some_ne_none, if_false, abs_pow]
              simpa using pow_le_pow_left₀ (abs_nonneg (x i)) ((hx i).trans hδ₁) l.val
          _ = δ ^ (k * (univ.filter (fun i => f i = none)).card) := by
            rw [← Finset.prod_filter, Finset.prod_const, pow_mul]
          _ ≤ _ := pow_le_pow_of_le_one hδ.le hδ₁ (Nat.mul_le_mul_left _ hc)
      have hd : |D (fun i => v i (f i))| ≤ P :=
        abs_det_le_entries (Matrix.of (fun i j => v i (f i) j)) (fun i j => hv i j (f i))
      simpa only [mul_comm P] using
        mul_le_mul hw hd (abs_nonneg _) (pow_nonneg hδ.le _)
    · simp only [Set.InjOn] at hi
      push Not at hi
      obtain ⟨i, hi, j, hj, he, hn⟩ := hi
      have hz : D (fun i => v i (f i)) = 0 := by
        apply D.map_eq_zero_of_eq (i := i) (j := j) _ _ hn
        have hne : f i ≠ none := (Finset.mem_filter.1 hi).2
        cases h : f i with
        | none => exact False.elim (hne h)
        | some l => simp [v, h, ← he]
      rw [hz, abs_zero, mul_zero]
      positivity
  change |D (fun i j => Real.exp (a j * x i))| ≤ _
  rw [show (fun i j => Real.exp (a j * x i)) =
      (fun i => ∑ o, w i o • v i o) from funext fun i => (hrow i).symm]
  rw [show D (fun i => ∑ o, w i o • v i o) =
      ∑ f : Fin n → Option (Fin k), D (fun i => w i (f i) • v i (f i)) from
    D.toMultilinearMap.map_sum (fun i o => w i o • v i o)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
      Finset.sum_le_sum (s := univ) fun f _ => hterm f)

private lemma irrational_sub_mul_inj {n : ℕ} {α L : ℝ} (hα : Irrational α) (hL : 0 < L)
    (a b : Fin n → ℕ) (hab : Function.Injective (fun i => (a i, b i))) :
    Function.Injective (fun i => ((a i : ℝ) - α * b i) / L) := by
  intro i j hij
  have h : (a i : ℝ) - α * b i = (a j : ℝ) - α * b j :=
    (div_left_inj' hL.ne').mp hij
  have hb : b i = b j := by
    by_contra hne
    have hzi : (b i : ℤ) - (b j : ℤ) ≠ 0 := by omega
    have hz : (b i : ℝ) - (b j : ℝ) ≠ 0 := by exact_mod_cast hzi
    apply (irrational_iff_ne_rational α).mp hα ((a i : ℤ) - (a j : ℤ)) _ hzi
    push_cast
    apply (eq_div_iff hz).2
    linarith
  have ha : a i = a j := by
    rw [hb, sub_left_inj] at h
    exact_mod_cast h
  exact hab (Prod.ext ha hb)

private lemma monomial_det_lower {n d : ℕ} {α L H M K : ℝ} {base : Fin n}
    (hL : 0 < L) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (h m : Fin n → ℤ) (a b : Fin n → ℕ)
    (ha : ∀ j, a j ≤ d) (hb : ∀ j, b j ≤ d)
    (hlo : ∀ i, H ≤ (h i : ℝ)) (hhi : ∀ i, (h i : ℝ) ≤ 2 * H)
    (mlo : ∀ i, M ≤ (m i : ℝ)) (mhi : ∀ i, (m i : ℝ) ≤ 2 * M)
    (he : ∀ i, (m i : ℝ) * (h i : ℝ) ^ α = K)
    (x : Fin n → ℝ)
    (hx : ∀ i, x i = L * (Real.log (h i : ℝ) - Real.log (h base : ℝ)))
    (hmono : StrictMono x)
    (hinj : Function.Injective (fun j => ((a j : ℝ) - α * b j) / L)) :
    1 ≤ (4 * (H * M)) ^ (d * n) *
      |(Matrix.of (fun i j => Real.exp ((((a j : ℝ) - α * b j) / L) * x i))).det| := by
  classical
  have hp (i : Fin n) : 0 < (h i : ℝ) := by linarith [hlo i]
  have mp (i : Fin n) : 0 < (m i : ℝ) := by linarith [mlo i]
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => h i ^ a j * m i ^ b j
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => Real.exp ((((a j : ℝ) - α * b j) / L) * x i)
  let c : Fin n → ℝ := fun j => (h base : ℝ) ^ a j * (m base : ℝ) ^ b j
  have hc (j : Fin n) : 0 < c j := mul_pos (pow_pos (hp base) _) (pow_pos (mp base) _)
  have hl (i : Fin n) :
      Real.log (m i : ℝ) + α * Real.log (h i : ℝ) =
        Real.log (m base : ℝ) + α * Real.log (h base : ℝ) := by
    have hz := congrArg Real.log ((he i).trans (he base).symm)
    rw [Real.log_mul (mp i).ne' (Real.rpow_pos_of_pos (hp i) α).ne',
      Real.log_mul (mp base).ne' (Real.rpow_pos_of_pos (hp base) α).ne',
      Real.log_rpow (hp i), Real.log_rpow (hp base)] at hz
    exact hz
  have hai (i j : Fin n) :
      (A i j : ℝ) = Real.exp ((a j : ℝ) * Real.log (h i : ℝ) +
        (b j : ℝ) * Real.log (m i : ℝ)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (hp i),
      Real.exp_log (mp i)]
    change ((h i ^ a j * m i ^ b j : ℤ) : ℝ) = _
    simp only [Int.cast_mul, Int.cast_pow]
  have hentry (i j : Fin n) : (A i j : ℝ) = c j * B i j := by
    rw [hai]
    have hcj : c j = Real.exp ((a j : ℝ) * Real.log (h base : ℝ) +
        (b j : ℝ) * Real.log (m base : ℝ)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (hp base),
        Real.exp_log (mp base)]
    rw [hcj]
    change _ = _ * Real.exp ((((a j : ℝ) - α * b j) / L) * x i)
    have hcancel : (((a j : ℝ) - α * b j) / L) * x i =
        ((a j : ℝ) - α * b j) * (Real.log (h i : ℝ) - Real.log (h base : ℝ)) := by
      rw [hx]
      field_simp [hL.ne'] <;> ring
    rw [hcancel, ← Real.exp_add]
    congr 1
    linear_combination (b j : ℝ) * hl i
  have hd : (A.det : ℝ) = (∏ j, c j) * B.det := by
    rw [show (A.det : ℝ) = ((Int.castRingHom ℝ).mapMatrix A).det from
      (Int.castRingHom ℝ).map_det A, ← Matrix.det_transpose ((Int.castRingHom ℝ).mapMatrix A),
      ← Matrix.det_transpose B]
    change Matrix.detRowAlternating (fun j i => (A i j : ℝ)) =
      (∏ j, c j) * Matrix.detRowAlternating B.transpose
    simp_rw [hentry]
    exact Matrix.detRowAlternating.map_smul_univ c B.transpose
  have hprod : 0 < ∏ j, c j := Finset.prod_pos (fun j _ => hc j)
  have hne : B.det ≠ 0 := det_exp_ne_zero _ _ hinj hmono
  have hz : A.det ≠ 0 := by
    intro hh
    have heq := hd
    rw [hh, Int.cast_zero] at heq
    exact (mul_ne_zero hprod.ne' hne) heq.symm
  have hge : (1 : ℝ) ≤ |(A.det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have H₂ : 1 ≤ 2 * H := by linarith
  have M₂ : 1 ≤ 2 * M := by linarith
  have hcu (j : Fin n) : c j ≤ (4 * (H * M)) ^ d := by
    calc
      c j ≤ (2 * H) ^ a j * (2 * M) ^ b j := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (hp base).le (hhi base) _
        · exact pow_le_pow_left₀ (mp base).le (mhi base) _
        · exact pow_nonneg (mp base).le _
        · positivity
      _ ≤ (2 * H) ^ d * (2 * M) ^ d :=
        mul_le_mul (pow_le_pow_right₀ H₂ (ha j)) (pow_le_pow_right₀ M₂ (hb j))
          (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow, show (2 * H) * (2 * M) = 4 * (H * M) by ring]
  have hp' : (∏ j, c j) ≤ (4 * (H * M)) ^ (d * n) := by
    calc
      _ ≤ ∏ _j : Fin n, (4 * (H * M)) ^ d :=
        Finset.prod_le_prod (fun j _ => (hc j).le) (fun j _ => hcu j)
      _ = _ := by simp [pow_mul]
  rw [hd, abs_mul, abs_of_pos hprod] at hge
  exact hge.trans (mul_le_mul_of_nonneg_right hp' (abs_nonneg _))

private lemma card_bins {n : ℕ} {s : Finset ℤ} {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (u : ℤ → ℝ) (hu : ∀ z ∈ s, 0 ≤ u z ∧ u z ≤ A) (base : Fin n)
    (hsmall : ∀ h : Fin n → ℤ, StrictMono h → (∀ i, h i ∈ s) →
      (∀ i, |u (h i) - u (h base)| ≤ δ) → False) :
    (s.card : ℝ) ≤ (n : ℝ) * (A / δ + 1) := by
  classical
  let N := ⌊A / δ⌋₊ + 1
  let buck : ℤ → ℕ := fun z => ⌊u z / δ⌋₊
  have hb : ∀ z ∈ s, buck z ∈ range N := by
    intro z hz
    apply mem_range.2 (Nat.lt_succ_of_le ?_)
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hu z hz).2 hδ.le)
  have hcard (j : ℕ) : (s.filter fun z => buck z = j).card ≤ n := by
    by_contra! hc
    obtain ⟨v, hv, hvn⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hc)
    let h := v.orderEmbOfFin hvn
    have hh (i : Fin n) : h i ∈ s ∧ buck (h i) = j :=
      Finset.mem_filter.1 (hv (v.orderEmbOfFin_mem hvn i))
    apply hsmall h h.strictMono (fun i => (hh i).1)
    have hlo (i : Fin n) : (j : ℝ) * δ ≤ u (h i) := by
      apply (le_div_iff₀ hδ).1
      rw [← (hh i).2]
      exact Nat.floor_le (div_nonneg (hu _ (hh i).1).1 hδ.le)
    have hhi (i : Fin n) : u (h i) < ((j : ℝ) + 1) * δ := by
      apply (div_lt_iff₀ hδ).1
      rw [← (hh i).2]
      exact Nat.lt_floor_add_one _
    intro i
    exact abs_le.2 ⟨by linarith [hlo i, hhi base], by linarith [hhi i, hlo base]⟩
  have hc : s.card ≤ N * n := by
    calc
      s.card = ∑ j ∈ range N, (s.filter fun z => buck z = j).card :=
        Finset.card_eq_sum_card_fiberwise (fun z hz => hb z hz)
      _ ≤ ∑ _j ∈ range N, n := Finset.sum_le_sum fun j _ => hcard j
      _ = _ := by simp
  have hN : (N : ℝ) ≤ A / δ + 1 := by
    simpa [N, add_comm] using add_le_add_right (Nat.floor_le (div_nonneg hA hδ.le)) (1 : ℝ)
  have hcast : (s.card : ℝ) ≤ (N : ℝ) * (n : ℝ) := by exact_mod_cast hc
  rw [mul_comm] at hcast
  exact hcast.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))

private lemma determinant_scale {X C ε : ℝ} {p q : ℕ}
    (hX : 1 ≤ X) (hC : 0 < C) (hε : 0 < ε) (hq : 0 < q)
    (hpq : (p : ℝ) ≤ ε * q) :
    let δ := ((C + 1) * X ^ ε)⁻¹
    0 < δ ∧ δ ≤ 1 ∧ X ^ p * (C * δ ^ q) < 1 := by
  intro δ
  have hXp : 0 < X := by linarith
  have hY : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hYp : 0 < X ^ ε := by linarith
  have hCp : 0 < C + 1 := by linarith
  have hCp₁ : 1 ≤ C + 1 := by linarith
  have hδ : 0 < δ := inv_pos.mpr (mul_pos hCp hYp)
  refine ⟨hδ, ?_, ?_⟩
  · have he := mul_le_mul hCp₁ hY (zero_le_one : (0 : ℝ) ≤ 1) hCp.le
    dsimp [δ]
    exact inv_le_one_of_one_le₀ (by simpa using he)
  have hp : X ^ p ≤ (X ^ ε) ^ q := by
    rw [← Real.rpow_natCast X p, ← Real.rpow_natCast (X ^ ε) q, ← Real.rpow_mul hXp.le]
    exact Real.rpow_le_rpow_of_exponent_le hX hpq
  have hCq : C + 1 ≤ (C + 1) ^ q := by
    simpa only [pow_one] using pow_le_pow_right₀ hCp₁ (Nat.succ_le_of_lt hq)
  calc
    X ^ p * (C * δ ^ q) ≤ (X ^ ε) ^ q * (C * δ ^ q) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = C / (C + 1) ^ q := by
      dsimp [δ]
      rw [← mul_assoc, mul_comm ((X ^ ε) ^ q) C, mul_assoc, inv_pow, mul_pow]
      field_simp [hCp.ne', hYp.ne'] <;> ring
    _ < 1 := (div_lt_iff₀ (pow_pos hCp _)).2 (by linarith)

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_459833.main := by
  classical
  intro α hα hαirr ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  have hr₁ : 2 ≤ ε * (r : ℝ) := by
    have hh := (div_lt_iff₀ hε).1 hr
    linarith
  have hrp : 0 < r := by
    by_contra! he
    have heq : r = 0 := by omega
    norm_num [heq] at hr₁
  let d := 2 * r
  let n := d * d
  let k := r * d
  have hd : 0 < d := by dsimp [d]; omega
  have hn : 0 < n := Nat.mul_pos hd hd
  have hk : 0 < k := Nat.mul_pos hrp hd
  have hnk : n = 2 * k := by dsimp [n, k, d]; ring
  have hdiff : n - k = k := by omega
  have hq : 0 < k * (n - k) := by rw [hdiff]; exact Nat.mul_pos hk hk
  have hpq : ((d * n : ℕ) : ℝ) ≤ ε * (k * (n - k) : ℕ) := by
    have hdn : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := Nat.cast_mul _ _
    have hkk : ((k * (n - k) : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) := by
      rw [hdiff]
      exact Nat.cast_mul _ _
    have hkn : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hnk
    rw [hdn, hkk, hkn]
    calc
      (d : ℝ) * (2 * (k : ℝ)) = 2 * ((d : ℝ) * (k : ℝ)) := by ring
      _ ≤ (ε * (r : ℝ)) * ((d : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = ε * ((k : ℝ) * (k : ℝ)) := by
        rw [show (k : ℝ) = (r : ℝ) * (d : ℝ) by exact_mod_cast (rfl : k = r * d)]
        ring
  let base : Fin n := ⟨0, hn⟩
  let e := (finProdFinEquiv (m := d) (n := d)).symm
  let a : Fin n → ℕ := fun j => (e j).1.val
  let b : Fin n → ℕ := fun j => (e j).2.val
  have ha (j : Fin n) : a j ≤ d := (e j).1.isLt.le
  have hb (j : Fin n) : b j ≤ d := (e j).2.isLt.le
  have hab : Function.Injective (fun j => (a j, b j)) := by
    intro i j hij
    apply e.injective
    exact Prod.ext (Fin.ext (congrArg Prod.fst hij)) (Fin.ext (congrArg Prod.snd hij))
  let L : ℝ := 1 + (d : ℝ) + α * (d : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let rates : Fin n → ℝ := fun j => ((a j : ℝ) - α * b j) / L
  have hrate : Function.Injective rates := irrational_sub_mul_inj hαirr hL a b hab
  have hrate₁ (j : Fin n) : |rates j| ≤ 1 := by
    simp only [rates, abs_div, abs_of_pos hL]
    apply (div_le_one hL).2
    have ha' : (a j : ℝ) ≤ d := by exact_mod_cast ha j
    have hb' : (b j : ℝ) ≤ d := by exact_mod_cast hb j
    have hh := mul_le_mul_of_nonneg_left hb' hα.le
    have hn₁ : 0 ≤ (a j : ℝ) := Nat.cast_nonneg _
    have hn₂ : 0 ≤ α * (b j : ℝ) := by positivity
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp [L] <;> linarith
  obtain ⟨D, hD, hdet⟩ := abs_det_taylor (n := n) hk
  let A := L * Real.log 2
  have hA : 0 ≤ A := mul_nonneg hL.le (Real.log_nonneg (by norm_num))
  refine ⟨(n : ℝ) * (A * (D + 1) + 1) * (4 : ℝ) ^ ε, ?_⟩
  intro H M hH hM h₀ m₀ _ _ _ _
  have hH₀ : 0 < H := by linarith
  have hM₀ : 0 < M := by linarith
  have hHM : 1 ≤ H * M := by simpa using mul_le_mul hH hM (by norm_num : (0 : ℝ) ≤ 1) hH₀.le
  let X := 4 * (H * M)
  have hX : 1 ≤ X := by dsimp [X]; linarith
  let δ := ((D + 1) * X ^ ε)⁻¹
  have hscale := determinant_scale hX hD hε hq hpq
  change 0 < δ ∧ δ ≤ 1 ∧ X ^ (d * n) * (D * δ ^ (k * (n - k))) < 1 at hscale
  obtain ⟨hδ, hδ₁, hscale⟩ := hscale
  let K := (m₀ : ℝ) * (h₀ : ℝ) ^ α
  let S : Set (ℤ × ℤ) := {p | H ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * H ∧
    M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M ∧ (p.2 : ℝ) * (p.1 : ℝ) ^ α = K}
  have hS : S.Finite := by
    apply ((Finset.Icc ⌈H⌉ ⌊2 * H⌋).finite_toSet.prod
      (Finset.Icc ⌈M⌉ ⌊2 * M⌋).finite_toSet).subset
    intro p hp
    change H ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * H ∧
      M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M ∧ _ at hp
    simpa only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor] using
      And.intro (And.intro hp.1 hp.2.1) (And.intro hp.2.2.1 hp.2.2.2.1)
  have hfst : Set.InjOn Prod.fst S := by
    intro p hp q hq hpq
    have hp₁ : 0 < (p.1 : ℝ) := hH₀.trans_le hp.1
    have h := hp.2.2.2.2.trans hq.2.2.2.2.symm
    change (p.2 : ℝ) * (p.1 : ℝ) ^ α = (q.2 : ℝ) * (q.1 : ℝ) ^ α at h
    rw [← hpq] at h
    exact Prod.ext hpq (by exact_mod_cast
      (mul_right_cancel₀ (Real.rpow_pos_of_pos hp₁ α).ne' h))
  let s := hS.toFinset.image Prod.fst
  have hs : (OMA.S_mo_459833.count α H M h₀ m₀ : ℝ) = s.card := by
    change (S.ncard : ℝ) = s.card
    rw [Set.ncard_eq_toFinset_card _ hS]
    congr 1
    symm
    apply Finset.card_image_of_injOn
    simpa only [Set.Finite.coe_toFinset] using hfst
  have hw (z : ℤ) (hz : z ∈ s) : ∃ m : ℤ, (z, m) ∈ S := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.1 hz
    exact ⟨p.2, by simpa only [← he] using (hS.mem_toFinset.1 hp)⟩
  let u : ℤ → ℝ := fun z => L * (Real.log (z : ℝ) - Real.log H)
  have hu (z : ℤ) (hz : z ∈ s) : 0 ≤ u z ∧ u z ≤ A := by
    obtain ⟨m, hm⟩ := hw z hz
    have hlo := Real.log_le_log hH₀ hm.1
    have hhi := Real.log_le_log (hH₀.trans_le hm.1) hm.2.1
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH₀.ne'] at hhi
    exact ⟨mul_nonneg hL.le (sub_nonneg.2 hlo),
      mul_le_mul_of_nonneg_left (by linarith) hL.le⟩
  have hbnd : (s.card : ℝ) ≤ (n : ℝ) * (A / δ + 1) := by
    apply card_bins hA hδ u hu base
    intro h hm hmem hlocal
    choose m hmS using fun i => hw (h i) (hmem i)
    let x : Fin n → ℝ := fun i => u (h i) - u (h base)
    have hp (i : Fin n) : 0 < (h i : ℝ) := hH₀.trans_le (hmS i).1
    have hmono : StrictMono x := by
      intro i j hij
      apply sub_lt_sub_right
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.log_lt_log (hp i) (by
        exact_mod_cast hm hij)) _) hL
    have hx (i : Fin n) : x i = L * (Real.log (h i : ℝ) - Real.log (h base : ℝ)) := by
      dsimp [x, u]
      ring
    have hlower := monomial_det_lower (base := base) hL hH hM h m a b ha hb
      (fun i => (hmS i).1) (fun i => (hmS i).2.1)
      (fun i => (hmS i).2.2.1) (fun i => (hmS i).2.2.2.1)
      (fun i => (hmS i).2.2.2.2) x hx hmono hrate
    have hupper := hdet rates x δ hδ hδ₁ hrate₁ hlocal
    have ht : 1 ≤ X ^ (d * n) * (D * δ ^ (k * (n - k))) :=
      hlower.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
    exact (not_lt_of_ge ht) hscale
  rw [hs]
  have hy : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hwidth : A / δ + 1 ≤ (A * (D + 1) + 1) * X ^ ε := by
    dsimp [δ]
    rw [div_inv_eq_mul, add_mul (A * (D + 1)) 1 (X ^ ε), one_mul, ← mul_assoc A]
    gcongr <;> exact hy
  calc
    (s.card : ℝ) ≤ (n : ℝ) * (A / δ + 1) := hbnd
    _ ≤ (n : ℝ) * ((A * (D + 1) + 1) * X ^ ε) :=
      mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg _)
    _ = _ := by
      dsimp only [X]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hH₀.le hM₀.le)]
      ring
