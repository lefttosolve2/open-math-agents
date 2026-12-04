import OMAReductions.R_erdos_528_R1

section
open Classical Filter

private def stepVec1 {k : ℕ} (s : Fin k × Bool) : Fin k → ℤ :=
  fun j => if j = s.1 then (if s.2 then 1 else -1) else 0

private lemma sum_abs_stepVec1 {k : ℕ} (s : Fin k × Bool) :
    ∑ j : Fin k, |stepVec1 s j| = 1 := by
  have h : ∀ j : Fin k, |stepVec1 s j| = if j = s.1 then (1 : ℤ) else 0 := by
    intro j
    dsimp [stepVec1]
    split_ifs <;> simp
  simp [h]

private lemma exists_stepVec1_of_sum_abs_eq_one {k : ℕ} {v : Fin k → ℤ}
    (hv : ∑ j : Fin k, |v j| = 1) : ∃ s : Fin k × Bool, v = stepVec1 s := by
  have hex : ∃ j₀ : Fin k, |v j₀| ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hz : ∑ j : Fin k, |v j| = 0 := Finset.sum_eq_zero (fun j _ => hall j)
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hge1 : 1 ≤ |v j₀| := by
    have hnn : 0 ≤ |v j₀| := abs_nonneg _
    omega
  have hle1 : |v j₀| ≤ 1 := by
    have hle := Finset.single_le_sum (f := fun j : Fin k => |v j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j₀)
    omega
  have habs1 : |v j₀| = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase j₀, |v j| = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k => |v j|) (Finset.mem_univ j₀)
    omega
  have hother : ∀ j : Fin k, j ≠ j₀ → v j = 0 := by
    intro j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).mp
      hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp h0
  rcases abs_eq (show (0 : ℤ) ≤ 1 by norm_num) |>.mp habs1 with hpos | hneg
  · refine ⟨(j₀, true), ?_⟩
    funext j
    dsimp [stepVec1]
    by_cases hj : j = j₀
    · subst hj; simp [hpos]
    · simp [hj, hother j hj]
  · refine ⟨(j₀, false), ?_⟩
    funext j
    dsimp [stepVec1]
    by_cases hj : j = j₀
    · subst hj; simp [hneg]
    · simp [hj, hother j hj]

private def walkOfSteps1 {n k : ℕ} (d : Fin n → Fin k × Bool) : Fin (n + 1) → (Fin k → ℤ) :=
  fun i j => ∑ t : Fin n, if t.val < i.val then stepVec1 (d t) j else 0

private lemma walkOfSteps1_zero {n k : ℕ} (d : Fin n → Fin k × Bool) :
    walkOfSteps1 d 0 = 0 := by
  funext j
  simp [walkOfSteps1]

private lemma walkOfSteps1_step {n k : ℕ} (d : Fin n → Fin k × Bool) (i : Fin n) :
    ∀ j : Fin k, walkOfSteps1 d i.succ j - walkOfSteps1 d i.castSucc j = stepVec1 (d i) j := by
  intro j
  simp only [walkOfSteps1, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin n,
      (if t.val < i.val + 1 then stepVec1 (d t) j else 0) -
      (if t.val < i.val then stepVec1 (d t) j else 0) =
      if t = i then stepVec1 (d t) j else 0 := by
    intro t
    by_cases hti : t = i
    · subst hti; simp
    · have hne : t.val ≠ i.val := fun h => hti (Fin.ext h)
      by_cases hlt : t.val < i.val
      · have hlt' : t.val < i.val + 1 := by omega
        simp [hlt, hlt', hti]
      · have hlt' : ¬ t.val < i.val + 1 := by omega
        simp [hlt, hlt', hti]
  simp_rw [hterm]
  simp

private lemma eq_walkOfSteps1_of_steps {n k : ℕ} (w : Fin (n + 1) → (Fin k → ℤ))
    (d : Fin n → Fin k × Bool) (h0 : w 0 = 0)
    (hstep : ∀ i : Fin n, ∀ j : Fin k, w i.succ j - w i.castSucc j = stepVec1 (d i) j) :
    w = walkOfSteps1 d := by
  funext i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    change w 0 = walkOfSteps1 d 0
    rw [h0, walkOfSteps1_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have ih' := ih (Nat.lt_trans hm' (Nat.lt_succ_self n))
    funext j
    have hs1 := hstep ⟨m, hm'⟩ j
    have hs2 := walkOfSteps1_step d ⟨m, hm'⟩ j
    have hprev : w ⟨m, Nat.lt_trans hm' (Nat.lt_succ_self n)⟩ j =
        walkOfSteps1 d ⟨m, Nat.lt_trans hm' (Nat.lt_succ_self n)⟩ j := congrFun ih' j
    change w ⟨m + 1, hm⟩ j - w ⟨m, _⟩ j = stepVec1 (d ⟨m, hm'⟩) j at hs1
    change walkOfSteps1 d ⟨m + 1, hm⟩ j - walkOfSteps1 d ⟨m, _⟩ j = stepVec1 (d ⟨m, hm'⟩) j at hs2
    linarith

private lemma saw_finite1 (n k : ℕ) :
    Set.Finite {w : Fin (n + 1) → (Fin k → ℤ) | OMA.S_erdos_528.IsSelfAvoidingWalk n k w} := by
  refine (Set.finite_range (walkOfSteps1 (n := n) (k := k))).subset ?_
  intro w hw
  rcases hw with ⟨h0, hstep, _⟩
  have hex : ∀ i : Fin n, ∃ s : Fin k × Bool,
      (fun j => w i.succ j - w i.castSucc j) = stepVec1 s :=
    fun i => exists_stepVec1_of_sum_abs_eq_one (hstep i)
  choose d hd using hex
  exact ⟨d, (eq_walkOfSteps1_of_steps w d h0 (fun i j => congrFun (hd i) j)).symm⟩

private lemma saw_pos {n k : ℕ} (hk : 1 ≤ k) :
    1 ≤ OMA.S_erdos_528.f n k := by
  let j0 : Fin k := ⟨0, by omega⟩
  let w0 : Fin (n + 1) → (Fin k → ℤ) := fun i j => if j = j0 then (i.val : ℤ) else 0
  have hw0 : OMA.S_erdos_528.IsSelfAvoidingWalk n k w0 := by
    refine ⟨?_, ?_, ?_⟩
    · funext j; simp [w0]
    · intro i
      have hterm : ∀ j : Fin k, |w0 i.succ j - w0 i.castSucc j| = if j = j0 then (1 : ℤ) else 0 := by
        intro j
        dsimp [w0]
        by_cases hj : j = j0
        · simp [hj]
        · simp [hj]
      simp [hterm]
    · intro i₁ i₂ heq
      have h0 := congrFun heq j0
      simp only [w0, if_pos rfl] at h0
      exact Fin.ext (by exact_mod_cast h0)
  have hne : {w : Fin (n + 1) → (Fin k → ℤ) | OMA.S_erdos_528.IsSelfAvoidingWalk n k w}.Nonempty :=
    ⟨w0, hw0⟩
  have hpos := (Set.ncard_pos (saw_finite1 n k)).mpr hne
  exact hpos

private lemma f_submul (k m n : ℕ) :
    OMA.S_erdos_528.f (m + n) k ≤ OMA.S_erdos_528.f m k * OMA.S_erdos_528.f n k := by
  let S (r : ℕ) : Set (Fin (r + 1) → (Fin k → ℤ)) :=
    {w | OMA.S_erdos_528.IsSelfAvoidingWalk r k w}
  let splitWalk : (Fin (m + n + 1) → (Fin k → ℤ)) →
      (Fin (m + 1) → (Fin k → ℤ)) × (Fin (n + 1) → (Fin k → ℤ)) :=
    fun w =>
      (fun i => w ⟨i.val, by omega⟩,
       fun i j => w ⟨m + i.val, by omega⟩ j - w ⟨m, by omega⟩ j)
  have hinj : Function.Injective splitWalk := by
    intro w₁ w₂ heq
    have h1 : (fun i : Fin (m + 1) => w₁ ⟨i.val, by omega⟩) =
        (fun i : Fin (m + 1) => w₂ ⟨i.val, by omega⟩) := congrArg Prod.fst heq
    have h2 : (fun (i : Fin (n + 1)) (j : Fin k) => w₁ ⟨m + i.val, by omega⟩ j - w₁ ⟨m, by omega⟩ j) =
        (fun (i : Fin (n + 1)) (j : Fin k) => w₂ ⟨m + i.val, by omega⟩ j - w₂ ⟨m, by omega⟩ j) :=
      congrArg Prod.snd heq
    have hm_eq : w₁ ⟨m, by omega⟩ = w₂ ⟨m, by omega⟩ :=
      congrFun h1 ⟨m, Nat.lt_succ_self m⟩
    funext i j
    by_cases hi : i.val ≤ m
    · have h := congrFun (congrFun h1 ⟨i.val, by omega⟩) j
      simpa using h
    · have h := congrFun (congrFun h2 ⟨i.val - m, by omega⟩) j
      have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (m + n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h
      have hmj := congrFun hm_eq j
      linarith
  have hsub : splitWalk '' S (m + n) ⊆ S m ×ˢ S n := by
    rintro _ ⟨w, ⟨h0, hstep, hwinj⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa [splitWalk] using h0
    · intro i
      dsimp [splitWalk]
      exact hstep ⟨i.val, by omega⟩
    · intro i₁ i₂ h
      have hidx := hwinj h
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · funext j; simp [splitWalk]
    · intro i
      have hsub_eq : ∀ j : Fin k,
          (w ⟨m + (i.val + 1), by omega⟩ j - w ⟨m, by omega⟩ j) -
          (w ⟨m + i.val, by omega⟩ j - w ⟨m, by omega⟩ j) =
          w ⟨m + i.val + 1, by omega⟩ j - w ⟨m + i.val, by omega⟩ j := by
        intro j; ring
      dsimp [splitWalk]
      simp_rw [hsub_eq]
      exact hstep ⟨m + i.val, by omega⟩
    · intro i₁ i₂ h
      have hEq : w ⟨m + i₁.val, by omega⟩ = w ⟨m + i₂.val, by omega⟩ := by
        funext j
        have hj := congrFun h j
        dsimp [splitWalk] at hj
        linarith
      have hidx := congrArg Fin.val (hwinj hEq)
      dsimp at hidx
      exact Fin.ext (by omega)
  have hle := Set.ncard_le_ncard hsub ((saw_finite1 m k).prod (saw_finite1 n k))
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_prod] at hle
  exact hle

private lemma fekete_subadd {a : ℕ → ℝ} (hnn : ∀ n, 0 ≤ a n)
    (hsub : ∀ m n, a (m + n) ≤ a m + a n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (nhds L) := by
  let S : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = a m / (m : ℝ)}
  have hSne : S.Nonempty := ⟨a 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact div_nonneg (hnn m) (Nat.cast_nonneg m)⟩
  refine ⟨sInf S, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨x, ⟨m, hm, rfl⟩, hxlt⟩ := Real.lt_sInf_add_pos hSne (half_pos hε)
  let M : ℝ := ∑ r ∈ Finset.range m, a r
  have hMnn : 0 ≤ M := Finset.sum_nonneg (fun r _ => hnn r)
  have hsub_mul : ∀ q : ℕ, 1 ≤ q → a (q * m) ≤ (q : ℝ) * a m := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (hsub (q * m) m).trans (add_le_add (ih (by omega)) le_rfl)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hinf_le : sInf S ≤ a n / (n : ℝ) := csInf_le hSbdd ⟨n, hn1, rfl⟩
  let q := n / m
  let r := n % m
  have hdiv_eq : q * m + r = n := by
    rw [mul_comm]; exact Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n (by omega)
  have har_le : a r ≤ M :=
    Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_range.mpr hr_lt)
  have han_le : a n ≤ (q : ℝ) * a m + M := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · have hnr : n = r := by rw [hq0, zero_mul, zero_add] at hdiv_eq; exact hdiv_eq.symm
      rw [hnr, hq0, Nat.cast_zero, zero_mul, zero_add]
      exact har_le
    · rw [← hdiv_eq]
      exact (hsub (q * m) r).trans (add_le_add (hsub_mul q (Nat.pos_of_ne_zero hq0)) har_le)
  have hqm_le : ((q : ℝ) * (m : ℝ)) ≤ (n : ℝ) := by
    have : q * m ≤ n := Nat.div_mul_le_self n m
    exact_mod_cast this
  have hq_div : (q : ℝ) * a m / (n : ℝ) ≤ a m / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [div_le_div_iff₀ hn_pos hm_pos]
    have h := mul_le_mul_of_nonneg_right hqm_le (hnn m)
    linarith
  have hM_div : M / (n : ℝ) < ε / 2 := by
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((le_max_left N 1).trans hn)
    have hlt : 2 * M / ε < (n : ℝ) := lt_of_lt_of_le hN hN_le
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hupper : a n / (n : ℝ) < sInf S + ε := by
    have h1 : a n / (n : ℝ) ≤ ((q : ℝ) * a m + M) / (n : ℝ) :=
      div_le_div_of_nonneg_right han_le hn_pos.le
    rw [add_div] at h1
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hinf_le)]
  linarith

theorem OMA.solution : OMA.R_erdos_528_R1.H1 := by
  intro k hk
  let a : ℕ → ℝ := fun n => Real.log (OMA.S_erdos_528.f n k : ℝ)
  have hf_pos : ∀ n, (0 : ℝ) < (OMA.S_erdos_528.f n k : ℝ) :=
    fun n => by exact_mod_cast (show 0 < OMA.S_erdos_528.f n k by have := saw_pos (n := n) hk; omega)
  have hnn : ∀ n, 0 ≤ a n := fun n =>
    Real.log_nonneg (by exact_mod_cast saw_pos (n := n) hk)
  have hsub : ∀ m n, a (m + n) ≤ a m + a n := by
    intro m n
    dsimp [a]
    rw [← Real.log_mul (hf_pos m).ne' (hf_pos n).ne']
    apply Real.log_le_log (hf_pos (m + n))
    exact_mod_cast f_submul k m n
  obtain ⟨L, hL⟩ := fekete_subadd hnn hsub
  refine ⟨Real.exp L, ?_⟩
  have hexp : Tendsto (fun n : ℕ => Real.exp (a n / (n : ℝ))) atTop (nhds (Real.exp L)) :=
    (Real.continuous_exp.tendsto L).comp hL
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp [a]
  rw [Real.rpow_def_of_pos (hf_pos n)]
  congr 1
  ring

end
