import OMAStatements.S_mo_365160
import Mathlib

open Filter Topology OMA.S_mo_365160

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365160.main) := by
  rintro ⟨C, hC, hS⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => Real.exp x - 1 := ⟨_, rfl⟩
  have Gdef : ∀ x, G x = Real.exp x - 1 := fun x => by rw [hG]
  have low : ∀ r : ℕ, 1 + (r:ℝ)/2 ≤ G^[r] 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Gdef]
      have h0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
      have h1 : 1 ≤ G^[r] 1 := by linarith
      have h2 := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans h1)
      push_cast
      nlinarith [mul_le_mul h1 h1 zero_le_one (zero_le_one.trans h1)]
  have pos : ∀ r : ℕ, (0:ℝ) ≤ G^[r] 1 := fun r => by
    linarith [low r, (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have up : ∀ r : ℕ, G^[r] 1 + 1 ≤ G^[r] 2 := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      simp only [Function.iterate_succ_apply', Gdef]
      have h1 := Real.exp_le_exp.2 ih
      rw [Real.exp_add] at h1
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (G^[r] 1)).le
      have h3 := Real.one_le_exp (pos r)
      linarith
  have Fpos : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → 0 ≤ F^[n] a ∧ F^[n] a ≤ F^[n] b := by
    intro n
    induction n with
    | zero => exact fun a b ha hab => ⟨ha, hab⟩
    | succ n ih =>
      intro a b ha hab
      exact ih (F a) (F b) (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by linarith))
  have Fle : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → F^[n] x ≤ x := by
    intro n
    induction n with
    | zero => exact fun x _ => le_rfl
    | succ n ih =>
      intro x hx
      have h1 : 0 ≤ F x := Real.log_nonneg (by linarith)
      have h2 : F x ≤ x :=
        (Real.log_le_sub_one_of_pos (by linarith : 0 < x + 1)).trans (by linarith)
      exact (ih _ h1).trans h2
  have inv : ∀ (n r : ℕ) (x : ℝ), n ≤ r → F^[n] (G^[r] x) = G^[r-n] x := by
    intro n r x h
    have hl : Function.LeftInverse F G := fun y => by simp [F, Gdef]
    have e : G^[r] x = G^[n] (G^[r-n] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h]
    rw [e]
    exact hl.iterate n _
  have mono : Monotone fun k : ℕ => G^[k] 2 := by
    refine monotone_nat_of_le_succ fun k => ?_
    simp only [Function.iterate_succ_apply', Gdef]
    linarith [Real.add_one_le_exp (G^[k] 2)]
  have bd : ∀ r : ℕ, G^[r] 1 ≤ ((|⌈G^[r] 1⌉| : ℤ) : ℝ) ∧
      ((|⌈G^[r] 1⌉| : ℤ) : ℝ) ≤ G^[r] 2 := by
    intro r
    rw [abs_of_nonneg (Int.ceil_nonneg (pos r))]
    exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans (up r)⟩
  have up2 : ∀ n m t : ℕ, G^[m] 2 < F^[n] ((|⌈G^[t] 1⌉| : ℤ) : ℝ) → m + n ≤ t := by
    intro n m t hlt
    have ha : (0:ℝ) ≤ ((|⌈G^[t] 1⌉| : ℤ) : ℝ) := by positivity
    have hb := (bd t).2
    generalize ((|⌈G^[t] 1⌉| : ℤ) : ℝ) = a at hlt ha hb
    have h2 : (2:ℝ) ≤ G^[m] 2 := mono (Nat.zero_le m)
    have hnt : n ≤ t := by
      by_contra hc
      have e : F^[n] a = F^[n - t] (F^[t] a) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ n)]
      have h4 := (Fpos t a _ ha hb).2
      rw [inv t t 2 le_rfl, Nat.sub_self] at h4
      have h5 := Fle (n - t) _ (Fpos t a _ ha hb).1
      have h6 : F^[t] a ≤ 2 := h4
      linarith
    have h7 := (Fpos n a _ ha hb).2
    rw [inv n t 2 hnt] at h7
    have h8 : m < t - n := mono.reflect_lt (hlt.trans_le h7)
    omega
  have key : ∀ r : ℕ → ℕ, (fun j => ⌈G^[r j] 1⌉) ∈ SS ↔
      ∀ m : ℕ, ∃ K, ∀ k ≥ K, ∃ j ≥ k, j + m ≤ r j + k := by
    intro r
    have sh : ∀ (k n : ℕ) (s : ℕ → ℤ), shift^[k] s n = s (n + k) := by
      intro k
      induction k with
      | zero => exact fun _ _ => rfl
      | succ k ih => exact fun n s => ih n (shift s)
    simp only [SS, Set.mem_setOf_eq, EReal.tendsto_nhds_top_iff_real, eventually_atTop]
    constructor
    · intro h m
      obtain ⟨K, hK⟩ := h (G^[m] 2)
      refine ⟨K, fun k hk => ?_⟩
      have h1 := hK k hk
      unfold tStar at h1
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 h1
      rw [EReal.coe_lt_coe_iff, sh] at hn
      have := up2 n m (r (n+k)) hn
      exact ⟨n+k, by omega, by omega⟩
    · intro h x
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * x)
      obtain ⟨K, hK⟩ := h m
      refine ⟨K, fun k hk => ?_⟩
      obtain ⟨j, hj, hjm⟩ := hK k hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
      unfold tStar
      refine lt_iSup_iff.2 ⟨n, ?_⟩
      rw [EReal.coe_lt_coe_iff, sh]
      have h2 := (Fpos n _ _ (pos (r (n+k))) (bd (r (n+k))).1).2
      rw [inv n _ _ (by omega)] at h2
      have h3 : (m:ℝ) ≤ ((r (n+k) - n : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      linarith [low (r (n+k) - n)]
  have T : ∀ r : ℕ → ℕ, (∀ m : ℕ, ∃ K, ∀ k ≥ K, ∃ j ≥ k, j + m ≤ r j + k) ↔
      ∀ n, ∃ m, (fun j => ⌈G^[r j] 1⌉) ∈ C n m := by
    intro r
    rw [← key r, hS]
    simp only [Set.mem_iInter, Set.mem_iUnion]
  have step : ∀ (n : ℕ) (a : ℕ × (ℕ → ℕ)), ∃ b : ℕ × (ℕ → ℕ), a.1 < b.1 ∧
      (∀ j ≥ b.1, b.2 j + b.1 ≤ j) ∧ ∀ y : ℕ → ℕ, (∀ j < b.1, y j = b.2 j) →
      (∀ j ≥ b.1, y j + b.1 ≤ j) → (∀ j < a.1, y j = a.2 j) ∧ (∀ j ≥ a.1, y j + a.1 ≤ j) ∧
      ∃ m, (fun j => ⌈G^[y j] 1⌉) ∈ C n m := by
    rintro n ⟨h, p⟩
    dsimp only
    obtain ⟨φ, hφ⟩ : ∃ φ : (ℕ → ℕ) → ℕ → ℕ,
        φ = fun z j => if j < h then p j else min (z j) (j - h) := ⟨_, rfl⟩
    have cont : ∀ j, Continuous fun z => φ z j := fun j => by
      rw [hφ]
      exact (continuous_of_discreteTopology
        (f := fun a : ℕ => if j < h then p j else min a (j - h))).comp (continuous_apply j)
    have mem : ∀ z, (∀ j < h, φ z j = p j) ∧ (∀ j ≥ h, φ z j + h ≤ j) := by
      intro z
      refine ⟨fun j hj => by simp only [hφ, if_pos hj], fun j hj => ?_⟩
      simp only [hφ, if_neg (not_lt.2 hj)]
      omega
    obtain ⟨S, hS1⟩ : ∃ S : ℕ ⊕ ℕ → Set (ℕ → ℕ), S = Sum.elim
        (fun m => {z | (fun j => ⌈G^[φ z j] 1⌉) ∈ C n m})
        (fun i => {z | ∀ j ≥ i, φ z j + h ≠ j}) := ⟨_, rfl⟩
    have cl : ∀ i, IsClosed (S i) := by
      rintro (m | i) <;> rw [hS1]
      · exact (hC n m).preimage (continuous_pi fun j =>
          (continuous_of_discreteTopology (f := fun a : ℕ => ⌈G^[a] 1⌉)).comp (cont j))
      · simp only [Sum.elim_inr, Set.setOf_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          (isClosed_discrete {a : ℕ | a + h ≠ j}).preimage (cont j)
    have cov : (⋃ i, S i) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ?_
      by_cases hz : ∀ i, ∃ j ≥ i, φ z j + h = j
      · have hT : ∀ m : ℕ, ∃ K, ∀ k ≥ K, ∃ j ≥ k, j + m ≤ φ z j + k := by
          intro m
          refine ⟨h + m, fun k hk => ?_⟩
          obtain ⟨j, hj, e⟩ := hz k
          exact ⟨j, hj, by omega⟩
        obtain ⟨m, hm⟩ := (T (φ z)).1 hT n
        exact ⟨Sum.inl m, by rw [hS1]; exact hm⟩
      · push_neg at hz
        obtain ⟨i, hi⟩ := hz
        exact ⟨Sum.inr i, by rw [hS1]; exact hi⟩
    obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed cl cov
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 isOpen_interior x hx
    have near : ∀ z : ℕ → ℕ, (∀ j ≤ I.sup id, z j = x j) → z ∈ S i := by
      intro z hz
      have : z ∈ (I : Set ℕ).pi u := fun a ha => by
        rw [hz a (Finset.le_sup (f := id) ha)]
        exact (hu a ha).2
      exact interior_subset (hsub this)
    rcases i with m | i
    · refine ⟨(h + I.sup id + 1, fun j => if j < h + I.sup id + 1 then φ x j else 0),
        by show h < h + I.sup id + 1; omega, fun j hj => ?_, fun y hy hy' => ?_⟩
      · dsimp only at hj ⊢
        simp only [if_neg (not_lt.2 hj)]
        omega
      · dsimp only at hy hy'
        have hy1 : ∀ j < h + I.sup id + 1, y j = φ x j := fun j hj => (hy j hj).trans (if_pos hj)
        have hP : (∀ j < h, y j = p j) ∧ (∀ j ≥ h, y j + h ≤ j) := by
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · rw [hy1 j (by omega)]
            exact (mem x).1 j hj
          · by_cases hj' : j < h + I.sup id + 1
            · rw [hy1 j hj']
              exact (mem x).2 j hj
            · have := hy' j (by omega)
              omega
        have hz : φ (fun j => if j ≤ I.sup id then x j else y j) = y := by
          funext j
          by_cases hj : j ≤ I.sup id
          · rw [hy1 j (by omega)]
            simp only [hφ, if_pos hj]
          · simp only [hφ, if_neg hj]
            split_ifs with h1
            · exact (hP.1 j h1).symm
            · have := hP.2 j (by omega)
              omega
        have := near (fun j => if j ≤ I.sup id then x j else y j) (fun j hj => if_pos hj)
        rw [hS1] at this
        change (fun j => ⌈G^[φ (fun j => if j ≤ I.sup id then x j else y j) j] 1⌉) ∈ C n m at this
        rw [hz] at this
        exact ⟨hP.1, hP.2, m, this⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, j = i + h + I.sup id + 1 := ⟨_, rfl⟩
      have := near (Function.update x j (j - h))
        (fun a ha => Function.update_of_ne (by omega) _ _)
      rw [hS1] at this
      change ∀ k ≥ i, φ (Function.update x j (j - h)) k + h ≠ k at this
      apply this j (by omega)
      simp only [hφ, Function.update_self, if_neg (show ¬ j < h by omega)]
      omega
  choose nx h1 h2 h3 using step
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℕ → ℕ × (ℕ → ℕ), q 0 = (0, fun _ => 0) ∧
      ∀ n, q (n+1) = nx n (q n) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ × (ℕ → ℕ)) (0, fun _ => 0) nx n, rfl, fun _ => rfl⟩
  have invq : ∀ n, ∀ j ≥ (q n).1, (q n).2 j + (q n).1 ≤ j := by
    rintro (_ | n) j hj
    · simp [hq0]
    · rw [hq] at hj ⊢
      exact h2 _ _ j hj
  have big : ∀ n, n ≤ (q n).1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hq]
      exact Nat.succ_le_of_lt (ih.trans_lt (h1 _ _))
  have nest : ∀ (y : ℕ → ℕ) n m, n ≤ m →
      (∀ j < (q m).1, y j = (q m).2 j) ∧ (∀ j ≥ (q m).1, y j + (q m).1 ≤ j) →
      (∀ j < (q n).1, y j = (q n).2 j) ∧ (∀ j ≥ (q n).1, y j + (q n).1 ≤ j) := by
    intro y n m hnm
    induction hnm with
    | refl => exact id
    | step _ ih =>
      intro hy
      rw [hq] at hy
      have := h3 _ _ y hy.1 hy.2
      exact ih ⟨this.1, this.2.1⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ j, r j = (q (j+1)).2 j := ⟨_, fun _ => rfl⟩
  have hall : ∀ n, (∀ j < (q n).1, r j = (q n).2 j) ∧ (∀ j ≥ (q n).1, r j + (q n).1 ≤ j) := by
    intro n
    have e : ∀ j, (q (max n (j+1))).2 j = r j := fun j => by
      rw [hr]
      exact (nest (q (max n (j+1))).2 (j+1) _ (le_max_right _ _)
        ⟨fun _ _ => rfl, invq _⟩).1 j (big (j+1))
    have hn := fun j => nest (q (max n (j+1))).2 n _ (le_max_left _ _) ⟨fun _ _ => rfl, invq _⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← e j]
      exact (hn j).1 j hj
    · rw [← e j]
      exact (hn j).2 j hj
  have hrT : ∀ m : ℕ, ∃ K, ∀ k ≥ K, ∃ j ≥ k, j + m ≤ r j + k := by
    refine (T r).2 fun n => ?_
    have := h3 n (q n) r
    rw [← hq] at this
    exact (this (hall (n+1)).1 (hall (n+1)).2).2.2
  obtain ⟨K, hK⟩ := hrT 1
  obtain ⟨j, hj, hle⟩ := hK _ (big K)
  have := (hall K).2 j hj
  omega
