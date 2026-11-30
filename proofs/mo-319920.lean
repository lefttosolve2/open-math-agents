import OMAStatements.S_mo_319920

open Set Filter OMA.S_mo_319920

private theorem locallyEventuallyEqual {T : Type*} [MetricSpace T] (f : T → ℕ → ℝ)
    (hf : @Continuous T (ℕ → ℝ) inferInstance boxTopology f) (x : T) :
    ∃ ε > 0, ∃ N : ℕ, ∀ y ∈ Metric.ball x ε, ∀ i ≥ N, f y i = f x i := by
  classical
  letI : TopologicalSpace (ℕ → ℝ) := boxTopology
  by_contra! h
  choose point hpoint index hindex hdiff using h
  let j : ℕ → ℕ := Nat.rec (index 1 (by norm_num) 0)
    (fun n k => index (1 / ((n : ℝ) + 2)) (by positivity) (k + 1))
  let y : ℕ → T := Nat.rec (point 1 (by norm_num) 0)
    (fun n _ => point (1 / ((n : ℝ) + 2)) (by positivity) (j n + 1))
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => by
    change j n < index (1 / ((n : ℝ) + 2)) (by positivity) (j n + 1)
    exact
    Nat.lt_of_succ_le (hindex (1 / ((n : ℝ) + 2)) (by positivity) (j n + 1))
  have hne (n : ℕ) : f (y n) (j n) ≠ f x (j n) := by
    cases n with
    | zero => exact hdiff 1 (by norm_num) 0
    | succ n => exact hdiff (1 / ((n : ℝ) + 2)) (by positivity) (j n + 1)
  have hy (n : ℕ) : dist (y n) x < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => simpa [y] using hpoint 1 (by norm_num) 0
    | succ n => simpa [y, Nat.cast_succ, ← add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, add_assoc] using hpoint (1 / ((n : ℝ) + 2)) (by positivity) (j n + 1)
  let V : ℕ → Set ℝ := fun i => @dite (Set ℝ) (i ∈ range j) (Classical.propDecidable _)
    (fun h => {f (y (Classical.choose h)) i}ᶜ) (fun _ => univ)
  have hV (i : ℕ) : IsOpen (V i) := by
    dsimp [V]
    split <;> simp [isClosed_singleton.isOpen_compl]
  have hbox : @IsOpen (ℕ → ℝ) boxTopology (univ.pi V) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, hV, rfl⟩
  have hx : f x ∈ univ.pi V := by
    intro i hi
    dsimp [V]
    split
    · rename_i hi
      have he : j (Classical.choose hi) = i := Classical.choose_spec hi
      exact fun hmem => hne (Classical.choose hi) (by simpa [he] using (mem_singleton_iff.mp hmem).symm)
    · exact mem_univ _
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hbox.preimage hf) x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 / ((n : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hn'' := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hmem := hsub (Metric.mem_ball.mpr ((hy n).trans hn')) (j n) (mem_univ _)
  have hr : j n ∈ range j := ⟨n, rfl⟩
  have hchoose : Classical.choose hr = n := hj.injective (Classical.choose_spec hr)
  simpa [V, dif_pos hr, hchoose] using hmem

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  letI : TopologicalSpace (ℕ → ℝ) := boxTopology
  intro h
  letI : PathConnectedSpace (ℕ → ℝ) := h
  let a : ℕ → ℝ := fun _ => 0
  let b : ℕ → ℝ := fun _ => 1
  let p : Path a b := PathConnectedSpace.somePath a b
  let S : Set unitInterval := {t | ∃ N : ℕ, ∀ i ≥ N, p t i = 0}
  have hlocal (x : unitInterval) : ∃ ε > 0, ∀ y ∈ Metric.ball x ε, (y ∈ S ↔ x ∈ S) := by
    obtain ⟨ε, hε, N, hN⟩ := locallyEventuallyEqual p p.continuous x
    refine ⟨ε, hε, fun y hy => ?_⟩
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨max M N, fun i hi => ?_⟩
      rw [← hN y hy i ((le_max_right _ _).trans hi)]
      exact hM i ((le_max_left _ _).trans hi)
    · rintro ⟨M, hM⟩
      refine ⟨max M N, fun i hi => ?_⟩
      rw [hN y hy i ((le_max_right _ _).trans hi)]
      exact hM i ((le_max_left _ _).trans hi)
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      refine Metric.isOpen_iff.mpr fun x hx => ?_
      obtain ⟨ε, hε, hε'⟩ := hlocal x
      exact ⟨ε, hε, fun y hy hy' => hx ((hε' y hy).mp hy')⟩
    · refine Metric.isOpen_iff.mpr fun x hx => ?_
      obtain ⟨ε, hε, hε'⟩ := hlocal x
      exact ⟨ε, hε, fun y hy => (hε' y hy).mpr hx⟩
  have hzero : (0 : unitInterval) ∈ S := ⟨0, fun i _ => by simp [p, a]⟩
  have hone : (1 : unitInterval) ∈ S := by rw [hc.eq_univ ⟨0, hzero⟩]; trivial
  obtain ⟨N, hN⟩ := hone
  have := hN N le_rfl
  simpa [p, b] using this
