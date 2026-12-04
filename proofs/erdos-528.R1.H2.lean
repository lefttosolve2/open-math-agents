import OMAReductions.R_erdos_528_R1

section
open Classical

private def stepVec {k : ℕ} (s : Fin k × Bool) : Fin k → ℤ :=
  fun j => if j = s.1 then (if s.2 then 1 else -1) else 0

private lemma stepVec_inj {k : ℕ} : Function.Injective (stepVec (k := k)) := by
  intro s₁ s₂ h
  have h1 := congrFun h s₁.1
  dsimp [stepVec] at h1
  rw [if_pos rfl] at h1
  by_cases hj : s₁.1 = s₂.1
  · rw [if_pos hj] at h1
    cases hb1 : s₁.2 <;> cases hb2 : s₂.2 <;> simp [hb1, hb2] at h1
    · exact Prod.ext hj (hb1.trans hb2.symm)
    · exact Prod.ext hj (hb1.trans hb2.symm)
  · rw [if_neg hj] at h1
    cases hb1 : s₁.2 <;> simp [hb1] at h1

private lemma sum_abs_stepVec {k : ℕ} (s : Fin k × Bool) :
    ∑ j : Fin k, |stepVec s j| = 1 := by
  have h : ∀ j : Fin k, |stepVec s j| = if j = s.1 then (1 : ℤ) else 0 := by
    intro j
    dsimp [stepVec]
    split_ifs <;> simp
  simp [h]

private lemma exists_stepVec_of_sum_abs_eq_one {k : ℕ} {v : Fin k → ℤ}
    (hv : ∑ j : Fin k, |v j| = 1) : ∃ s : Fin k × Bool, v = stepVec s := by
  have hex : ∃ j₀ : Fin k, |v j₀| ≠ 0 := by
    by_contra hall
    push Not at hall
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
    dsimp [stepVec]
    by_cases hj : j = j₀
    · subst hj; simp [hpos]
    · simp [hj, hother j hj]
  · refine ⟨(j₀, false), ?_⟩
    funext j
    dsimp [stepVec]
    by_cases hj : j = j₀
    · subst hj; simp [hneg]
    · simp [hj, hother j hj]

private def walkOfSteps {n k : ℕ} (d : Fin n → Fin k × Bool) : Fin (n + 1) → (Fin k → ℤ) :=
  fun i j => ∑ t : Fin n, if t.val < i.val then stepVec (d t) j else 0

private lemma walkOfSteps_zero {n k : ℕ} (d : Fin n → Fin k × Bool) :
    walkOfSteps d 0 = 0 := by
  funext j
  simp [walkOfSteps]

private lemma walkOfSteps_step {n k : ℕ} (d : Fin n → Fin k × Bool) (i : Fin n) :
    ∀ j : Fin k, walkOfSteps d i.succ j - walkOfSteps d i.castSucc j = stepVec (d i) j := by
  intro j
  simp only [walkOfSteps, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin n,
      (if t.val < i.val + 1 then stepVec (d t) j else 0) -
      (if t.val < i.val then stepVec (d t) j else 0) =
      if t = i then stepVec (d t) j else 0 := by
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

private lemma walkOfSteps_inj {n k : ℕ} : Function.Injective (walkOfSteps (n := n) (k := k)) := by
  intro d₁ d₂ h
  funext i
  apply stepVec_inj
  funext j
  rw [← walkOfSteps_step d₁ i j, ← walkOfSteps_step d₂ i j, h]

private lemma eq_walkOfSteps_of_steps {n k : ℕ} (w : Fin (n + 1) → (Fin k → ℤ))
    (d : Fin n → Fin k × Bool) (h0 : w 0 = 0)
    (hstep : ∀ i : Fin n, ∀ j : Fin k, w i.succ j - w i.castSucc j = stepVec (d i) j) :
    w = walkOfSteps d := by
  funext i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    change w 0 = walkOfSteps d 0
    rw [h0, walkOfSteps_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have ih' := ih (Nat.lt_trans hm' (Nat.lt_succ_self n))
    funext j
    have hs1 := hstep ⟨m, hm'⟩ j
    have hs2 := walkOfSteps_step d ⟨m, hm'⟩ j
    have hprev : w ⟨m, Nat.lt_trans hm' (Nat.lt_succ_self n)⟩ j =
        walkOfSteps d ⟨m, Nat.lt_trans hm' (Nat.lt_succ_self n)⟩ j := congrFun ih' j
    change w ⟨m + 1, hm⟩ j - w ⟨m, _⟩ j = stepVec (d ⟨m, hm'⟩) j at hs1
    change walkOfSteps d ⟨m + 1, hm⟩ j - walkOfSteps d ⟨m, _⟩ j = stepVec (d ⟨m, hm'⟩) j at hs2
    linarith

private lemma saw_finite (n k : ℕ) :
    Set.Finite {w : Fin (n + 1) → (Fin k → ℤ) | OMA.S_erdos_528.IsSelfAvoidingWalk n k w} := by
  refine (Set.finite_range (walkOfSteps (n := n) (k := k))).subset ?_
  intro w hw
  rcases hw with ⟨h0, hstep, _⟩
  have hex : ∀ i : Fin n, ∃ s : Fin k × Bool,
      (fun j => w i.succ j - w i.castSucc j) = stepVec s :=
    fun i => exists_stepVec_of_sum_abs_eq_one (hstep i)
  choose d hd using hex
  exact ⟨d, (eq_walkOfSteps_of_steps w d h0 (fun i j => congrFun (hd i) j)).symm⟩

private lemma lower_bound_nat (k n : ℕ) :
    k ^ n ≤ OMA.S_erdos_528.f n k := by
  let g : (Fin n → Fin k) → (Fin (n + 1) → (Fin k → ℤ)) :=
    fun u => walkOfSteps (fun t => (u t, true))
  have hginj : Function.Injective g := by
    intro u₁ u₂ h
    have hd := walkOfSteps_inj h
    funext t
    exact congrArg Prod.fst (congrFun hd t)
  have hmem : ∀ u : Fin n → Fin k,
      g u ∈ {w : Fin (n + 1) → (Fin k → ℤ) | OMA.S_erdos_528.IsSelfAvoidingWalk n k w} := by
    intro u
    refine ⟨walkOfSteps_zero _, ?_, ?_⟩
    · intro i
      have h1 : ∀ j, g u i.succ j - g u i.castSucc j = stepVec (u i, true) j :=
        walkOfSteps_step (fun t => (u t, true)) i
      simp_rw [h1]
      exact sum_abs_stepVec (u i, true)
    · intro i₁ i₂ heq
      have hsum : ∀ i : Fin (n + 1), ∑ j : Fin k, g u i j = (i.val : ℤ) := by
        intro i
        dsimp [g, walkOfSteps]
        rw [Finset.sum_comm]
        have hinner : ∀ t : Fin n,
            (∑ j : Fin k, if t.val < i.val then stepVec (u t, true) j else 0) =
            if t.val < i.val then (1 : ℤ) else 0 := by
          intro t
          by_cases hlt : t.val < i.val
          · simp [hlt, stepVec]
          · simp [hlt]
        simp_rw [hinner]
        have hcnt : (Finset.univ.filter (fun t : Fin n => t.val < i.val)).card = i.val := by
          have hbij : Finset.univ.filter (fun t : Fin n => t.val < i.val) =
              (Finset.range i.val).attach.image
                (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hlt; exact ⟨t.val, hlt, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        rw [Finset.sum_boole, hcnt]
      have hval : (i₁.val : ℤ) = (i₂.val : ℤ) := by
        rw [← hsum i₁, ← hsum i₂, heq]
      exact Fin.ext (by exact_mod_cast hval)
  have hsub : Set.range g ⊆ {w | OMA.S_erdos_528.IsSelfAvoidingWalk n k w} := by
    rintro _ ⟨u, rfl⟩
    exact hmem u
  have hcard := Set.ncard_le_ncard hsub (saw_finite n k)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

private def nonBacktracking (n k : ℕ) : Finset (Fin (n + 1) → Fin k × Bool) :=
  Finset.univ.filter (fun d => ∀ t : Fin n, d t.succ ≠ ((d t.castSucc).1, !(d t.castSucc).2))

private lemma card_nonBacktracking (n k : ℕ) :
    (nonBacktracking n k).card = 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero =>
    have huniv : nonBacktracking 0 k = Finset.univ := by
      ext d
      simp [nonBacktracking]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  | succ n ih =>
    let splitFn : (Fin (n + 2) → Fin k × Bool) →
        (Fin (n + 1) → Fin k × Bool) × (Fin k × Bool) :=
      fun d => (Fin.init d, d (Fin.last (n + 1)))
    have hsplit_inj : Function.Injective splitFn := by
      intro d₁ d₂ h
      have h1 : Fin.init d₁ = Fin.init d₂ := congrArg Prod.fst h
      have h2 : d₁ (Fin.last (n + 1)) = d₂ (Fin.last (n + 1)) := congrArg Prod.snd h
      funext i
      refine Fin.lastCases h2 (fun j => congrFun h1 j) i
    let tgt : Finset ((Fin (n + 1) → Fin k × Bool) × (Fin k × Bool)) :=
      (nonBacktracking n k).biUnion (fun d =>
        (Finset.univ.erase ((d (Fin.last n)).1, !(d (Fin.last n)).2)).image (fun s => (d, s)))
    have himg : (nonBacktracking (n + 1) k).image splitFn = tgt := by
      ext ⟨d₀, s⟩
      simp only [Finset.mem_image, nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and,
        tgt, Finset.mem_biUnion, Finset.mem_erase, Prod.mk.injEq, splitFn]
      constructor
      · rintro ⟨d, hd, rfl, rfl⟩
        refine ⟨Fin.init d, fun t => ?_, d (Fin.last (n + 1)), ?_, rfl, rfl⟩
        · have ht := hd t.castSucc
          simpa [Fin.init, Fin.castSucc_lt_last] using ht
        · have ht := hd (Fin.last n)
          simpa [Fin.init] using ht
      · rintro ⟨d₁, hd₁, s₁, hs₁, rfl, rfl⟩
        refine ⟨Fin.snoc d₁ s₁, ?_, ?_, ?_⟩
        · intro t
          refine Fin.lastCases ?_ ?_ t
          · simpa [Fin.snoc_last, Fin.snoc_castSucc] using hs₁
          · intro j
            have hj := hd₁ j
            rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hj
        · simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
    have hcard_eq : (nonBacktracking (n + 1) k).card = tgt.card := by
      rw [← himg, Finset.card_image_of_injective _ hsplit_inj]
    have hdisj : Set.PairwiseDisjoint (↑(nonBacktracking n k) : Set (Fin (n + 1) → Fin k × Bool))
        (fun d => (Finset.univ.erase ((d (Fin.last n)).1, !(d (Fin.last n)).2)).image
          (fun s => (d, s))) := by
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨s2, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
    rw [hcard_eq, Finset.card_biUnion hdisj]
    have hfiber : ∀ d ∈ nonBacktracking n k,
        ((Finset.univ.erase ((d (Fin.last n)).1, !(d (Fin.last n)).2)).image
          (fun s => (d, s))).card = 2 * k - 1 := by
      intro d _
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring_nf
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih, pow_succ]
    ring

private lemma upper_bound_nat (k n : ℕ) :
    OMA.S_erdos_528.f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  have hsub : {w : Fin (n + 2) → (Fin k → ℤ) | OMA.S_erdos_528.IsSelfAvoidingWalk (n + 1) k w} ⊆
      walkOfSteps '' (nonBacktracking n k : Set (Fin (n + 1) → Fin k × Bool)) := by
    intro w hw
    rcases hw with ⟨h0, hstep, hinj⟩
    have hex : ∀ i : Fin (n + 1), ∃ s : Fin k × Bool,
        (fun j => w i.succ j - w i.castSucc j) = stepVec s :=
      fun i => exists_stepVec_of_sum_abs_eq_one (hstep i)
    choose d hd using hex
    have hw_eq : w = walkOfSteps d :=
      eq_walkOfSteps_of_steps w d h0 (fun i j => congrFun (hd i) j)
    refine ⟨d, ?_, hw_eq.symm⟩
    simp only [Finset.mem_coe, nonBacktracking, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t hback
    have h2 : w t.succ.succ = w t.castSucc.castSucc := by
      funext j
      have ha := congrFun (hd t.succ) j
      have hb := congrFun (hd t.castSucc) j
      have hc : stepVec (d t.succ) j + stepVec (d t.castSucc) j = 0 := by
        rw [hback]
        dsimp [stepVec]
        cases hb2 : (d t.castSucc).2 <;> simp [hb2] <;> split_ifs <;> ring
      have hmid : (t.castSucc.succ : Fin (n + 2)) = t.succ.castSucc := by
        ext; simp
      rw [hmid] at hb
      linarith
    have hidx := hinj h2
    have hval := congrArg Fin.val hidx
    simp at hval
    omega
  have hfin : (walkOfSteps '' (nonBacktracking n k : Set (Fin (n + 1) → Fin k × Bool))).Finite :=
    (Finset.finite_toSet _).image _
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ walkOfSteps_inj, Set.ncard_coe_finset,
    card_nonBacktracking] at hle
  exact hle

theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  constructor
  · exact_mod_cast lower_bound_nat k n
  · have hnat : OMA.S_erdos_528.f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := upper_bound_nat k n
    have hcast : (OMA.S_erdos_528.f (n + 1) k : ℝ) ≤ ((2 * k * (2 * k - 1) ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h1 : 1 ≤ 2 * k := by omega
    push_cast [Nat.cast_sub h1] at hcast
    exact hcast

end
