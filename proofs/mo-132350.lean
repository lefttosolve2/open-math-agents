import OMAStatements.S_mo_132350

-- Problem: Rectangology and squareology
-- Upstream: formal-conjectures statements/mo-132350.lean:0 (declaration OMA.S_mo_132350.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_132350

theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  refine ⟨?_, ?_⟩
  · intro n a s hs hdisj
    classical
    let f : Fin n → Bool × Bool :=
      fun i => (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))
    have hcoord : ∀ (ax ar xi ri xj rj : ℝ),
        ar ≤ ri → ar ≤ rj →
        |ax - xi| < ar + ri → |ax - xj| < ar + rj →
        (decide (ax ≤ xi) = decide (ax ≤ xj)) →
        |xi - xj| < ri + rj := by
      intro ax ar xi ri xj rj hri hrj hi hj hdec
      rw [abs_lt] at hi hj ⊢
      by_cases hxi : ax ≤ xi
      · have hxj : ax ≤ xj :=
          of_decide_eq_true (hdec.symm.trans (decide_eq_true hxi))
        constructor <;> linarith
      · have hxj : ¬ (ax ≤ xj) :=
          of_decide_eq_false (hdec.symm.trans (decide_eq_false hxi))
        have hxi' : xi < ax := lt_of_not_ge hxi
        have hxj' : xj < ax := lt_of_not_ge hxj
        constructor <;> linarith
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hx : decide (a.x ≤ (s i).x) = decide (a.x ≤ (s j).x) := congrArg Prod.fst hij
      have hy : decide (a.y ≤ (s i).y) = decide (a.y ≤ (s j).y) := congrArg Prod.snd hij
      have hhit : hit (s i) (s j) :=
        ⟨hcoord a.x a.r (s i).x (s i).r (s j).x (s j).r (hs i).1 (hs j).1 (hs i).2.1 (hs j).2.1 hx,
         hcoord a.y a.r (s i).y (s i).r (s j).y (s j).r (hs i).1 (hs j).1 (hs i).2.2 (hs j).2.2 hy⟩
      exact hdisj i j hne hhit
    have hcard := Fintype.card_le_of_injective f hinj
    simpa using hcard
  · intro hbound
    let a : Sq := ⟨0, 0, 1, zero_lt_one⟩
    let s : Fin 5 → Sq := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨2, 0, 1, zero_lt_one⟩
      | ⟨1, _⟩ => ⟨-2, 0, 1, zero_lt_one⟩
      | ⟨2, _⟩ => ⟨0, 2, 1, zero_lt_one⟩
      | ⟨3, _⟩ => ⟨0, -2, 1, zero_lt_one⟩
      | ⟨4, _⟩ => ⟨2, 2, 1, zero_lt_one⟩
    have hs : ∀ i : Fin 5, a.r ≤ (s i).r ∧ touch a (s i) := by
      intro i
      fin_cases i <;> simp [a, s, touch] <;> norm_num
    have hdisj : ∀ i j : Fin 5, i ≠ j → ¬ hit (s i) (s j) := by
      intro i j hne
      fin_cases i <;> fin_cases j <;> simp_all [s, hit] <;> norm_num
    have hle := hbound 5 a s hs hdisj
    omega
