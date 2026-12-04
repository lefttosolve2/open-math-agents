import OMAStatements.S_mo_199123

namespace OMA.X_mo_199123

open Finset Filter Asymptotics OMA.S_mo_199123

private noncomputable def avoid {α : Type*} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact U.powerset.filter (fun I => ∀ P ∈ F, ¬P ⊆ I)

private theorem mem_avoid {α : Type*} [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} {I : Finset α} :
    I ∈ avoid U F ↔ I ⊆ U ∧ ∀ P ∈ F, ¬P ⊆ I := by
  classical
  simp only [avoid, mem_filter, mem_powerset]

private theorem count_avoid {α : Type*} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α))
    (hF : ∀ P ∈ F, P ⊆ U ∧ P.Nonempty ∧ P.card ≤ 2)
    (hd : (F : Set (Finset α)).Pairwise Disjoint) :
    ((avoid U F).card : ℝ) ≤ 2 ^ U.card * (3/4 : ℝ) ^ F.card := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty =>
    simp [avoid, card_powerset]
  | @insert P F hP ih =>
    obtain ⟨hPU, hp, hp2⟩ := hF P (mem_insert_self _ _)
    have hdis (Q : Finset α) (hQ : Q ∈ F) : Disjoint Q P :=
      hd (mem_insert_of_mem hQ) (mem_insert_self _ _) (by rintro rfl; exact hP hQ)
    have hsmall : ∀ Q ∈ F, Q ⊆ U \ P ∧ Q.Nonempty ∧ Q.card ≤ 2 := by
      intro Q hQ
      obtain ⟨hQU, hne, hcard⟩ := hF Q (mem_insert_of_mem hQ)
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hQU hx, disjoint_left.mp (hdis Q hQ) hx⟩, hne, hcard⟩
    specialize ih (U \ P) hsmall (hd.mono (by simp))
    have hcount : (avoid U (insert P F)).card ≤
        (P.powerset.erase P).card * (avoid (U \ P) F).card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun I : Finset α => (I ∩ P, I \ P))
      · intro I hI
        change I ∈ avoid U (insert P F) at hI
        change (I ∩ P, I \ P) ∈ _
        obtain ⟨hIU, hI⟩ := mem_avoid.mp hI
        apply mem_product.mpr
        refine ⟨mem_erase.mpr ⟨?_, mem_powerset.mpr inter_subset_right⟩, mem_avoid.mpr ⟨?_, ?_⟩⟩
        · intro heq
          exact hI P (mem_insert_self _ _) (heq ▸ inter_subset_left)
        · intro x hx
          exact mem_sdiff.mpr ⟨hIU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
        · intro Q hQ hQI
          exact hI Q (mem_insert_of_mem hQ) (hQI.trans sdiff_subset)
      · intro I _ J _ h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        change I ∩ P = J ∩ P at h₁
        change I \ P = J \ P at h₂
        have restore (K : Finset α) : K ∩ P ∪ (K \ P) = K := by
          ext x
          by_cases hx : x ∈ P <;> simp [hx]
        calc
          I = I ∩ P ∪ (I \ P) := (restore I).symm
          _ = J ∩ P ∪ (J \ P) := by rw [h₁, h₂]
          _ = J := restore J
    have hproper : ((P.powerset.erase P).card : ℝ) ≤ (2 : ℝ) ^ P.card * (3/4) := by
      rw [card_erase_of_mem (mem_powerset_self _), card_powerset]
      have hp1 := card_pos.mpr hp
      interval_cases P.card <;> norm_num
    have hparts := card_sdiff_add_card_eq_card hPU
    calc
      ((avoid U (insert P F)).card : ℝ) ≤
          ((P.powerset.erase P).card : ℝ) * ((avoid (U \ P) F).card : ℝ) := by
        exact_mod_cast hcount
      _ ≤ ((2 : ℝ)^P.card * (3/4)) * ((2 : ℝ)^(U \ P).card * (3/4)^F.card) :=
        mul_le_mul hproper ih (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [card_insert_of_notMem hP, ← hparts, pow_add, pow_succ (3/4 : ℝ)]
        ring

private theorem maximal_disjoint {α : Type*} [DecidableEq α] (S : Finset (Finset α))
    (hne : ∀ P ∈ S, P.Nonempty) :
    ∃ F : Finset (Finset α), F ⊆ S ∧ (F : Set (Finset α)).Pairwise Disjoint ∧
      ∀ P ∈ S, ∃ x ∈ P, x ∈ F.biUnion id := by
  classical
  let A : Finset (Finset (Finset α)) :=
    S.powerset.filter (fun F => (F : Set (Finset α)).Pairwise Disjoint)
  have hA : ∀ F, F ∈ A ↔ F ⊆ S ∧ (F : Set (Finset α)).Pairwise Disjoint := by
    intro F
    simp only [A, mem_filter, mem_powerset]
  have hAn : A.Nonempty := ⟨∅, (hA _).mpr ⟨empty_subset _, by simp⟩⟩
  obtain ⟨F, hFA, hmax⟩ := exists_max_image A card hAn
  obtain ⟨hFS, hd⟩ := (hA F).mp hFA
  refine ⟨F, hFS, hd, ?_⟩
  intro P hPS
  by_contra! h
  have hP : P ∉ F := by
    intro hPF
    obtain ⟨x, hx⟩ := hne P hPS
    exact h x hx (mem_biUnion.mpr ⟨P, hPF, hx⟩)
  have hd' : (↑(insert P F) : Set (Finset α)).Pairwise Disjoint := by
    rw [coe_insert, Set.pairwise_insert]
    refine ⟨hd, fun Q hQ _ => ?_⟩
    have hh : Disjoint P Q := disjoint_left.mpr fun x hx hxQ =>
      h x hx (mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
    exact ⟨hh, hh.symm⟩
  have hle := hmax (insert P F) ((hA _).mpr ⟨insert_subset hPS hFS, hd'⟩)
  rw [card_insert_of_notMem hP] at hle
  omega

private theorem edge_reaches {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k))
    {x y : Fin N} (h : c s(x, y) ∈ I) : (colourGraph c I).Reachable x y := by
  by_cases he : x = y
  · subst y
    exact SimpleGraph.Reachable.rfl
  · exact (show (colourGraph c I).Adj x y from ⟨he, Or.inl h⟩).reachable

private theorem colourGraph_mono {N k : ℕ} (c : Sym2 (Fin N) → Fin k)
    {I J : Finset (Fin k)} (h : I ⊆ J) : colourGraph c I ≤ colourGraph c J := by
  intro u v hu
  exact ⟨hu.1, hu.2.imp (fun h' => h h') (fun h' => h h')⟩

private theorem many_paths {N m : ℕ} (c : Sym2 (Fin N) → Fin (2*m+1))
    (noSmall : ∀ I : Finset (Fin (2*m+1)), (colourGraph c I).Connected → m < I.card)
    (u v : Fin N) :
    ∃ F : Finset (Finset (Fin (2*m+1))), (F : Set (Finset (Fin (2*m+1)))).Pairwise Disjoint ∧
      m ≤ 2 * F.card ∧
      ∀ P ∈ F, P.Nonempty ∧ P.card ≤ 2 ∧
        ∀ I, P ⊆ I → (colourGraph c I).Reachable u v := by
  classical
  let pathColours (w : Fin N) : Finset (Fin (2*m+1)) := {c s(u,w), c s(w,v)}
  let S := univ.image pathColours
  have hS : ∀ P ∈ S, P.Nonempty := by
    intro P hP
    obtain ⟨w, _, rfl⟩ := mem_image.mp hP
    exact ⟨_, mem_insert_self _ _⟩
  obtain ⟨F, hFS, hd, hhit⟩ := maximal_disjoint S hS
  have hpc : ∀ P ∈ S, P.card ≤ 2 := by
    intro P hP
    obtain ⟨w, _, rfl⟩ := mem_image.mp hP
    exact (card_insert_le _ _).trans (by simp)
  refine ⟨F, hd, ?_, ?_⟩
  · let C := F.biUnion id
    let J := insert (c s(u,v)) C
    have hC : C.card ≤ 2 * F.card := calc
      C.card ≤ ∑ P ∈ F, P.card := card_biUnion_le
      _ ≤ ∑ _P ∈ F, 2 := sum_le_sum (fun P hP => hpc P (hFS hP))
      _ = 2 * F.card := by simp [Nat.mul_comm]
    have huv : (colourGraph c J).Reachable u v := edge_reaches c J (mem_insert_self _ _)
    have hc : (colourGraph c J).Connected := by
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨u, fun w => ?_⟩
      obtain ⟨a, ha, haC⟩ := hhit (pathColours w) (mem_image_of_mem _ (mem_univ w))
      have haJ : a ∈ J := mem_insert_of_mem haC
      change a ∈ ({c s(u,w), c s(w,v)} : Finset _) at ha
      rcases mem_insert.mp ha with he | he
      · exact edge_reaches c J (he ▸ haJ)
      · have he' := mem_singleton.mp he
        exact huv.trans (edge_reaches c J (he' ▸ haJ)).symm
    have hJ := noSmall J hc
    have hJ' : J.card ≤ C.card + 1 := card_insert_le _ _
    omega
  · intro P hP
    refine ⟨hS P (hFS hP), hpc P (hFS hP), ?_⟩
    obtain ⟨w, _, rfl⟩ := mem_image.mp (hFS hP)
    intro I hI
    exact (edge_reaches c I (hI (mem_insert_self _ _))).trans
      (edge_reaches c I (hI (mem_insert_of_mem (mem_singleton_self _))))

private noncomputable def bad {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (u : Fin N) :
    Finset (Finset (Fin k)) := by
  classical
  exact univ.filter (fun I => ∃ v, ¬(colourGraph c I).Reachable u v)

private theorem mem_bad {N k : ℕ} {c : Sym2 (Fin N) → Fin k} {u : Fin N}
    {I : Finset (Fin k)} :
    I ∈ bad c u ↔ ∃ v, ¬(colourGraph c I).Reachable u v := by
  classical
  simp [bad]

private theorem finite_bound {N m : ℕ} (u : Fin N)
    (c : Sym2 (Fin N) → Fin (2*m+1))
    (hN : (N : ℝ) * Real.exp ((m : ℝ) * Real.log (3/4) / 2) < 1/2) :
    ∃ I : Finset (Fin (2*m+1)), I.card = m ∧ (colourGraph c I).Connected := by
  classical
  by_contra! h
  have hno : ∀ I : Finset (Fin (2*m+1)), (colourGraph c I).Connected → m < I.card := by
    intro I hc
    by_contra! hI
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq
      (s := Iᶜ) (n := m - I.card) (by rw [card_compl]; simp; omega)
    have hd : Disjoint I J := disjoint_left.mpr fun x hx hxJ => (mem_compl.mp (hJI hxJ)) hx
    have hcard : (I ∪ J).card = m := by rw [card_union_of_disjoint hd, hJ]; omega
    exact h _ hcard (hc.mono (colourGraph_mono c subset_union_left))
  let a : ℝ := (2 : ℝ)^(2*m+1)
  let q : ℝ := Real.exp ((m : ℝ) * Real.log (3/4) / 2)
  have hbad (v : Fin N) : (((univ : Finset (Finset (Fin (2*m+1)))).filter
      (fun I => ¬(colourGraph c I).Reachable u v)).card : ℝ) ≤ a * q := by
    obtain ⟨F, hd, hm, hF⟩ := many_paths c hno u v
    have hsub : (univ.filter (fun I => ¬(colourGraph c I).Reachable u v)) ⊆ avoid univ F := by
      intro I hI
      exact mem_avoid.mpr ⟨subset_univ _, fun P hP hPI => (mem_filter.mp hI).2 ((hF P hP).2.2 I hPI)⟩
    have hu := count_avoid univ F (fun P hP => ⟨subset_univ _, (hF P hP).1, (hF P hP).2.1⟩) hd
    have hp : (3/4 : ℝ)^F.card ≤ q := by
      have hr : (m : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hm
      rw [← Real.exp_log (show (0:ℝ) < 3/4 by norm_num), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (3/4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      change (F.card : ℝ) * Real.log (3/4) ≤ (m : ℝ) * Real.log (3/4) / 2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (F.card : ℝ) - (m : ℝ)/2 by linarith) hlog.le]
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hh : (2:ℝ) ^ (univ : Finset (Fin (2*m+1))).card = a := by simp [a]
    rw [hh] at hu
    exact (show (_ : ℝ) ≤ ((avoid univ F).card : ℝ) by exact_mod_cast card_le_card hsub).trans
      (hu.trans (mul_le_mul_of_nonneg_left hp ha))
  have hunion : bad c u = univ.biUnion (fun v : Fin N =>
      univ.filter (fun I => ¬(colourGraph c I).Reachable u v)) := by
    ext I
    simp [mem_bad]
  have htotal : ((bad c u).card : ℝ) ≤ (N : ℝ) * (a*q) := by
    rw [hunion]
    have hc := card_biUnion_le (s := (univ : Finset (Fin N)))
      (t := fun v => univ.filter (fun I => ¬(colourGraph c I).Reachable u v))
    have hc' : ((univ.biUnion (fun v : Fin N =>
        univ.filter (fun I : Finset (Fin (2*m+1)) => ¬(colourGraph c I).Reachable u v))).card : ℝ) ≤ ∑ v : Fin N,
        (((univ : Finset (Finset (Fin (2*m+1)))).filter
          (fun I => ¬(colourGraph c I).Reachable u v)).card : ℝ) := by
      exact_mod_cast hc
    exact hc'.trans (by simpa using (sum_le_sum (s := (univ : Finset (Fin N))) (fun v _ => hbad v)))
  have hinj : (univ : Finset (Finset (Fin (2*m+1)))).card ≤
      ((bad c u).product (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun I => if I ∈ bad c u then (I,false) else (Iᶜ,true)) ?_ ?_
    · intro I _
      by_cases hI : I ∈ bad c u
      · simp [hI]
      · have hcI : (colourGraph c I).Connected := by
          refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨u, fun v => ?_⟩
          by_contra hv
          exact hI (mem_bad.mpr ⟨v, hv⟩)
        have hJ : Iᶜ ∈ bad c u := by
          by_contra hJ
          have hcJ : (colourGraph c Iᶜ).Connected := by
            refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨u, fun v => ?_⟩
            by_contra hv
            exact hJ (mem_bad.mpr ⟨v, hv⟩)
          have hmI := hno I hcI
          have hmJ := hno Iᶜ hcJ
          rw [card_compl, Fintype.card_fin] at hmJ
          omega
        simp [hI, hJ]
    · intro I _ J _ hIJ
      by_cases hI : I ∈ bad c u <;> by_cases hJ : J ∈ bad c u <;> simp_all
  have hlower' : a ≤ ((bad c u).card : ℝ) * 2 := by
    have hlower : 2 ^ (2*m+1) ≤ (bad c u).card * 2 := by simpa using hinj
    dsimp [a]
    exact_mod_cast hlower
  have ha : 0 < a := by dsimp [a]; positivity
  have hh : (N : ℝ) * q * a < 1/2 * a := mul_lt_mul_of_pos_right hN ha
  nlinarith [show (N : ℝ) * (a*q) = (N : ℝ) * q * a by ring]

end OMA.X_mo_199123

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  open Filter Asymptotics in
  intro n hn hlog
  let b : ℝ := -Real.log (3/4)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * Real.log 2 / b)
  filter_upwards [hlog.bound (show 0 < b/4 by positivity), Filter.eventually_ge_atTop M] with m hm hmM
  intro c
  have hnm : (1:ℝ) ≤ n m := by exact_mod_cast hn m
  have hc : Real.log (n m) ≤ b/4 * m := by
    simpa [Real.norm_of_nonneg (Real.log_nonneg hnm), Real.norm_of_nonneg (Nat.cast_nonneg m)] using hm
  have hm' : 4 * Real.log 2 / b < (m : ℝ) := hM.trans_le (by exact_mod_cast hmM)
  have hlt : 4 * Real.log 2 < (m : ℝ) * b := (div_lt_iff₀ hb).mp hm'
  refine OMA.X_mo_199123.finite_bound ⟨0, hn m⟩ c ?_
  rw [← Real.exp_log (by positivity : (0:ℝ) < n m), ← Real.exp_add]
  calc
    Real.exp (Real.log (n m) + (m : ℝ) * Real.log (3/4) / 2) <
        Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by
      have he : Real.log (3/4) = -b := by simp [b]
      rw [he]
      nlinarith)
    _ = 1/2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
