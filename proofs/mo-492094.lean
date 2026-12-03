import OMAStatements.S_mo_492094
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D hAB hABd hCD hCDd hAne hA hB hBA hC hD
  obtain ⟨x₀, hx₀B, hx₀A⟩ := hBA
  obtain ⟨a₀, ha₀⟩ := hAne
  have key : ∀ C D : Set Y, C ∪ D = Set.univ → Disjoint C D → Dense C → Dense D →
      IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) := by
    intro C D hCD hCDd hC hD
    have hCD' : ∀ y, y ∈ C → y ∈ D → False := fun y h1 h2 => Set.disjoint_left.mp hCDd h1 h2
    have hcovY : ∀ y, y ∈ C ∨ y ∈ D := fun y => by
      have h : y ∈ C ∪ D := by
        rw [hCD]
        trivial
      exact h
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hC.nonempty
      exact ⟨(a₀, c), Or.inl (Set.mk_mem_prod ha₀ hc)⟩
    · have core : ∀ (U V : Set (X × Y)), IsOpen U → IsOpen V →
          ((A ×ˢ C) ∪ (B ×ˢ D)) ⊆ U ∪ V →
          (∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ U → p ∈ V → False) →
          (∀ c ∈ C, (∀ x ∈ A, (x, c) ∈ U) ∨ (∀ x ∈ A, (x, c) ∈ V)) ∧
          (∀ d ∈ D, (∀ x ∈ B, (x, d) ∈ U) ∨ (∀ x ∈ B, (x, d) ∈ V)) := by
        intro U V hU hV hcov hdisj
        constructor
        · intro c hc
          have hpre : IsPreconnected ((fun x : X => (x, c)) '' A) :=
            hA.image _ (by fun_prop : Continuous fun x : X => (x, c)).continuousOn
          have h := isPreconnected_iff_subset_of_disjoint.mp hpre U V hU hV
            (by
              rintro _ ⟨x, hx, rfl⟩
              exact hcov (Or.inl (Set.mk_mem_prod hx hc)))
            (Set.eq_empty_of_forall_notMem (by
              rintro _ ⟨⟨x, hx, rfl⟩, hpU, hpV⟩
              exact hdisj _ (Or.inl (Set.mk_mem_prod hx hc)) hpU hpV))
          rcases h with h | h
          · exact Or.inl (fun x hx => h ⟨x, hx, rfl⟩)
          · exact Or.inr (fun x hx => h ⟨x, hx, rfl⟩)
        · intro d hd
          have hpre : IsPreconnected ((fun x : X => (x, d)) '' B) :=
            hB.image _ (by fun_prop : Continuous fun x : X => (x, d)).continuousOn
          have h := isPreconnected_iff_subset_of_disjoint.mp hpre U V hU hV
            (by
              rintro _ ⟨x, hx, rfl⟩
              exact hcov (Or.inr (Set.mk_mem_prod hx hd)))
            (Set.eq_empty_of_forall_notMem (by
              rintro _ ⟨⟨x, hx, rfl⟩, hpU, hpV⟩
              exact hdisj _ (Or.inr (Set.mk_mem_prod hx hd)) hpU hpV))
          rcases h with h | h
          · exact Or.inl (fun x hx => h ⟨x, hx, rfl⟩)
          · exact Or.inr (fun x hx => h ⟨x, hx, rfl⟩)
      have nbD : ∀ (U V : Set (X × Y)), IsOpen U → IsOpen V →
          ((A ×ˢ C) ∪ (B ×ˢ D)) ⊆ U ∪ V →
          (∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ U → p ∈ V → False) →
          ∀ d ∈ D, (∀ x ∈ B, (x, d) ∈ U) → ∃ N : Set Y, IsOpen N ∧ d ∈ N ∧
            ∀ y ∈ N, (y ∈ C → ∀ x ∈ A, (x, y) ∈ U) ∧ (y ∈ D → ∀ x ∈ B, (x, y) ∈ U) := by
        intro U V hU hV hcov hdisj d hd hdU
        obtain ⟨hlA, hlB⟩ := core U V hU hV hcov hdisj
        obtain ⟨Nx, Ny, hNx, hNy, hx₀N, hdN, hsub⟩ := isOpen_prod_iff.mp hU x₀ d (hdU x₀ hx₀B)
        obtain ⟨a, haN, haA⟩ := mem_closure_iff.mp hx₀A Nx hNx hx₀N
        refine ⟨Ny, hNy, hdN, fun y hy => ⟨fun hyC => ?_, fun hyD => ?_⟩⟩
        · rcases hlA y hyC with h | h
          · exact h
          · exact (hdisj (a, y) (Or.inl (Set.mk_mem_prod haA hyC))
              (hsub (Set.mk_mem_prod haN hy)) (h a haA)).elim
        · rcases hlB y hyD with h | h
          · exact h
          · exact (hdisj (x₀, y) (Or.inr (Set.mk_mem_prod hx₀B hyD))
              (hsub (Set.mk_mem_prod hx₀N hy)) (h x₀ hx₀B)).elim
      have hPopen : ∀ (U V : Set (X × Y)), IsOpen U → IsOpen V →
          ((A ×ˢ C) ∪ (B ×ˢ D)) ⊆ U ∪ V →
          (∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ U → p ∈ V → False) →
          IsOpen {y : Y | (y ∈ C ∧ ∀ x ∈ A, (x, y) ∈ U) ∨ (y ∈ D ∧ ∀ x ∈ B, (x, y) ∈ U)} := by
        intro U V hU hV hcov hdisj
        have hcov' : ((A ×ˢ C) ∪ (B ×ˢ D)) ⊆ V ∪ U := by
          rw [Set.union_comm V U]
          exact hcov
        have hdisj' : ∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ V → p ∈ U → False :=
          fun p hp h1 h2 => hdisj p hp h2 h1
        obtain ⟨hlA, hlB⟩ := core U V hU hV hcov hdisj
        rw [isOpen_iff_mem_nhds]
        intro y hy
        rcases hy with ⟨hyC, hyU⟩ | ⟨hyD, hyU⟩
        · obtain ⟨Nx, Ny, hNx, hNy, haN, hyN, hsub⟩ := isOpen_prod_iff.mp hU a₀ y (hyU a₀ ha₀)
          refine mem_nhds_iff.mpr ⟨Ny, fun y' hy' => ?_, hNy, hyN⟩
          rcases hcovY y' with hC' | hD'
          · refine Or.inl ⟨hC', ?_⟩
            rcases hlA y' hC' with h | h
            · exact h
            · exact (hdisj (a₀, y') (Or.inl (Set.mk_mem_prod ha₀ hC'))
                (hsub (Set.mk_mem_prod haN hy')) (h a₀ ha₀)).elim
          · refine Or.inr ⟨hD', ?_⟩
            rcases hlB y' hD' with h | h
            · exact h
            · obtain ⟨N', hN', hy'N', hN'V⟩ := nbD V U hV hU hcov' hdisj' y' hD' h
              obtain ⟨c'', hc''N, hc''C⟩ := hC.inter_open_nonempty (Ny ∩ N') (hNy.inter hN')
                ⟨y', hy', hy'N'⟩
              exact (hdisj (a₀, c'') (Or.inl (Set.mk_mem_prod ha₀ hc''C))
                (hsub (Set.mk_mem_prod haN hc''N.1))
                ((hN'V c'' hc''N.2).1 hc''C a₀ ha₀)).elim
        · obtain ⟨N, hN, hyN, hNU⟩ := nbD U V hU hV hcov hdisj y hyD hyU
          refine mem_nhds_iff.mpr ⟨N, fun y' hy' => ?_, hN, hyN⟩
          rcases hcovY y' with hC' | hD'
          · exact Or.inl ⟨hC', (hNU y' hy').1 hC'⟩
          · exact Or.inr ⟨hD', (hNU y' hy').2 hD'⟩
      rw [isPreconnected_iff_subset_of_disjoint]
      intro U V hU hV hcov hem
      have hdisj : ∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ U → p ∈ V → False := by
        intro p hp hpU hpV
        have h : p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)) ∩ (U ∩ V) := ⟨hp, hpU, hpV⟩
        rw [hem] at h
        exact h
      have hcov' : ((A ×ˢ C) ∪ (B ×ˢ D)) ⊆ V ∪ U := by
        rw [Set.union_comm V U]
        exact hcov
      have hdisj' : ∀ p ∈ ((A ×ˢ C) ∪ (B ×ˢ D)), p ∈ V → p ∈ U → False :=
        fun p hp h1 h2 => hdisj p hp h2 h1
      obtain ⟨hlA, hlB⟩ := core U V hU hV hcov hdisj
      have hPU := hPopen U V hU hV hcov hdisj
      have hPV := hPopen V U hV hU hcov' hdisj'
      have hY := isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_univ (α := Y)) _ _ hPU hPV
        (by
          intro y _
          rcases hcovY y with hC' | hD'
          · rcases hlA y hC' with h | h
            · exact Or.inl (Or.inl ⟨hC', h⟩)
            · exact Or.inr (Or.inl ⟨hC', h⟩)
          · rcases hlB y hD' with h | h
            · exact Or.inl (Or.inr ⟨hD', h⟩)
            · exact Or.inr (Or.inr ⟨hD', h⟩))
        (Set.eq_empty_of_forall_notMem (by
          rintro y ⟨-, hy1, hy2⟩
          rcases hy1 with ⟨hyC, hyU⟩ | ⟨hyD, hyU⟩
          · rcases hy2 with ⟨_, hyV⟩ | ⟨hyD, _⟩
            · exact hdisj (a₀, y) (Or.inl (Set.mk_mem_prod ha₀ hyC)) (hyU a₀ ha₀) (hyV a₀ ha₀)
            · exact hCD' y hyC hyD
          · rcases hy2 with ⟨hyC, _⟩ | ⟨_, hyV⟩
            · exact hCD' y hyC hyD
            · exact hdisj (x₀, y) (Or.inr (Set.mk_mem_prod hx₀B hyD)) (hyU x₀ hx₀B)
                (hyV x₀ hx₀B)))
      rcases hY with h | h
      · left
        rintro ⟨x, y⟩ hp
        rcases h (Set.mem_univ y) with ⟨hyC, hyU⟩ | ⟨hyD, hyU⟩
        · rcases hp with hp | hp
          · exact hyU x hp.1
          · exact (hCD' y hyC hp.2).elim
        · rcases hp with hp | hp
          · exact (hCD' y hp.2 hyD).elim
          · exact hyU x hp.1
      · right
        rintro ⟨x, y⟩ hp
        rcases h (Set.mem_univ y) with ⟨hyC, hyV⟩ | ⟨hyD, hyV⟩
        · rcases hp with hp | hp
          · exact hyV x hp.1
          · exact (hCD' y hyC hp.2).elim
        · rcases hp with hp | hp
          · exact (hCD' y hp.2 hyD).elim
          · exact hyV x hp.1
  exact ⟨key C D hCD hCDd hC hD, key D C (by rw [Set.union_comm]; exact hCD) hCDd.symm hD hC⟩
