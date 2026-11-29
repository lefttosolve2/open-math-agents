import OMAReductions.R_Erdos568_erdos_568_R1

-- Step Erdos568.erdos_568.R1.H1: hypothesis H1 of reduction Erdos568.erdos_568.R1
-- Credit: @rubencampanacho

open SimpleGraph
open scoped Classical

private lemma card_ordered_edges_eq_ncard {n : ℕ} (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := by
  have hfin : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
  rw [hfin]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [mem_edgeFinset]
    exact hp'.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso
      rw [ha, hb] at h₁
      exact lt_asymm h₁.1 h₂.1
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := he
      have hne : u ≠ v := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

private lemma ramsey_complete_exists (k n : ℕ) :
    ∀ (m : ℕ), (k + n).choose k ≤ m →
      ∀ (C : SimpleGraph (Fin m)),
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin n)).IsContained Cᶜ := by
  induction hk : k + n generalizing k n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    intro m _ C
    left
    exact ⟨{
      toHom := { toFun := Fin.elim0, map_rel' := fun {a} => Fin.elim0 a }
      injective' := fun a => Fin.elim0 a
    }⟩
  | succ s ih =>
    intro m hm C
    cases k with
    | zero =>
      left
      exact ⟨{
        toHom := { toFun := Fin.elim0, map_rel' := fun {a} => Fin.elim0 a }
        injective' := fun a => Fin.elim0 a
      }⟩
    | succ k' =>
      cases n with
      | zero =>
        right
        exact ⟨{
          toHom := { toFun := Fin.elim0, map_rel' := fun {a} => Fin.elim0 a }
          injective' := fun a => Fin.elim0 a
        }⟩
      | succ n' =>
        rw [← hk] at hm
        have hpos : 0 < m := by
          have h1 : 1 ≤ (k' + 1 + (n' + 1)).choose (k' + 1) :=
            Nat.choose_pos (by omega)
          omega
        let v₀ : Fin m := ⟨0, hpos⟩
        let A : Finset (Fin m) := Finset.univ.filter (fun u => C.Adj v₀ u)
        let B : Finset (Fin m) := Finset.univ.filter (fun u => u ≠ v₀ ∧ ¬ C.Adj v₀ u)
        have hpart : A.card + B.card + 1 = m := by
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro u huA huB
            exact (Finset.mem_filter.mp huB).2.2 (Finset.mem_filter.mp huA).2
          have hunion : A ∪ B = Finset.univ.erase v₀ := by
            ext u
            simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, and_true]
            constructor
            · rintro (hadj | ⟨hne, _⟩)
              · exact (C.ne_of_adj hadj).symm
              · exact hne
            · intro hne
              by_cases hadj : C.Adj v₀ u
              · left; exact hadj
              · right; exact ⟨hne, hadj⟩
          have hcard := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
            Fintype.card_fin] at hcard
          omega
        have hbinom : (k' + 1 + (n' + 1)).choose (k' + 1) =
            (k' + (n' + 1)).choose k' + (k' + 1 + n').choose (k' + 1) := by
          have h1 : k' + 1 + (n' + 1) = (k' + (n' + 1)) + 1 := by omega
          have h2 : k' + 1 + n' = k' + (n' + 1) := by omega
          rw [h1, Nat.choose_succ_succ, h2]
        have hcase : (k' + (n' + 1)).choose k' ≤ A.card ∨ (k' + 1 + n').choose (k' + 1) ≤ B.card := by
          omega
        rcases hcase with hA | hB
        · let eA : Fin A.card ≃ {u : Fin m // u ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
          let CA : SimpleGraph (Fin A.card) := C.comap (fun i => (eA i).1)
          have hA' : s.choose k' ≤ A.card := by rwa [show s = k' + (n' + 1) by omega]
          rcases ih k' (n' + 1) (by omega) A.card hA' CA with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
          · left
            refine ⟨{
              toHom := {
                toFun := Fin.cons v₀ (fun i => (eA (f.toHom i)).1)
                map_rel' := by
                  intro a b hab
                  induction a using Fin.cases with
                  | zero =>
                    induction b using Fin.cases with
                    | zero => exact absurd rfl hab
                    | succ j =>
                      simp only [Fin.cons_zero, Fin.cons_succ]
                      exact (Finset.mem_filter.mp (eA (f.toHom j)).2).2
                  | succ i =>
                    induction b using Fin.cases with
                    | zero =>
                      simp only [Fin.cons_zero, Fin.cons_succ]
                      exact ((Finset.mem_filter.mp (eA (f.toHom i)).2).2).symm
                    | succ j =>
                      simp only [Fin.cons_succ]
                      have hij : i ≠ j := fun h => hab (by rw [h])
                      exact f.toHom.map_rel' hij
              }
              injective' := by
                intro a b hab
                induction a using Fin.cases with
                | zero =>
                  induction b using Fin.cases with
                  | zero => rfl
                  | succ j =>
                    exfalso
                    change v₀ = (eA (f.toHom j)).1 at hab
                    have hadj := (Finset.mem_filter.mp (eA (f.toHom j)).2).2
                    exact C.loopless.irrefl v₀ (hab ▸ hadj)
                | succ i =>
                  induction b using Fin.cases with
                  | zero =>
                    exfalso
                    change (eA (f.toHom i)).1 = v₀ at hab
                    have hadj := (Finset.mem_filter.mp (eA (f.toHom i)).2).2
                    exact C.loopless.irrefl v₀ (hab.symm ▸ hadj)
                  | succ j =>
                    change (eA (f.toHom i)).1 = (eA (f.toHom j)).1 at hab
                    have heq : eA (f.toHom i) = eA (f.toHom j) := Subtype.ext hab
                    rw [f.injective' (eA.injective heq)]
            }⟩
          · right
            refine ⟨{
              toHom := {
                toFun := fun i => (eA (g.toHom i)).1
                map_rel' := by
                  intro i j hij
                  have h := g.toHom.map_rel' hij
                  exact ⟨fun heq => h.1 (eA.injective (Subtype.ext heq)), h.2⟩
              }
              injective' := fun i j hij => g.injective' (eA.injective (Subtype.ext hij))
            }⟩
        · let eB : Fin B.card ≃ {u : Fin m // u ∈ B} := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
          let CB : SimpleGraph (Fin B.card) := C.comap (fun i => (eB i).1)
          have hB' : s.choose (k' + 1) ≤ B.card := by rwa [show s = k' + 1 + n' by omega]
          rcases ih (k' + 1) n' (by omega) B.card hB' CB with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
          · left
            refine ⟨{
              toHom := {
                toFun := fun i => (eB (f.toHom i)).1
                map_rel' := fun hij => f.toHom.map_rel' hij
              }
              injective' := fun i j hij => f.injective' (eB.injective (Subtype.ext hij))
            }⟩
          · right
            refine ⟨{
              toHom := {
                toFun := Fin.cons v₀ (fun i => (eB (g.toHom i)).1)
                map_rel' := by
                  intro a b hab
                  induction a using Fin.cases with
                  | zero =>
                    induction b using Fin.cases with
                    | zero => exact absurd rfl hab
                    | succ j =>
                      simp only [Fin.cons_zero, Fin.cons_succ]
                      have hmem := (Finset.mem_filter.mp (eB (g.toHom j)).2).2
                      exact ⟨hmem.1.symm, hmem.2⟩
                  | succ i =>
                    induction b using Fin.cases with
                    | zero =>
                      simp only [Fin.cons_zero, Fin.cons_succ]
                      have hmem := (Finset.mem_filter.mp (eB (g.toHom i)).2).2
                      exact ⟨hmem.1, fun hadj => hmem.2 hadj.symm⟩
                    | succ j =>
                      simp only [Fin.cons_succ]
                      have hij : i ≠ j := fun h => hab (by rw [h])
                      have h := g.toHom.map_rel' hij
                      exact ⟨fun heq => h.1 (eB.injective (Subtype.ext heq)), h.2⟩
              }
              injective' := by
                intro a b hab
                induction a using Fin.cases with
                | zero =>
                  induction b using Fin.cases with
                  | zero => rfl
                  | succ j =>
                    exfalso
                    change v₀ = (eB (g.toHom j)).1 at hab
                    exact (Finset.mem_filter.mp (eB (g.toHom j)).2).2.1 hab.symm
                | succ i =>
                  induction b using Fin.cases with
                  | zero =>
                    exfalso
                    change (eB (g.toHom i)).1 = v₀ at hab
                    exact (Finset.mem_filter.mp (eB (g.toHom i)).2).2.1 hab
                  | succ j =>
                    change (eB (g.toHom i)).1 = (eB (g.toHom j)).1 at hab
                    rw [g.injective' (eB.injective (Subtype.ext hab))]
            }⟩

private lemma graphRamsey_nonempty {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    { m : ℕ | ∀ (C : SimpleGraph (Fin m)), G.IsContained C ∨ H.IsContained Cᶜ }.Nonempty := by
  let k := Fintype.card α
  let n := Fintype.card β
  refine ⟨(k + n).choose k, ?_⟩
  intro C
  let eα : α ≃ Fin k := Fintype.equivFin α
  let eβ : β ≃ Fin n := Fintype.equivFin β
  rcases ramsey_complete_exists k n ((k + n).choose k) le_rfl C with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · left
    exact ⟨{
      toHom := {
        toFun := fun u => f.toHom (eα u)
        map_rel' := fun hadj => f.toHom.map_rel' (eα.injective.ne (G.ne_of_adj hadj))
      }
      injective' := f.injective'.comp eα.injective
    }⟩
  · right
    exact ⟨{
      toHom := {
        toFun := fun u => g.toHom (eβ u)
        map_rel' := fun hadj => g.toHom.map_rel' (eβ.injective.ne (H.ne_of_adj hadj))
      }
      injective' := g.injective'.comp eβ.injective
    }⟩

private lemma graphRamsey_le_imp {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) {M : ℕ} (hM : graphRamsey G H ≤ M)
    (C : SimpleGraph (Fin M)) :
    G.IsContained C ∨ H.IsContained Cᶜ := by
  have hmem := Nat.sInf_mem (graphRamsey_nonempty G H)
  let emb : Fin (graphRamsey G H) → Fin M := Fin.castLE hM
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hM
  let C' : SimpleGraph (Fin (graphRamsey G H)) := C.comap emb
  rcases hmem C' with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · left
    exact ⟨{
      toHom := { toFun := fun u => emb (f.toHom u), map_rel' := fun hadj => f.toHom.map_rel' hadj }
      injective' := hemb_inj.comp f.injective'
    }⟩
  · right
    exact ⟨{
      toHom := {
        toFun := fun u => emb (g.toHom u)
        map_rel' := fun hadj =>
          let h := g.toHom.map_rel' hadj
          ⟨hemb_inj.ne h.1, h.2⟩
      }
      injective' := hemb_inj.comp g.injective'
    }⟩

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1.H1 := by
  intro hH2 V _ G hTree hClique
  let k := Fintype.card V
  let eV : V ≃ Fin k := Fintype.equivFin V
  let G' : SimpleGraph (Fin k) := G.comap eV.symm
  have hTree' : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v)) := by
    obtain ⟨c₁, hc₁, hT⟩ := hTree
    let C₁ : ℕ := max 1 ⌈c₁⌉₊
    refine ⟨C₁, le_max_left _ _, ?_⟩
    intro n T hTis C
    have hleR : (graphRamsey G T : ℝ) ≤ (C₁ * n : ℕ) := by
      have h1 := hT n T hTis
      have h2 : c₁ ≤ (C₁ : ℝ) := (Nat.le_ceil c₁).trans (by exact_mod_cast le_max_right 1 ⌈c₁⌉₊)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
    have hle : graphRamsey G T ≤ C₁ * n := by exact_mod_cast hleR
    rcases graphRamsey_le_imp G T hle C with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
    · left
      refine ⟨fun i => f.toHom (eV.symm i), f.injective'.comp eV.symm.injective, ?_⟩
      intro u v hadj
      exact f.toHom.map_rel' hadj
    · right
      refine ⟨g.toHom, g.injective', fun u v hadj => (g.toHom.map_rel' hadj).2⟩
  have hClique' : ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v) := by
    obtain ⟨c₂, hc₂, hK⟩ := hClique
    let C₂ : ℕ := max 1 ⌈c₂⌉₊
    refine ⟨C₂, le_max_left _ _, ?_⟩
    intro n C
    have hleR : (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ (C₂ * n ^ 2 : ℕ) := by
      have h1 := hK n
      have h2 : c₂ ≤ (C₂ : ℝ) := (Nat.le_ceil c₂).trans (by exact_mod_cast le_max_right 1 ⌈c₂⌉₊)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      push_cast
      nlinarith
    have hle : graphRamsey G (completeGraph (Fin n)) ≤ C₂ * n ^ 2 := by exact_mod_cast hleR
    rcases graphRamsey_le_imp G (completeGraph (Fin n)) hle C with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
    · left
      refine ⟨fun i => f.toHom (eV.symm i), f.injective'.comp eV.symm.injective, ?_⟩
      intro u v hadj
      exact f.toHom.map_rel' hadj
    · right
      refine ⟨Finset.univ.image g.toHom, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ g.injective', Finset.card_univ, Fintype.card_fin]
      · intro u hu v hv huv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h => huv (by rw [h])
        exact (g.toHom.map_rel' hij).2
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := hH2 k G' hTree' hClique'
  refine ⟨(C₀ : ℝ), by exact_mod_cast (by omega : 0 < C₀), ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (mem_neighborFinset H v w).mp hw⟩
  clear hdeg inst
  have hm : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := card_ordered_edges_eq_ncard H
  have hram : graphRamsey G H ≤
      C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hC₀ n H hiso C with ⟨f, hfinj, hfadj⟩ | ⟨g, hginj, hgadj⟩
    · left
      refine ⟨{
        toHom := {
          toFun := fun u => f (eV u)
          map_rel' := by
            intro u v hadj
            apply hfadj
            change G.Adj (eV.symm (eV u)) (eV.symm (eV v))
            simpa using hadj
        }
        injective' := hfinj.comp eV.injective
      }⟩
    · right
      refine ⟨{
        toHom := {
          toFun := g
          map_rel' := fun hadj => ⟨fun heq => H.ne_of_adj hadj (hginj heq), hgadj _ _ hadj⟩
        }
        injective' := hginj
      }⟩
  rw [hm] at hram
  exact_mod_cast hram
