-- Port: Gyarfas path theorem from proofs/GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path.lean,
-- plus the fact that a tree of maximum degree at most two is an induced subgraph of a path.
import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1

open SimpleGraph

namespace OMA

variable {V : Type*}

def gyarfas (t k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k + 1 => 1 + (t - 2) * gyarfas t k

theorem q1 (t : ℕ) {k k' : ℕ} (h : k ≤ k') : gyarfas t k ≤ gyarfas t k' := by
  induction k' generalizing k with
  | zero =>
      cases Nat.eq_zero_of_le_zero h
      exact le_rfl
  | succ k' ih =>
      cases k with
      | zero => simp [gyarfas]
      | succ k =>
          have hk := ih (Nat.le_of_succ_le_succ h)
          simpa [gyarfas] using Nat.add_le_add_left (Nat.mul_le_mul_left (t - 2) hk) 1

theorem q2 (t k : ℕ) : gyarfas t (k + 1) = 1 + (t - 2) * gyarfas t k := rfl

def IsInducedPathFrom (G : SimpleGraph V) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (hℓ : 0 < ℓ) (f : Fin ℓ → V), f ⟨0, hℓ⟩ = v ∧ Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem q3 {G : SimpleGraph V} {v : V} {ℓ : ℕ}
    (h : IsInducedPathFrom G v ℓ) : IsIndContained (pathGraph ℓ) G := by
  obtain ⟨_, f, _, hinj, hadj⟩ := h
  exact ⟨⟨f, hinj⟩, fun {i j} ↦ by rw [pathGraph_adj]; exact hadj i j⟩

theorem q4 {G : SimpleGraph V} {t : ℕ}
    (h : ¬ IsIndContained (pathGraph t) G) (v : V) : ¬ IsInducedPathFrom G v t :=
  fun hv ↦ h (q3 hv)

theorem q5 {G : SimpleGraph V} (s : Set V) :
    (G.induce s).chromaticNumber ≤ G.chromaticNumber :=
  chromaticNumber_mono_of_hom (Embedding.induce s).toHom

theorem q6 {G : SimpleGraph V} {n : ℕ}
    (h : ∀ v, (G.induce {w | G.Reachable v w}).Colorable n) : G.Colorable n := by
  classical
  have z66 (v : V) : {w | G.connectedComponentMk w = G.connectedComponentMk v} =
      {w | G.Reachable v w} := by
    ext w
    simp [ConnectedComponent.eq, reachable_comm]
  have z64 : ∀ c : G.ConnectedComponent,
      (G.induce {w | G.connectedComponentMk w = c}).Colorable n := by
    intro c
    refine ConnectedComponent.ind (fun v ↦ ?_) c
    exact z66 v ▸ h v
  let z11 (c : G.ConnectedComponent) :
      (G.induce {w | G.connectedComponentMk w = c}).Coloring (Fin n) :=
    Classical.choice (z64 c)
  let z0 : V → Fin n := fun v ↦ z11 (G.connectedComponentMk v) ⟨v, rfl⟩
  refine ⟨⟨z0, ?_⟩⟩
  intro a b z1
  have z43 := ConnectedComponent.connectedComponentMk_eq_of_adj z1
  have z58 : (G.induce {w | G.connectedComponentMk w = G.connectedComponentMk a}).Adj
      ⟨a, rfl⟩ ⟨b, by simp [z43]⟩ := by simpa [induce_adj] using z1
  have z5 := (z11 (G.connectedComponentMk a)).valid z58
  have z33 (c : G.ConnectedComponent) (hc : G.connectedComponentMk b = c)
      (hx : G.connectedComponentMk b = c) :
      z11 c ⟨b, hx⟩ = z11 (G.connectedComponentMk b) ⟨b, rfl⟩ := by
    cases hc
    rfl
  have z30 := z33 (G.connectedComponentMk a) z43.symm (by simp [z43])
  simp only [z0, completeGraph_eq_top, top_adj] at z5 ⊢
  rw [← z30]
  exact z5

theorem q7 {G : SimpleGraph V} {a b t : V} (w : G.Walk a b)
    (ht : t ∈ w.support) : G.Reachable a t := by
  induction w with
  | nil =>
      simp at ht
      subst ht
      exact Reachable.rfl
  | cons h w ih =>
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Reachable.rfl
      · exact (Adj.reachable h).trans (ih ht)

theorem q8 {G : SimpleGraph V} {v u : V} {C : Set V} {m : ℕ}
    (z23 : G.Adj v u) (z18 : ∀ x ∈ C, ¬ G.Adj v x) (_huC : u ∉ C) (z22 : v ∉ C)
    (hf : IsInducedPathFrom (G.induce (insert u C)) ⟨u, by simp⟩ m) :
    IsInducedPathFrom G v (m + 1) := by
  obtain ⟨hm, f, hf0, hinj, hadj⟩ := hf
  let g : Fin (m + 1) → V := Fin.cases v (fun i ↦ (f i).1)
  have z8 : g 0 = v := rfl
  have z9 (i : Fin m) : g i.succ = (f i).1 := rfl
  have z46 : v ≠ u := G.ne_of_adj z23
  refine ⟨Nat.succ_pos _, g, z8, ?_, ?_⟩
  · intro i j z4
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
            rcases Set.mem_insert_iff.mp (f j).2 with z15 | z14
            · have z37 : f j = ⟨u, by simp⟩ := Subtype.ext z15
              have z21 : j = ⟨0, hm⟩ := hinj (z37.trans hf0.symm)
              have z19 : v = u := by
                rw [z8] at z4
                rw [z9, z21, hf0] at z4
                exact z4
              exact (z46 z19).elim
            · exact (z22 (by rw [z8, z9] at z4; exact z4.symm ▸ z14)).elim
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            rcases Set.mem_insert_iff.mp (f i).2 with z15 | z14
            · have z36 : f i = ⟨u, by simp⟩ := Subtype.ext z15
              have z16 : i = ⟨0, hm⟩ := hinj (z36.trans hf0.symm)
              have z19 : u = v := by
                rw [z8] at z4
                rw [z9, z16, hf0] at z4
                exact z4
              exact (z46 z19.symm).elim
            · exact (z22 (by rw [z8, z9] at z4; exact z4 ▸ z14)).elim
        | succ j =>
            exact congrArg Fin.succ (hinj (Subtype.ext (by simpa [z9] using z4)))
  · intro i j
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => simp [z8]
        | succ j =>
            constructor
            · intro h
              rcases Set.mem_insert_iff.mp (f j).2 with z15 | z14
              · have z37 : f j = ⟨u, by simp⟩ := Subtype.ext z15
                have z21 : j = ⟨0, hm⟩ := hinj (z37.trans hf0.symm)
                simp [z21]
              · exact (z18 _ z14 (by simpa [z8, z9] using h)).elim
            · intro h
              have z21 : j = ⟨0, hm⟩ := by
                apply Fin.ext
                rcases h with h | h
                · have z17 : (0 : ℕ) + 1 = j.val + 1 := by
                    simpa [Fin.val_zero, Fin.val_succ] using h
                  exact (Nat.add_right_cancel z17).symm
                · have z17 : j.val + 2 = 0 := by
                    simpa [Fin.val_zero, Fin.val_succ] using h
                  omega
              simpa [z8, z9, show f j = ⟨u, by simp⟩ from z21.symm ▸ hf0] using z23
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            constructor
            · intro h
              rcases Set.mem_insert_iff.mp (f i).2 with z15 | z14
              · have z36 : f i = ⟨u, by simp⟩ := Subtype.ext z15
                have z16 : i = ⟨0, hm⟩ := hinj (z36.trans hf0.symm)
                simp [z16]
              · exact (z18 _ z14 (by simpa [z8, z9] using h.symm)).elim
            · intro h
              have z16 : i = ⟨0, hm⟩ := by
                apply Fin.ext
                rcases h with h | h
                · have z17 : i.val + 2 = 0 := by
                    simpa [Fin.val_zero, Fin.val_succ] using h
                  omega
                · have z17 : (0 : ℕ) + 1 = i.val + 1 := by
                    simpa [Fin.val_zero, Fin.val_succ] using h
                  exact (Nat.add_right_cancel z17).symm
              simpa [z8, z9, show f i = ⟨u, by simp⟩ from z16.symm ▸ hf0] using z23.symm
        | succ j =>
            simpa [z9, induce_adj, Fin.val_succ] using hadj i j

theorem q9 {G : SimpleGraph V} {s : Set V} {a b : s}
    (w : (G.induce s).Walk a b) {t : V}
    (ht : t ∈ (w.map (Embedding.induce s).toHom).support) : t ∈ s := by
  have z35 := Walk.support_map (Embedding.induce s).toHom w
  rw [z35, List.mem_map] at ht
  obtain ⟨u, _, rfl⟩ := ht
  exact u.2

theorem q10 {G : SimpleGraph V} {s : Set V} {a b : V}
    (w : G.Walk a b) (ha : a ∈ s) (z24 : ∀ {x y}, G.Adj x y → (x ∈ s ↔ y ∈ s)) :
    ∀ x ∈ w.support, x ∈ s := by
  induction w with
  | nil =>
      intro x hx
      simp at hx
      subst hx
      exact ha
  | cons h w ih =>
      intro x hx
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih ((z24 h).mp ha) x hx

theorem q11 {G : SimpleGraph V} (u : V) :
    (G.induce ({u} : Set V)).Preconnected := by
  intro a b
  have ha : (a : V) = u := a.2
  have hb : (b : V) = u := b.2
  have z1 : a = b := Subtype.ext (ha.trans hb.symm)
  subst z1
  exact Reachable.rfl

theorem q12 (c : ℕ) :
    ∀ ℓ, 2 ≤ ℓ → ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      (∀ v, (G.induce (G.neighborSet v)).chromaticNumber ≤ c) →
      (∃ v, ¬ IsInducedPathFrom G v ℓ) →
      G.chromaticNumber ≤ (1 + (ℓ - 2) * c : ℕ) := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
    intro hℓ V _ _ G _ z12 hN ⟨v, hv⟩
    by_cases h3 : 3 ≤ ℓ
    · let N : Set V := G.neighborSet v
      let Far : Set V := {w | w ≠ v ∧ w ∉ N}
      let m : ℕ := 1 + (ℓ - 3) * c
      have z67 : ℓ - 2 = ℓ - 3 + 1 := by
        calc ℓ - 2 = (ℓ - 3 + 3) - 2 := by rw [Nat.sub_add_cancel h3]
          _ = ℓ - 3 + (3 - 2) := Nat.add_sub_assoc (by decide : 2 ≤ 3) _
          _ = ℓ - 3 + 1 := by simp
      have z31 : c + m = 1 + (ℓ - 2) * c := by
        simp only [m, z67]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have z57 : (G.induce Far).chromaticNumber ≤ (m : ℕ) := by
        rw [chromaticNumber_le_iff_colorable]
        refine q6 ?_
        intro x
        let GF := G.induce Far
        let C : Set V := {y | ∃ hy : y ∈ Far, GF.Reachable x ⟨y, hy⟩}
        have z82 : (x : V) ∈ C := ⟨x.2, Reachable.rfl⟩
        have z22 : v ∉ C := by
          intro h
          obtain ⟨hy, _⟩ := h
          exact hy.1 rfl
        have z45 : ∃ u ∈ N, ∃ y ∈ C, G.Adj u y := by
          by_contra hnone
          push_neg at hnone
          have z24 : ∀ {a b}, G.Adj a b → (a ∈ C ↔ b ∈ C) := by
            intro a b z1
            constructor
            · intro z25
              obtain ⟨haF, hra⟩ := z25
              have z61 : b ≠ v := by
                intro z74
                exact haF.2 (by simpa [N, z74] using z1.symm)
              have hbN : b ∉ N := fun hb ↦ hnone b hb a ⟨haF, hra⟩ z1.symm
              have hbFar : b ∈ Far := ⟨z61, hbN⟩
              have z40 : GF.Adj ⟨a, haF⟩ ⟨b, hbFar⟩ := by simpa [GF, induce_adj] using z1
              exact ⟨hbFar, hra.trans (Adj.reachable z40)⟩
            · intro z25
              obtain ⟨hbF, hrb⟩ := z25
              have z60 : a ≠ v := by
                intro z72
                exact hbF.2 (by simpa [N, z72] using z1)
              have haN : a ∉ N := fun hNa ↦ hnone a hNa b ⟨hbF, hrb⟩ z1
              have haFar : a ∈ Far := ⟨z60, haN⟩
              have z40 : GF.Adj ⟨b, hbF⟩ ⟨a, haFar⟩ := by simpa [GF, induce_adj] using z1.symm
              exact ⟨haFar, hrb.trans (Adj.reachable z40)⟩
          obtain ⟨w⟩ := z12.preconnected (x : V) v
          exact z22 (q10 w z82 z24 v w.end_mem_support)
        obtain ⟨u, huN, y, hyC, huy⟩ := z45
        have z80 : u ∉ C := by
          intro hu
          obtain ⟨hy, _⟩ := hu
          exact hy.2 huN
        have z23 : G.Adj v u := by simpa [N] using huN
        have z48 : (G.induce C).Preconnected := by
          intro p q
          obtain ⟨pF, hp⟩ := p.2
          obtain ⟨qF, hq⟩ := q.2
          refine (hp.symm.trans hq).elim fun w ↦ ?_
          have z68 : ∀ t ∈ (w.map (Embedding.induce Far).toHom).support, t ∈ C := by
            intro t ht
            have z89 := q9 w ht
            have z35 := Walk.support_map (Embedding.induce Far).toHom w
            rw [z35, List.mem_map] at ht
            obtain ⟨s, hs, rfl⟩ := ht
            exact ⟨s.2, hp.trans (q7 w hs)⟩
          exact ⟨(w.map (Embedding.induce Far).toHom).induce C z68⟩
        have z32 : (G.induce (insert u C)).Connected := by
          rw [Set.insert_eq]
          exact G.connected_induce_union (q11 u) z48
            (Set.mem_singleton _) hyC huy
        have z70 : ∀ w : ↑(insert u C),
            ((G.induce (insert u C)).induce
              ((G.induce (insert u C)).neighborSet w)).chromaticNumber ≤ c := by
          intro w
          let G' := G.induce (insert u C)
          let φ : (G'.induce (G'.neighborSet w)) →g G.induce (G.neighborSet w.1) := {
            toFun := fun z ↦ ⟨z.1.1, z.2⟩
            map_rel' := fun {_ _} h ↦ h }
          exact (chromaticNumber_mono_of_hom φ).trans (hN w.1)
        have z77 : ¬ IsInducedPathFrom (G.induce (insert u C)) ⟨u, by simp⟩ (ℓ - 1) := by
          intro z52
          apply hv
          have z18 : ∀ z ∈ C, ¬ G.Adj v z := by
            intro z hz
            obtain ⟨z84, _⟩ := hz
            simpa [N] using z84.2
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] using
            q8 z23 z18 z80 z22 z52
        have z50 := ih (ℓ - 1) (by omega) (by omega) (G.induce (insert u C)) z32 z70
          ⟨⟨u, by simp⟩, z77⟩
        have z65 : 1 + ((ℓ - 1) - 2) * c ≤ m := by
          have : (ℓ - 1) - 2 = ℓ - 3 := by rw [Nat.sub_sub]
          simp [m, this]
        have z51 : (GF.induce {w | GF.Reachable x w}).chromaticNumber ≤
            (G.induce (insert u C)).chromaticNumber := by
          let φ : (GF.induce {w | GF.Reachable x w}) →g G.induce (insert u C) := {
            toFun := fun p ↦ ⟨p.1.1, Or.inr ⟨p.1.2, p.2⟩⟩
            map_rel' := fun {_ _} h ↦ by simpa [GF, induce_adj] using h }
          exact chromaticNumber_mono_of_hom φ
        exact chromaticNumber_le_iff_colorable.mp
          (z51.trans (z50.trans (by exact_mod_cast z65)))
      obtain ⟨z2⟩ := chromaticNumber_le_iff_colorable.mp (hN v)
      obtain ⟨z10⟩ := chromaticNumber_le_iff_colorable.mp z57
      rw [z31.symm, chromaticNumber_le_iff_colorable]
      let z0 : V → Fin (c + m) := fun z ↦
        if hz : z = v then ⟨c, by simp [m]⟩
        else if hzN : z ∈ N then ⟨z2 ⟨z, hzN⟩, by have := (z2 ⟨z, hzN⟩).isLt; omega⟩
        else ⟨c + (z10 ⟨z, ⟨hz, hzN⟩⟩).1, by
          have := (z10 ⟨z, ⟨hz, hzN⟩⟩).isLt
          omega⟩
      refine ⟨⟨z0, ?_⟩⟩
      intro a b z1
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact (G.ne_of_adj z1 (ha.trans hb.symm)).elim
      · have hbN : b ∈ N := by simpa [N, ha] using z1
        exact Fin.ne_of_val_ne (by
          have z87 : (z0 a : ℕ) = c := by simp [z0, ha, m]
          have z20 : (z0 b : ℕ) = z2 ⟨b, hbN⟩ := by simp [z0, hb, hbN]
          have z27 := (z2 ⟨b, hbN⟩).isLt
          omega)
      · have haN : a ∈ N := by simpa [N, hb] using z1.symm
        exact Fin.ne_of_val_ne (by
          have z26 : (z0 a : ℕ) = z2 ⟨a, haN⟩ := by simp [z0, ha, haN]
          have z20 : (z0 b : ℕ) = c := by simp [z0, hb, m]
          have z27 := (z2 ⟨a, haN⟩).isLt
          omega)
      · by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N
        · have z5 := z2.valid (show (G.induce N).Adj ⟨a, haN⟩ ⟨b, hbN⟩ by
            simpa [induce_adj] using z1)
          exact Fin.ne_of_val_ne (by
            have z26 : (z0 a : ℕ) = z2 ⟨a, haN⟩ := by simp [z0, ha, haN]
            have z20 : (z0 b : ℕ) = z2 ⟨b, hbN⟩ := by simp [z0, hb, hbN]
            omega)
        · exact Fin.ne_of_val_ne (by
            have z26 : (z0 a : ℕ) = z2 ⟨a, haN⟩ := by simp [z0, ha, haN]
            have z20 : (z0 b : ℕ) = c + z10 ⟨b, ⟨hb, hbN⟩⟩ := by simp [z0, hb, hbN]
            have z27 := (z2 ⟨a, haN⟩).isLt
            omega)
        · exact Fin.ne_of_val_ne (by
            have z26 : (z0 a : ℕ) = c + z10 ⟨a, ⟨ha, haN⟩⟩ := by simp [z0, ha, haN]
            have z20 : (z0 b : ℕ) = z2 ⟨b, hbN⟩ := by simp [z0, hb, hbN]
            have z27 := (z2 ⟨b, hbN⟩).isLt
            omega)
        · have z5 := z10.valid (show (G.induce Far).Adj ⟨a, ⟨ha, haN⟩⟩ ⟨b, ⟨hb, hbN⟩⟩ by
            simpa [induce_adj] using z1)
          exact Fin.ne_of_val_ne (by
            have z26 : (z0 a : ℕ) = c + z10 ⟨a, ⟨ha, haN⟩⟩ := by simp [z0, ha, haN]
            have z20 : (z0 b : ℕ) = c + z10 ⟨b, ⟨hb, hbN⟩⟩ := by simp [z0, hb, hbN]
            omega)
    · have hℓ2 : ℓ = 2 := by omega
      subst hℓ2
      have z62 : G = ⊥ := by
        have z41 : ∀ u, ¬ G.Adj v u := by
          intro u hu
          apply hv
          have z5 : v ≠ u := G.ne_of_adj hu
          let f : Fin 2 → V := fun i ↦ if i.val = 0 then v else u
          refine ⟨by decide, f, by simp [f], ?_, ?_⟩
          · intro i j z4
            fin_cases i <;> fin_cases j <;> simp [f] at z4 ⊢ <;>
              first | rfl | exact (z5 z4).elim | exact (z5 z4.symm).elim
          · intro i j
            fin_cases i <;> fin_cases j <;> simp [f, hu, hu.symm, z5, z5.symm]
        ext a b
        simp only [bot_adj, iff_false]
        intro z1
        have ha : a = v := by
          obtain ⟨w⟩ := z12.preconnected v a
          cases w with
          | nil => rfl
          | @cons _ u _ h _ => exact (z41 u h).elim
        have hb : b = v := by
          obtain ⟨w⟩ := z12.preconnected v b
          cases w with
          | nil => rfl
          | @cons _ u _ h _ => exact (z41 u h).elim
        exact G.ne_of_adj z1 (ha.trans hb.symm)
      rw [show (1 + (2 - 2) * c : ℕ) = 1 by simp, chromaticNumber_le_iff_colorable,
        colorable_one_iff]
      exact z62

theorem chi_le_all (t : ℕ) (ht : 2 ≤ t) :
    ∀ k, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.cliqueNum ≤ k → ¬ IsIndContained (pathGraph t) G →
        G.chromaticNumber ≤ gyarfas t k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ G _ hk z7
    cases k with
    | zero =>
        have z34 : IsEmpty V := by
          constructor
          intro v
          have h1 : 1 ≤ G.cliqueNum := by
            have hc : G.IsClique ({v} : Finset V) := IsClique.of_subsingleton (by simp)
            simpa using hc.card_le_cliqueNum
          omega
        rw [chromaticNumber_le_iff_colorable, gyarfas]
        exact ⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩⟩
    | succ k =>
        have z49 : ∀ v, (G.induce (G.neighborSet v)).chromaticNumber ≤ gyarfas t k := by
          intro v
          have z39 : ¬ IsIndContained (pathGraph t) (G.induce (G.neighborSet v)) := by
            intro ⟨f⟩
            exact z7 ⟨Embedding.comp (Embedding.induce _) f⟩
          have z76 : (G.induce (G.neighborSet v)).cliqueNum ≤ k := by
            classical
            obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
            let z29 := s.map (⟨Subtype.val, Subtype.val_injective⟩ : _ ↪ V)
            have z55 : G.IsNClique (G.induce (G.neighborSet v)).cliqueNum z29 :=
              (isNClique_induce_iff _ _ _).1 hs
            have z54 : v ∉ z29 := by
              intro h
              obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp h
              exact (G.ne_of_adj x.2 hxv.symm).elim
            have z75 : G.IsClique (insert v z29 : Finset V) := by
              intro a ha b hb z5
              simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact (z5 (ha.trans hb.symm)).elim
              · rw [ha]
                obtain ⟨x, _, hxb⟩ := Finset.mem_map.mp hb
                exact hxb ▸ x.2
              · rw [hb]
                obtain ⟨x, _, hxa⟩ := Finset.mem_map.mp ha
                exact hxa ▸ x.2.symm
              · exact z55.isClique ha hb z5
            have z86 : (insert v z29).card =
                (G.induce (G.neighborSet v)).cliqueNum + 1 := by
              rw [Finset.card_insert_of_notMem z54, z55.card_eq]
            have := z75.card_le_cliqueNum
            omega
          exact ih k (by omega) _ z76 z39
        rw [q2]
        rw [chromaticNumber_le_iff_colorable]
        refine q6 ?_
        intro v
        have z12 : (G.induce {w | G.Reachable v w}).Connected := by
          haveI : Nonempty {w | G.Reachable v w} := ⟨⟨v, Reachable.rfl⟩⟩
          exact ⟨fun a b ↦ (a.2.symm.trans b.2).elim fun w ↦
            ⟨w.induce _ (fun t ht ↦ a.2.trans (q7 w ht))⟩⟩
        have z38 : ¬ IsIndContained (pathGraph t)
            (G.induce {w | G.Reachable v w}) := by
          intro ⟨f⟩
          exact z7 ⟨Embedding.comp (Embedding.induce _) f⟩
        have z69 : ∀ w, ((G.induce {w | G.Reachable v w}).induce
            ((G.induce {w | G.Reachable v w}).neighborSet w)).chromaticNumber ≤
            gyarfas t k := by
          intro w
          let GC := G.induce {w | G.Reachable v w}
          let φ : (GC.induce (GC.neighborSet w)) →g G.induce (G.neighborSet w.1) := {
            toFun := fun z ↦ ⟨z.1.1, z.2⟩
            map_rel' := fun {_ _} h ↦ h }
          exact (chromaticNumber_mono_of_hom φ).trans (z49 w.1)
        have z63 := q12 (gyarfas t k) t (by omega)
          (G.induce {w | G.Reachable v w}) z12 z69
          ⟨⟨v, Reachable.rfl⟩, q4 z38 _⟩
        refine chromaticNumber_le_iff_colorable.mp ?_
        convert z63 using 1

end OMA

theorem OMA.path_chi (n : ℕ) :
    ∃ f : ℕ → ℕ, GyarfasSumnerConjecture.IsChiBoundedBy (pathGraph n) f := by
  classical
  by_cases hn : 2 ≤ n
  · refine ⟨OMA.gyarfas n, ?_⟩
    intro V _ _ G _ z7
    simpa using OMA.chi_le_all n hn G.cliqueNum G (le_rfl) z7
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro V _ _ G _ z7
    have z44 : n = 0 ∨ n = 1 := by omega
    have z13 : IsIndContained (pathGraph n) G ∨ IsEmpty V := by
      rcases z44 with rfl | rfl
      · left
        exact ⟨⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩⟩
      · by_cases hV : Nonempty V
        · left
          inhabit V
          exact ⟨⟨⟨fun _ ↦ default, by intro i j _; fin_cases i; fin_cases j; rfl⟩,
            fun {i j} ↦ by fin_cases i; fin_cases j; simp [pathGraph_adj]⟩⟩
        · right
          exact not_nonempty_iff.mp hV
    rcases z13 with z13 | z34
    · exact (z7 z13).elim
    · rw [chromaticNumber_le_iff_colorable]
      exact ⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩⟩


namespace TreePath

variable {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]

lemma q13 (hd : ∀ w, T.degree w ≤ 2) {x a b c : W} (ha : T.Adj x a) (hb : T.Adj x b)
    (hc : T.Adj x c) (z1 : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have h3 : 2 < (T.neighborFinset x).card :=
    Finset.two_lt_card_iff.mpr ⟨a, b, c, (T.mem_neighborFinset x a).mpr ha,
      (T.mem_neighborFinset x b).mpr hb, (T.mem_neighborFinset x c).mpr hc, z1, hac, hbc⟩
  have h2 := hd x
  rw [← T.card_neighborFinset_eq_degree] at h2
  omega

theorem tree_path (hT : T.IsTree) (hd : ∀ w, T.degree w ≤ 2) : ∃ m, T.IsIndContained (pathGraph m) := by
  classical
  obtain ⟨w0⟩ := hT.isConnected.nonempty
  let P : ℕ → Prop := fun L => ∃ u v : W, ∃ p : T.Walk u v, p.IsPath ∧ p.length = L
  have P0 : P 0 := ⟨w0, w0, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨u, v, p, hp, z78⟩ : P (Nat.findGreatest P (Fintype.card W)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) P0
  set L := Nat.findGreatest P (Fintype.card W) with hLdef
  have z42 : ∀ {a b : W} (q : T.Walk a b), q.IsPath → q.length ≤ L := fun q hq =>
    Nat.le_findGreatest hq.length_lt.le ⟨_, _, q, hq, rfl⟩
  have z3 : ∀ k, k < L → T.Adj (p.getVert k) (p.getVert (k + 1)) :=
    fun k hk => p.adj_getVert_succ (by omega)
  have z6 : ∀ k l, k ≤ L → l ≤ L → p.getVert k = p.getVert l → k = l :=
    fun k l hk hl h => hp.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) h
  have z59 : ∀ w, w ∈ p.support := by
    intro w
    by_contra hw
    obtain ⟨d, -, hdS, hdN⟩ := (hT.isConnected.preconnected u w).some.exists_boundary_dart
      {x | x ∈ p.support} p.start_mem_support hw
    have z47 : T.Adj d.toProd.1 d.toProd.2 := d.adj
    have z28 : d.toProd.2 ∉ p.support := hdN
    obtain ⟨i, hix, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp hdS
    by_cases z16 : i = 0
    · rw [z16, Walk.getVert_zero] at hix
      have z83 : T.Adj d.toProd.2 u := by rw [hix]; exact z47.symm
      have hq := (Walk.cons_isPath_iff z83 p).mpr ⟨hp, z28⟩
      have := z42 _ hq
      simp only [Walk.length_cons] at this
      omega
    by_cases hiL' : i = L
    · rw [hiL', ← z78, Walk.getVert_length] at hix
      have z81 : T.Adj v d.toProd.2 := by rw [hix]; exact z47
      have hq := hp.concat z28 z81
      have := z42 _ hq
      simp only [Walk.length_concat] at this
      omega
    have h1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have := z3 (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have h2 := z3 i (by omega)
    rw [hix] at h1 h2
    refine q13 hd h1 h2 z47 ?_ ?_ ?_
    · intro e; have := z6 _ _ (by omega) (by omega) e; omega
    · intro e; exact z28 (e ▸ p.getVert_mem_support _)
    · intro e; exact z28 (e ▸ p.getVert_mem_support _)
  have z56 : ∀ a b : ℕ, a ≤ L → b ≤ L → a + 2 ≤ b →
      T.Adj (p.getVert a) (p.getVert b) → False := by
    intro a b ha hb z1 h
    by_cases ha0 : 0 < a
    · have h1 : T.Adj (p.getVert a) (p.getVert (a - 1)) := by
        have := z3 (a - 1) (by omega)
        rw [Nat.sub_add_cancel ha0] at this
        exact this.symm
      have h2 := z3 a (by omega)
      refine q13 hd h1 h2 h ?_ ?_ ?_
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
    by_cases hbL : b < L
    · have h1 : T.Adj (p.getVert b) (p.getVert (b - 1)) := by
        have := z3 (b - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.symm
      have h2 := z3 b hbL
      refine q13 hd h1 h2 h.symm ?_ ?_ ?_
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
      · intro e; have := z6 _ _ (by omega) (by omega) e; omega
    have z71 : a = 0 := by omega
    have z73 : b = p.length := by omega
    rw [z71, z73, Walk.getVert_zero, Walk.getVert_length] at h
    have z79 := (hT.IsAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ (Path.singleton h)
    have hl := congrArg (fun q : T.Path u v => q.1.length) z79
    simp only [Path.singleton, Walk.length_cons, Walk.length_nil] at hl
    omega
  let f : Fin (L + 1) → W := fun i => p.getVert i
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (z6 _ _ (by omega) (by omega) h)
  have z53 : Function.Surjective f := fun w => by
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp (z59 w)
    exact ⟨⟨n, by omega⟩, hn⟩
  have hadj : ∀ i j : Fin (L + 1), T.Adj (f i) (f j) ↔ (pathGraph (L + 1)).Adj i j := by
    intro i j
    rw [pathGraph_adj]
    constructor
    · intro h
      by_contra z5
      have z4 : (i : ℕ) ≠ j := fun e => h.ne (by simp only [f]; rw [e])
      rcases lt_or_gt_of_ne z4 with z27 | z88
      · exact z56 i j (by omega) (by omega) (by omega) h
      · exact z56 j i (by omega) (by omega) (by omega) h.symm
    · rintro (h | h)
      · have := z3 i (by omega)
        simp only [f]
        rw [← h]
        exact this
      · have := z3 j (by omega)
        simp only [f]
        rw [← h]
        exact this.symm
  let e := Equiv.ofBijective f ⟨hinj, z53⟩
  let z85 : pathGraph (L + 1) ≃g T := ⟨e, fun {i j} => hadj i j⟩
  exact ⟨L + 1, ⟨z85.symm.toEmbedding⟩⟩

end TreePath

theorem OMA.solution : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H2 := by
  intro W _ _ T _ hT hd
  obtain ⟨m, hm⟩ := TreePath.tree_path hT hd
  obtain ⟨f, hf⟩ := OMA.path_chi m
  refine ⟨f, ?_⟩
  intro V _ _ G _ hG
  exact hf G (fun hP => hG (hm.trans hP))
