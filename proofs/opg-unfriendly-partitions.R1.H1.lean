import OMAReductions.R_opg_unfriendly_partitions_R1

-- Credit: @dogaozden

open OMA.S_opg_unfriendly_partitions

theorem OMA.R_opg_unfriendly_partitions_R1.H1_holds : OMA.R_opg_unfriendly_partitions_R1.H1 := by
  intro V _ _ G hE
  classical
  have hS : {x : V | ∃ e ∈ G.edgeSet, x ∈ e}.Finite := by
    have h : {x : V | ∃ e ∈ G.edgeSet, x ∈ e} = ⋃ e ∈ G.edgeSet, {x | x ∈ e} := by
      ext x
      simp
    rw [h]
    refine hE.biUnion fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => exact (Set.toFinite ({a, b} : Set V)).subset (fun x hx => by simpa [Sym2.mem_iff] using hx)
  have hP : {p : V × V | G.Adj p.1 p.2}.Finite := by
    refine (hS.prod hS).subset ?_
    rintro ⟨a, b⟩ hab
    exact ⟨⟨s(a, b), hab, Sym2.mem_mk_left a b⟩, ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩⟩
  set P : Finset (V × V) := hP.toFinset with hPdef
  have hmemP : ∀ p : V × V, p ∈ P ↔ G.Adj p.1 p.2 := fun p => by simp [P]
  let ind : (V → Bool) → V × V → ℕ := fun c p => if c p.1 = c p.2 then 1 else 0
  let mono : (V → Bool) → ℕ := fun c => ∑ p ∈ P, ind c p
  have hex : ∃ k : ℕ, ∃ c : V → Bool, mono c = k := ⟨_, fun _ => true, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', mono c ≤ mono c' := fun c' => hc ▸ Nat.find_min' hex ⟨c', rfl⟩
  refine ⟨c, fun v => ?_⟩
  set Nv : Finset V := (P.filter (fun p => p.1 = v)).image Prod.snd with hNvdef
  have hNv : ∀ w, w ∈ Nv ↔ G.Adj v w := by
    intro w
    simp only [Nv, Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
      exact hab
    · intro h
      exact ⟨v, w, ⟨h, rfl⟩, rfl⟩
  have e1 : Cardinal.mk {w // G.Adj v w ∧ c w = c v} = ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  have e2 : Cardinal.mk {w // G.Adj v w ∧ c w ≠ c v} = ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  rw [e1, e2]
  have hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card := by
    by_contra hlt
    push_neg at hlt
    let c' : V → Bool := Function.update c v (!c v)
    let g : V → ℤ := fun w => (if c w ≠ c v then 1 else 0) - (if c w = c v then 1 else 0)
    have hgsum : ∑ w ∈ Nv, g w =
        ((Nv.filter (fun w => c w ≠ c v)).card : ℤ) - (Nv.filter (fun w => c w = c v)).card := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole]
    have hdiff : ∀ p ∈ P, ((ind c' p : ℕ) : ℤ) - ind c p =
        (if p.1 = v then g p.2 else 0) + (if p.2 = v then g p.1 else 0) := by
      rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (hmemP _).1 hp
      have hne : a ≠ b := G.ne_of_adj hab
      simp only [ind, c', g, Function.update_apply]
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hne.symm
        simp only [hb, if_true, if_false]
        cases c a <;> cases c b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [ha, if_true, if_false]
          cases c a <;> cases c b <;> simp
        · simp [ha, hb]
    have hsum1 : ∑ p ∈ P, (if p.1 = v then g p.2 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter, hNvdef, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have hsum2 : ∑ p ∈ P, (if p.2 = v then g p.1 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter]
      have himg : Nv = (P.filter (fun p => p.2 = v)).image Prod.fst := by
        ext w
        rw [hNv]
        simp only [Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
        constructor
        · intro h
          exact ⟨w, v, ⟨h.symm, rfl⟩, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
          exact hab.symm
      rw [himg, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have key : ((mono c' : ℕ) : ℤ) - mono c = 2 * ∑ w ∈ Nv, g w := by
      simp only [mono]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    have := hmin c'
    rw [hgsum] at key
    omega
  exact_mod_cast hle
