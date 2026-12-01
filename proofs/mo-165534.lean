import OMAStatements.S_mo_165534

open Set OMA.S_mo_165534

private theorem avoid {n : ℕ} (W : Finset (Point n))
    (hne : ∀ w ∈ W, w ≠ 0) : ∃ v : Point n, ∀ w ∈ W, v ⬝ᵥ w ≠ 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a W _ ih =>
    have ha : a ≠ 0 := hne a (Finset.mem_insert_self _ _)
    obtain ⟨v, hv⟩ := ih (fun w hw => hne w (Finset.mem_insert_of_mem hw))
    by_cases hva : v ⬝ᵥ a = 0
    · let bad := insert 0 (W.image (fun w => -(v ⬝ᵥ w) / (a ⬝ᵥ w)))
      obtain ⟨t, ht⟩ := Finset.exists_notMem bad
      have ht0 : t ≠ 0 := fun he => ht (he ▸ Finset.mem_insert_self _ _)
      refine ⟨v + t • a, ?_⟩
      intro w hw
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [hva, zero_add]
        exact mul_ne_zero ht0 (fun hz => ha (dotProduct_self_eq_zero.mp hz))
      · intro hz
        by_cases haw : a ⬝ᵥ w = 0
        · exact hv w hw (by simpa [haw] using hz)
        · have he : t = -(v ⬝ᵥ w) / (a ⬝ᵥ w) := (eq_div_iff haw).mpr (by linarith)
          exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hw, he.symm⟩))
    · exact ⟨v, fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hva) (hv w)⟩

theorem OMA.solution : type_of% @OMA.S_mo_165534.main := by
  constructor
  · intro n S hS
    let G : Set (Point n) := {x | ∀ i, x i ∈ coordinate i S}
    have hG : G.Finite := Set.Finite.pi' (fun i => by
      unfold coordinate
      exact hS.image (fun x => x i))
    let W : Set (Point n) := ((fun p : Point n × Point n => p.1 - p.2) '' (G ×ˢ G)) \ {0}
    have hW : W.Finite := ((hG.prod hG).image (fun p => p.1 - p.2)).sdiff
    obtain ⟨v, hv⟩ := avoid hW.toFinset (by
      intro w hw hz
      exact (hW.mem_toFinset.mp hw).2 (mem_singleton_iff.mpr hz))
    have inject : Set.InjOn (fun x => v ⬝ᵥ x) G := by
      intro x hx y hy he
      change v ⬝ᵥ x = v ⬝ᵥ y at he
      by_contra hne
      have hw : x - y ∈ W :=
        ⟨⟨(x,y), ⟨hx, hy⟩, rfl⟩, by simpa only [mem_singleton_iff] using sub_ne_zero.mpr hne⟩
      exact hv (x-y) (hW.mem_toFinset.mpr hw) (by rw [dotProduct_sub, he, sub_self])
    refine ⟨v, fun T hc hp => ?_⟩
    have hSG : S ⊆ G := fun x hx i => ⟨x, hx, rfl⟩
    have hTG : T ⊆ G := fun x hx i => by
      rw [hc i]
      exact ⟨x, hx, rfl⟩
    apply Subset.antisymm
    · intro x hx
      have h : v ⬝ᵥ x ∈ project v S := ⟨x, hx, rfl⟩
      rw [hp] at h
      obtain ⟨y, hy, he⟩ := h
      exact inject (hTG hy) (hSG hx) he ▸ hy
    · intro x hx
      have h : v ⬝ᵥ x ∈ project v T := ⟨x, hx, rfl⟩
      rw [← hp] at h
      obtain ⟨y, hy, he⟩ := h
      exact inject (hSG hy) (hTG hx) he ▸ hy
  · intro n N V hV S T hS hT hProj
    classical
    have sub (A B : Finset (Point n)) (hB : B.card = N)
        (hP : ∀ v ∈ V, project v A = project v B) : A ⊆ B := by
      intro x hx
      by_contra hxB
      let e := B.equivFinOfCardEq hB
      let w (i : Fin N) : Point n := x - (e.symm i).val
      have hw (i) : w i ≠ 0 := by
        exact sub_ne_zero.mpr (fun h => hxB (h ▸ (e.symm i).property))
      obtain ⟨v, hv, hvw⟩ := hV w hw
      have hp : v ⬝ᵥ x ∈ project v A := ⟨x, hx, rfl⟩
      rw [hP v hv] at hp
      obtain ⟨y, hy, he⟩ := hp
      let i := e ⟨y, hy⟩
      have eqY : (e.symm i).val = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
      apply hvw i
      change v ⬝ᵥ (x - (e.symm i).val) = 0
      change v ⬝ᵥ y = v ⬝ᵥ x at he
      rw [eqY, dotProduct_sub, he, sub_self]
    exact Finset.Subset.antisymm (sub S T hT hProj) (sub T S hS (fun v hv => (hProj v hv).symm))
