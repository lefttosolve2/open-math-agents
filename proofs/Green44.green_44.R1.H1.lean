import OMAReductions.R_Green44_green_44_R1

-- Credit: @Oceanswave
/-! `ZMod.val` non-dependent residue-set transport bridge (`Green44.green_44.R1.H1`). -/

theorem OMA.solution : OMA.R_Green44_green_44_R1.H1 := by
  intro h2 N p A
  dsimp only
  intro hp hmono hN hcard
  have hne : ∀ i : Fin 1000, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  let R : Fin 1000 → Finset ℕ := fun i => (A i).image ZMod.val
  have hstep : ∀ i : Fin 999, p i.castSucc < p i.succ := fun i => hmono (Fin.castSucc_lt_succ)
  have hR_lt : ∀ i, ∀ r ∈ R i, r < p i := by
    intro i r hr
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
    have : NeZero (p i) := hne i
    exact ZMod.val_lt z
  have hR_card : ∀ i, (R i).card = p i / 2 := by
    intro i
    have : NeZero (p i) := hne i
    rw [Finset.card_image_of_injective _ (ZMod.val_injective (p i)), hcard i]
  have hfilt_eq : (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i) =
      (Finset.Icc 1 N).filter (fun x => ∀ i, x % p i ∉ R i) := by
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    have : NeZero (p i) := hne i
    refine not_congr ?_
    constructor
    · intro hx
      rw [← ZMod.val_natCast (n := p i) x]
      exact Finset.mem_image_of_mem ZMod.val hx
    · intro hx
      obtain ⟨z, hz, hval⟩ := Finset.mem_image.mp hx
      rw [← ZMod.val_natCast (n := p i) x] at hval
      have heq : z = (x : ZMod (p i)) := ZMod.val_injective (p i) hval
      rwa [← heq]
  rw [hfilt_eq]
  exact h2 N p R hp hstep hN hR_lt hR_card
