import OMAStatements.S_mo_38044

open OMA.S_mo_38044

private abbrev Labelled (k n r : ℕ) :=
  (s : Partition k n r) × (Quotient s.val ≃ Fin n)

private def assign {k n r : ℕ} : Labelled k n r → Assignments k n r
  | ⟨s,e⟩ => ⟨fun x => e (Quotient.mk s.val x), by
      intro b
      obtain ⟨x,hx⟩ := Quotient.exists_rep (e.symm b)
      have hb : e (Quotient.mk s.val x) = b := by rw [hx, e.apply_symm_apply]
      have hrel (y : Fin k) : s.val.r y x ↔ e (Quotient.mk s.val y) = b := by
        rw [← hb, e.injective.eq_iff, Quotient.eq]
      exact (s.property.2 x).trans_eq (Nat.card_congr (Equiv.subtypeEquivRight hrel))⟩

private theorem bij {k n r : ℕ} (hr : 0 < r) : Function.Bijective (@assign k n r) := by
  classical
  constructor
  · rintro ⟨⟨s,hs⟩,e⟩ ⟨⟨t,ht⟩,d⟩ heq
    have h (x : Fin k) : e (Quotient.mk s x) = d (Quotient.mk t x) :=
      congrFun (congrArg Subtype.val heq) x
    have he : s = t := by
      ext x y
      rw [← @Quotient.eq _ s, ← e.injective.eq_iff, h, h, d.injective.eq_iff, Quotient.eq]
    subst t
    have hed : e = d := by
      apply Equiv.ext
      intro q
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      exact h x
    subst d
    rfl
  · rintro ⟨f,hf⟩
    have hsur : Function.Surjective f := by
      intro b
      obtain ⟨⟨x,hx⟩⟩ := Nat.card_pos_iff.mp (hr.trans_le (hf b)) |>.1
      exact ⟨x,hx⟩
    let s := Setoid.ker f
    let e : Quotient s ≃ Fin n := Equiv.ofBijective (Quotient.lift f (fun _ _ h => h))
      ⟨by
         intro x y
         induction x using Quotient.inductionOn with
         | _ x =>
           induction y using Quotient.inductionOn with
           | _ y => exact fun hxy => @Quotient.sound _ s x y hxy
       , by
         intro b
         obtain ⟨x,hx⟩ := hsur b
         exact ⟨Quotient.mk s x,hx⟩⟩
    have hc : Nat.card (Quotient s) = n := by simpa using Nat.card_congr e
    exact ⟨⟨⟨s,hc,fun x => hf (f x)⟩,e⟩,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_38044.main := by
  classical
  refine ⟨fun k n r => Nat.card (Partition k n r), fun k n r hr => ⟨rfl, ?_⟩⟩
  letI : Finite (Setoid (Fin k)) :=
    Finite.of_injective (fun s : Setoid (Fin k) => s.r) (fun s t h => Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  letI : Fintype (Partition k n r) := Fintype.ofFinite _
  let e := Equiv.ofBijective (@assign k n r) (bij hr)
  rw [← Nat.card_congr e]
  change _ = Nat.card ((s : Partition k n r) × (Quotient s.val ≃ Fin n)) / _
  rw [Nat.card_sigma]
  have h (s : Partition k n r) : Nat.card (Quotient s.val ≃ Fin n) = n.factorial := by
    let d := Classical.choice (Finite.card_eq.mp (by simpa using s.property.1) :
      Nonempty (Quotient s.val ≃ Fin n))
    rw [Nat.card_congr (Equiv.equivCongr d (Equiv.refl _))]
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  simp_rw [h]
  simp [Nat.factorial_pos]
