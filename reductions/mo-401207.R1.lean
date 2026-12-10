import OMAStatements.S_mo_401207

-- Reduction mo-401207.R1 of Uniform word problem in finitely presented simple groups
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/401207 (triviality formulation)

namespace OMA.R_mo_401207_R1

open OMA.S_mo_401207

/-- A semidecision procedure for nontriviality on the promised presentations. -/
def H1 : Prop :=
  ∃ test : (ℕ × List (List (ℕ × Bool))) → ℕ → Bool, Computable₂ test ∧
    ∀ (n : ℕ) (R : List (Word n)),
      (Subsingleton (PresentedGroup (relatorSet R)) ∨
        IsSimpleGroup (PresentedGroup (relatorSet R))) →
      ((∃ t, test (n, R.map encodeWord) t = true) ↔
        Nontrivial (PresentedGroup (relatorSet R)))

/-- A semidecision procedure for triviality of arbitrary finite presentations. -/
def H2 : Prop :=
  ∃ test : (ℕ × List (List (ℕ × Bool))) → ℕ → Bool, Computable₂ test ∧
    ∀ (n : ℕ) (R : List (Word n)),
      (∃ t, test (n, R.map encodeWord) t = true) ↔
        Subsingleton (PresentedGroup (relatorSet R))

/-- In a nontrivial simple presentation, adjoining a relator gives a nontrivial quotient
exactly when the relator already represents the identity. -/
theorem augmented_simple_or_trivial {n : ℕ} (R : List (Word n)) (w : Word n)
    (simple : IsSimpleGroup (PresentedGroup (relatorSet R))) :
    (Subsingleton (PresentedGroup (relatorSet (w :: R))) ∨
      IsSimpleGroup (PresentedGroup (relatorSet (w :: R)))) ∧
    (Nontrivial (PresentedGroup (relatorSet (w :: R))) ↔
      PresentedGroup.mk (relatorSet R) (FreeGroup.mk w) = 1) := by
  let _ := simple
  let S := relatorSet R
  let T := relatorSet (w :: R)
  let g := FreeGroup.mk w
  have hg : g ∈ T := ⟨w, List.mem_cons_self, rfl⟩
  have hST : S ⊆ T := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩
  by_cases hw : PresentedGroup.mk S g = 1
  · have hTS : Subgroup.normalClosure T ≤ Subgroup.normalClosure S := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨r, hr, rfl⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact PresentedGroup.mk_eq_one_iff.mp hw
      · exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    have he : Subgroup.normalClosure T = Subgroup.normalClosure S :=
      le_antisymm hTS (Subgroup.normalClosure_mono hST)
    have hs : IsSimpleGroup (PresentedGroup T) := by
      let _ : IsSimpleGroup (FreeGroup (Fin n) ⧸ Subgroup.normalClosure S) := simple
      exact (QuotientGroup.quotientMulEquivOfEq he).isSimpleGroup
    exact ⟨Or.inr hs, fun _ => hw, fun _ => hs.toNontrivial⟩
  · let π : PresentedGroup S →* PresentedGroup T :=
      PresentedGroup.map (MonoidHom.id _) hST
    have hπ (x : FreeGroup (Fin n)) : π (PresentedGroup.mk S x) = PresentedGroup.mk T x := rfl
    have hker : PresentedGroup.mk S g ∈ π.ker :=
      MonoidHom.mem_ker.mpr ((hπ g).trans (PresentedGroup.one_of_mem hg))
    have htop : π.ker = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top (H := π.ker) inferInstance).resolve_left
      (fun h => hw (Subgroup.mem_bot.mp (h ▸ hker)))
    have hone (a : PresentedGroup T) : a = 1 := by
      rcases PresentedGroup.mk_surjective T a with ⟨x, rfl⟩
      rw [← hπ x]
      exact MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top (PresentedGroup.mk S x))
    have hs : Subsingleton (PresentedGroup T) := ⟨fun a b => (hone a).trans (hone b).symm⟩
    exact ⟨Or.inl hs, fun h => (not_subsingleton_iff_nontrivial.mpr h hs).elim,
      fun h => (hw h).elim⟩

private theorem presentationDecider (h1 : H1) (h2 : H2) :
    ∃ run : (ℕ × List (List (ℕ × Bool))) → Part Bool, Partrec run ∧
      ∀ (n : ℕ) (R : List (Word n)),
        (Subsingleton (PresentedGroup (relatorSet R)) ∨
          IsSimpleGroup (PresentedGroup (relatorSet R))) →
        ∃ b ∈ run (n, R.map encodeWord),
          (b = true ↔ Nontrivial (PresentedGroup (relatorSet R))) := by
  obtain ⟨pos, hpos, pos_spec⟩ := h1
  obtain ⟨neg, hneg, neg_spec⟩ := h2
  let step := fun p t => bif pos p t then some true else bif neg p t then some false else none
  have hc : Computable₂ step :=
    Computable.cond hpos (Computable.const _) <|
      Computable.cond hneg (Computable.const _) (Computable.const _)
  refine ⟨fun p => Nat.rfindOpt (step p), Partrec.rfindOpt hc, ?_⟩
  intro n R promised
  let p := (n, R.map encodeWord)
  have hdom : (Nat.rfindOpt (step p)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    rcases promised with htriv | hsimple
    · obtain ⟨t, ht⟩ := (neg_spec n R).mpr htriv
      cases ho : pos p t
      · exact ⟨t, false, by simp [step, ho, show neg p t = true from ht]⟩
      · exact ⟨t, true, by simp [step, ho]⟩
    · obtain ⟨t, ht⟩ := (pos_spec n R (Or.inr hsimple)).mpr hsimple.toNontrivial
      exact ⟨t, true, by simp [step, show pos p t = true from ht]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨b, hb, ?_⟩
  obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hb
  cases ho : pos p t
  · cases hn : neg p t
    · simp [step, ho, hn] at ht
    · have htriv := (neg_spec n R).mp ⟨t, hn⟩
      have : b = false := by simpa [step, ho, hn] using ht
      rw [this]
      exact ⟨fun h => by contradiction, fun h => (not_subsingleton_iff_nontrivial.mpr h htriv).elim⟩
  · have : b = true := by simpa [step, ho] using ht
    rw [this]
    exact ⟨fun _ => (pos_spec n R promised).mp ⟨t, ho⟩, fun _ => rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_401207.main := by
  intro h1 h2
  obtain ⟨run, hrun, run_spec⟩ := presentationDecider h1 h2
  let input := fun x : Input => (x.1, x.2.1)
  let augmented := fun x : Input => (x.1, x.2.2 :: x.2.1)
  let choose := fun (x : Input) (b : Bool) => if b then run (augmented x) else Part.some true
  have hinput : Computable input := Computable.fst.pair (Computable.fst.comp Computable.snd)
  have haugmented : Computable augmented := Computable.fst.pair <|
    Computable.list_cons.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)
  have hchoose : Partrec₂ choose := by
    change Partrec (fun p : Input × Bool => choose p.1 p.2)
    have hbranch : Partrec₂ (fun (p : Input × Bool) (_ : ℕ) => run (augmented p.1)) :=
      ((hrun.comp (haugmented.comp Computable.fst)).comp Computable.fst).to₂
    exact (Partrec.nat_casesOn_right (Primrec.encode.to_comp.comp Computable.snd)
      (Computable.const true) hbranch).of_eq (fun ⟨x, b⟩ => by cases b <;> rfl)
  refine ⟨fun x => (run (input x)).bind (choose x), (hrun.comp hinput).bind hchoose, ?_⟩
  intro n R w promised
  obtain ⟨b, hb, b_spec⟩ := run_spec n R promised
  rcases promised with triv | simple
  · have hfalse : b = false := by
      rw [← Bool.not_eq_true]
      exact fun h => not_subsingleton_iff_nontrivial.mpr (b_spec.mp h) triv
    subst b
    exact ⟨true, Part.mem_bind_iff.mpr ⟨false, hb, Part.mem_some true⟩,
      fun _ => triv.elim _ _, fun _ => rfl⟩
  · have htrue := b_spec.mpr simple.toNontrivial
    subst b
    obtain ⟨hpromise, hcorr⟩ := augmented_simple_or_trivial R w simple
    obtain ⟨answer, ha, a_spec⟩ := run_spec n (w :: R) hpromise
    exact ⟨answer, Part.mem_bind_iff.mpr ⟨true, hb, ha⟩, a_spec.trans hcorr⟩

end OMA.R_mo_401207_R1
