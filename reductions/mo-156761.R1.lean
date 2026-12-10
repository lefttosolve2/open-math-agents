import OMAStatements.S_mo_156761

namespace OMA.R_mo_156761_R1

open OMA.S_mo_156761

private abbrev Generators (n : ℕ) := List (Word n)

private def Good {n : ℕ} (input candidate : Generators n) : Prop :=
  ∀ w ∈ candidate, InProsolvableClosure (generated input) (FreeGroup.mk w)

private def RejectsWithin {n : ℕ} (input candidate : Generators n) (b : ℕ) : Prop :=
  ∃ (d : ℕ) (_ : Group (Fin d)) (_ : Group.IsSolvable (Fin d)), d ≤ b ∧
    ∃ (g : Fin n → Fin d), ∃ w ∈ candidate,
      FreeGroup.lift g (FreeGroup.mk w) ∉ (generated input).map (FreeGroup.lift g)

private theorem rejects_not_good {n : ℕ} {input candidate : Generators n} {b : ℕ}
    (hr : RejectsWithin input candidate b) : ¬ Good input candidate := by
  rintro hg
  obtain ⟨d, D, hs, _, g, w, hw, hr⟩ := hr
  exact hr (@hg w hw (Fin d) D inferInstance hs (FreeGroup.lift g))

private theorem good_contains_generated {n : ℕ} {input candidate : Generators n}
    (hg : Good input candidate) {g : FreeGroup (Fin n)} (hm : g ∈ generated candidate) :
    InProsolvableClosure (generated input) g := by
  intro Q _ _ _ φ
  have hle : generated candidate ≤ ((generated input).map φ).comap φ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hg w hw Q φ
  exact hle hm

/-- The existence of a bound for one bad candidate does not require an effective modulus.
Transport its separating finite solvable quotient onto a finite set of indices. -/
private theorem some_rejection {n : ℕ} {input candidate : Generators n}
    (h : ¬ Good input candidate) : ∃ b, RejectsWithin input candidate b := by
  classical
  have hw : ∃ w ∈ candidate, ¬ InProsolvableClosure (generated input) (FreeGroup.mk w) := by
    simpa [Good] using h
  obtain ⟨w, hw, hn⟩ := hw
  simp only [InProsolvableClosure, not_forall] at hn
  obtain ⟨Q, _, _, _, φ, hn⟩ := hn
  let e := (Finite.equivFin Q).symm
  let D : Group (Fin (Nat.card Q)) := e.group
  let m : Mul (Fin (Nat.card Q)) := e.mul
  let E : Fin (Nat.card Q) ≃* Q := e.mulEquiv
  let hs : Group.IsSolvable (Fin (Nat.card Q)) :=
    Group.isSolvable_of_isSolvable_injective (f := E.toMonoidHom) E.injective
  let f : FreeGroup (Fin n) →* Fin (Nat.card Q) := E.symm.toMonoidHom.comp φ
  have he : (FreeGroup.lift (f ∘ FreeGroup.of) : FreeGroup (Fin n) →* Fin (Nat.card Q)) = f :=
    FreeGroup.ext_hom _ _ (fun a => FreeGroup.lift_apply_of)
  refine ⟨Nat.card Q, Nat.card Q, D, hs, le_rfl,
    f ∘ FreeGroup.of, w, hw, ?_⟩
  rw [he]
  rintro ⟨x, hx, heq⟩
  exact hn ⟨x, hx, E.symm.injective heq⟩

private theorem bound_for_list {n : ℕ} (input : Generators n)
    (candidates : List (Generators n)) :
    ∃ b, ∀ c ∈ candidates, ¬ Good input c → RejectsWithin input c b := by
  classical
  have mono {a b : ℕ} (h : a ≤ b) (c : Generators n) :
      RejectsWithin input c a → RejectsWithin input c b := by
    rintro ⟨d, D, hs, hd, g, w, hw, hsep⟩
    exact ⟨d, D, hs, hd.trans h, g, w, hw, hsep⟩
  induction candidates with
  | nil => exact ⟨0, by simp⟩
  | cons c cs ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : Good input c
    · refine ⟨b, fun x hx hn => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hn h).elim
      · exact hb x hx hn
    · obtain ⟨a, ha⟩ := some_rejection h
      refine ⟨max a b, fun x hx hn => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mono (le_max_left _ _) _ ha
      · exact mono (le_max_right _ _) _ (hb _ hx hn)

private def collectPrefix {β : Type} (candidates : List (List β))
    (reject : List β → Bool) (n : ℕ) : List β :=
  Nat.rec [] (fun i acc =>
    let c := candidates.getD i []
    bif reject c then acc else c ++ acc) n

private theorem mem_collectPrefix {β : Type} (candidates : List (List β))
    (reject : List β → Bool) (w : β) (n : ℕ) :
    w ∈ collectPrefix candidates reject n ↔
      ∃ i < n, reject (candidates.getD i []) = false ∧ w ∈ candidates.getD i [] := by
  induction n with
  | zero => simp [collectPrefix]
  | succ n ih =>
    rw [show collectPrefix candidates reject (n + 1) =
      (bif reject (candidates.getD n []) then collectPrefix candidates reject n
       else candidates.getD n [] ++ collectPrefix candidates reject n) from rfl]
    have splitIndex : ∀ i < n + 1, i = n ∨ i < n := fun i hi => by omega
    cases h : reject (candidates.getD n []) <;> simp only [Bool.cond_false,
      Bool.cond_true, List.mem_append, ih]
    · constructor
      · rintro (hw | ⟨i, hi, hh⟩)
        · exact ⟨n, Nat.lt_succ_self _, h, hw⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩
      · rintro ⟨i, hi, hh, hw⟩
        rcases splitIndex i hi with rfl | hi
        · exact Or.inl hw
        · exact Or.inr ⟨i, hi, hh, hw⟩
    · constructor
      · rintro ⟨i, hi, hh⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩
      · rintro ⟨i, hi, hh, hw⟩
        rcases splitIndex i hi with rfl | hi
        · rw [h] at hh
          contradiction
        · exact ⟨i, hi, hh, hw⟩

private def collect {β : Type} (candidates : List (List β)) (reject : List β → Bool) : List β :=
  collectPrefix candidates reject candidates.length

private theorem mem_collect {β : Type} (candidates : List (List β))
    (reject : List β → Bool) (w : β) :
    w ∈ collect candidates reject ↔ ∃ c ∈ candidates, reject c = false ∧ w ∈ c := by
  rw [collect, mem_collectPrefix, List.exists_mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hh⟩
    exact ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi] at hh⟩
  · rintro ⟨i, hi, hh⟩
    exact ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi]⟩

private theorem computable_collect {α β : Type} [Primcodable α] [Primcodable β]
    {candidates : α → List (List β)} {reject : α → List β → Bool}
    (hc : Computable candidates) (hr : Computable₂ reject) :
    Computable (fun x => collect (candidates x) (reject x)) := by
  have hget : Computable (fun p : α × (ℕ × List β) => (candidates p.1).getD p.2.1 []) :=
    (Primrec.list_getD ([] : List β)).to_comp.comp (hc.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ (fun (x : α) (p : ℕ × List β) =>
      let c := (candidates x).getD p.1 []
      bif reject x c then p.2 else c ++ p.2) := by
    have ht := hr.comp Computable.fst hget
    have ha : Computable (fun p : α × (ℕ × List β) => p.2.2) :=
      Computable.snd.comp Computable.snd
    exact (Computable.cond ht ha (Computable.list_append.comp hget ha)).to₂
  exact Computable.nat_rec (Computable.list_length.comp hc) (Computable.const []) hstep

/-- Effectively list finitely many overgroup candidates, one of which generates the exact closure.
The finite list of algebraic extensions supplied by Stallings automata is a candidate source. -/
def H1 : Prop := ∀ n, ∃ candidates : Generators n → List (Generators n),
  Computable candidates ∧ ∀ input, ∃ c ∈ candidates input,
    ∀ g, g ∈ generated c ↔ InProsolvableClosure (generated input) g

/-- Make the pointwise finite list bound effective for a list containing the closure. -/
def H2 : Prop := ∀ n (candidates : Generators n → List (Generators n)),
  Computable candidates →
  (∀ input, ∃ c ∈ candidates input,
    ∀ g, g ∈ generated c ↔ InProsolvableClosure (generated input) g) →
  ∃ bound : Generators n → ℕ, Computable bound ∧
    ∀ input c, c ∈ candidates input → ¬ Good input c → RejectsWithin input c (bound input)

/-- Decide rejection when the finite solvable target group is restricted to a given size. -/
def H3 : Prop := ∀ n, ComputablePred (fun p : Generators n × Generators n × ℕ =>
  RejectsWithin p.1 p.2.1 p.2.2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_156761.main := by
  intro hlist hbound htest n
  obtain ⟨candidates, hc, hex⟩ := hlist n
  obtain ⟨bound, hb, hreject⟩ := hbound n candidates hc hex
  obtain ⟨inst, hd⟩ := htest n
  let reject (input c : Generators n) := @decide (RejectsWithin input c (bound input))
    (inst (input, c, bound input))
  have hr : Computable₂ reject :=
    (hd.comp (Computable.fst.pair (Computable.snd.pair (hb.comp Computable.fst)))).to₂
  refine ⟨fun input => collect (candidates input) (reject input), computable_collect hc hr, ?_⟩
  intro input g
  have pass_good {c : Generators n} (hm : c ∈ candidates input) (hp : reject input c = false) :
      Good input c := by
    by_contra hg
    have hre := hreject input c hm hg
    have ht : reject input c = true := @decide_eq_true _ (inst (input, c, bound input)) hre
    simp [hp] at ht
  constructor
  · apply fun hm => good_contains_generated (input := input) ?_ hm
    intro w hw
    obtain ⟨c, hc, hp, hw⟩ := (mem_collect _ _ _).mp hw
    exact pass_good hc hp w hw
  · intro hg
    obtain ⟨c, hmem, htrue⟩ := hex input
    have hgood : Good input c := fun w hw => (htrue _).mp (Subgroup.subset_closure ⟨w, hw, rfl⟩)
    have hpass : reject input c = false :=
      @decide_eq_false _ (inst (input, c, bound input)) (fun h => rejects_not_good h hgood)
    apply (Subgroup.closure_le _).mpr ?_ ((htrue g).mpr hg)
    rintro _ ⟨w, hw, rfl⟩
    exact Subgroup.subset_closure ⟨w, (mem_collect _ _ _).mpr ⟨c, hmem, hpass, hw⟩, rfl⟩

end OMA.R_mo_156761_R1
