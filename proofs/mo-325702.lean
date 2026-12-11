import OMAStatements.S_mo_325702

namespace OMA.P_mo_325702

open OMA.S_mo_325702

private lemma lob_of_trans_cwf {F : KripkeFrame}
    (htrans : TransitiveFrame F) (hcwf : ConverselyWellFounded F) :
    ValidOnFrame F lobAxiom := by
  intro V w hbox u hwu
  induction u using hcwf.induction with
  | h u ih =>
    apply hbox u hwu
    intro v huv
    exact ih v huv (htrans w u v hwu huv)

private lemma cwf_of_lob {F : KripkeFrame} (hlob : ValidOnFrame F lobAxiom) :
    ConverselyWellFounded F := by
  refine ⟨fun w => ?_⟩
  let V : ℕ → F.W → Prop := fun _ u => Acc (fun a b => F.R b a) u
  have hbox : Forces F V w (.box (.imp (.box (.atom 0)) (.atom 0))) :=
    fun u _ hsub => Acc.intro u hsub
  exact Acc.intro w (hlob V w hbox)

private lemma trans_of_lob {F : KripkeFrame} (hlob : ValidOnFrame F lobAxiom) :
    TransitiveFrame F := by
  intro x y z hxy hyz
  by_contra hnxz
  let V : ℕ → F.W → Prop := fun _ u => u ≠ y ∧ u ≠ z
  have hbox : Forces F V x (.box (.imp (.box (.atom 0)) (.atom 0))) := by
    intro u hxu hsub
    refine ⟨?_, ?_⟩
    · intro huy
      subst huy
      exact (hsub z hyz).2 rfl
    · intro huz
      subst huz
      exact hnxz hxu
  exact (hlob V x hbox y hxy).1 rfl

private lemma lob_iff (F : KripkeFrame) :
    ValidOnFrame F lobAxiom ↔ (TransitiveFrame F ∧ ConverselyWellFounded F) :=
  ⟨fun h => ⟨trans_of_lob h, cwf_of_lob h⟩, fun ⟨ht, hc⟩ => lob_of_trans_cwf ht hc⟩

private lemma cwf_scattered_and_no_chain (F : KripkeFrame) (hcwf : ConverselyWellFounded F) :
    (∀ S : Set F.W, S.Nonempty → ∃ m ∈ S, ∀ u, F.R m u → u ∉ S) ∧
    (¬ ∃ f : ℕ → F.W, ∀ n, F.R (f n) (f (n + 1))) := by
  constructor
  · intro S ⟨x, hx⟩
    induction x using hcwf.induction with
    | h x ih =>
      by_cases h : ∃ u, F.R x u ∧ u ∈ S
      · obtain ⟨u, hxu, huS⟩ := h
        exact ih u hxu huS
      · exact ⟨x, hx, fun u hxu huS => h ⟨u, hxu, huS⟩⟩
  · rintro ⟨f, hf⟩
    have hacc : ∀ n : ℕ, Acc (fun a b => F.R b a) (f n) := fun n => hcwf.apply (f n)
    have hfalse : ∀ (x : F.W), Acc (fun a b => F.R b a) x →
        ∀ (g : ℕ → F.W), g 0 = x → (∀ n, F.R (g n) (g (n + 1))) → False := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro g hg0 hg
        have hstep : F.R x (g 1) := hg0 ▸ hg 0
        exact ih (g 1) hstep (fun n => g (n + 1)) rfl (fun n => hg (n + 1))
    exact hfalse (f 0) (hacc 0) f rfl hf

private lemma modalized_unique_fixpoint (F : KripkeFrame)
    (T : (F.W → Prop) → (F.W → Prop))
    (hcwf : ConverselyWellFounded F) (hT : IsModalized F T) :
    ∃ P : F.W → Prop,
      (∀ w, T P w ↔ P w) ∧
      ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w := by
  classical
  let P : F.W → Prop :=
    hcwf.fix (fun w rec => T (fun u => if h : F.R w u then rec u h else False) w)
  have hP : ∀ w, T P w ↔ P w := by
    intro w
    have hfix : P w = T (fun u => if h : F.R w u then P u else False) w :=
      hcwf.fix_eq (fun w rec => T (fun u => if h : F.R w u then rec u h else False) w) w
    rw [hfix]
    apply hT
    intro u hwu
    simp [hwu]
  refine ⟨P, hP, ?_⟩
  intro Q hQ w
  induction w using hcwf.induction with
  | h w ih =>
    rw [← hQ w, ← hP w]
    exact hT Q P w ih

private lemma negBoxOp_properties (F : KripkeFrame) :
    IsModalized F (negBoxOp F) ∧
    (ValidOnFrame F lobAxiom →
      ∃ P : F.W → Prop,
        (∀ w, negBoxOp F P w ↔ P w) ∧
        (∀ Q : F.W → Prop, (∀ w, negBoxOp F Q w ↔ Q w) → ∀ w, Q w ↔ P w) ∧
        (∀ w, (∀ u, ¬ F.R w u) → ¬ P w)) := by
  have hmod : IsModalized F (negBoxOp F) := by
    intro P Q w heq
    unfold negBoxOp
    constructor <;> intro h h' <;> apply h <;> intro u hwu
    · exact (heq u hwu).mpr (h' u hwu)
    · exact (heq u hwu).mp (h' u hwu)
  refine ⟨hmod, ?_⟩
  intro hlob
  obtain ⟨P, hP, huniq⟩ := modalized_unique_fixpoint F (negBoxOp F) (cwf_of_lob hlob) hmod
  refine ⟨P, hP, huniq, ?_⟩
  intro w hdead hPw
  have hnb : negBoxOp F P w := (hP w).mpr hPw
  exact hnb (fun u hwu => False.elim (hdead u hwu))

end OMA.P_mo_325702

theorem OMA.solution : type_of% @OMA.S_mo_325702.main :=
  ⟨OMA.P_mo_325702.lob_iff,
   OMA.P_mo_325702.cwf_scattered_and_no_chain,
   OMA.P_mo_325702.modalized_unique_fixpoint,
   OMA.P_mo_325702.negBoxOp_properties⟩
