import OMAStatements.S_mo_132793

namespace D8Grammar

lemma rewrite_context {alpha : Type*} {G : OMA.S_mo_132793.Grammar alpha} {x y : List alpha}
    (h : OMA.S_mo_132793.rewrite G x y) (p q : List alpha) :
    OMA.S_mo_132793.rewrite G (p++x++q) (p++y++q) := by
  rcases h with ⟨l,r,p0,q0,hr,rfl,rfl⟩
  refine ⟨l,r,p++p0,q0++q,hr,?_,?_⟩ <;> simp only [List.append_assoc]

lemma closure_context {alpha : Type*} {G : OMA.S_mo_132793.Grammar alpha} {x y : List alpha}
    (h : Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y) (p q : List alpha) :
    Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) (p++x++q) (p++y++q) := by
  exact Relation.ReflTransGen.lift (r := OMA.S_mo_132793.rewrite G) (p := OMA.S_mo_132793.rewrite G) (fun w => p++w++q)
    (fun a b hab => rewrite_context hab p q) x y h

def generate {alpha : Type*} (G : OMA.S_mo_132793.Grammar alpha) : OMA.S_mo_132793.ClosedLanguage alpha :=
  ⟨{r | Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) r.1 r.2},
    (fun x => Relation.ReflTransGen.refl),
    (fun x y z hxy hyz => hxy.trans hyz),
    (fun x y hxy p q => closure_context hxy p q)⟩

lemma generate_gc (alpha : Type*) :
    GaloisConnection (@generate alpha) (fun L => L.val) := by
  intro G L
  constructor
  · intro h r hr
    apply h
    exact Relation.ReflTransGen.single ⟨r.1,r.2,[],[],hr,by simp,by simp⟩
  · intro h
    rintro ⟨x,y⟩ hxy
    change Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y at hxy
    induction hxy using Relation.ReflTransGen.trans_induction_on with
    | refl a => exact L.property.1 a
    | @single a b hab =>
      rcases hab with ⟨l,r,p,q,hr,rfl,rfl⟩
      exact L.property.2.2 l r (h hr) p q
    | @trans a b c hab hbc ihab ihbc =>
      exact L.property.2.1 a b c ihab ihbc

lemma models_gc (alpha : Type*) :
    GaloisConnection
      (fun G : OMA.S_mo_132793.Grammar alpha =>
        (OrderDual.toDual (OMA.S_mo_132793.models G) : (Set (Set (List alpha)))ᵒᵈ))
      (fun S => OMA.S_mo_132793.theory (OrderDual.ofDual S)) := by
  intro G S
  change (OrderDual.ofDual S ⊆ OMA.S_mo_132793.models G) ↔ G ⊆ OMA.S_mo_132793.theory (OrderDual.ofDual S)
  constructor
  · intro h r hr L hL
    exact (h hL) r hr
  · intro h L hL r hr
    exact h hr L hL

lemma whole : ∀ (alpha : Type*),
  ∃ gen : OMA.S_mo_132793.Grammar alpha → OMA.S_mo_132793.ClosedLanguage alpha,
    (∀ (G : OMA.S_mo_132793.Grammar alpha) (x y : List alpha),
      (x,y) ∈ (gen G).val ↔ Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y) ∧
    GaloisConnection gen (fun L => L.val) ∧
    GaloisConnection
      (fun G : OMA.S_mo_132793.Grammar alpha =>
        (OrderDual.toDual (OMA.S_mo_132793.models G) : (Set (Set (List alpha)))ᵒᵈ))
      (fun S => OMA.S_mo_132793.theory (OrderDual.ofDual S)) := by
  intro alpha
  exact ⟨generate,fun G x y => Iff.rfl,generate_gc alpha,models_gc alpha⟩

end D8Grammar

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := D8Grammar.whole
