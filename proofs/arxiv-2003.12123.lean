import OMAStatements.S_arxiv_2003_12123

namespace D8UnitInterval
open OMA.S_arxiv_2003_12123
lemma inc_sym {n : ℕ} {lt : Fin n → Fin n → Prop} {a b : Fin n} (h : Inc lt a b) :
    Inc lt b a := ⟨Ne.symm h.1,h.2.2,h.2.1⟩

lemma whole : ∀ (n : ℕ) (lt : Fin n → Fin n → Prop),IsNatUnitIntervalOrder lt →
    (¬ ∃ a b c d : Fin n,lt b a ∧ lt c b ∧ Inc lt a d ∧ Inc lt d c) ∧
    (¬ ∃ a b c d : Fin n,lt b a ∧ lt d c ∧ Inc lt c b ∧ Inc lt a d) := by
  intro n lt h
  have tr (a b c : Fin n) (hab : lt a b) (hbc : lt b c) : lt a c :=
    h.1.trans a b c hab hbc
  constructor
  · rintro ⟨a,b,c,d,hba,hcb,had,hdc⟩
    have hdb : Inc lt d b := by
      refine ⟨?_,?_,?_⟩
      · intro he
        subst d
        exact had.2.2 hba
      · intro hdb
        exact had.2.2 (tr d b a hdb hba)
      · intro hbd
        exact hdc.2.2 (tr c b d hcb hbd)
    have hleft := h.2.2 d c b hcb hdc hdb
    have hright := h.2.2 d b a hba hdb (inc_sym had)
    exact (lt_asymm hleft.2) hright.1
  · rintro ⟨a,b,c,d,hba,hdc,hcb,had⟩
    have hac : Inc lt a c := by
      refine ⟨?_,?_,?_⟩
      · intro he
        subst c
        exact had.2.2 hdc
      · intro hac
        exact hcb.2.2 (tr b a c hba hac)
      · intro hca
        exact had.2.2 (tr d c a hdc hca)
    have hleft := h.2.2 c b a hba hcb (inc_sym hac)
    have hright := h.2.2 a d c hdc had hac
    exact (lt_asymm hleft.2) hright.2
end D8UnitInterval
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := D8UnitInterval.whole
