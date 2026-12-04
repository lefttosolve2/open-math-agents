import OMAStatements.S_mo_11647

namespace OMA.S_mo_11647

def numeralTest {V : Type} (v : V) (k : ℕ) : Formula V :=
  .conj (.ltNum v (k + 1)) (.neg (.ltNum v k))

lemma holds_numeralTest {V : Type} (a : V → ℕ) (v : V) (k : ℕ) :
    (numeralTest v k).Holds a ↔ a v = k := by
  change (a v < k + 1 ∧ ¬ a v < k) ↔ a v = k
  omega

lemma finiteUnary (A : Finset ℕ) :
    ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨.falsum, ?_⟩
    intro x
    simp [Formula.Holds]
  | @insert k A _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.disj (numeralTest () k) p, ?_⟩
    intro x
    change ((numeralTest () k).Holds (one x) ∨ p.Holds (one x)) ↔ x ∈ insert k A
    simp only [holds_numeralTest, hp, Finset.mem_insert]
    rfl

lemma finiteBinary (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨.falsum, ?_⟩
    intro x y
    simp [Formula.Holds]
  | @insert e E _ ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨q, hq⟩ := ih
    refine ⟨.disj (.conj (numeralTest false a) (numeralTest true b)) q, ?_⟩
    intro x y
    change (((numeralTest false a).Holds (two x y) ∧
      (numeralTest true b).Holds (two x y)) ∨ q.Holds (two x y)) ↔ (x, y) ∈ insert (a, b) E
    simp only [holds_numeralTest, hq, Finset.mem_insert, Prod.mk.injEq]
    rfl

end OMA.S_mo_11647

open OMA.S_mo_11647

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  refine ⟨finiteUnary, finiteBinary, ?_⟩
  intro n R
  classical
  let values : Fin n × Fin n ↪ ℕ × ℕ :=
    ⟨fun ij => (ij.1.val, ij.2.val), fun _ _ h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  let edges := (Finset.univ.filter (fun ij : Fin n × Fin n => R ij.1 ij.2)).map values
  obtain ⟨q, hq⟩ := finiteBinary edges
  refine ⟨.ltNum () n, q, fun _ => Iff.rfl, ?_⟩
  intro i j
  rw [hq]
  change values (i, j) ∈ edges ↔ R i j
  simp only [edges, Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
