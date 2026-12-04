import OMAStatements.S_mo_432486

namespace OMA.S_mo_432486.Proof

def leftVariable : Term → ℕ
  | .var i => i
  | .pow a _ => leftVariable a
  | _ => 0

def separatingValuation (i j : ℕ) : ℕ :=
  if j = i then 1 else 2

lemma evaluate_pos {v : ℕ → ℕ} (hv : ∀ i, 0 < v i) {t : Term}
    (ht : ExpOnly t) : 0 < evaluate naturalOperations v t := by
  induction ht with
  | var i => exact hv i
  | pow _ _ ih _ => exact pow_pos ih _

lemma evaluate_eq_one_iff (i : ℕ) {t : Term} (ht : ExpOnly t) :
    evaluate naturalOperations (separatingValuation i) t = 1 ↔ leftVariable t = i := by
  induction ht with
  | var j =>
    by_cases h : j = i <;> simp [evaluate, separatingValuation, leftVariable, h]
  | @pow a b _ hb ih _ =>
    have hbpos := evaluate_pos (v := separatingValuation i)
      (by intro j; simp [separatingValuation, apply_ite]) hb
    change evaluate naturalOperations (separatingValuation i) a ^
      evaluate naturalOperations (separatingValuation i) b = 1 ↔ leftVariable a = i
    exact (pow_eq_one_iff_of_nonneg (Nat.zero_le _) (Nat.ne_of_gt hbpos)).trans ih

lemma ring_evaluate_exp {R : Type} [CommRing R] (v : ℕ → R) {t : Term} (ht : ExpOnly t) :
    evaluate (ringOperations R) v t = v (leftVariable t) := by
  induction ht with
  | var _ => rfl
  | pow _ _ ih _ => exact ih

lemma ring_expModel (R : Type) [CommRing R] : ExpModel (ringOperations R) := by
  intro s t hs ht h v
  have hsOne := (evaluate_eq_one_iff (leftVariable s) hs).2 rfl
  have htOne := (h (separatingValuation (leftVariable s))).symm.trans hsOne
  have hleft := (evaluate_eq_one_iff (leftVariable s) ht).1 htOne
  rw [ring_evaluate_exp v hs, ring_evaluate_exp v ht, hleft]

abbrev x : Term := .var 0
abbrev y : Term := .var 1
abbrev z : Term := .var 2

def ringAxioms : Set (Term × Term) :=
  { (.add (.add x y) z, .add x (.add y z)),
    (.add .zero x, x),
    (.add (.neg x) x, .zero),
    (.mul (.mul x y) z, .mul x (.mul y z)),
    (.mul x y, .mul y x),
    (.mul .one x, x),
    (.mul x (.add y z), .add (.mul x y) (.mul x z)) }

lemma ringAxioms_valid {p : Term × Term} (hp : p ∈ ringAxioms) : RingLaw p.1 p.2 := by
  simp only [ringAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro R _ v
  · exact add_assoc (v 0) (v 1) (v 2)
  · exact zero_add (v 0)
  · exact neg_add_cancel (v 0)
  · exact mul_assoc (v 0) (v 1) (v 2)
  · exact mul_comm (v 0) (v 1)
  · exact one_mul (v 0)
  · exact mul_add (v 0) (v 1) (v 2)

/-- The common right summand can be cancelled under every valuation. -/
def encode (p : Term × Term) : Term × Term :=
  (x, .add (.add p.1 (.neg p.2)) x)

def extraEquations : Set (Term × Term) :=
  { (x, .add .zero x), (x, .neg (.neg x)), (x, .add (.add x y) (.neg y)) } ∪
    encode '' ringAxioms

lemma extraEquations_expLeft (e : Term × Term) (he : e ∈ extraEquations) : ExpOnly e.1 := by
  simp only [extraEquations, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_image] at he
  rcases he with (rfl | rfl | rfl) | ⟨p, _, rfl⟩ <;> exact ExpOnly.var 0

lemma extraEquations_valid {e : Term × Term} (he : e ∈ extraEquations) : RingLaw e.1 e.2 := by
  simp only [extraEquations, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_image] at he
  rcases he with (rfl | rfl | rfl) | ⟨p, hp, rfl⟩
  · intro R _ v
    exact (zero_add (v 0)).symm
  · intro R _ v
    exact (neg_neg (v 0)).symm
  · intro R _ v
    change v 0 = (v 0 + v 1) + -v 1
    rw [add_assoc, add_neg_cancel, add_zero]
  · intro R _ v
    have h := ringAxioms_valid hp R v
    change v 0 = (evaluate (ringOperations R) v p.1 + -evaluate (ringOperations R) v p.2) + v 0
    rw [h, add_neg_cancel, zero_add]

def valuation {α : Type} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ => c

lemma satisfy_ringAxioms {α : Type} (op : Operations α)
    (hall : ∀ e ∈ extraEquations, Satisfies op e.1 e.2) :
    ∀ p ∈ ringAxioms, Satisfies op p.1 p.2 := by
  have hzero (a : α) : op.add op.zero a = a :=
    (hall (x, .add .zero x) (by simp [extraEquations]) (fun _ => a)).symm
  have hneg (a : α) : op.neg (op.neg a) = a :=
    (hall (x, .neg (.neg x)) (by simp [extraEquations]) (fun _ => a)).symm
  have hcancel (a b : α) : op.add (op.add a b) (op.neg b) = a :=
    (hall (x, .add (.add x y) (.neg y)) (by simp [extraEquations]) (valuation a b b)).symm
  have hsum (a : α) : op.add a (op.neg a) = op.zero := by
    simpa only [hzero] using hcancel op.zero a
  intro p hp v
  have henc := hall (encode p) (Set.mem_union_right _ (Set.mem_image_of_mem encode hp)) v
  let a := evaluate op v p.1
  let b := evaluate op v p.2
  change v 0 = op.add (op.add a (op.neg b)) (v 0) at henc
  have hdiff := hcancel (op.add a (op.neg b)) (v 0)
  rw [← henc, hsum] at hdiff
  have h := hcancel a (op.neg b)
  rw [← hdiff, hneg, hzero] at h
  exact h.symm

lemma operations_agree {α : Type} (op : Operations α)
    (h : ∀ p ∈ ringAxioms, Satisfies op p.1 p.2) :
    ∃ r : CommRing α, ∀ {t : Term}, RingOnly t → ∀ v : ℕ → α,
      evaluate (@ringOperations α r) v t = evaluate op v t := by
  let _ : Add α := ⟨op.add⟩
  let _ : Mul α := ⟨op.mul⟩
  let _ : Neg α := ⟨op.neg⟩
  let _ : Zero α := ⟨op.zero⟩
  let _ : One α := ⟨op.one⟩
  have ha (a b c : α) : (a + b) + c = a + (b + c) :=
    h (.add (.add x y) z, .add x (.add y z)) (by simp [ringAxioms]) (valuation a b c)
  have hz (a : α) : 0 + a = a :=
    h (.add .zero x, x) (by simp [ringAxioms]) (fun _ => a)
  have hn (a : α) : -a + a = 0 :=
    h (.add (.neg x) x, .zero) (by simp [ringAxioms]) (fun _ => a)
  have hm (a b c : α) : (a * b) * c = a * (b * c) :=
    h (.mul (.mul x y) z, .mul x (.mul y z)) (by simp [ringAxioms]) (valuation a b c)
  have hc (a b : α) : a * b = b * a :=
    h (.mul x y, .mul y x) (by simp [ringAxioms]) (valuation a b b)
  have ho (a : α) : 1 * a = a :=
    h (.mul .one x, x) (by simp [ringAxioms]) (fun _ => a)
  have hd (a b c : α) : a * (b + c) = a * b + a * c :=
    h (.mul x (.add y z), .add (.mul x y) (.mul x z)) (by simp [ringAxioms]) (valuation a b c)
  let r := CommRing.ofMinimalAxioms ha hz hn hm hc ho hd
  refine ⟨r, ?_⟩
  intro t ht v
  induction ht with
  | var _ => rfl
  | add _ _ ih₁ ih₂ => exact congrArg₂ op.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ op.mul ih₁ ih₂
  | neg _ ih => exact congrArg op.neg ih
  | zero => rfl
  | one => rfl

end OMA.S_mo_432486.Proof

open OMA.S_mo_432486 OMA.S_mo_432486.Proof

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨extraEquations, extraEquations_expLeft, ?_⟩
  intro s t hs ht
  constructor
  · intro h α op _ he v
    obtain ⟨r, hr⟩ := operations_agree op (satisfy_ringAxioms op he)
    exact (hr hs v).symm.trans ((@h α r v).trans (hr ht v))
  · intro h α
    exact h α (ringOperations α) (ring_expModel α) (fun e he => extraEquations_valid he α)
