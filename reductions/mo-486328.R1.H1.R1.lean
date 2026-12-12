import OMAReductions.R_mo_486328_R1

-- Credit: @para1lel

namespace OMA.R_mo_486328_R1_H1_R1

open OMA.S_mo_486328

private abbrev PolynomialCode := List (ℕ × List ℕ)

private def encodeList : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun a _ r => Nat.pair a r + 1

private def encodePolynomial : PolynomialCode → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun t _ r => Nat.pair (Nat.pair t.1 (encodeList t.2)) r + 1

private noncomputable def normalForm : Term → PolynomialCode :=
  let insM (a : ℕ) : List ℕ → List ℕ :=
    List.rec (motive := fun _ => List ℕ) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih
  let mrgM (m₁ m₂ : List ℕ) : List ℕ := m₁.foldl (fun acc a => insM a acc) m₂
  let insT (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
    @ite PolynomialCode (t.1 = 0) (Nat.decEq t.1 0) p
      (@List.rec (ℕ × List ℕ) (fun _ => PolynomialCode) [t]
        (fun (b : ℕ × List ℕ) (l ih : PolynomialCode) =>
          @ite PolynomialCode (encodeList t.2 = encodeList b.2)
            (Nat.decEq (encodeList t.2) (encodeList b.2)) ((t.1 + b.1, b.2) :: l)
            (@ite PolynomialCode (encodeList t.2 ≤ encodeList b.2)
              (Nat.decLe (encodeList t.2) (encodeList b.2)) (t :: b :: l) (b :: ih))) p)
  let addP (p₁ p₂ : PolynomialCode) : PolynomialCode := p₁.foldl (fun acc t => insT t acc) p₂
  let mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
    p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []
  let mulP (p₁ p₂ : PolynomialCode) : PolynomialCode := p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []
  let factP (p : PolynomialCode) : PolynomialCode :=
    let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    let r := p.filter fun t => !t.2.isEmpty
    List.casesOn (motive := fun _ => PolynomialCode) r [(c.factorial, [])] fun _ _ =>
      Nat.rec [(1, [2 * encodePolynomial r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c
  Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP

private def oneVariable : Term → Prop :=
  Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a

private def occurring (m : List ℕ) : Prop :=
  ∃ t : Term, oneVariable t ∧ ∃ c : ℕ, (c, m) ∈ normalForm t

private abbrev Monomial := {m : List ℕ // occurring m}

private def evaluateMonomial (atom : ℕ → ℕ → ℕ) (m : List ℕ) (n : ℕ) : ℕ :=
  (m.map (atom n)).prod

private def evaluatePolynomial (atom : ℕ → ℕ → ℕ) (p : PolynomialCode) (n : ℕ) : ℕ :=
  (p.map fun t => t.1 * evaluateMonomial atom t.2 n).sum

private def AtomEvaluation (atom : ℕ → ℕ → ℕ) : Prop :=
  (∀ n i, atom n (2 * i) = n) ∧
  ∀ n p, atom n (2 * encodePolynomial p + 1) = (evaluatePolynomial atom p n).factorial

private noncomputable def coefficients (l : List (ℕ × Monomial)) : Monomial →₀ ℝ :=
  l.foldr (fun t a => Finsupp.single t.2 (t.1 : ℝ) + a) 0

private def ordered (l : List (ℕ × Monomial)) : Prop :=
  l.Pairwise (fun a b => encodeList a.2.val < encodeList b.2.val)

private lemma coefficient_absent {l : List (ℕ × Monomial)} {m : Monomial}
    (h : ∀ a ∈ l, a.2 ≠ m) : coefficients l m = 0 := by
  induction l with
  | nil => simp [coefficients]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (Finsupp.single a.2 (a.1 : ℝ) + coefficients l) m = 0
    simp [Finsupp.single_eq_of_ne (Ne.symm ha), hl]

private lemma coefficient_present {l : List (ℕ × Monomial)} (h : ordered l)
    {a : ℕ × Monomial} (ha : a ∈ l) : coefficients l a.2 = (a.1 : ℝ) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have ⟨hb, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · have hz := coefficient_absent (m := a.2) (fun c hc hca => (hb c hc).ne (congrArg (fun m : Monomial => encodeList m.val) hca).symm)
      change (Finsupp.single a.2 (a.1 : ℝ) + coefficients l) a.2 = (a.1 : ℝ)
      simp [hz]
    · have hne : b.2 ≠ a.2 := fun hba => (hb a ha).ne (congrArg (fun m : Monomial => encodeList m.val) hba)
      have hi := ih hl ha
      change (Finsupp.single b.2 (b.1 : ℝ) + coefficients l) a.2 = (a.1 : ℝ)
      simp [Finsupp.single_eq_of_ne (Ne.symm hne), hi]

private lemma eq_of_coefficients_eq {l r : List (ℕ × Monomial)} (hl : ordered l) (hr : ordered r)
    (hpl : ∀ t ∈ l, 0 < t.1) (hpr : ∀ t ∈ r, 0 < t.1)
    (he : coefficients l = coefficients r) : l = r := by
  classical
  let rel (a b : ℕ × Monomial) := encodeList a.2.val < encodeList b.2.val
  let : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
  have mem_of_eq {l r : List (ℕ × Monomial)} (hl : ordered l) (hr : ordered r)
      (hp : ∀ t ∈ l, 0 < t.1) (he : coefficients l = coefficients r) : l ⊆ r := by
    intro a ha
    have hae : coefficients r a.2 = (a.1 : ℝ) := he ▸ coefficient_present hl ha
    by_cases hex : ∃ b ∈ r, b.2 = a.2
    · obtain ⟨b, hb, hba⟩ := hex
      have hbe := coefficient_present hr hb
      rw [hba, hae] at hbe
      have hc : a.1 = b.1 := by exact_mod_cast hbe
      have hab : a = b := Prod.ext hc hba.symm
      exact hab ▸ hb
    · have hz := coefficient_absent (m := a.2) (fun b hb hba => hex ⟨b, hb, hba⟩)
      have ha' : (a.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hp a ha))
      exact (ha' (hae.symm.trans hz)).elim
  exact List.Pairwise.eq_of_mem_iff (r := rel) hl hr fun a =>
    ⟨fun ha => mem_of_eq hl hr hpl he ha, fun ha => mem_of_eq hr hl hpr he.symm ha⟩

private lemma evaluate_coefficients (v : Monomial → ℕ → ℝ) (l : List (ℕ × Monomial)) (n : ℕ) :
    Finsupp.linearCombination ℝ v (coefficients l) n = (l.map fun t => (t.1 : ℝ) * v t.2 n).sum := by
  induction l with
  | nil => simp [coefficients]
  | cons t l ih =>
    simpa [coefficients, Finsupp.linearCombination_single] using congrArg (fun z : ℝ => (t.1 : ℝ) * v t.2 n + z) ih

/-- The concrete codes are positive, ordered lists, and their atom evaluation
computes the original term on unary assignments. -/
def H1 : Prop := ∃ atom : ℕ → ℕ → ℕ, AtomEvaluation atom ∧
  ∀ t : Term, oneVariable t →
    (normalForm t).Pairwise (fun a b => encodeList a.2 < encodeList b.2) ∧
    (∀ a ∈ normalForm t, 0 < a.1) ∧
    ∀ n, evaluatePolynomial atom (normalForm t) n = t.eval (fun _ => n)

/-- Distinct monomials that occur in unary normal forms are linearly independent
as real-valued functions of the input. -/
def H2 : Prop := ∀ atom : ℕ → ℕ → ℕ, AtomEvaluation atom →
  LinearIndependent ℝ (fun (m : Monomial) n => (evaluateMonomial atom m.val n : ℝ))

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_mo_486328_R1.H1 := by
  classical
  rintro ⟨atom, hAtom, hNormal⟩ hIndependent
  change ∀ t₁ t₂ : Term, oneVariable t₁ → oneVariable t₂ →
    (∀ n : ℕ, t₁.eval (fun _ => n) = t₂.eval (fun _ => n)) → normalForm t₁ = normalForm t₂
  intro t₁ t₂ h₁ h₂ heq
  let v (m : Monomial) (n : ℕ) : ℝ := evaluateMonomial atom m.val n
  let lift (t : Term) (ht : oneVariable t) : List (ℕ × Monomial) :=
    (normalForm t).attach.map fun a => (a.val.1, ⟨a.val.2, t, ht, a.val.1, a.property⟩)
  have forget (t : Term) (ht : oneVariable t) : (lift t ht).map (fun a => (a.1, a.2.val)) = normalForm t := by
    unfold lift
    rw [List.map_map]
    change (normalForm t).attach.map Subtype.val = normalForm t
    exact List.attach_map_subtype_val _
  have invariants (t : Term) (ht : oneVariable t) : ordered (lift t ht) ∧ ∀ a ∈ lift t ht, 0 < a.1 := by
    have ⟨hs, hp, _⟩ := hNormal t ht
    refine ⟨?_, fun a ha => hp _ (forget t ht ▸ List.mem_map_of_mem ha)⟩
    rw [← forget t ht, List.pairwise_map] at hs
    exact hs
  have evaluate (t : Term) (ht : oneVariable t) (n : ℕ) :
      Finsupp.linearCombination ℝ v (coefficients (lift t ht)) n = (t.eval (fun _ => n) : ℝ) := by
    rw [evaluate_coefficients, ← (hNormal t ht).2.2 n]
    have eval_cast (p : PolynomialCode) :
        (evaluatePolynomial atom p n : ℝ) = (p.map fun t => (t.1 : ℝ) * (evaluateMonomial atom t.2 n : ℝ)).sum := by
      induction p with
      | nil => simp [evaluatePolynomial]
      | cons a p ih => simp [evaluatePolynomial, ← ih, Nat.cast_add, Nat.cast_mul]
    conv_rhs => rw [eval_cast, ← forget t ht, List.map_map]
    rfl
  have hCoeff : coefficients (lift t₁ h₁) = coefficients (lift t₂ h₂) := by
    apply (linearIndependent_iff_injective_finsuppLinearCombination.mp (hIndependent atom hAtom))
    funext n
    rw [evaluate t₁ h₁, evaluate t₂ h₂, heq]
  have hList := eq_of_coefficients_eq (invariants t₁ h₁).1 (invariants t₂ h₂).1
    (invariants t₁ h₁).2 (invariants t₂ h₂).2 hCoeff
  simpa only [forget] using congrArg (List.map (fun a : ℕ × Monomial => (a.1, a.2.val))) hList

end OMA.R_mo_486328_R1_H1_R1
