import OMAStatements.S_mo_507763
import Mathlib

open OMA.S_mo_507763
universe u

private def Node (A : ℕ → Type u) := Σ n : ℕ, (i : Fin n) → A i

private theorem nodes (A : ℕ → Type u) (h : ∀ n, Nonempty (A n)) (n : ℕ) :
    Nonempty ((i : Fin n) → A i) := by
  induction n with
  | zero => exact ⟨fun i => nomatch i⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨a⟩ := h n
    exact ⟨Fin.lastCases a f⟩

private theorem matching {X : Type u} (h : Halves X) :
    ∃ f : X → X, Function.Involutive f ∧ ∀ x, f x ≠ x := by
  classical
  obtain ⟨s, ⟨e⟩⟩ := h
  let f (x : X) : X := if hx : x ∈ s then (e ⟨x,hx⟩).val else (e.symm ⟨x,hx⟩).val
  refine ⟨f, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · have hn := (e ⟨x,hx⟩).property
      simp [f, hx, show (e ⟨x,hx⟩).val ∉ s from hn]
    · have hp := (e.symm ⟨x,hx⟩).property
      simp [f,hx,hp]
  · intro x he
    by_cases hx : x ∈ s
    · have hn := (e ⟨x,hx⟩).property
      have hx' : (e ⟨x,hx⟩).val = x := by simpa [f,hx] using he
      exact hn (hx'.symm ▸ hx)
    · have hp := (e.symm ⟨x,hx⟩).property
      have hx' : (e.symm ⟨x,hx⟩).val = x := by simpa [f,hx] using he
      exact hx (hx' ▸ hp)

private theorem ray {X : Type u} (f : X → X) (hf : Function.Involutive f)
    (g : Option X → Option X) (hg : Function.Involutive g) (gn : ∀ x, g x ≠ x)
    (fnn : ∀ x, f x ≠ x) : ∃ r : ℕ → Option X, Function.Injective r := by
  let F := Option.map f
  have hF : Function.Involutive F := by intro x; cases x <;> simp [F,hf _]
  let T := F ∘ g
  have ti : Function.Injective T := hF.injective.comp hg.injective
  let r (n : ℕ) := T^[n] none
  have step (n : ℕ) : r (n+1) = F (g (r n)) := Function.iterate_succ_apply' ..
  have symmRay (a b : ℕ) (h : r (a+b) = none) : F (r a) = r b := by
    induction a generalizing b with
    | zero => change none = r b; simpa using h.symm
    | succ a ih =>
      have he := ih (b+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      rw [step] at he
      rw [step,hF]
      simpa only [hg _] using congrArg g (hF.injective he)
  have nz (n : ℕ) : r (n+1) ≠ none := by
    intro he
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.even_or_odd (n+1) with ⟨k,hk⟩ | ⟨k,hk⟩
      · have hk0 : 0 < k := by omega
        have eq := symmRay k k (by simpa [← hk] using he)
        cases hv : r k with
        | none => exact ih (k-1) (by omega) (by simpa [Nat.sub_add_cancel hk0] using hv)
        | some x => exact fnn x (Option.some.inj (by simpa [hv,F] using eq))
      · have eq := symmRay k (k+1) (by convert he using 2 <;> omega)
        rw [step] at eq
        exact gn _ (hF.injective eq).symm
  refine ⟨r, ?_⟩
  intro a b he
  wlog hab : a ≤ b generalizing a b
  · exact (this he.symm (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  cases d with
  | zero => rfl
  | succ d =>
    have eq : none = r (d+1) := ti.iterate a (by simpa [r,Function.iterate_add_apply] using he)
    exact False.elim (nz d eq.symm)

theorem OMA.solution : type_of% @OMA.S_mo_507763.main := by
  intro H A hf hn
  let X := Node A
  have sur : Function.Surjective (fun x : X => x.1) := fun n => (nodes A hn n).elim fun p => ⟨⟨n,p⟩,rfl⟩
  haveI : Infinite X := Infinite.of_surjective _ sur
  obtain ⟨f,fi,fnn⟩ := matching (H X inferInstance)
  obtain ⟨g,gi,gn⟩ := matching (H (Option X) inferInstance)
  obtain ⟨r,ri⟩ := ray f fi g gi gn fnn
  let length : Option X → ℕ := Option.elim' 0 Sigma.fst
  have ub (n : ℕ) : ∃ k, n < length (r k) := by
    by_contra! hb
    let Y := Option (Σ i : Fin (n+1), (j : Fin i.val) → A j)
    letI (n : ℕ) : Finite (A n) := hf n
    haveI : Finite Y := inferInstanceAs (Finite (Option (Σ i : Fin (n+1), (j : Fin i.val) → A j)))
    let enc : (z : Option X) → length z ≤ n → Y := fun z => match z with
      | none => fun _ => none
      | some ⟨d,p⟩ => fun hd => some ⟨⟨d,Nat.lt_succ_of_le hd⟩,p⟩
    let dec : Y → Option X := Option.map fun q => ⟨q.1.val,q.2⟩
    have ed (z : Option X) (h : length z ≤ n) : dec (enc z h) = z := by cases z <;> rfl
    let E (k : ℕ) := enc (r k) (hb k)
    have inj : Function.Injective E := by
      intro a b h
      apply ri
      rw [← ed (r a) (hb a),← ed (r b) (hb b)]
      exact congrArg dec h
    haveI : Finite ℕ := Finite.of_injective E inj
    exact not_finite ℕ
  classical
  let k (n : ℕ) := Nat.find (ub n)
  refine ⟨fun n => ?_⟩
  have hk : n < length (r (k n)) := Nat.find_spec (ub n)
  cases he : r (k n) with
  | none => rw [he] at hk; exact False.elim (Nat.not_lt_zero n hk)
  | some p => rw [he] at hk; exact p.2 ⟨n,hk⟩
