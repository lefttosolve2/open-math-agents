import OMAStatements.S_mo_397092
import Mathlib

/-!
Part 1 is the standard HSP argument via the fact that homomorphisms commute with term
evaluation and that products evaluate terms coordinatewise. Part 2 uses functionality of the
implicit specification. Parts 3 to 5 transfer the variety equations to the raw operations,
prove uniqueness of inverses, pseudo-inverses and complements, and exhibit the subalgebras
N of Z, Z of Q and the three element chain inside Bool x Bool.
-/

open OMA.S_mo_397092 in
theorem OMA.solution : type_of% @OMA.S_mo_397092.main := by
  have hhom : ∀ (L : Signature) (A B : Alg L) (f : AlgHom A B) (n : ℕ) (env : Fin n → A.carrier)
      (t : Term L n), f.toFun (evalTerm A env t) = evalTerm B (fun i => f.toFun (env i)) t := by
    intro L A B f n env t
    induction t with
    | var i => rfl
    | app op args ih =>
      show f.toFun (A.eval op (fun i => evalTerm A env (args i))) =
        B.eval op (fun i => evalTerm B (fun j => f.toFun (env j)) (args i))
      rw [f.map_op]
      exact congrArg (B.eval op) (funext ih)
  have hprod : ∀ (L : Signature) (I : Type) (F : I → Alg L) (n : ℕ)
      (env : Fin n → (AlgProd I F).carrier) (t : Term L n) (i : I),
      evalTerm (AlgProd I F) env t i = evalTerm (F i) (fun j => env j i) t := by
    intro L I F n env t i
    induction t with
    | var j => rfl
    | app op args ih =>
      show (F i).eval op (fun j => evalTerm (AlgProd I F) env (args j) i) =
        (F i).eval op (fun j => evalTerm (F i) (fun k => env k i) (args j))
      exact congrArg ((F i).eval op) (funext ih)
  have hext : ∀ {α β : Type} (g : α → β) {k : ℕ} (xs : Fin k → α) (y : α),
      (fun j => g (extendEnv xs y j)) = extendEnv (fun i => g (xs i)) (g y) := by
    intro α β g k xs y
    funext j
    exact apply_dite g _ _ _
  have hbin : ∀ (L : Signature) (A : Alg L) (n : ℕ) (env : Fin n → A.carrier) (op : L.Op)
      (h : L.arity op = 2) (t₁ t₂ : Term L n),
      evalTerm A env (binTerm op h t₁ t₂) =
        A.eval op (fun i => if i.val = 0 then evalTerm A env t₁ else evalTerm A env t₂) := by
    intro L A n env op h t₁ t₂
    exact congrArg (A.eval op) (funext fun i => apply_ite (evalTerm A env) _ _ _)
  have hnull : ∀ (L : Signature) (A : Alg L) (n : ℕ) (env : Fin n → A.carrier) (op : L.Op)
      (h : L.arity op = 0),
      evalTerm A env (nullTerm op h) = A.eval op (fun i => Fin.elim0 (h ▸ i)) := by
    intro L A n env op h
    exact congrArg (A.eval op) (funext fun i => Fin.elim0 (h ▸ i))
  have hb2 : ∀ {L : Signature} {A : Alg L} {n : ℕ} {env : Fin n → A.carrier} {op : L.Op}
      {h : L.arity op = 2} {t₁ t₂ : Term L n} {a b : A.carrier},
      evalTerm A env t₁ = a → evalTerm A env t₂ = b →
      evalTerm A env (binTerm op h t₁ t₂) = A.eval op (fun i => if i.val = 0 then a else b) := by
    intro L A n env op h t₁ t₂ a b ha hb
    subst ha hb
    exact hbin L A n env op h t₁ t₂
  have hvar : ∀ (L : Signature) (E : Type) (eqs : E → Equation L),
      IsHSPClosed (Variety L E eqs) := by
    intro L E eqs
    refine ⟨?_, ?_, ?_⟩
    · rintro A B hA ⟨f, hf⟩ e env
      choose g hg using fun i => hf (env i)
      have h1 := congrArg f.toFun (hA e g)
      rw [hhom, hhom] at h1
      have hge : (fun i => f.toFun (g i)) = env := funext hg
      rw [hge] at h1
      exact h1
    · rintro A B hB ⟨f, hf⟩ e env
      apply hf
      rw [hhom, hhom]
      exact hB e _
    · intro I F hF e env
      funext i
      rw [hprod, hprod]
      exact hF i e _
  have vnr_uniq : ∀ (R : Type) [CommRing R] (x a b : R), x * x * a = x → a * a * x = a →
      x * x * b = x → b * b * x = b → a = b := by
    intro R _ x a b h1 h2 h3 h4
    linear_combination (-1 : R) * h2 + h4 + (a + b) * (b * h1 - a * h3)
  refine ⟨hvar, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro L E eqs k S hFun
    have hH : ClosedH (NearSubvariety (Variety L E eqs) S) := by
      rintro A B ⟨hA, hsol⟩ ⟨f, hf⟩
      refine ⟨(hvar L E eqs).1 A B hA ⟨f, hf⟩, ?_⟩
      intro xs
      choose g hg using fun i => hf (xs i)
      obtain ⟨y, hy⟩ := hsol g
      refine ⟨f.toFun y, fun s => ?_⟩
      have h1 := congrArg f.toFun (hy s)
      rw [hhom, hhom, hext] at h1
      have hge : (fun i => f.toFun (g i)) = xs := funext hg
      rw [hge] at h1
      exact h1
    have hP : ClosedP (NearSubvariety (Variety L E eqs) S) := by
      intro I F hF
      refine ⟨(hvar L E eqs).2.2 I F (fun i => (hF i).1), ?_⟩
      intro xs
      choose y hy using fun i => (hF i).2 (fun j => xs j i)
      refine ⟨y, fun s => ?_⟩
      funext i
      have henv : (fun j => extendEnv xs y j i) = extendEnv (fun j => xs j i) (y i) := by
        funext j
        exact apply_dite (fun p : ∀ i, (F i).carrier => p i) _ _ _
      rw [hprod, hprod, henv]
      exact hy i s
    refine ⟨?_, ?_, hH, hP, ⟨fun h => h.2.1, fun hS => ⟨hH, hS, hP⟩⟩⟩
    · intro A B hA hB f xs
      apply hFun (reduct B) hB.1 (fun i => f.toFun (xs i))
      · intro i
        have h1 := congrArg f.toFun (hA.2 xs i)
        rw [hhom, hhom] at h1
        have he := hext f.toFun xs (A.eval none xs)
        exact (congrArg (fun env => evalTerm (reduct B) env (S.lhs i)) he).symm.trans
          (h1.trans (congrArg (fun env => evalTerm (reduct B) env (S.rhs i)) he))
      · exact hB.2 _
    · intro A₁ A₂ h1 h2 hr
      obtain ⟨C, e1⟩ := A₁
      obtain ⟨C2, e2⟩ := A₂
      have hc : C = C2 := congrArg Alg.carrier hr
      subst hc
      have hev := eq_of_heq (Alg.mk.inj hr).2
      have he : ∀ (op : L.Op) (v : Fin (L.arity op) → C), e1 (some op) v = e2 (some op) v :=
        fun op v => congrFun (congrFun hev op) v
      have hterm : ∀ (n : ℕ) (env : Fin n → C) (t : Term L n),
          evalTerm (reduct (⟨C, e1⟩ : Alg (ExpandSig L k))) env t =
            evalTerm (reduct (⟨C, e2⟩ : Alg (ExpandSig L k))) env t := by
        intro n env t
        induction t with
        | var i => rfl
        | app op args ih =>
          show e1 (some op) (fun i => evalTerm (reduct (⟨C, e1⟩ : Alg (ExpandSig L k))) env (args i)) =
            e2 (some op) (fun i => evalTerm (reduct (⟨C, e2⟩ : Alg (ExpandSig L k))) env (args i))
          exact (he op _).trans (congrArg (e2 (some op)) (funext ih))
      have he1 : e1 = e2 := by
        funext op v
        cases op with
        | none =>
          apply hFun (reduct (⟨C, e2⟩ : Alg (ExpandSig L k))) h2.1 v
          · intro i
            have h3 := h1.2 v i
            exact Eq.trans (Eq.symm (hterm _ _ _)) (Eq.trans h3 (hterm _ _ _))
          · exact h2.2 v
        | some op => exact he op v
      subst he1
      rfl
  · intro A hA xs y1 y2 h1 h2
    let M : A.carrier → A.carrier → A.carrier :=
      fun a b => A.eval MonOp.mul (fun i => if i.val = 0 then a else b)
    let E : A.carrier := A.eval MonOp.one (fun i => Fin.elim0 (i : Fin 0))
    let x : A.carrier := xs ⟨0, (by decide : 0 < 1)⟩
    have e0 : ∀ a b c, M (M a b) c = M a (M b c) := by
      intro a b c
      have h : evalTerm A ![a, b, c] (binTerm (L := monoidSig) MonOp.mul rfl
          (binTerm MonOp.mul rfl (.var 0) (.var 1)) (.var 2)) =
        evalTerm A ![a, b, c] (binTerm (L := monoidSig) MonOp.mul rfl (.var 0)
          (binTerm MonOp.mul rfl (.var 1) (.var 2))) := hA ⟨0, (by decide : 0 < 3)⟩ ![a, b, c]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hb2 rfl rfl) rfl
      · exact hb2 rfl (hb2 rfl rfl)
    have e1 : ∀ a, M E a = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := monoidSig) MonOp.mul rfl
          (nullTerm MonOp.one rfl) (.var 0)) = evalTerm A ![a] (.var 0) :=
        hA ⟨1, (by decide : 1 < 3)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hnull _ _ _ _ _ _) rfl
      · rfl
    have e2 : ∀ a, M a E = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := monoidSig) MonOp.mul rfl
          (.var 0) (nullTerm MonOp.one rfl)) = evalTerm A ![a] (.var 0) :=
        hA ⟨2, (by decide : 2 < 3)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl (hnull _ _ _ _ _ _)
      · rfl
    have s : ∀ y, SatisfiesSpec groupSpec A xs y → M x y = E ∧ M y x = E := by
      intro y hy
      have h0 : evalTerm A (extendEnv xs y) (binTerm (L := monoidSig) MonOp.mul rfl
          (.var 0) (.var 1)) = evalTerm A (extendEnv xs y) (nullTerm (L := monoidSig) MonOp.one rfl) :=
        hy ⟨0, (by decide : 0 < 2)⟩
      have h1 : evalTerm A (extendEnv xs y) (binTerm (L := monoidSig) MonOp.mul rfl
          (.var 1) (.var 0)) = evalTerm A (extendEnv xs y) (nullTerm (L := monoidSig) MonOp.one rfl) :=
        hy ⟨1, (by decide : 1 < 2)⟩
      refine ⟨Eq.trans (Eq.symm ?_) (Eq.trans h0 ?_), Eq.trans (Eq.symm ?_) (Eq.trans h1 ?_)⟩
      · exact hb2 rfl rfl
      · exact hnull _ _ _ _ _ _
      · exact hb2 rfl rfl
      · exact hnull _ _ _ _ _ _
    obtain ⟨-, s11⟩ := s y1 h1
    obtain ⟨s20, -⟩ := s y2 h2
    calc y1 = M y1 E := (e2 y1).symm
      _ = M y1 (M x y2) := by rw [s20]
      _ = M (M y1 x) y2 := (e0 y1 x y2).symm
      _ = M E y2 := by rw [s11]
      _ = y2 := e1 y2
  · intro hS
    let evN : (op : monoidSig.Op) → (Fin (monoidSig.arity op) → ℕ) → ℕ := fun op v =>
      MonOp.casesOn (motive := fun op => (Fin (monoidSig.arity op) → ℕ) → ℕ) op
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ + w ⟨1, (by decide : 1 < 2)⟩) (fun _ => 0) v
    let evZ : (op : monoidSig.Op) → (Fin (monoidSig.arity op) → ℤ) → ℤ := fun op v =>
      MonOp.casesOn (motive := fun op => (Fin (monoidSig.arity op) → ℤ) → ℤ) op
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ + w ⟨1, (by decide : 1 < 2)⟩) (fun _ => 0) v
    have hint : NearSubvariety monoidVariety groupSpec (Alg.mk ℤ evZ) := by
      refine ⟨?_, ?_⟩
      · intro e
        rcases e with ⟨_ | _ | _ | n, he⟩
        · intro env
          exact add_assoc (env ⟨0, (by decide : 0 < 3)⟩) (env ⟨1, (by decide : 1 < 3)⟩)
            (env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact zero_add (env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact add_zero (env ⟨0, (by decide : 0 < 1)⟩)
        · exact absurd he (by omega)
      · intro xs
        refine ⟨-(xs ⟨0, (by decide : 0 < 1)⟩ : ℤ), ?_⟩
        intro i
        rcases i with ⟨_ | _ | n, hi⟩
        · exact add_neg_cancel (xs ⟨0, (by decide : 0 < 1)⟩ : ℤ)
        · exact neg_add_cancel (xs ⟨0, (by decide : 0 < 1)⟩ : ℤ)
        · exact absurd hi (by omega)
    have hnat : ¬ NearSubvariety monoidVariety groupSpec (Alg.mk ℕ evN) := by
      rintro ⟨-, hsol⟩
      obtain ⟨y, hy⟩ := hsol (fun _ => (1 : ℕ))
      have h : (1 : ℕ) + (y : ℕ) = 0 := hy ⟨0, (by decide : 0 < 2)⟩
      omega
    refine hnat (hS (Alg.mk ℕ evN) (Alg.mk ℤ evZ) hint ⟨⟨fun n : ℕ => (n : ℤ), ?_⟩, Nat.cast_injective⟩)
    intro op v
    cases op
    · exact Nat.cast_add (v ⟨0, (by decide : 0 < 2)⟩) (v ⟨1, (by decide : 1 < 2)⟩)
    · rfl
  · intro A hA xs y1 y2 h1 h2
    let Ad : A.carrier → A.carrier → A.carrier :=
      fun a b => A.eval RingOp.add (fun i => if i.val = 0 then a else b)
    let Mu : A.carrier → A.carrier → A.carrier :=
      fun a b => A.eval RingOp.mul (fun i => if i.val = 0 then a else b)
    let Ng : A.carrier → A.carrier := fun a => A.eval RingOp.neg (fun _ => a)
    let Z : A.carrier := A.eval RingOp.zero (fun i => Fin.elim0 (i : Fin 0))
    let O : A.carrier := A.eval RingOp.one (fun i => Fin.elim0 (i : Fin 0))
    let x : A.carrier := xs ⟨0, (by decide : 0 < 1)⟩
    have r0 : ∀ a b c, Ad (Ad a b) c = Ad a (Ad b c) := by
      intro a b c
      have h : evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.add rfl
          (binTerm RingOp.add rfl (.var 0) (.var 1)) (.var 2)) =
        evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.add rfl (.var 0)
          (binTerm RingOp.add rfl (.var 1) (.var 2))) := hA ⟨0, (by decide : 0 < 8)⟩ ![a, b, c]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hb2 rfl rfl) rfl
      · exact hb2 rfl (hb2 rfl rfl)
    have r2 : ∀ a, Ad Z a = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := commRingSig) RingOp.add rfl
          (nullTerm RingOp.zero rfl) (.var 0)) = evalTerm A ![a] (.var 0) :=
        hA ⟨2, (by decide : 2 < 8)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hnull _ _ _ _ _ _) rfl
      · rfl
    have r3 : ∀ a, Ad (Ng a) a = Z := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := commRingSig) RingOp.add rfl
          (unTerm RingOp.neg rfl (.var 0)) (.var 0)) =
        evalTerm A ![a] (nullTerm (L := commRingSig) RingOp.zero rfl) :=
        hA ⟨3, (by decide : 3 < 8)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl rfl
      · exact hnull _ _ _ _ _ _
    have r4 : ∀ a b c, Mu (Mu a b) c = Mu a (Mu b c) := by
      intro a b c
      have h : evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.mul rfl
          (binTerm RingOp.mul rfl (.var 0) (.var 1)) (.var 2)) =
        evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.mul rfl (.var 0)
          (binTerm RingOp.mul rfl (.var 1) (.var 2))) := hA ⟨4, (by decide : 4 < 8)⟩ ![a, b, c]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hb2 rfl rfl) rfl
      · exact hb2 rfl (hb2 rfl rfl)
    have r5 : ∀ a b, Mu a b = Mu b a := by
      intro a b
      have h : evalTerm A ![a, b] (binTerm (L := commRingSig) RingOp.mul rfl (.var 0) (.var 1)) =
        evalTerm A ![a, b] (binTerm (L := commRingSig) RingOp.mul rfl (.var 1) (.var 0)) :=
        hA ⟨5, (by decide : 5 < 8)⟩ ![a, b]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl rfl
      · exact hb2 rfl rfl
    have r6 : ∀ a, Mu O a = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := commRingSig) RingOp.mul rfl
          (nullTerm RingOp.one rfl) (.var 0)) = evalTerm A ![a] (.var 0) :=
        hA ⟨6, (by decide : 6 < 8)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 (hnull _ _ _ _ _ _) rfl
      · rfl
    have r7 : ∀ a b c, Mu a (Ad b c) = Ad (Mu a b) (Mu a c) := by
      intro a b c
      have h : evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.mul rfl (.var 0)
          (binTerm RingOp.add rfl (.var 1) (.var 2))) =
        evalTerm A ![a, b, c] (binTerm (L := commRingSig) RingOp.add rfl
          (binTerm RingOp.mul rfl (.var 0) (.var 1)) (binTerm RingOp.mul rfl (.var 0) (.var 2))) :=
        hA ⟨7, (by decide : 7 < 8)⟩ ![a, b, c]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl (hb2 rfl rfl)
      · exact hb2 (hb2 rfl rfl) (hb2 rfl rfl)
    have s : ∀ y, SatisfiesSpec vnrSpec A xs y → Mu (Mu x x) y = x ∧ Mu (Mu y y) x = y := by
      intro y hy
      have h0 : evalTerm A (extendEnv xs y) (binTerm (L := commRingSig) RingOp.mul rfl
          (binTerm RingOp.mul rfl (.var 0) (.var 0)) (.var 1)) =
          evalTerm A (extendEnv xs y) (.var 0) := hy ⟨0, (by decide : 0 < 2)⟩
      have h1 : evalTerm A (extendEnv xs y) (binTerm (L := commRingSig) RingOp.mul rfl
          (binTerm RingOp.mul rfl (.var 1) (.var 1)) (.var 0)) =
          evalTerm A (extendEnv xs y) (.var 1) := hy ⟨1, (by decide : 1 < 2)⟩
      refine ⟨Eq.trans (Eq.symm ?_) (Eq.trans h0 ?_), Eq.trans (Eq.symm ?_) (Eq.trans h1 ?_)⟩
      · exact hb2 (hb2 rfl rfl) rfl
      · rfl
      · exact hb2 (hb2 rfl rfl) rfl
      · rfl
    exact @vnr_uniq A.carrier
      (@CommRing.ofMinimalAxioms A.carrier ⟨Ad⟩ ⟨Mu⟩ ⟨Ng⟩ ⟨Z⟩ ⟨O⟩ r0 r2 r3 r4 r5 r6 r7)
      x y1 y2 (s y1 h1).1 (s y1 h1).2 (s y2 h2).1 (s y2 h2).2
  · intro hS
    let evZR : (op : commRingSig.Op) → (Fin (commRingSig.arity op) → ℤ) → ℤ := fun op v =>
      RingOp.casesOn (motive := fun op => (Fin (commRingSig.arity op) → ℤ) → ℤ) op
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ + w ⟨1, (by decide : 1 < 2)⟩)
        (fun _ => 0)
        (fun w => -w ⟨0, (by decide : 0 < 1)⟩)
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ * w ⟨1, (by decide : 1 < 2)⟩)
        (fun _ => 1) v
    let evQ : (op : commRingSig.Op) → (Fin (commRingSig.arity op) → ℚ) → ℚ := fun op v =>
      RingOp.casesOn (motive := fun op => (Fin (commRingSig.arity op) → ℚ) → ℚ) op
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ + w ⟨1, (by decide : 1 < 2)⟩)
        (fun _ => 0)
        (fun w => -w ⟨0, (by decide : 0 < 1)⟩)
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ * w ⟨1, (by decide : 1 < 2)⟩)
        (fun _ => 1) v
    have hq : ∀ q : ℚ, q * q * q⁻¹ = q ∧ q⁻¹ * q⁻¹ * q = q⁻¹ := by
      intro q
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · exact ⟨by rw [mul_assoc, mul_inv_cancel₀ hq, mul_one],
          by rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]⟩
    have hrat : NearSubvariety commRingVariety vnrSpec (Alg.mk ℚ evQ) := by
      refine ⟨?_, ?_⟩
      · intro e
        rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, he⟩
        · intro env
          exact add_assoc (env ⟨0, (by decide : 0 < 3)⟩) (env ⟨1, (by decide : 1 < 3)⟩)
            (env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact add_comm (env ⟨0, (by decide : 0 < 2)⟩) (env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact zero_add (env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact neg_add_cancel (env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact mul_assoc (env ⟨0, (by decide : 0 < 3)⟩) (env ⟨1, (by decide : 1 < 3)⟩)
            (env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact mul_comm (env ⟨0, (by decide : 0 < 2)⟩) (env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact one_mul (env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact mul_add (env ⟨0, (by decide : 0 < 3)⟩) (env ⟨1, (by decide : 1 < 3)⟩)
            (env ⟨2, (by decide : 2 < 3)⟩)
        · exact absurd he (by omega)
      · intro xs
        refine ⟨(xs ⟨0, (by decide : 0 < 1)⟩ : ℚ)⁻¹, ?_⟩
        intro i
        rcases i with ⟨_ | _ | n, hi⟩
        · exact (hq (xs ⟨0, (by decide : 0 < 1)⟩)).1
        · exact (hq (xs ⟨0, (by decide : 0 < 1)⟩)).2
        · exact absurd hi (by omega)
    have hint : ¬ NearSubvariety commRingVariety vnrSpec (Alg.mk ℤ evZR) := by
      rintro ⟨-, hsol⟩
      obtain ⟨y, hy⟩ := hsol (fun _ => (2 : ℤ))
      have h : (2 : ℤ) * 2 * (y : ℤ) = 2 := hy ⟨0, (by decide : 0 < 2)⟩
      omega
    refine hint (hS (Alg.mk ℤ evZR) (Alg.mk ℚ evQ) hrat ⟨⟨fun n : ℤ => (n : ℚ), ?_⟩, Int.cast_injective⟩)
    intro op v
    cases op
    · exact Int.cast_add (v ⟨0, (by decide : 0 < 2)⟩) (v ⟨1, (by decide : 1 < 2)⟩)
    · exact Int.cast_zero
    · exact Int.cast_neg (v ⟨0, (by decide : 0 < 1)⟩)
    · exact Int.cast_mul (v ⟨0, (by decide : 0 < 2)⟩) (v ⟨1, (by decide : 1 < 2)⟩)
    · exact Int.cast_one
  · intro A hA xs y1 y2 h1 h2
    let Me : A.carrier → A.carrier → A.carrier :=
      fun a b => A.eval BdlOp.meet (fun i => if i.val = 0 then a else b)
    let Jo : A.carrier → A.carrier → A.carrier :=
      fun a b => A.eval BdlOp.join (fun i => if i.val = 0 then a else b)
    let Bo : A.carrier := A.eval BdlOp.bot (fun i => Fin.elim0 (i : Fin 0))
    let To : A.carrier := A.eval BdlOp.top (fun i => Fin.elim0 (i : Fin 0))
    let x : A.carrier := xs ⟨0, (by decide : 0 < 1)⟩
    have l1 : ∀ a b, Me a b = Me b a := by
      intro a b
      have h : evalTerm A ![a, b] (binTerm (L := bdlSig) BdlOp.meet rfl (.var 0) (.var 1)) =
        evalTerm A ![a, b] (binTerm (L := bdlSig) BdlOp.meet rfl (.var 1) (.var 0)) :=
        hA ⟨1, (by decide : 1 < 11)⟩ ![a, b]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl rfl
      · exact hb2 rfl rfl
    have l4 : ∀ a b, Jo a b = Jo b a := by
      intro a b
      have h : evalTerm A ![a, b] (binTerm (L := bdlSig) BdlOp.join rfl (.var 0) (.var 1)) =
        evalTerm A ![a, b] (binTerm (L := bdlSig) BdlOp.join rfl (.var 1) (.var 0)) :=
        hA ⟨4, (by decide : 4 < 11)⟩ ![a, b]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl rfl
      · exact hb2 rfl rfl
    have l8 : ∀ a b c, Me a (Jo b c) = Jo (Me a b) (Me a c) := by
      intro a b c
      have h : evalTerm A ![a, b, c] (binTerm (L := bdlSig) BdlOp.meet rfl (.var 0)
          (binTerm BdlOp.join rfl (.var 1) (.var 2))) =
        evalTerm A ![a, b, c] (binTerm (L := bdlSig) BdlOp.join rfl
          (binTerm BdlOp.meet rfl (.var 0) (.var 1)) (binTerm BdlOp.meet rfl (.var 0) (.var 2))) :=
        hA ⟨8, (by decide : 8 < 11)⟩ ![a, b, c]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl (hb2 rfl rfl)
      · exact hb2 (hb2 rfl rfl) (hb2 rfl rfl)
    have l9 : ∀ a, Me a To = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := bdlSig) BdlOp.meet rfl
          (.var 0) (nullTerm BdlOp.top rfl)) = evalTerm A ![a] (.var 0) :=
        hA ⟨9, (by decide : 9 < 11)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl (hnull _ _ _ _ _ _)
      · rfl
    have l10 : ∀ a, Jo a Bo = a := by
      intro a
      have h : evalTerm A ![a] (binTerm (L := bdlSig) BdlOp.join rfl
          (.var 0) (nullTerm BdlOp.bot rfl)) = evalTerm A ![a] (.var 0) :=
        hA ⟨10, (by decide : 10 < 11)⟩ ![a]
      refine Eq.trans (Eq.symm ?_) (Eq.trans h ?_)
      · exact hb2 rfl (hnull _ _ _ _ _ _)
      · rfl
    have s : ∀ y, SatisfiesSpec boolSpec A xs y → Me x y = Bo ∧ Jo x y = To := by
      intro y hy
      have h0 : evalTerm A (extendEnv xs y) (binTerm (L := bdlSig) BdlOp.meet rfl
          (.var 0) (.var 1)) = evalTerm A (extendEnv xs y) (nullTerm (L := bdlSig) BdlOp.bot rfl) :=
        hy ⟨0, (by decide : 0 < 2)⟩
      have h1 : evalTerm A (extendEnv xs y) (binTerm (L := bdlSig) BdlOp.join rfl
          (.var 0) (.var 1)) = evalTerm A (extendEnv xs y) (nullTerm (L := bdlSig) BdlOp.top rfl) :=
        hy ⟨1, (by decide : 1 < 2)⟩
      refine ⟨Eq.trans (Eq.symm ?_) (Eq.trans h0 ?_), Eq.trans (Eq.symm ?_) (Eq.trans h1 ?_)⟩
      · exact hb2 rfl rfl
      · exact hnull _ _ _ _ _ _
      · exact hb2 rfl rfl
      · exact hnull _ _ _ _ _ _
    have key : ∀ a b, Me x a = Bo → Jo x b = To → a = Me a b := by
      intro a b ha hb
      calc a = Me a To := (l9 a).symm
        _ = Me a (Jo x b) := by rw [hb]
        _ = Jo (Me a x) (Me a b) := l8 a x b
        _ = Jo Bo (Me a b) := by rw [l1 a x, ha]
        _ = Jo (Me a b) Bo := l4 _ _
        _ = Me a b := l10 _
    obtain ⟨s10, s11⟩ := s y1 h1
    obtain ⟨s20, s21⟩ := s y2 h2
    calc y1 = Me y1 y2 := key y1 y2 s10 s21
      _ = Me y2 y1 := l1 y1 y2
      _ = y2 := (key y2 y1 s20 s11).symm
  · intro hS
    let evB : (op : bdlSig.Op) → (Fin (bdlSig.arity op) → Bool × Bool) → Bool × Bool :=
      fun op v =>
      BdlOp.casesOn (motive := fun op => (Fin (bdlSig.arity op) → Bool × Bool) → Bool × Bool) op
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ ⊓ w ⟨1, (by decide : 1 < 2)⟩)
        (fun w => w ⟨0, (by decide : 0 < 2)⟩ ⊔ w ⟨1, (by decide : 1 < 2)⟩)
        (fun _ => ⊥) (fun _ => ⊤) v
    have hm : ∀ a b : Bool × Bool, a ≠ (true, false) → b ≠ (true, false) →
        a ⊓ b ≠ (true, false) := by decide
    have hj : ∀ a b : Bool × Bool, a ≠ (true, false) → b ≠ (true, false) →
        a ⊔ b ≠ (true, false) := by decide
    let evS : (op : bdlSig.Op) → (Fin (bdlSig.arity op) → {p : Bool × Bool // p ≠ (true, false)}) →
        {p : Bool × Bool // p ≠ (true, false)} := fun op v =>
      BdlOp.casesOn (motive := fun op => (Fin (bdlSig.arity op) →
          {p : Bool × Bool // p ≠ (true, false)}) → {p : Bool × Bool // p ≠ (true, false)}) op
        (fun w => ⟨(w ⟨0, (by decide : 0 < 2)⟩).1 ⊓ (w ⟨1, (by decide : 1 < 2)⟩).1,
          hm _ _ (w ⟨0, (by decide : 0 < 2)⟩).2 (w ⟨1, (by decide : 1 < 2)⟩).2⟩)
        (fun w => ⟨(w ⟨0, (by decide : 0 < 2)⟩).1 ⊔ (w ⟨1, (by decide : 1 < 2)⟩).1,
          hj _ _ (w ⟨0, (by decide : 0 < 2)⟩).2 (w ⟨1, (by decide : 1 < 2)⟩).2⟩)
        (fun _ => ⟨⊥, by decide⟩) (fun _ => ⟨⊤, by decide⟩) v
    have hB : NearSubvariety bdlVariety boolSpec (Alg.mk (Bool × Bool) evB) := by
      refine ⟨?_, ?_⟩
      · intro e
        rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, he⟩
        · intro env
          exact inf_assoc (a := env ⟨0, (by decide : 0 < 3)⟩) (b := env ⟨1, (by decide : 1 < 3)⟩)
            (c := env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact inf_comm (a := env ⟨0, (by decide : 0 < 2)⟩) (b := env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact inf_idem (a := env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact sup_assoc (a := env ⟨0, (by decide : 0 < 3)⟩) (b := env ⟨1, (by decide : 1 < 3)⟩)
            (c := env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact sup_comm (a := env ⟨0, (by decide : 0 < 2)⟩) (b := env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact sup_idem (a := env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact inf_sup_self (a := env ⟨0, (by decide : 0 < 2)⟩) (b := env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact sup_inf_self (a := env ⟨0, (by decide : 0 < 2)⟩) (b := env ⟨1, (by decide : 1 < 2)⟩)
        · intro env
          exact inf_sup_left (a := env ⟨0, (by decide : 0 < 3)⟩) (b := env ⟨1, (by decide : 1 < 3)⟩)
            (c := env ⟨2, (by decide : 2 < 3)⟩)
        · intro env
          exact inf_top_eq (a := env ⟨0, (by decide : 0 < 1)⟩)
        · intro env
          exact sup_bot_eq (a := env ⟨0, (by decide : 0 < 1)⟩)
        · exact absurd he (by omega)
      · intro xs
        refine ⟨(xs ⟨0, (by decide : 0 < 1)⟩ : Bool × Bool)ᶜ, ?_⟩
        intro i
        rcases i with ⟨_ | _ | n, hi⟩
        · exact inf_compl_eq_bot (a := (xs ⟨0, (by decide : 0 < 1)⟩ : Bool × Bool))
        · exact sup_compl_eq_top (x := (xs ⟨0, (by decide : 0 < 1)⟩ : Bool × Bool))
        · exact absurd hi (by omega)
    have hA : ¬ NearSubvariety bdlVariety boolSpec
        (Alg.mk {p : Bool × Bool // p ≠ (true, false)} evS) := by
      rintro ⟨-, hsol⟩
      obtain ⟨⟨⟨a, b⟩, hab⟩, hy⟩ := hsol (fun _ => ⟨(false, true), by decide⟩)
      have h0 : ((false, true) : Bool × Bool) ⊓ (a, b) = ⊥ :=
        congrArg Subtype.val (hy ⟨0, (by decide : 0 < 2)⟩)
      have h1 : ((false, true) : Bool × Bool) ⊔ (a, b) = ⊤ :=
        congrArg Subtype.val (hy ⟨1, (by decide : 1 < 2)⟩)
      have key : ∀ a b : Bool, ((a, b) : Bool × Bool) ≠ (true, false) →
          ((false, true) : Bool × Bool) ⊓ (a, b) = ⊥ →
          ((false, true) : Bool × Bool) ⊔ (a, b) = ⊤ → False := by decide
      exact key a b hab h0 h1
    refine hA (hS (Alg.mk {p : Bool × Bool // p ≠ (true, false)} evS) (Alg.mk (Bool × Bool) evB)
      hB ⟨⟨fun p => p.1, ?_⟩, Subtype.val_injective⟩)
    intro op v
    cases op <;> rfl
