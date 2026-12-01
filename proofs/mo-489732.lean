import OMAStatements.S_mo_489732

open OMA.S_mo_489732

theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  let Digits := (n : ℕ) → Fin (digitCount p q n)
  let encode (a : Ray T) : Digits := fun n =>
    (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩
  let vertices (digits : Digits) : (n : ℕ) → T.Level n :=
    Nat.rec T.root (fun n v => (T.child n v (digits n)).1)
  let decode (digits : Digits) : Ray T :=
    ⟨vertices digits, rfl, fun n => (T.child n (vertices digits n) (digits n)).2⟩
  have child_encode (a : Ray T) (n : ℕ) :
      (T.child n (a.1 n) (encode a n)).1 = a.1 (n + 1) :=
    congrArg Subtype.val ((T.child n (a.1 n)).apply_symm_apply ⟨_, a.2.2 n⟩)
  refine ⟨{ toFun := encode, invFun := decode, left_inv := ?_, right_inv := ?_ }, child_encode⟩
  · intro a
    apply Subtype.ext
    funext n
    change vertices (encode a) n = a.1 n
    induction n with
    | zero => exact a.2.1.symm
    | succ n ih =>
      change (T.child n (vertices (encode a) n) (encode a n)).1 = a.1 (n + 1)
      rw [ih, child_encode]
  · intro digits
    funext n
    apply (T.child n (vertices digits n)).injective
    apply Subtype.ext
    exact child_encode (decode digits) n
