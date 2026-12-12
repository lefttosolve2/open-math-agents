import OMAStatements.S_mo_121491

/-!
# Proof of MathOverflow 121491: Newton point and Newton polygon stratifications
-/

namespace OMA.P_mo_121491

open OMA.S_mo_121491

/-! ### Section 1: Elementary `OrdDivGrp` arithmetic & order lemmas -/

private theorem add_zero {Q : Type} (oQ : OrdDivGrp Q) (a : Q) : oQ.add a oQ.zero = a := by
  rw [oQ.add_comm, oQ.zero_add]

private theorem neg_add {Q : Type} (oQ : OrdDivGrp Q) (a : Q) : oQ.add (oQ.neg a) a = oQ.zero := by
  rw [oQ.add_comm, oQ.add_neg]

private theorem add_left_cancel {Q : Type} (oQ : OrdDivGrp Q) (a b c : Q)
    (h : oQ.add a b = oQ.add a c) : b = c := by
  have h1 := congrArg (fun x => oQ.add (oQ.neg a) x) h
  rw [← oQ.add_assoc, ← oQ.add_assoc, neg_add, oQ.zero_add, oQ.zero_add] at h1
  exact h1

private theorem neg_neg {Q : Type} (oQ : OrdDivGrp Q) (a : Q) : oQ.neg (oQ.neg a) = a := by
  apply add_left_cancel oQ (oQ.neg a)
  rw [oQ.add_neg, neg_add]

private theorem add_sub_cancel {Q : Type} (oQ : OrdDivGrp Q) (a b : Q) :
    oQ.add a (sub oQ b a) = b := by
  dsimp [sub]
  rw [oQ.add_comm b (oQ.neg a), ← oQ.add_assoc, oQ.add_neg, oQ.zero_add]

private theorem sub_sub_cancel {Q : Type} (oQ : OrdDivGrp Q) (c a : Q) :
    sub oQ c (sub oQ c a) = a := by
  apply add_left_cancel oQ (sub oQ c a)
  rw [add_sub_cancel, oQ.add_comm, add_sub_cancel]

private theorem sub_eq_iff {Q : Type} (oQ : OrdDivGrp Q) (c a b : Q) :
    sub oQ c a = b ↔ oQ.add a b = c := by
  constructor
  · intro h
    rw [← h, add_sub_cancel]
  · intro h
    apply add_left_cancel oQ a
    rw [add_sub_cancel, h]

private theorem sub_self_eq_iff {Q : Type} (oQ : OrdDivGrp Q) (c a : Q) :
    sub oQ c a = a ↔ oQ.add a a = c :=
  sub_eq_iff oQ c a a

private theorem sub_inj {Q : Type} (oQ : OrdDivGrp Q) (c a b : Q)
    (h : sub oQ c a = sub oQ c b) : a = b := by
  have h1 := congrArg (fun x => sub oQ c x) h
  rw [sub_sub_cancel, sub_sub_cancel] at h1
  exact h1

private theorem add_le_add {Q : Type} (oQ : OrdDivGrp Q) {a b c d : Q}
    (h1 : oQ.le a b) (h2 : oQ.le c d) : oQ.le (oQ.add a c) (oQ.add b d) := by
  have hL : oQ.le (oQ.add a c) (oQ.add a d) := oQ.add_le_add_left c d a h2
  have hR : oQ.le (oQ.add a d) (oQ.add b d) := by
    rw [oQ.add_comm a d, oQ.add_comm b d]
    exact oQ.add_le_add_left a b d h1
  exact oQ.le_trans _ _ _ hL hR

private theorem add_lt_add {Q : Type} (oQ : OrdDivGrp Q) {a b c d : Q}
    (h1 : oQ.le a b ∧ a ≠ b) (h2 : oQ.le c d) :
    oQ.le (oQ.add a c) (oQ.add b d) ∧ oQ.add a c ≠ oQ.add b d := by
  refine ⟨add_le_add oQ h1.1 h2, ?_⟩
  intro heq
  have h3 : oQ.le (oQ.add b c) (oQ.add b d) := oQ.add_le_add_left c d b h2
  rw [← heq] at h3
  have h4 : oQ.le (oQ.add a c) (oQ.add b c) := by
    rw [oQ.add_comm a c, oQ.add_comm b c]
    exact oQ.add_le_add_left a b c h1.1
  have h5 : oQ.add a c = oQ.add b c := oQ.le_antisymm _ _ h4 h3
  rw [oQ.add_comm a c, oQ.add_comm b c] at h5
  exact h1.2 (add_left_cancel oQ c a b h5)

private def nsmul {Q : Type} (oQ : OrdDivGrp Q) : Nat → Q → Q
  | 0, _ => oQ.zero
  | n + 1, a => oQ.add (nsmul oQ n a) a

private theorem nsmul_lt_nsmul {Q : Type} (oQ : OrdDivGrp Q) {a b : Q}
    (h : oQ.le a b ∧ a ≠ b) : ∀ n : Nat, n ≥ 1 →
    oQ.le (nsmul oQ n a) (nsmul oQ n b) ∧ nsmul oQ n a ≠ nsmul oQ n b := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp [nsmul]
      rw [oQ.zero_add, oQ.zero_add]
      exact h
    | succ k =>
      have ihm := ih (by omega)
      dsimp [nsmul]
      exact add_lt_add oQ ihm h.1

private theorem nsmul_cancel {Q : Type} (oQ : OrdDivGrp Q) (n : Nat) (hn : n ≥ 1)
    (a b : Q) (h : nsmul oQ n a = nsmul oQ n b) : a = b := by
  rcases oQ.le_total a b with hab | hba
  · by_cases heq : a = b
    · exact heq
    · exact absurd h (nsmul_lt_nsmul oQ ⟨hab, heq⟩ n hn).2
  · by_cases heq : b = a
    · exact heq.symm
    · exact absurd h.symm (nsmul_lt_nsmul oQ ⟨hba, heq⟩ n hn).2

private theorem double_sub_le_iff {Q : Type} (oQ : OrdDivGrp Q) (c a : Q) :
    oQ.le c (oQ.add (sub oQ c a) (sub oQ c a)) ↔ oQ.le (oQ.add a a) c := by
  have hid : oQ.add (oQ.add a a) (oQ.add (sub oQ c a) (sub oQ c a)) = oQ.add c c := by
    have h1 : oQ.add (oQ.add a a) (oQ.add (sub oQ c a) (sub oQ c a)) =
        oQ.add (oQ.add a (sub oQ c a)) (oQ.add a (sub oQ c a)) := by
      rw [oQ.add_assoc, ← oQ.add_assoc a (sub oQ c a) (sub oQ c a),
          oQ.add_comm (oQ.add a (sub oQ c a)) (sub oQ c a),
          ← oQ.add_assoc, oQ.add_assoc a (sub oQ c a) (oQ.add a (sub oQ c a))]
    rw [h1, add_sub_cancel]
  constructor
  · intro h
    have h1 := oQ.add_le_add_left _ _ (oQ.add a a) h
    rw [hid] at h1
    have h2 := oQ.add_le_add_left _ _ (oQ.neg c) h1
    rw [← oQ.add_assoc, oQ.add_comm (oQ.neg c) (oQ.add a a), oQ.add_assoc,
        neg_add, add_zero, ← oQ.add_assoc, neg_add, oQ.zero_add] at h2
    exact h2
  · intro h
    have h1 := oQ.add_le_add_left _ _ (oQ.add (sub oQ c a) (sub oQ c a)) h
    rw [oQ.add_comm (oQ.add (sub oQ c a) (sub oQ c a)) (oQ.add a a), hid] at h1
    have h2 := oQ.add_le_add_left _ _ (oQ.neg c) h1
    rw [← oQ.add_assoc, neg_add, oQ.zero_add,
        ← oQ.add_assoc, oQ.add_comm (oQ.neg c) _, oQ.add_assoc, neg_add, add_zero] at h2
    exact h2

/-! ### Section 2: `finCount`, `finFold`, swapping, and `pairedSlopes` -/

private def finFold {α : Type} (zero : α) (op : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => zero
  | _ + 1, f => op (finFold zero op (fun i => f i.castSucc)) (f (Fin.last _))

private theorem finFold_congr {α : Type} (zero : α) (op : α → α → α) {n : Nat}
    {f g : Fin n → α} (h : ∀ i, f i = g i) : finFold zero op f = finFold zero op g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finFold]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finFold_swap_last {α : Type} (zero : α) (op : α → α → α)
    (op_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (op_comm : ∀ a b, op a b = op b a) :
    ∀ {m : Nat} (f : Fin (m + 1) → α) (k : Fin (m + 1)),
      finFold zero op (fun j =>
        if j = Fin.last m then f k else if j = k then f (Fin.last m) else f j) =
      finFold zero op f := by
  intro m
  induction m with
  | zero =>
    intro f k
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    apply finFold_congr
    intro j
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    subst hj; simp
  | succ r ih =>
    intro f k
    by_cases hk : k = Fin.last (r + 1)
    · subst hk
      apply finFold_congr
      intro j
      by_cases hj : j = Fin.last (r + 1)
      · subst hj; simp
      · simp [hj]
    · have hk_lt : k.1 < r + 1 := by
        have hlt := k.2
        have hne : k.1 ≠ r + 1 := fun h => hk (Fin.ext h)
        omega
      let k' : Fin (r + 1) := ⟨k.1, hk_lt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      let g : Fin (r + 1) → α := fun i =>
        if i = k' then f (Fin.last (r + 1)) else f i.castSucc
      have hLHS : finFold zero op (fun j : Fin (r + 2) =>
          if j = Fin.last (r + 1) then f k else if j = k then f (Fin.last (r + 1)) else f j) =
          op (finFold zero op g) (f k'.castSucc) := by
        show op (finFold zero op (fun i : Fin (r + 1) =>
            if i.castSucc = Fin.last (r + 1) then f k
            else if i.castSucc = k then f (Fin.last (r + 1)) else f i.castSucc))
            (if Fin.last (r + 1) = Fin.last (r + 1) then f k
            else if Fin.last (r + 1) = k then f (Fin.last (r + 1)) else f (Fin.last (r + 1))) =
          op (finFold zero op g) (f k'.castSucc)
        rw [if_pos rfl, hk_eq]
        congr 1
        apply finFold_congr
        intro i
        have hne : i.castSucc ≠ Fin.last (r + 1) := by
          intro h; have hv : i.1 = r + 1 := congrArg Fin.val h; omega
        rw [if_neg hne]
        by_cases hi : i = k'
        · subst hi; simp [g]
        · have hi' : i.castSucc ≠ k'.castSucc := fun h =>
            hi (Fin.ext (congrArg (fun x : Fin (r + 2) => x.1) h))
          simp [g, hi, hi']
      rw [hLHS]
      -- Now swap k' to the last position inside Fin (r + 1)
      have hswap_g := ih g k'
      have hswap_f := ih (fun i : Fin (r + 1) => f i.castSucc) k'
      rw [← hswap_g]
      have hRHS : finFold zero op f =
          op (finFold zero op (fun i : Fin (r + 1) => f i.castSucc)) (f (Fin.last (r + 1))) := rfl
      rw [hRHS, ← hswap_f]
      dsimp [finFold]
      have hsame : (fun i : Fin r =>
          if i.castSucc = Fin.last r then g k'
          else if i.castSucc = k' then g (Fin.last r) else g i.castSucc) =
          (fun i : Fin r =>
          if i.castSucc = Fin.last r then f k'.castSucc
          else if i.castSucc = k' then f (Fin.last r).castSucc else f i.castSucc.castSucc) := by
        funext i
        have hne : i.castSucc ≠ Fin.last r := by
          intro h; have hv : i.1 = r := congrArg Fin.val h; omega
        rw [if_neg hne, if_neg hne]
        by_cases hi : i.castSucc = k'
        · rw [if_pos hi, if_pos hi]
          dsimp [g]
          have hlast_ne : Fin.last r ≠ k' := by
            intro h; rw [← h] at hi; exact hne hi
          rw [if_neg hlast_ne]
        · rw [if_neg hi, if_neg hi]
          dsimp [g]
          rw [if_neg hi]
      rw [hsame, if_pos rfl, if_pos rfl]
      dsimp [g]
      rw [if_pos rfl]
      rw [op_assoc, op_comm (f (Fin.last (r + 1))) (f k'.castSucc), ← op_assoc]

private theorem finCount_eq_finFold {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (u : Fin n → Q) (q : Q) :
    finCount oQ u q =
      finFold 0 Nat.add (fun i => if @Decidable.decide (u i = q) (oQ.decEq _ _) then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finCount, finFold]
    rw [ih]

private theorem exists_eq_of_finCount_pos {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (u : Fin n → Q) (q : Q) (h : finCount oQ u q > 0) :
    ∃ k : Fin n, u k = q := by
  induction n with
  | zero => dsimp [finCount] at h; omega
  | succ m ih =>
    dsimp [finCount] at h
    by_cases hlast : u (Fin.last m) = q
    · exact ⟨Fin.last m, hlast⟩
    · have hdec : @Decidable.decide (u (Fin.last m) = q) (oQ.decEq _ _) = false :=
        @decide_eq_false _ (oQ.decEq _ _) hlast
      rw [hdec] at h
      dsimp at h
      obtain ⟨k, hk⟩ := ih (fun i => u i.castSucc) (by omega)
      exact ⟨k.castSucc, hk⟩

private theorem ind_ite {Q : Type} (oQ : OrdDivGrp Q) (P : Prop) [Decidable P] (a b q : Q) :
    (if @Decidable.decide ((if P then a else b) = q) (oQ.decEq _ _) then 1 else 0) =
      if P then (if @Decidable.decide (a = q) (oQ.decEq _ _) then 1 else 0)
      else (if @Decidable.decide (b = q) (oQ.decEq _ _) then 1 else 0) := by
  by_cases hP : P
  · have h1 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0)
      (if_pos hP : (if P then a else b) = a)
    exact h1.trans (if_pos hP).symm
  · have h1 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0)
      (if_neg hP : (if P then a else b) = b)
    exact h1.trans (if_neg hP).symm

private theorem sameMultiset_fold {Q α : Type} (oQ : OrdDivGrp Q)
    (zero : α) (op : α → α → α)
    (op_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (op_comm : ∀ a b, op a b = op b a)
    (f : Q → α) :
    ∀ {n : Nat} (u v : Fin n → Q), SameMultiset oQ u v →
      finFold zero op (fun i => f (u i)) = finFold zero op (fun i => f (v i)) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro u v hsame
    let x := u (Fin.last m)
    have hpos : finCount oQ v x > 0 := by
      rw [← hsame x]
      dsimp [finCount]
      have hdec : @Decidable.decide (u (Fin.last m) = x) (oQ.decEq _ _) = true :=
        @decide_eq_true _ (oQ.decEq _ _) rfl
      rw [hdec]; dsimp; omega
    obtain ⟨k, hk⟩ := exists_eq_of_finCount_pos oQ v x hpos
    let v' : Fin (m + 1) → Q := fun j =>
      if j = Fin.last m then v k else if j = k then v (Fin.last m) else v j
    have hfold_v : finFold zero op (fun i => f (v' i)) = finFold zero op (fun i => f (v i)) := by
      have hfn : (fun i => f (v' i)) =
          (fun j => if j = Fin.last m then f (v k) else if j = k then f (v (Fin.last m)) else f (v j)) := by
        funext j; dsimp [v']
        by_cases h1 : j = Fin.last m
        · simp [h1]
        · by_cases h2 : j = k
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hfn]
      exact finFold_swap_last zero op op_assoc op_comm (fun i => f (v i)) k
    have hcount_v' : SameMultiset oQ v' v := by
      intro q
      rw [finCount_eq_finFold, finCount_eq_finFold]
      have hfn : (fun i => if @Decidable.decide (v' i = q) (oQ.decEq _ _) then 1 else 0) =
          (fun j => if j = Fin.last m then
              (if @Decidable.decide (v k = q) (oQ.decEq _ _) then 1 else 0)
            else if j = k then
              (if @Decidable.decide (v (Fin.last m) = q) (oQ.decEq _ _) then 1 else 0)
            else
              (if @Decidable.decide (v j = q) (oQ.decEq _ _) then 1 else 0)) := by
        funext j; dsimp [v']; rw [ind_ite, ind_ite]
      rw [hfn]
      exact finFold_swap_last 0 Nat.add Nat.add_assoc Nat.add_comm _ k
    have hsub : SameMultiset oQ (fun i : Fin m => u i.castSucc) (fun i : Fin m => v' i.castSucc) := by
      intro q
      have h1 := (hsame q).trans (hcount_v' q).symm
      dsimp [finCount] at h1
      have hv'last : v' (Fin.last m) = u (Fin.last m) := by
        dsimp [v']; rw [if_pos rfl, hk]
      rw [hv'last] at h1
      omega
    rw [← hfold_v]
    dsimp [finFold]
    have hv'last : v' (Fin.last m) = u (Fin.last m) := by
      dsimp [v']; rw [if_pos rfl, hk]
    rw [ih _ _ hsub, hv'last]

private theorem finSum_eq_finFold {Q : Type} (oQ : OrdDivGrp Q) {n : Nat} (u : Fin n → Q) :
    finSum oQ u = finFold oQ.zero oQ.add u := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [finSum, finFold]; rw [ih]

private theorem sameMultiset_finSum {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (u v : Fin n → Q) (h : SameMultiset oQ u v) : finSum oQ u = finSum oQ v := by
  rw [finSum_eq_finFold, finSum_eq_finFold]
  exact sameMultiset_fold oQ oQ.zero oQ.add oQ.add_assoc oQ.add_comm id u v h

private def concat {α : Type} {m n : Nat} (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α :=
  fun k => if h : k.1 < m then a ⟨k.1, h⟩ else b ⟨k.1 - m, by omega⟩

private theorem finCount_concat {Q : Type} (oQ : OrdDivGrp Q) {m n : Nat}
    (a : Fin m → Q) (b : Fin n → Q) (q : Q) :
    finCount oQ (concat a b) q = finCount oQ a q + finCount oQ b q := by
  induction n with
  | zero =>
    dsimp [finCount]
    have hcon : concat a b = a := by
      funext k
      dsimp [concat]
      have hlt : k.1 < m := k.2
      rw [dif_pos hlt]
    rw [hcon]
  | succ r ih =>
    dsimp [finCount]
    have hcast : (fun i : Fin (m + r) => concat a b i.castSucc) =
        concat a (fun i : Fin r => b i.castSucc) := rfl
    have hlast : concat a b (Fin.last (m + r)) = b (Fin.last r) := by
      dsimp [concat, Fin.last]
      have hge : ¬ (m + r < m) := by omega
      rw [dif_neg hge]
      apply congrArg b; apply Fin.ext; dsimp; omega
    rw [hcast, ih (fun i => b i.castSucc), Nat.add_assoc]
    congr 2
    exact congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0) hlast

private theorem finCount_pairedSlopes {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (nu : Fin g → Q) (c q : Q) :
    finCount oQ (pairedSlopes oQ nu c) q =
      finCount oQ nu q + finCount oQ (fun i => sub oQ c (nu i)) q := by
  exact finCount_concat oQ nu (fun i => sub oQ c (nu i)) q

private theorem finSum_concat {Q : Type} (oQ : OrdDivGrp Q) {m n : Nat}
    (a : Fin m → Q) (b : Fin n → Q) :
    finSum oQ (concat a b) = oQ.add (finSum oQ a) (finSum oQ b) := by
  induction n with
  | zero =>
    dsimp [finSum]
    rw [add_zero]
    have hcon : concat a b = a := by
      funext k; dsimp [concat]; have hlt : k.1 < m := k.2; rw [dif_pos hlt]
    rw [hcon]
  | succ r ih =>
    dsimp [finSum]
    have hcast : (fun i : Fin (m + r) => concat a b i.castSucc) =
        concat a (fun i : Fin r => b i.castSucc) := rfl
    have hlast : concat a b (Fin.last (m + r)) = b (Fin.last r) := by
      dsimp [concat, Fin.last]
      have hge : ¬ (m + r < m) := by omega
      rw [dif_neg hge]; apply congrArg b; apply Fin.ext; dsimp; omega
    rw [hcast, hlast, ih (fun i => b i.castSucc), oQ.add_assoc]

private theorem finSum_add {Q : Type} (oQ : OrdDivGrp Q) {n : Nat} (a b : Fin n → Q) :
    finSum oQ (fun i => oQ.add (a i) (b i)) = oQ.add (finSum oQ a) (finSum oQ b) := by
  induction n with
  | zero => dsimp [finSum]; exact (oQ.zero_add oQ.zero).symm
  | succ m ih =>
    dsimp [finSum]
    rw [ih]
    rw [oQ.add_assoc, ← oQ.add_assoc (finSum oQ (fun i => b i.castSucc)) (a (Fin.last m)) (b (Fin.last m)),
        oQ.add_comm (finSum oQ (fun i => b i.castSucc)) (a (Fin.last m)),
        oQ.add_assoc (a (Fin.last m)), ← oQ.add_assoc]

private theorem finSum_const {Q : Type} (oQ : OrdDivGrp Q) (n : Nat) (c : Q) :
    finSum oQ (fun _ : Fin n => c) = nsmul oQ n c := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [finSum, nsmul]; rw [ih]

private theorem finSum_pairedSlopes {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (nu : Fin g → Q) (c : Q) :
    finSum oQ (pairedSlopes oQ nu c) = nsmul oQ g c := by
  have h1 : finSum oQ (pairedSlopes oQ nu c) =
      oQ.add (finSum oQ nu) (finSum oQ (fun i => sub oQ c (nu i))) :=
    finSum_concat oQ nu (fun i => sub oQ c (nu i))
  rw [h1, ← finSum_add]
  have h2 : (fun i : Fin g => oQ.add (nu i) (sub oQ c (nu i))) = (fun _ => c) := by
    funext i; exact add_sub_cancel oQ (nu i) c
  rw [h2, finSum_const]

private theorem similitude_eq_of_same_paired {Q : Type} (oQ : OrdDivGrp Q) {g : Nat} (hg : g ≥ 1)
    (nu1 nu2 : Fin g → Q) (c1 c2 : Q)
    (h : SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2)) :
    c1 = c2 := by
  have hs := sameMultiset_finSum oQ _ _ h
  rw [finSum_pairedSlopes, finSum_pairedSlopes] at hs
  exact nsmul_cancel oQ g hg c1 c2 hs

private theorem finCount_sub {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (u : Fin n → Q) (c q : Q) :
    finCount oQ (fun i => sub oQ c (u i)) q = finCount oQ u (sub oQ c q) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finCount]
    rw [ih (fun i => u i.castSucc)]
    congr 1
    have hiff : sub oQ c (u (Fin.last m)) = q ↔ u (Fin.last m) = sub oQ c q := by
      constructor
      · intro h; rw [← h, sub_sub_cancel]
      · intro h; rw [h, sub_sub_cancel]
    by_cases h1 : sub oQ c (u (Fin.last m)) = q
    · have d1 : @Decidable.decide (sub oQ c (u (Fin.last m)) = q) (oQ.decEq _ _) = true :=
        @decide_eq_true _ (oQ.decEq _ _) h1
      have d2 : @Decidable.decide (u (Fin.last m) = sub oQ c q) (oQ.decEq _ _) = true :=
        @decide_eq_true _ (oQ.decEq _ _) (hiff.mp h1)
      rw [d1, d2]
    · have d1 : @Decidable.decide (sub oQ c (u (Fin.last m)) = q) (oQ.decEq _ _) = false :=
        @decide_eq_false _ (oQ.decEq _ _) h1
      have d2 : @Decidable.decide (u (Fin.last m) = sub oQ c q) (oQ.decEq _ _) = false :=
        @decide_eq_false _ (oQ.decEq _ _) (fun h2 => h1 (hiff.mpr h2))
      rw [d1, d2]

private theorem pairedSlopes_signFlip {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (s : Fin g → Bool) (c : Q) (nu : Fin g → Q) :
    SameMultiset oQ (pairedSlopes oQ (signFlip oQ s c nu) c) (pairedSlopes oQ nu c) := by
  intro q
  rw [finCount_pairedSlopes, finCount_pairedSlopes]
  induction g with
  | zero => rfl
  | succ m ih =>
    dsimp [finCount]
    have ihm := ih (fun i => s i.castSucc) (fun i => nu i.castSucc)
    by_cases hs : s (Fin.last m) = true
    · have h1 : signFlip oQ s c nu (Fin.last m) = sub oQ c (nu (Fin.last m)) := by
        dsimp [signFlip]; rw [if_pos hs]
      have h2 : sub oQ c (signFlip oQ s c nu (Fin.last m)) = nu (Fin.last m) := by
        rw [h1, sub_sub_cancel]
      have hi1 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0) h1
      have hi2 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0) h2
      rw [hi1, hi2]
      have hcast1 : (fun i : Fin m => signFlip oQ s c nu i.castSucc) =
          signFlip oQ (fun i => s i.castSucc) c (fun i => nu i.castSucc) := rfl
      have hcast2 : (fun i : Fin m => sub oQ c (signFlip oQ s c nu i.castSucc)) =
          (fun i : Fin m => sub oQ c (signFlip oQ (fun j => s j.castSucc) c (fun j => nu j.castSucc) i)) := rfl
      rw [hcast1, hcast2]
      omega
    · have h1 : signFlip oQ s c nu (Fin.last m) = nu (Fin.last m) := by
        dsimp [signFlip]; rw [if_neg hs]
      have h2 : sub oQ c (signFlip oQ s c nu (Fin.last m)) = sub oQ c (nu (Fin.last m)) := by
        rw [h1]
      have hi1 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0) h1
      have hi2 := congrArg (fun z => if @Decidable.decide (z = q) (oQ.decEq _ _) then 1 else 0) h2
      rw [hi1, hi2]
      have hcast1 : (fun i : Fin m => signFlip oQ s c nu i.castSucc) =
          signFlip oQ (fun i => s i.castSucc) c (fun i => nu i.castSucc) := rfl
      have hcast2 : (fun i : Fin m => sub oQ c (signFlip oQ s c nu i.castSucc)) =
          (fun i : Fin m => sub oQ c (signFlip oQ (fun j => s j.castSucc) c (fun j => nu j.castSucc) i)) := rfl
      rw [hcast1, hcast2]
      omega

private theorem finCount_zero_of_forall_ne {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (u : Fin n → Q) (q : Q) (h : ∀ i : Fin n, u i ≠ q) : finCount oQ u q = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finCount]
    rw [ih (fun i => u i.castSucc) (fun i => h i.castSucc)]
    have hdec : @Decidable.decide (u (Fin.last m) = q) (oQ.decEq _ _) = false :=
      @decide_eq_false _ (oQ.decEq _ _) (h (Fin.last m))
    rw [hdec]; rfl

private theorem signFlip_comp {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (s1 s2 : Fin g → Bool) (c : Q) (nu : Fin g → Q) :
    signFlip oQ s2 c (signFlip oQ s1 c nu) = signFlip oQ (fun i => xor (s1 i) (s2 i)) c nu := by
  funext i
  dsimp [signFlip]
  by_cases h1 : s1 i = true <;> by_cases h2 : s2 i = true <;> simp [h1, h2, sub_sub_cancel]

private theorem sameMultiset_symm {Q : Type} {oQ : OrdDivGrp Q} {n : Nat} {u v : Fin n → Q}
    (h : SameMultiset oQ u v) : SameMultiset oQ v u :=
  fun q => (h q).symm

private theorem sameMultiset_trans {Q : Type} {oQ : OrdDivGrp Q} {n : Nat} {u v w : Fin n → Q}
    (h1 : SameMultiset oQ u v) (h2 : SameMultiset oQ v w) : SameMultiset oQ u w :=
  fun q => (h1 q).trans (h2 q)

private theorem sameMultiset_signFlip_lift {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (u v : Fin g → Q) (c : Q) (s : Fin g → Bool) (h : SameMultiset oQ u v) :
    ∃ s' : Fin g → Bool, SameMultiset oQ (signFlip oQ s' c u) (signFlip oQ s c v) := by
  -- Instead of transporting s through a permutation, we normalize BOTH sides directly!
  -- Actually, in Part 1 we normalize nu1 -> nu1_norm and nu2 -> nu2_norm, and we only need
  -- to invert the normalization of nu2 back onto nu1!
  -- Wait: if SameMultiset u v, then for each q, we can match elements, OR even simpler:
  -- prove by induction on g via swapping!
  induction g with
  | zero => exact ⟨s, fun _ => rfl⟩
  | succ m ih =>
    let x := v (Fin.last m)
    have hpos : finCount oQ u x > 0 := by
      rw [h x]
      dsimp [finCount]
      have hdec : @Decidable.decide (v (Fin.last m) = x) (oQ.decEq _ _) = true := @decide_eq_true _ (oQ.decEq _ _) rfl
      rw [hdec]; dsimp; omega
    obtain ⟨k, hk⟩ := exists_eq_of_finCount_pos oQ u x hpos
    let u' : Fin (m + 1) → Q := fun j =>
      if j = Fin.last m then u k else if j = k then u (Fin.last m) else u j
    have hu' : SameMultiset oQ u' u := by
      intro q
      rw [finCount_eq_finFold, finCount_eq_finFold]
      have hfn : (fun i => if @Decidable.decide (u' i = q) (oQ.decEq _ _) then 1 else 0) =
          (fun j => if j = Fin.last m then
              (if @Decidable.decide (u k = q) (oQ.decEq _ _) then 1 else 0)
            else if j = k then
              (if @Decidable.decide (u (Fin.last m) = q) (oQ.decEq _ _) then 1 else 0)
            else
              (if @Decidable.decide (u j = q) (oQ.decEq _ _) then 1 else 0)) := by
        funext j; dsimp [u']; rw [ind_ite, ind_ite]
      rw [hfn]
      exact finFold_swap_last 0 Nat.add Nat.add_assoc Nat.add_comm _ k
    have hsub : SameMultiset oQ (fun i : Fin m => u' i.castSucc) (fun i : Fin m => v i.castSucc) := by
      intro q
      have h1 := (hu' q).trans (h q)
      dsimp [finCount] at h1
      have hu'last : u' (Fin.last m) = v (Fin.last m) := by dsimp [u']; rw [if_pos rfl, hk]
      rw [hu'last] at h1
      omega
    obtain ⟨s0, hs0⟩ := ih (fun i => u' i.castSucc) (fun i => v i.castSucc) (fun i => s i.castSucc) hsub
    let s1 : Fin (m + 1) → Bool := fun j =>
      if hlt : j.1 < m then s0 ⟨j.1, hlt⟩ else s (Fin.last m)
    let s' : Fin (m + 1) → Bool := fun j =>
      if j = Fin.last m then s1 k else if j = k then s1 (Fin.last m) else s1 j
    refine ⟨s', ?_⟩
    have hsf : SameMultiset oQ (signFlip oQ s' c u) (signFlip oQ s1 c u') := by
      intro q
      rw [finCount_eq_finFold, finCount_eq_finFold]
      have hval : ∀ j : Fin (m + 1),
          signFlip oQ s1 c u' j =
            if j = Fin.last m then signFlip oQ s' c u k
            else if j = k then signFlip oQ s' c u (Fin.last m)
            else signFlip oQ s' c u j := by
        intro j
        by_cases hj1 : j = Fin.last m
        · subst hj1
          by_cases hk1 : Fin.last m = k
          · subst hk1; simp [signFlip, u', s']
          · have hk1' : k ≠ Fin.last m := fun h => hk1 h.symm
            simp [signFlip, u', s', hk1']
        · by_cases hj2 : j = k
          · subst hj2; simp [signFlip, u', s', hj1]
          · simp [signFlip, u', s', hj1, hj2]
      have hfn : (fun j => if @Decidable.decide (signFlip oQ s1 c u' j = q) (oQ.decEq _ _) then 1 else 0) =
          (fun j => if j = Fin.last m then
              (if @Decidable.decide (signFlip oQ s' c u k = q) (oQ.decEq _ _) then 1 else 0)
            else if j = k then
              (if @Decidable.decide (signFlip oQ s' c u (Fin.last m) = q) (oQ.decEq _ _) then 1 else 0)
            else
              (if @Decidable.decide (signFlip oQ s' c u j = q) (oQ.decEq _ _) then 1 else 0)) := by
        funext j
        rw [hval j, ind_ite, ind_ite]
      rw [hfn]
      exact (finFold_swap_last 0 Nat.add Nat.add_assoc Nat.add_comm _ k).symm
    refine sameMultiset_trans hsf ?_
    intro q
    dsimp [finCount]
    have hcast : (fun i : Fin m => signFlip oQ s1 c u' i.castSucc) =
        signFlip oQ s0 c (fun i : Fin m => u' i.castSucc) := by
      funext i; simp [signFlip, s1, Fin.castSucc, i.2]
    have hlast : signFlip oQ s1 c u' (Fin.last m) = signFlip oQ s c v (Fin.last m) := by
      simp [signFlip, s1, u', Fin.last, hk, x]
    rw [hcast, hlast, hs0 q]; rfl

/-! ### Section 3: Part 1 — Type C (`GSp_{2g}`) Injectivity -/

private theorem part1 :
    ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
        SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
          GSpOrbitEquiv oQ nu1 c1 nu2 c2 := by
  intro Q oQ g hg nu1 nu2 c1 c2
  constructor
  · intro hsame
    have hc : c1 = c2 := similitude_eq_of_same_paired oQ hg nu1 nu2 c1 c2 hsame
    subst hc
    -- Normalize nu1 and nu2 so all entries satisfy c1 <= x + x
    let s1 : Fin g → Bool := fun i =>
      !(@Decidable.decide (oQ.le c1 (oQ.add (nu1 i) (nu1 i))) (oQ.decLe _ _))
    let s2 : Fin g → Bool := fun i =>
      !(@Decidable.decide (oQ.le c1 (oQ.add (nu2 i) (nu2 i))) (oQ.decLe _ _))
    let u1 := signFlip oQ s1 c1 nu1
    let u2 := signFlip oQ s2 c1 nu2
    have hu1_ge : ∀ i : Fin g, oQ.le c1 (oQ.add (u1 i) (u1 i)) := by
      intro i
      by_cases hle : oQ.le c1 (oQ.add (nu1 i) (nu1 i))
      · have hval : u1 i = nu1 i := by
          dsimp [u1, signFlip, s1]
          have hd : @Decidable.decide (oQ.le c1 (oQ.add (nu1 i) (nu1 i))) (oQ.decLe _ _) = true :=
            @decide_eq_true _ (oQ.decLe _ _) hle
          simp [hd]
        rw [hval]; exact hle
      · have hval : u1 i = sub oQ c1 (nu1 i) := by
          dsimp [u1, signFlip, s1]
          have hd : @Decidable.decide (oQ.le c1 (oQ.add (nu1 i) (nu1 i))) (oQ.decLe _ _) = false :=
            @decide_eq_false _ (oQ.decLe _ _) hle
          simp [hd]
        rw [hval]
        rcases oQ.le_total c1 (oQ.add (nu1 i) (nu1 i)) with h1 | h1
        · exact absurd h1 hle
        · exact (double_sub_le_iff oQ c1 (nu1 i)).mpr h1
    have hu2_ge : ∀ i : Fin g, oQ.le c1 (oQ.add (u2 i) (u2 i)) := by
      intro i
      by_cases hle : oQ.le c1 (oQ.add (nu2 i) (nu2 i))
      · have hval : u2 i = nu2 i := by
          dsimp [u2, signFlip, s2]
          have hd : @Decidable.decide (oQ.le c1 (oQ.add (nu2 i) (nu2 i))) (oQ.decLe _ _) = true :=
            @decide_eq_true _ (oQ.decLe _ _) hle
          simp [hd]
        rw [hval]; exact hle
      · have hval : u2 i = sub oQ c1 (nu2 i) := by
          dsimp [u2, signFlip, s2]
          have hd : @Decidable.decide (oQ.le c1 (oQ.add (nu2 i) (nu2 i))) (oQ.decLe _ _) = false :=
            @decide_eq_false _ (oQ.decLe _ _) hle
          simp [hd]
        rw [hval]
        rcases oQ.le_total c1 (oQ.add (nu2 i) (nu2 i)) with h1 | h1
        · exact absurd h1 hle
        · exact (double_sub_le_iff oQ c1 (nu2 i)).mpr h1
    have hpaired : SameMultiset oQ (pairedSlopes oQ u1 c1) (pairedSlopes oQ u2 c1) :=
      sameMultiset_trans (pairedSlopes_signFlip oQ s1 c1 nu1)
        (sameMultiset_trans hsame (sameMultiset_symm (pairedSlopes_signFlip oQ s2 c1 nu2)))
    have hu_same : SameMultiset oQ u1 u2 := by
      intro q
      have hpq := hpaired q
      rw [finCount_pairedSlopes, finCount_pairedSlopes, finCount_sub, finCount_sub] at hpq
      rcases oQ.le_total c1 (oQ.add q q) with hge | hle
      · by_cases heq : oQ.add q q = c1
        · have hsubq : sub oQ c1 q = q := (sub_self_eq_iff oQ c1 q).mpr heq
          rw [hsubq] at hpq
          omega
        · have hzero1 : finCount oQ u1 (sub oQ c1 q) = 0 := by
            apply finCount_zero_of_forall_ne
            intro i hi
            have hgei := hu1_ge i
            rw [hi] at hgei
            have hlei := (double_sub_le_iff oQ c1 q).mp hgei
            exact heq (oQ.le_antisymm _ _ hlei hge)
          have hzero2 : finCount oQ u2 (sub oQ c1 q) = 0 := by
            apply finCount_zero_of_forall_ne
            intro i hi
            have hgei := hu2_ge i
            rw [hi] at hgei
            have hlei := (double_sub_le_iff oQ c1 q).mp hgei
            exact heq (oQ.le_antisymm _ _ hlei hge)
          rw [hzero1, hzero2] at hpq
          omega
      · by_cases heq : oQ.add q q = c1
        · have hsubq : sub oQ c1 q = q := (sub_self_eq_iff oQ c1 q).mpr heq
          rw [hsubq] at hpq
          omega
        · have hzero1 : finCount oQ u1 q = 0 := by
            apply finCount_zero_of_forall_ne
            intro i hi
            have hgei := hu1_ge i
            rw [hi] at hgei
            exact heq (oQ.le_antisymm _ _ hle hgei)
          have hzero2 : finCount oQ u2 q = 0 := by
            apply finCount_zero_of_forall_ne
            intro i hi
            have hgei := hu2_ge i
            rw [hi] at hgei
            exact heq (oQ.le_antisymm _ _ hle hgei)
          rw [hzero1, hzero2]
    obtain ⟨s', hs'⟩ := sameMultiset_signFlip_lift oQ u1 u2 c1 s2 hu_same
    have hu2_back : signFlip oQ s2 c1 u2 = nu2 := by
      dsimp [u2]
      rw [signFlip_comp]
      funext i
      simp [signFlip]
    rw [hu2_back] at hs'
    dsimp [u1] at hs'
    rw [signFlip_comp] at hs'
    exact ⟨rfl, fun i => xor (s1 i) (s' i), hs'⟩
  · rintro ⟨rfl, s, hs⟩
    refine sameMultiset_trans (sameMultiset_symm (pairedSlopes_signFlip oQ s c1 nu1)) ?_
    intro q
    rw [finCount_pairedSlopes, finCount_pairedSlopes, finCount_sub, finCount_sub]
    rw [hs q, hs (sub oQ c1 q)]

/-! ### Section 4: Part 2 — Type A Unitary (`GU_n`), Inert vs. Split -/

private theorem part2 :
    (∀ (Q : Type) (oQ : OrdDivGrp Q) (n : Nat), n ≥ 1 →
      ∀ (nu1 nu2 : Fin n → Q) (c1 c2 : Q),
        IsInertGaloisInvariant oQ nu1 c1 → IsInertGaloisInvariant oQ nu2 c2 →
        (SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
          GUOrbitEquiv oQ nu1 c1 nu2 c2)) ∧
    (SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit2A 1)
                            (pairedSlopes intOrdGrp unitarySplit2B 1) ∧
      ¬ GUOrbitEquiv intOrdGrp unitarySplit2A 1 unitarySplit2B 1) ∧
    (finSum intOrdGrp unitarySplit3A = finSum intOrdGrp unitarySplit3B ∧
      SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit3A 6)
                             (pairedSlopes intOrdGrp unitarySplit3B 6) ∧
      ¬ GUOrbitEquiv intOrdGrp unitarySplit3A 6 unitarySplit3B 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q oQ n hn nu1 nu2 c1 c2 hinv1 hinv2
    constructor
    · intro hsame
      have hc : c1 = c2 := similitude_eq_of_same_paired oQ hn nu1 nu2 c1 c2 hsame
      subst hc
      refine ⟨rfl, fun q => ?_⟩
      have hpq := hsame q
      rw [finCount_pairedSlopes, finCount_pairedSlopes, ← hinv1 q, ← hinv2 q] at hpq
      omega
    · rintro ⟨rfl, hsame⟩ q
      rw [finCount_pairedSlopes, finCount_pairedSlopes, finCount_sub, finCount_sub,
          hsame q, hsame (sub oQ c1 q)]
  · constructor
    · intro q
      rw [finCount_pairedSlopes, finCount_pairedSlopes]
      change (0 + (if decide ((1 : Int) = q) = true then 1 else 0) +
                  (if decide ((1 : Int) = q) = true then 1 else 0)) +
             (0 + (if decide ((0 : Int) = q) = true then 1 else 0) +
                  (if decide ((0 : Int) = q) = true then 1 else 0)) =
             (0 + (if decide ((1 : Int) = q) = true then 1 else 0) +
                  (if decide ((0 : Int) = q) = true then 1 else 0)) +
             (0 + (if decide ((0 : Int) = q) = true then 1 else 0) +
                  (if decide ((1 : Int) = q) = true then 1 else 0))
      omega
    · rintro ⟨_, hsame⟩
      have h0 := hsame 0
      revert h0
      decide
  · refine ⟨rfl, ?_, ?_⟩
    · intro q
      rw [finCount_pairedSlopes, finCount_pairedSlopes]
      change (0 + (if decide ((5 : Int) = q) = true then 1 else 0) +
                  (if decide ((2 : Int) = q) = true then 1 else 0) +
                  (if decide ((2 : Int) = q) = true then 1 else 0)) +
             (0 + (if decide ((1 : Int) = q) = true then 1 else 0) +
                  (if decide ((4 : Int) = q) = true then 1 else 0) +
                  (if decide ((4 : Int) = q) = true then 1 else 0)) =
             (0 + (if decide ((4 : Int) = q) = true then 1 else 0) +
                  (if decide ((4 : Int) = q) = true then 1 else 0) +
                  (if decide ((1 : Int) = q) = true then 1 else 0)) +
             (0 + (if decide ((2 : Int) = q) = true then 1 else 0) +
                  (if decide ((2 : Int) = q) = true then 1 else 0) +
                  (if decide ((5 : Int) = q) = true then 1 else 0))
      omega
    · rintro ⟨_, hsame⟩
      have h5 := hsame 5
      revert h5
      decide

/-! ### Section 5: Part 3 — Type D (`GSO_{2g}`) Midpoint Criterion & Strict Refinement -/

private theorem parityBool_toggle {g : Nat} (s : Fin g → Bool) (i : Fin g) :
    parityBool (fun j => if j = i then !(s j) else s j) = !(parityBool s) := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [parityBool]
    by_cases hi : i = Fin.last m
    · subst hi
      have hcast : (fun j : Fin m => if j.castSucc = Fin.last m then !(s j.castSucc) else s j.castSucc) =
          (fun j : Fin m => s j.castSucc) := by
        funext j
        have hne : j.castSucc ≠ Fin.last m := by
          intro h; have hv : j.1 = m := congrArg Fin.val h; omega
        rw [if_neg hne]
      rw [hcast, if_pos rfl]
      cases parityBool (fun j : Fin m => s j.castSucc) <;> cases s (Fin.last m) <;> rfl
    · have hi_lt : i.1 < m := by
        have hlt := i.2
        have hne : i.1 ≠ m := fun h => hi (Fin.ext h)
        omega
      let i' : Fin m := ⟨i.1, hi_lt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      have hlast : Fin.last m ≠ i'.castSucc := by
        intro h; have hv : m = i'.1 := congrArg Fin.val h; omega
      have hcast : (fun j : Fin m => if j.castSucc = i'.castSucc then !(s j.castSucc) else s j.castSucc) =
          (fun j : Fin m => if j = i' then !(s j.castSucc) else s j.castSucc) := by
        funext j
        by_cases hj : j = i'
        · subst hj; simp
        · have hj' : j.castSucc ≠ i'.castSucc := fun h =>
            hj (Fin.ext (congrArg (fun x : Fin (m + 1) => x.1) h))
          rw [if_neg hj', if_neg hj]
      rw [hcast, if_neg hlast, ih (fun j => s j.castSucc) i']
      cases parityBool (fun j : Fin m => s j.castSucc) <;> cases s (Fin.last m) <;> rfl

private theorem parityBool_false {g : Nat} : parityBool (fun _ : Fin g => false) = false := by
  induction g with
  | zero => rfl
  | succ m ih => dsimp [parityBool]; rw [ih]; rfl

private def gtHalfBool {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) : Bool :=
  @Decidable.decide (oQ.le c (oQ.add x x)) (oQ.decLe _ _)

private theorem gtHalfBool_sub {Q : Type} (oQ : OrdDivGrp Q) (c x : Q)
    (hne : oQ.add x x ≠ c) :
    gtHalfBool oQ c (sub oQ c x) = !(gtHalfBool oQ c x) := by
  dsimp [gtHalfBool]
  by_cases hge : oQ.le c (oQ.add x x)
  · have h1 : @Decidable.decide (oQ.le c (oQ.add x x)) (oQ.decLe _ _) = true :=
      @decide_eq_true _ (oQ.decLe _ _) hge
    have h2 : @Decidable.decide (oQ.le c (oQ.add (sub oQ c x) (sub oQ c x))) (oQ.decLe _ _) = false :=
      @decide_eq_false _ (oQ.decLe _ _) (fun hsub =>
        hne (oQ.le_antisymm _ _ ((double_sub_le_iff oQ c x).mp hsub) hge))
    rw [h1, h2]; rfl
  · have h1 : @Decidable.decide (oQ.le c (oQ.add x x)) (oQ.decLe _ _) = false :=
      @decide_eq_false _ (oQ.decLe _ _) hge
    have hle : oQ.le (oQ.add x x) c := by
      rcases oQ.le_total c (oQ.add x x) with h | h
      · exact absurd h hge
      · exact h
    have h2 : @Decidable.decide (oQ.le c (oQ.add (sub oQ c x) (sub oQ c x))) (oQ.decLe _ _) = true :=
      @decide_eq_true _ (oQ.decLe _ _) ((double_sub_le_iff oQ c x).mpr hle)
    rw [h1, h2]; rfl

private theorem gtHalfParity_signFlip {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (c : Q) (nu : Fin g → Q) (hno : ∀ i : Fin g, oQ.add (nu i) (nu i) ≠ c) (s : Fin g → Bool) :
    finFold false xor (fun i => gtHalfBool oQ c (signFlip oQ s c nu i)) =
      xor (finFold false xor (fun i => gtHalfBool oQ c (nu i))) (parityBool s) := by
  induction g with
  | zero => rfl
  | succ m ih =>
    dsimp [finFold, parityBool]
    have hcast : (fun i : Fin m => gtHalfBool oQ c (signFlip oQ s c nu i.castSucc)) =
        (fun i : Fin m => gtHalfBool oQ c (signFlip oQ (fun j => s j.castSucc) c (fun j => nu j.castSucc) i)) := rfl
    rw [hcast, ih (fun i => nu i.castSucc) (fun i => hno i.castSucc) (fun i => s i.castSucc)]
    dsimp [signFlip]
    cases hs : s (Fin.last m)
    · dsimp
      cases finFold false xor (fun i : Fin m => gtHalfBool oQ c (nu i.castSucc)) <;>
        cases parityBool (fun i : Fin m => s i.castSucc) <;>
        cases gtHalfBool oQ c (nu (Fin.last m)) <;> rfl
    · dsimp
      rw [gtHalfBool_sub oQ c (nu (Fin.last m)) (hno (Fin.last m))]
      cases finFold false xor (fun i : Fin m => gtHalfBool oQ c (nu i.castSucc)) <;>
        cases parityBool (fun i : Fin m => s i.castSucc) <;>
        cases gtHalfBool oQ c (nu (Fin.last m)) <;> rfl

private theorem part3 :
    (∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
        (∃ i : Fin g, oQ.add (nu1 i) (nu1 i) = c1) →
        SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) →
        GSOOrbitEquiv oQ nu1 c1 nu2 c2) ∧
    (∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 : Fin g → Q) (c1 : Q),
        (∀ i : Fin g, oQ.add (nu1 i) (nu1 i) ≠ c1) →
        ∃ nu2 : Fin g → Q,
          SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c1) ∧
          ¬ GSOOrbitEquiv oQ nu1 c1 nu2 c1) ∧
    (∀ (g : Nat), g ≥ 1 →
      ∃ (nu1 nu2 : Fin g → Int),
        SameMultiset intOrdGrp (pairedSlopes intOrdGrp nu1 1) (pairedSlopes intOrdGrp nu2 1) ∧
        ¬ GSOOrbitEquiv intOrdGrp nu1 1 nu2 1) := by
  have h3a : ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
        (∃ i : Fin g, oQ.add (nu1 i) (nu1 i) = c1) →
        SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) →
        GSOOrbitEquiv oQ nu1 c1 nu2 c2 := by
    intro Q oQ g hg nu1 nu2 c1 c2 ⟨i0, hi0⟩ hsame
    obtain ⟨rfl, s, hs⟩ := (part1 Q oQ g hg nu1 nu2 c1 c2).mp hsame
    cases hp : parityBool s
    · exact ⟨rfl, s, hp, hs⟩
    · let s' : Fin g → Bool := fun j => if j = i0 then !(s j) else s j
      have hp' : parityBool s' = false := by
        dsimp [s']
        rw [parityBool_toggle, hp]; rfl
      have hsf_eq : signFlip oQ s' c1 nu1 = signFlip oQ s c1 nu1 := by
        funext j
        dsimp [signFlip, s']
        by_cases hj : j = i0
        · subst hj
          have hsub : sub oQ c1 (nu1 j) = nu1 j := (sub_self_eq_iff oQ c1 (nu1 j)).mpr hi0
          simp [hsub]
        · simp [hj]
      rw [← hsf_eq] at hs
      exact ⟨rfl, s', hp', hs⟩
  have h3b : ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 : Fin g → Q) (c1 : Q),
        (∀ i : Fin g, oQ.add (nu1 i) (nu1 i) ≠ c1) →
        ∃ nu2 : Fin g → Q,
          SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c1) ∧
          ¬ GSOOrbitEquiv oQ nu1 c1 nu2 c1 := by
    intro Q oQ g hg nu1 c1 hno
    let i0 : Fin g := ⟨0, hg⟩
    let s0 : Fin g → Bool := fun j => if j = i0 then true else false
    let nu2 := signFlip oQ s0 c1 nu1
    have hp0 : parityBool s0 = true := by
      have hs0 : s0 = (fun j => if j = i0 then !(false) else false) := rfl
      rw [hs0, parityBool_toggle (fun _ => false) i0, parityBool_false]; rfl
    refine ⟨nu2, sameMultiset_symm (pairedSlopes_signFlip oQ s0 c1 nu1), ?_⟩
    rintro ⟨_, s, hps, hsame⟩
    have hfold := sameMultiset_fold oQ false xor Bool.xor_assoc Bool.xor_comm
      (gtHalfBool oQ c1) (signFlip oQ s c1 nu1) nu2 hsame
    rw [gtHalfParity_signFlip oQ c1 nu1 hno s, hps, Bool.xor_false] at hfold
    dsimp [nu2] at hfold
    rw [gtHalfParity_signFlip oQ c1 nu1 hno s0, hp0] at hfold
    cases h : finFold false xor (fun i => gtHalfBool oQ c1 (nu1 i)) <;> simp_all
  have h3c : ∀ (g : Nat), g ≥ 1 →
      ∃ (nu1 nu2 : Fin g → Int),
        SameMultiset intOrdGrp (pairedSlopes intOrdGrp nu1 1) (pairedSlopes intOrdGrp nu2 1) ∧
        ¬ GSOOrbitEquiv intOrdGrp nu1 1 nu2 1 := by
    intro g hg
    let nu1 : Fin g → Int := fun _ => 1
    have hno : ∀ i : Fin g, intOrdGrp.add (nu1 i) (nu1 i) ≠ 1 := by
      intro i; dsimp [nu1, intOrdGrp]; omega
    obtain ⟨nu2, hsame, hne⟩ := h3b Int intOrdGrp g hg nu1 1 hno
    exact ⟨nu1, nu2, hsame, hne⟩
  exact ⟨h3a, h3b, h3c⟩

end OMA.P_mo_121491

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  exact ⟨OMA.P_mo_121491.part1, OMA.P_mo_121491.part2, OMA.P_mo_121491.part3⟩
