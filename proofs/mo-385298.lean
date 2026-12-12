import OMAStatements.S_mo_385298

namespace OMA.S_mo_385298

section FieldLemmas

variable {F : Type} (K : OrderedField F)

private theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem add_cancel_left {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_cancel_right {a b c : F} (h : K.add a c = K.add b c) : a = b := by
  apply add_cancel_left K (a := c)
  rw [K.add_comm c a, K.add_comm c b]
  exact h

private theorem neg_zero : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem neg_neg (a : F) : K.neg (K.neg a) = a := by
  apply add_cancel_left K (a := K.neg a)
  rw [K.add_neg, neg_add]

private theorem neg_add_distrib (a b : F) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply add_cancel_left K (a := K.add a b)
  rw [K.add_neg, K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), K.add_neg, add_zero, K.add_neg]

private theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (a b c : F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  apply add_cancel_left K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, add_zero]

private theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply add_cancel_left K (a := K.mul a b)
  rw [← K.left_distrib, K.add_neg, mul_zero, K.add_neg]

private theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private theorem neg_mul_neg (a b : F) : K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

private theorem fsub_self (a : F) : fsub K a a = K.zero :=
  K.add_neg a

private theorem fsub_zero (a : F) : fsub K a K.zero = a := by
  unfold fsub
  rw [neg_zero, add_zero]

private theorem fsub_add_cancel (a b : F) : K.add (fsub K a b) b = a := by
  unfold fsub
  rw [K.add_assoc, neg_add, add_zero]

private theorem eq_of_fsub_eq_zero {a b : F} (h : fsub K a b = K.zero) : a = b := by
  have h1 := congrArg (fun x => K.add x b) h
  rw [fsub_add_cancel, K.zero_add] at h1
  exact h1

private theorem mul_fsub (a b c : F) :
    K.mul a (fsub K b c) = fsub K (K.mul a b) (K.mul a c) := by
  unfold fsub
  rw [K.left_distrib, mul_neg]

private theorem fsub_mul (a b c : F) :
    K.mul (fsub K a b) c = fsub K (K.mul a c) (K.mul b c) := by
  unfold fsub
  rw [right_distrib, neg_mul]

private theorem add_add_add_comm (a b c d : F) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc a b (K.add c d), ← K.add_assoc b c d, K.add_comm b c,
      K.add_assoc c b d, ← K.add_assoc a c (K.add b d)]

private theorem fsub_add_fsub (a b c d : F) :
    K.add (fsub K a b) (fsub K c d) = fsub K (K.add a c) (K.add b d) := by
  unfold fsub
  rw [neg_add_distrib, add_add_add_comm]

private theorem inv_mul {a : F} (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv ha]

private theorem ne_zero_of_pos {a : F} (h : K.lt K.zero a) : a ≠ K.zero := by
  intro heq
  rw [heq] at h
  exact K.lt_irrefl K.zero h

private theorem lt_asymm {a b : F} (h1 : K.lt a b) (h2 : K.lt b a) : False :=
  K.lt_irrefl a (K.lt_trans h1 h2)

private theorem lt_add_right {a b : F} (c : F) (h : K.lt a b) : K.lt (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.lt_add_left c h

private theorem lt_add_lt {a b c d : F} (h1 : K.lt a b) (h2 : K.lt c d) :
    K.lt (K.add a c) (K.add b d) :=
  K.lt_trans (lt_add_right K c h1) (K.lt_add_left b h2)

private theorem fle_refl (a : F) : fle K a a := Or.inr rfl

private theorem fle_trans {a b c : F} (h1 : fle K a b) (h2 : fle K b c) : fle K a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (K.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem fle_add {a b c d : F} (h1 : fle K a b) (h2 : fle K c d) :
    fle K (K.add a c) (K.add b d) := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lt_add_lt K h1 h2)
    · exact Or.inl (lt_add_right K c h1)
  · rcases h2 with h2 | rfl
    · exact Or.inl (K.lt_add_left a h2)
    · exact Or.inr rfl

private theorem fle_add_lt {a b c d : F} (h1 : fle K a b) (h2 : K.lt c d) :
    K.lt (K.add a c) (K.add b d) := by
  rcases h1 with h1 | rfl
  · exact lt_add_lt K h1 h2
  · exact K.lt_add_left a h2

private theorem lt_add_fle {a b c d : F} (h1 : K.lt a b) (h2 : fle K c d) :
    K.lt (K.add a c) (K.add b d) := by
  rcases h2 with h2 | rfl
  · exact lt_add_lt K h1 h2
  · exact lt_add_right K c h1

private theorem mul_pos {a b : F} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (K.mul a b) := by
  have h := K.lt_mul_pos ha hb
  rw [mul_zero] at h
  exact h

private theorem mul_nonneg {a b : F} (ha : fle K K.zero a) (hb : fle K K.zero b) :
    fle K K.zero (K.mul a b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (mul_pos K ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl

private theorem fle_mul_nonneg {a b c : F} (hc : fle K K.zero c) (h : fle K a b) :
    fle K (K.mul c a) (K.mul c b) := by
  rcases hc with hc | rfl
  · rcases h with h | rfl
    · exact Or.inl (K.lt_mul_pos hc h)
    · exact Or.inr rfl
  · rw [zero_mul, zero_mul]; exact Or.inr rfl

private theorem fsub_pos_of_lt {a b : F} (h : K.lt a b) : K.lt K.zero (fsub K b a) := by
  have h1 := lt_add_right K (K.neg a) h
  rw [K.add_neg] at h1
  exact h1

private theorem lt_of_fsub_pos {a b : F} (h : K.lt K.zero (fsub K b a)) : K.lt a b := by
  have h1 := lt_add_right K a h
  rw [K.zero_add, fsub_add_cancel] at h1
  exact h1

private theorem neg_pos_of_neg {a : F} (h : K.lt a K.zero) : K.lt K.zero (K.neg a) := by
  have h1 := K.lt_add_left (K.neg a) h
  rw [neg_add, add_zero] at h1
  exact h1

private theorem inv_pos {a : F} (ha : K.lt K.zero a) : K.lt K.zero (K.inv a) := by
  rcases K.le_total K.zero (K.inv a) with hpos | heq | hneg
  · exact hpos
  · have h1 := K.mul_inv (ne_zero_of_pos K ha)
    rw [← heq, mul_zero] at h1
    exact absurd h1.symm (ne_zero_of_pos K K.zero_lt_one)
  · have hnp := neg_pos_of_neg K hneg
    have hmul := mul_pos K ha hnp
    rw [mul_neg, K.mul_inv (ne_zero_of_pos K ha)] at hmul
    have hcontra := K.lt_add_left K.one hmul
    rw [add_zero, K.add_neg] at hcontra
    exact absurd hcontra (lt_asymm K K.zero_lt_one)

private theorem mul_ne_zero {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro hab
  have h1 := congrArg (fun x => K.mul (K.inv a) x) hab
  rw [← K.mul_assoc, inv_mul K ha, K.one_mul, mul_zero] at h1
  exact hb h1

private theorem inv_mul_distrib {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.inv (K.mul a b) = K.mul (K.inv a) (K.inv b) := by
  have h1 : K.mul (K.mul a b) (K.inv (K.mul a b)) =
      K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b)) := by
    rw [K.mul_inv (mul_ne_zero K ha hb)]
    rw [K.mul_assoc a b (K.mul (K.inv a) (K.inv b)),
        ← K.mul_assoc b (K.inv a) (K.inv b), K.mul_comm b (K.inv a),
        K.mul_assoc (K.inv a) b (K.inv b), K.mul_inv hb, mul_one, K.mul_inv ha]
  have h2 := congrArg (fun x => K.mul (K.inv (K.mul a b)) x) h1
  rw [← K.mul_assoc (K.inv (K.mul a b)) (K.mul a b),
      ← K.mul_assoc (K.inv (K.mul a b)) (K.mul a b),
      inv_mul K (mul_ne_zero K ha hb), K.one_mul, K.one_mul] at h2
  exact h2

private theorem fdiv_mul_cancel_left {a b lam : F} (hlam : lam ≠ K.zero) (hb : b ≠ K.zero) :
    fdiv K (K.mul lam a) (K.mul lam b) = fdiv K a b := by
  unfold fdiv
  rw [inv_mul_distrib K hlam hb, K.mul_assoc lam a, ← K.mul_assoc a (K.inv lam),
      K.mul_comm a (K.inv lam), K.mul_assoc (K.inv lam) a (K.inv b),
      ← K.mul_assoc lam (K.inv lam), K.mul_inv hlam, K.one_mul]

private theorem fdiv_mul_cancel_right {a b : F} (hb : b ≠ K.zero) :
    K.mul (fdiv K a b) b = a := by
  unfold fdiv
  rw [K.mul_assoc, inv_mul K hb, mul_one]

private theorem mul_fdiv_left (c a b : F) :
    K.mul c (fdiv K a b) = fdiv K (K.mul c a) b := by
  unfold fdiv
  rw [K.mul_assoc]

private theorem fdiv_add_fdiv (a b c : F) :
    K.add (fdiv K a c) (fdiv K b c) = fdiv K (K.add a b) c := by
  unfold fdiv
  rw [← right_distrib]

private theorem fdiv_sub_fdiv {a b c d : F} (hb : b ≠ K.zero) (hd : d ≠ K.zero) :
    fsub K (fdiv K a b) (fdiv K c d) =
      fdiv K (fsub K (K.mul a d) (K.mul c b)) (K.mul b d) := by
  unfold fdiv
  rw [inv_mul_distrib K hb hd, fsub_mul]
  congr 1
  · rw [K.mul_assoc a d, ← K.mul_assoc d (K.inv b), K.mul_comm d (K.inv b),
        K.mul_assoc (K.inv b) d (K.inv d), K.mul_inv hd, mul_one]
  · rw [K.mul_assoc c b, ← K.mul_assoc b (K.inv b), K.mul_inv hb, K.one_mul]

private theorem fdiv_eq_iff {a b c : F} (hb : b ≠ K.zero) :
    fdiv K a b = c ↔ a = K.mul c b := by
  constructor
  · intro h
    rw [← h, fdiv_mul_cancel_right K hb]
  · intro h
    rw [h]
    unfold fdiv
    rw [K.mul_assoc, K.mul_inv hb, mul_one]

private theorem fdiv_pos {a b : F} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (fdiv K a b) :=
  mul_pos K ha (inv_pos K hb)

private theorem fdiv_nonneg {a b : F} (ha : fle K K.zero a) (hb : K.lt K.zero b) :
    fle K K.zero (fdiv K a b) :=
  mul_nonneg K ha (Or.inl (inv_pos K hb))

private theorem fle_fdiv_iff {a b c : F} (hb : K.lt K.zero b) :
    fle K c (fdiv K a b) ↔ fle K (K.mul c b) a := by
  have hbi := inv_pos K hb
  have hbne := ne_zero_of_pos K hb
  constructor
  · intro h
    have h1 := fle_mul_nonneg K (Or.inl hb) h
    rw [K.mul_comm b c, K.mul_comm b (fdiv K a b), fdiv_mul_cancel_right K hbne] at h1
    exact h1
  · intro h
    have h1 := fle_mul_nonneg K (Or.inl hbi) h
    rw [K.mul_comm (K.inv b) (K.mul c b), K.mul_assoc c b (K.inv b),
        K.mul_inv hbne, mul_one, K.mul_comm (K.inv b) a] at h1
    exact h1

private theorem fdiv_fle_iff {a b c : F} (hb : K.lt K.zero b) :
    fle K (fdiv K a b) c ↔ fle K a (K.mul c b) := by
  have hbi := inv_pos K hb
  have hbne := ne_zero_of_pos K hb
  constructor
  · intro h
    have h1 := fle_mul_nonneg K (Or.inl hb) h
    rw [K.mul_comm b (fdiv K a b), fdiv_mul_cancel_right K hbne, K.mul_comm b c] at h1
    exact h1
  · intro h
    have h1 := fle_mul_nonneg K (Or.inl hbi) h
    rw [K.mul_comm (K.inv b) a, K.mul_comm (K.inv b) (K.mul c b),
        K.mul_assoc c b (K.inv b), K.mul_inv hbne, mul_one] at h1
    exact h1

private theorem two_pos : K.lt K.zero (K.add K.one K.one) :=
  lt_add_lt K K.zero_lt_one K.zero_lt_one |> fun h => by rwa [K.zero_add] at h

end FieldLemmas

section SumLemmas

variable {F : Type} (K : OrderedField F)

private theorem fsum_congr {r : Nat} {f g : Fin r → F} (h : ∀ i, f i = g i) :
    fsum K f = fsum K g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    unfold fsum
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem fsum_zero {r : Nat} : fsum K (fun _ : Fin r => K.zero) = K.zero := by
  induction r with
  | zero => rfl
  | succ k ih =>
    unfold fsum
    rw [ih, K.zero_add]

private theorem fsum_add {r : Nat} (f g : Fin r → F) :
    fsum K (fun i => K.add (f i) (g i)) = K.add (fsum K f) (fsum K g) := by
  induction r with
  | zero =>
    unfold fsum
    rw [K.zero_add]
  | succ k ih =>
    unfold fsum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_add_add_comm]

private theorem fsum_fsub {r : Nat} (f g : Fin r → F) :
    fsum K (fun i => fsub K (f i) (g i)) = fsub K (fsum K f) (fsum K g) := by
  induction r with
  | zero =>
    unfold fsum
    rw [fsub_self]
  | succ k ih =>
    unfold fsum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), fsub_add_fsub]

private theorem fsum_mul_left {r : Nat} (c : F) (f : Fin r → F) :
    fsum K (fun i => K.mul c (f i)) = K.mul c (fsum K f) := by
  induction r with
  | zero =>
    unfold fsum
    rw [mul_zero]
  | succ k ih =>
    unfold fsum
    rw [ih (fun i => f i.castSucc), ← K.left_distrib]

private theorem fsum_mul_right {r : Nat} (f : Fin r → F) (c : F) :
    fsum K (fun i => K.mul (f i) c) = K.mul (fsum K f) c := by
  induction r with
  | zero =>
    unfold fsum
    rw [zero_mul]
  | succ k ih =>
    unfold fsum
    rw [ih (fun i => f i.castSucc), ← right_distrib]

private theorem fsum_swap {r n : Nat} (g : Fin r → Fin n → F) :
    fsum K (fun j => fsum K (fun i => g i j)) = fsum K (fun i => fsum K (fun j => g i j)) := by
  induction r with
  | zero =>
    exact fsum_zero K
  | succ k ih =>
    have hstep : fsum K (fun j => fsum K (fun i : Fin (k + 1) => g i j)) =
        K.add (fsum K (fun j => fsum K (fun i : Fin k => g i.castSucc j)))
              (fsum K (fun j => g (Fin.last k) j)) := by
      rw [← fsum_add]
      exact fsum_congr K (fun _ => rfl)
    rw [hstep, ih (fun i j => g i.castSucc j)]
    rfl

private theorem fsum_fle {r : Nat} {f g : Fin r → F} (h : ∀ i, fle K (f i) (g i)) :
    fle K (fsum K f) (fsum K g) := by
  induction r with
  | zero => exact Or.inr rfl
  | succ k ih =>
    unfold fsum
    exact fle_add K (ih (fun i => h i.castSucc)) (h (Fin.last k))

private theorem fsum_nonneg {r : Nat} {f : Fin r → F} (h : ∀ i, fle K K.zero (f i)) :
    fle K K.zero (fsum K f) := by
  have h1 := fsum_fle K h
  rw [fsum_zero] at h1
  exact h1

private theorem fsum_pos_of_pos {r : Nat} (hr : 0 < r) {f : Fin r → F}
    (h : ∀ i, K.lt K.zero (f i)) : K.lt K.zero (fsum K f) := by
  cases r with
  | zero => omega
  | succ k =>
    unfold fsum
    have hnn := fsum_nonneg K (fun i : Fin k => Or.inl (h i.castSucc))
    have hlt := fle_add_lt K hnn (h (Fin.last k))
    rw [K.zero_add] at hlt
    exact hlt

private theorem fsum_lt_of_exists_lt {r : Nat} {f g : Fin r → F}
    (hle : ∀ i, fle K (f i) (g i)) (i₀ : Fin r) (hlt : K.lt (f i₀) (g i₀)) :
    K.lt (fsum K f) (fsum K g) := by
  induction r with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    unfold fsum
    revert hlt
    refine Fin.lastCases ?_ ?_ i₀
    · intro hlt_last
      exact fle_add_lt K (fsum_fle K (fun i => hle i.castSucc)) hlt_last
    · intro j hlt_j
      exact lt_add_fle K (ih (fun i => hle i.castSucc) j hlt_j) (hle (Fin.last k))

private theorem fsum_eq_zero_iff_all_zero {r : Nat} {f : Fin r → F}
    (hnn : ∀ i, fle K K.zero (f i)) :
    fsum K f = K.zero ↔ ∀ i, f i = K.zero := by
  constructor
  · intro hsum i
    rcases hnn i with hpos | hzero
    · have hlt := fsum_lt_of_exists_lt K hnn i hpos
      rw [fsum_zero, hsum] at hlt
      exact absurd hlt (K.lt_irrefl K.zero)
    · exact hzero.symm
  · intro hall
    rw [fsum_congr K hall, fsum_zero]

private theorem fdot_algMoment {r n : Nat} (A : Fin r → Fin n → F) (w : Fin r → F) (c : Fin n → F) :
    fdot K c (algMoment K A w) =
      fdiv K (fsum K (fun i => K.mul (w i) (fdot K c (A i)))) (fsum K w) := by
  unfold fdot algMoment
  have h1 : fsum K (fun j => K.mul (c j) (fdiv K (fsum K (fun i => K.mul (w i) (A i j))) (fsum K w))) =
      fdiv K (fsum K (fun j => K.mul (c j) (fsum K (fun i => K.mul (w i) (A i j))))) (fsum K w) := by
    have hmul : ∀ j, K.mul (c j) (fdiv K (fsum K (fun i => K.mul (w i) (A i j))) (fsum K w)) =
        K.mul (K.mul (c j) (fsum K (fun i => K.mul (w i) (A i j)))) (K.inv (fsum K w)) := by
      intro j
      unfold fdiv
      rw [K.mul_assoc]
    rw [fsum_congr K hmul, fsum_mul_right]
    rfl
  rw [h1]
  congr 1
  have h2 : ∀ j, K.mul (c j) (fsum K (fun i => K.mul (w i) (A i j))) =
      fsum K (fun i => K.mul (w i) (K.mul (c j) (A i j))) := by
    intro j
    rw [← fsum_mul_left]
    refine fsum_congr K (fun i => ?_)
    rw [← K.mul_assoc, K.mul_comm (c j) (w i), K.mul_assoc]
  rw [fsum_congr K h2, fsum_swap]
  refine fsum_congr K (fun i => ?_)
  rw [fsum_mul_left]

end SumLemmas

section Part1

private theorem exp_zero {F : Type} {K : OrderedField F} (E : ExpData K) :
    E.exp K.zero = K.one := by
  have h := E.exp_add K.zero K.zero
  rw [K.zero_add] at h
  have hpos := E.exp_pos K.zero
  have hne := ne_zero_of_pos K hpos
  have h1 := congrArg (fun x => K.mul (K.inv (E.exp K.zero)) x) h
  rw [← K.mul_assoc, inv_mul K hne, K.one_mul] at h1
  exact h1.symm

private theorem exp_fscale {F : Type} {K : OrderedField F} (E : ExpData K) (p : Nat) (x : F) :
    E.exp (fscale K p x) = fpow K (E.exp x) p := by
  induction p with
  | zero => exact exp_zero E
  | succ k ih =>
    unfold fscale fpow
    rw [E.exp_add, ih]

private theorem fdot_fscale_left {F : Type} (K : OrderedField F) {n : Nat}
    (p : Nat) (α v : Fin n → F) :
    fdot K (fun j => fscale K p (α j)) v = fscale K p (fdot K α v) := by
  induction p with
  | zero =>
    unfold fdot fscale
    have hz : ∀ j, K.mul K.zero (v j) = K.zero := fun j => zero_mul K (v j)
    rw [fsum_congr K hz, fsum_zero]
  | succ k ih =>
    unfold fdot fscale
    have hadd : ∀ j, K.mul (K.add (fscale K k (α j)) (α j)) (v j) =
        K.add (K.mul (fscale K k (α j)) (v j)) (K.mul (α j) (v j)) :=
      fun j => right_distrib K _ _ _
    rw [fsum_congr K hadd, fsum_add]
    unfold fdot at ih
    rw [ih]

private theorem fdot_add_left {F : Type} (K : OrderedField F) {n : Nat} (u v w : Fin n → F) :
    fdot K (fun j => K.add (u j) (v j)) w = K.add (fdot K u w) (fdot K v w) := by
  unfold fdot
  have h : ∀ j, K.mul (K.add (u j) (v j)) (w j) = K.add (K.mul (u j) (w j)) (K.mul (v j) (w j)) :=
    fun j => right_distrib K _ _ _
  rw [fsum_congr K h, fsum_add]

private theorem algMoment_scale_inv {F : Type} (K : OrderedField F) {r n : Nat}
    (A : Fin r → Fin n → F) (w : Fin r → F) (lam : F)
    (hlam : lam ≠ K.zero) (hsum : fsum K w ≠ K.zero) :
    algMoment K A (fun i => K.mul lam (w i)) = algMoment K A w := by
  funext j
  unfold algMoment
  have hnum : fsum K (fun i => K.mul (K.mul lam (w i)) (A i j)) =
      K.mul lam (fsum K (fun i => K.mul (w i) (A i j))) := by
    rw [← fsum_mul_left]
    exact fsum_congr K (fun i => K.mul_assoc lam (w i) (A i j))
  rw [hnum, fsum_mul_left, fdiv_mul_cancel_left K hlam hsum]

private theorem part1_intertwining (F : Type) (K : OrderedField F) (r n : Nat)
    (A : Fin r → Fin n → F) :
    (∀ (w : Fin r → F) (s : Fin r → Bool),
      sympMoment K A (fun i => if s i then K.neg (w i) else w i) = sympMoment K A w) ∧
    (∀ (E : ExpData K) (p : Nat) (α : Fin n → F),
      powMoment K A p (torusWeights K E A α) =
        algMoment K A (torusWeights K E A (fun j => fscale K p (α j)))) ∧
    (∀ (E : ExpData K) (α : Fin n → F),
      sympMoment K A (torusWeights K E A α) =
        algMoment K A (torusWeights K E A (fun j => K.add (α j) (α j)))) ∧
    (∀ (w : Fin r → F) (lam : F), lam ≠ K.zero → fsum K w ≠ K.zero →
      algMoment K A (fun i => K.mul lam (w i)) = algMoment K A w) ∧
    (∀ (w : Fin r → F) (lam : F), lam ≠ K.zero →
      fsum K (fun i => K.mul (w i) (w i)) ≠ K.zero →
      sympMoment K A (fun i => K.mul lam (w i)) = sympMoment K A w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Coordinate sign-flip invariance of μ_symp
    intro w s
    unfold sympMoment
    have hsq : (fun i => K.mul (if s i then K.neg (w i) else w i)
        (if s i then K.neg (w i) else w i)) = (fun i => K.mul (w i) (w i)) := by
      funext i
      cases s i with
      | false => rfl
      | true => exact neg_mul_neg K (w i) (w i)
    rw [hsq]
  · -- (1b) General p-power torus intertwining
    intro E p α
    unfold powMoment
    have hw : (fun i => fpow K (torusWeights K E A α i) p) =
        torusWeights K E A (fun j => fscale K p (α j)) := by
      funext i
      unfold torusWeights
      rw [fdot_fscale_left, exp_fscale]
    rw [hw]
  · -- (1c) Symplectic-algebraic squaring intertwining
    intro E α
    unfold sympMoment
    have hw : (fun i => K.mul (torusWeights K E A α i) (torusWeights K E A α i)) =
        torusWeights K E A (fun j => K.add (α j) (α j)) := by
      funext i
      unfold torusWeights
      rw [fdot_add_left, E.exp_add]
    rw [hw]
  · -- (1d) Projective scale invariance of μ_alg
    intro w lam hlam hsum
    exact algMoment_scale_inv K A w lam hlam hsum
  · -- (1e) Projective scale invariance of μ_symp
    intro w lam hlam hsum
    unfold sympMoment
    have hsq : (fun i => K.mul (K.mul lam (w i)) (K.mul lam (w i))) =
        (fun i => K.mul (K.mul lam lam) (K.mul (w i) (w i))) := by
      funext i
      rw [K.mul_assoc lam (w i), ← K.mul_assoc (w i) lam (w i),
          K.mul_comm (w i) lam, K.mul_assoc lam (w i) (w i), ← K.mul_assoc lam lam]
    rw [hsq]
    exact algMoment_scale_inv K A (fun i => K.mul (w i) (w i))
      (K.mul lam lam) (mul_ne_zero K hlam hlam) hsum

end Part1

section Part2

private theorem part2_convex_face (F : Type) (K : OrderedField F) (r n : Nat)
    (A : Fin r → Fin n → F) (w : Fin r → F) (c : Fin n → F) (m M : F)
    (hwnn : ∀ i, fle K K.zero (w i))
    (hwpos : K.lt K.zero (fsum K w))
    (hlow : ∀ i, fle K m (fdot K c (A i)))
    (hhigh : ∀ i, fle K (fdot K c (A i)) M) :
    fle K m (fdot K c (algMoment K A w)) ∧
    fle K (fdot K c (algMoment K A w)) M ∧
    (fdot K c (algMoment K A w) = M ↔
      ∀ i, K.lt (fdot K c (A i)) M → w i = K.zero) := by
  rw [fdot_algMoment]
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound m ≤ ⟨c, μ_alg(w)⟩
    rw [fle_fdiv_iff K hwpos]
    rw [← fsum_mul_left]
    refine fsum_fle K (fun i => ?_)
    rw [K.mul_comm m (w i)]
    exact fle_mul_nonneg K (hwnn i) (hlow i)
  · -- Upper bound ⟨c, μ_alg(w)⟩ ≤ M
    rw [fdiv_fle_iff K hwpos]
    rw [← fsum_mul_left]
    refine fsum_fle K (fun i => ?_)
    rw [K.mul_comm M (w i)]
    exact fle_mul_nonneg K (hwnn i) (hhigh i)
  · -- Exact supporting-face characterization
    rw [fdiv_eq_iff K (ne_zero_of_pos K hwpos)]
    have hdiff_eq : fsum K (fun i => K.mul (w i) (fdot K c (A i))) = K.mul M (fsum K w) ↔
        fsum K (fun i => K.mul (w i) (fsub K M (fdot K c (A i)))) = K.zero := by
      have hterm : fsum K (fun i => K.mul (w i) (fsub K M (fdot K c (A i)))) =
          fsub K (K.mul M (fsum K w)) (fsum K (fun i => K.mul (w i) (fdot K c (A i)))) := by
        have h1 : ∀ i, K.mul (w i) (fsub K M (fdot K c (A i))) =
            fsub K (K.mul M (w i)) (K.mul (w i) (fdot K c (A i))) := by
          intro i
          rw [mul_fsub, K.mul_comm (w i) M]
        rw [fsum_congr K h1, fsum_fsub, fsum_mul_left]
      rw [hterm]
      constructor
      · intro heq; rw [heq, fsub_self]
      · intro h0; exact (eq_of_fsub_eq_zero K h0).symm
    rw [hdiff_eq]
    have hnn_term : ∀ i, fle K K.zero (K.mul (w i) (fsub K M (fdot K c (A i)))) := by
      intro i
      refine mul_nonneg K (hwnn i) ?_
      rcases hhigh i with hlt | heq
      · exact Or.inl (fsub_pos_of_lt K hlt)
      · rw [heq, fsub_self]; exact Or.inr rfl
    rw [fsum_eq_zero_iff_all_zero K hnn_term]
    constructor
    · intro hall i hlt
      have hpos := fsub_pos_of_lt K hlt
      have hprod := hall i
      rcases hwnn i with hw_pos | hw_zero
      · exact absurd hprod (ne_zero_of_pos K (mul_pos K hw_pos hpos))
      · exact hw_zero.symm
    · intro hsupp i
      rcases hhigh i with hlt | heq
      · rw [hsupp i hlt, zero_mul]
      · rw [heq, fsub_self, mul_zero]

end Part2

section Part3

private theorem fdot_fsub_left {F : Type} (K : OrderedField F) {n : Nat} (u v w : Fin n → F) :
    fdot K (fun j => fsub K (u j) (v j)) w = fsub K (fdot K u w) (fdot K v w) := by
  unfold fdot
  have h : ∀ j, K.mul (fsub K (u j) (v j)) (w j) = fsub K (K.mul (u j) (w j)) (K.mul (v j) (w j)) :=
    fun j => fsub_mul K _ _ _
  rw [fsum_congr K h, fsum_fsub]

private theorem fdot_fsub_right {F : Type} (K : OrderedField F) {n : Nat} (u v w : Fin n → F) :
    fdot K u (fun j => fsub K (v j) (w j)) = fsub K (fdot K u v) (fdot K u w) := by
  unfold fdot
  have h : ∀ j, K.mul (u j) (fsub K (v j) (w j)) = fsub K (K.mul (u j) (v j)) (K.mul (u j) (w j)) :=
    fun j => mul_fsub K _ _ _
  rw [fsum_congr K h, fsum_fsub]

/-- Exact Chebyshev double-sum identity:
`∑_i ∑_j w_i w_j (r_i - r_j)(x_i - x_j) = 2 * ((∑ w_j)(∑ w_i r_i x_i) - (∑ w_j r_j)(∑ w_i x_i))`. -/
private theorem chebyshev_double_sum {F : Type} (K : OrderedField F) {r : Nat}
    (w rv x : Fin r → F) :
    fsum K (fun i => fsum K (fun j =>
      K.mul (K.mul (w i) (w j)) (K.mul (fsub K (rv i) (rv j)) (fsub K (x i) (x j))))) =
    K.mul (K.add K.one K.one)
      (fsub K
        (K.mul (fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i))) (fsum K w))
        (K.mul (fsum K (fun i => K.mul (w i) (x i))) (fsum K (fun i => K.mul (w i) (rv i))))) := by
  have hexpand : ∀ i j : Fin r,
      K.mul (K.mul (w i) (w j)) (K.mul (fsub K (rv i) (rv j)) (fsub K (x i) (x j))) =
      K.add
        (fsub K (K.mul (K.mul (K.mul (w i) (rv i)) (x i)) (w j))
                (K.mul (K.mul (w i) (x i)) (K.mul (w j) (rv j))))
        (fsub K (K.mul (w i) (K.mul (K.mul (w j) (rv j)) (x j)))
                (K.mul (K.mul (w i) (rv i)) (K.mul (w j) (x j)))) := by
    intro i j
    rw [fsub_mul, mul_fsub, mul_fsub, mul_fsub, mul_fsub, mul_fsub]
    unfold fsub
    rw [neg_add_distrib, neg_neg, add_add_add_comm]
    congr 1
    · congr 1
      · rw [← K.mul_assoc (K.mul (w i) (w j)) (rv i) (x i),
            K.mul_assoc (w i) (w j) (rv i), K.mul_comm (w j) (rv i),
            ← K.mul_assoc (w i) (rv i) (w j),
            K.mul_assoc (K.mul (w i) (rv i)) (w j) (x i), K.mul_comm (w j) (x i),
            ← K.mul_assoc (K.mul (w i) (rv i)) (x i) (w j)]
      · congr 1
        rw [K.mul_assoc (w i) (w j), ← K.mul_assoc (w j) (rv j) (x i),
            K.mul_comm (K.mul (w j) (rv j)) (x i), ← K.mul_assoc (w i) (x i)]
    · rw [K.add_comm]
      congr 1
      · rw [K.mul_assoc (w i) (w j), ← K.mul_assoc (w j) (rv j) (x j)]
      · congr 1
        rw [← K.mul_assoc (K.mul (w i) (w j)) (rv i) (x j),
            K.mul_assoc (w i) (w j) (rv i), K.mul_comm (w j) (rv i),
            ← K.mul_assoc (w i) (rv i) (w j),
            K.mul_assoc (K.mul (w i) (rv i)) (w j) (x j)]
  have hsum_eq : fsum K (fun i => fsum K (fun j =>
      K.mul (K.mul (w i) (w j)) (K.mul (fsub K (rv i) (rv j)) (fsub K (x i) (x j))))) =
      K.add
        (fsum K (fun i => fsum K (fun j =>
          fsub K (K.mul (K.mul (K.mul (w i) (rv i)) (x i)) (w j))
                 (K.mul (K.mul (w i) (x i)) (K.mul (w j) (rv j))))))
        (fsum K (fun i => fsum K (fun j =>
          fsub K (K.mul (w i) (K.mul (K.mul (w j) (rv j)) (x j)))
                 (K.mul (K.mul (w i) (rv i)) (K.mul (w j) (x j)))))) := by
    rw [← fsum_add]
    refine fsum_congr K (fun i => ?_)
    rw [← fsum_add]
    exact fsum_congr K (fun j => hexpand i j)
  rw [hsum_eq]
  have hA : fsum K (fun i => fsum K (fun j =>
      fsub K (K.mul (K.mul (K.mul (w i) (rv i)) (x i)) (w j))
             (K.mul (K.mul (w i) (x i)) (K.mul (w j) (rv j))))) =
      fsub K
        (K.mul (fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i))) (fsum K w))
        (K.mul (fsum K (fun i => K.mul (w i) (x i))) (fsum K (fun i => K.mul (w i) (rv i)))) := by
    have hi : ∀ i, fsum K (fun j =>
        fsub K (K.mul (K.mul (K.mul (w i) (rv i)) (x i)) (w j))
               (K.mul (K.mul (w i) (x i)) (K.mul (w j) (rv j)))) =
        fsub K (K.mul (K.mul (K.mul (w i) (rv i)) (x i)) (fsum K w))
               (K.mul (K.mul (w i) (x i)) (fsum K (fun j => K.mul (w j) (rv j)))) := by
      intro i
      rw [fsum_fsub, fsum_mul_left, fsum_mul_left]
    rw [fsum_congr K hi, fsum_fsub, fsum_mul_right, fsum_mul_right]
  have hB : fsum K (fun i => fsum K (fun j =>
      fsub K (K.mul (w i) (K.mul (K.mul (w j) (rv j)) (x j)))
             (K.mul (K.mul (w i) (rv i)) (K.mul (w j) (x j))))) =
      fsub K
        (K.mul (fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i))) (fsum K w))
        (K.mul (fsum K (fun i => K.mul (w i) (x i))) (fsum K (fun i => K.mul (w i) (rv i)))) := by
    have hi : ∀ i, fsum K (fun j =>
        fsub K (K.mul (w i) (K.mul (K.mul (w j) (rv j)) (x j)))
               (K.mul (K.mul (w i) (rv i)) (K.mul (w j) (x j)))) =
        fsub K (K.mul (w i) (fsum K (fun j => K.mul (K.mul (w j) (rv j)) (x j))))
               (K.mul (K.mul (w i) (rv i)) (fsum K (fun j => K.mul (w j) (x j)))) := by
      intro i
      rw [fsum_fsub, fsum_mul_left, fsum_mul_left]
    rw [fsum_congr K hi, fsum_fsub, fsum_mul_right, fsum_mul_right,
        K.mul_comm (fsum K w), K.mul_comm (fsum K (fun i => K.mul (w i) (rv i)))]
  rw [hA, hB, right_distrib, K.one_mul]

private theorem part3_birch (F : Type) (K : OrderedField F) (E : ExpData K) (r n : Nat)
    (A : Fin r → Fin n → F) (α β : Fin n → F) (hr : 0 < r) :
    fle K K.zero
      (fdot K (fun j => fsub K (β j) (α j))
        (fun j => fsub K
          (algMoment K A (torusWeights K E A β) j)
          (algMoment K A (torusWeights K E A α) j))) ∧
    (algMoment K A (torusWeights K E A β) = algMoment K A (torusWeights K E A α) ↔
      ∀ i k : Fin r,
        fdot K (fun j => fsub K (β j) (α j)) (A i) =
          fdot K (fun j => fsub K (β j) (α j)) (A k)) := by
  let d : Fin n → F := fun j => fsub K (β j) (α j)
  let x : Fin r → F := fun i => fdot K d (A i)
  let w : Fin r → F := torusWeights K E A α
  let rv : Fin r → F := fun i => E.exp (x i)
  have hw_pos : ∀ i, K.lt K.zero (w i) := fun i => E.exp_pos _
  have hrv_pos : ∀ i, K.lt K.zero (rv i) := fun i => E.exp_pos _
  have hβ_eq : ∀ i, torusWeights K E A β i = K.mul (w i) (rv i) := by
    intro i
    show E.exp (fdot K β (A i)) = K.mul (E.exp (fdot K α (A i))) (E.exp (fdot K d (A i)))
    rw [← E.exp_add]
    congr 1
    rw [fdot_fsub_left, K.add_comm, fsub_add_cancel]
  have hSw_pos : K.lt K.zero (fsum K w) := fsum_pos_of_pos K hr hw_pos
  have hSwr_pos : K.lt K.zero (fsum K (fun i => K.mul (w i) (rv i))) :=
    fsum_pos_of_pos K hr (fun i => mul_pos K (hw_pos i) (hrv_pos i))
  have hdenom_pos : K.lt K.zero (K.mul (fsum K (fun i => K.mul (w i) (rv i))) (fsum K w)) :=
    mul_pos K hSwr_pos hSw_pos
  have hdot_eq :
      fdot K d (fun j => fsub K (algMoment K A (torusWeights K E A β) j)
                                (algMoment K A (torusWeights K E A α) j)) =
      fdiv K
        (fsub K
          (K.mul (fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i))) (fsum K w))
          (K.mul (fsum K (fun i => K.mul (w i) (x i))) (fsum K (fun i => K.mul (w i) (rv i)))))
        (K.mul (fsum K (fun i => K.mul (w i) (rv i))) (fsum K w)) := by
    rw [fdot_fsub_right, fdot_algMoment, fdot_algMoment]
    have h1 : fsum K (fun i => K.mul (torusWeights K E A β i) (fdot K d (A i))) =
        fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i)) :=
      fsum_congr K (fun i => by rw [hβ_eq i])
    have h2 : fsum K (torusWeights K E A β) = fsum K (fun i => K.mul (w i) (rv i)) :=
      fsum_congr K hβ_eq
    rw [h1, h2, fdiv_sub_fdiv K (ne_zero_of_pos K hSwr_pos) (ne_zero_of_pos K hSw_pos)]
  have hterm_nn : ∀ i j : Fin r,
      fle K K.zero (K.mul (K.mul (w i) (w j)) (K.mul (fsub K (rv i) (rv j)) (fsub K (x i) (x j)))) := by
    intro i j
    have hww := mul_pos K (hw_pos i) (hw_pos j)
    rcases K.le_total (x i) (x j) with hlt | heq | hgt
    · have h1 := fsub_pos_of_lt K (E.exp_strictMono hlt)
      have h2 := fsub_pos_of_lt K hlt
      have hneg1 : fsub K (rv i) (rv j) = K.neg (fsub K (rv j) (rv i)) := by
        unfold fsub; rw [neg_add_distrib, neg_neg, K.add_comm]
      have hneg2 : fsub K (x i) (x j) = K.neg (fsub K (x j) (x i)) := by
        unfold fsub; rw [neg_add_distrib, neg_neg, K.add_comm]
      rw [hneg1, hneg2, neg_mul_neg]
      exact Or.inl (mul_pos K hww (mul_pos K h1 h2))
    · rw [heq, fsub_self, mul_zero, mul_zero]
      exact Or.inr rfl
    · have h1 := fsub_pos_of_lt K (E.exp_strictMono hgt)
      have h2 := fsub_pos_of_lt K hgt
      exact Or.inl (mul_pos K hww (mul_pos K h1 h2))
  have hcheb := chebyshev_double_sum K w rv x
  have hcheb_nn : fle K K.zero
      (fsum K (fun i => fsum K (fun j =>
        K.mul (K.mul (w i) (w j)) (K.mul (fsub K (rv i) (rv j)) (fsub K (x i) (x j)))))) :=
    fsum_nonneg K (fun i => fsum_nonneg K (fun j => hterm_nn i j))
  have hnum_nn : fle K K.zero
      (fsub K
        (K.mul (fsum K (fun i => K.mul (K.mul (w i) (rv i)) (x i))) (fsum K w))
        (K.mul (fsum K (fun i => K.mul (w i) (x i))) (fsum K (fun i => K.mul (w i) (rv i))))) := by
    rw [hcheb] at hcheb_nn
    have h2pos := two_pos K
    have h2inv := inv_pos K h2pos
    have h := fle_mul_nonneg K (Or.inl h2inv) hcheb_nn
    rw [mul_zero, ← K.mul_assoc, inv_mul K (ne_zero_of_pos K h2pos), K.one_mul] at h
    exact h
  refine ⟨?_, ?_⟩
  · -- (3a) Global monotonicity
    change fle K K.zero (fdot K d (fun j => fsub K (algMoment K A (torusWeights K E A β) j)
                                                  (algMoment K A (torusWeights K E A α) j)))
    rw [hdot_eq]
    exact fdiv_nonneg K hnum_nn hdenom_pos
  · -- (3b) Exact equality criterion
    constructor
    · intro hmom i k
      have hdot0 : fdot K d (fun j => fsub K (algMoment K A (torusWeights K E A β) j)
                                            (algMoment K A (torusWeights K E A α) j)) = K.zero := by
        rw [hmom]
        unfold fdot
        have hz : ∀ j, K.mul (d j) (fsub K (algMoment K A (torusWeights K E A α) j)
                                           (algMoment K A (torusWeights K E A α) j)) = K.zero := by
          intro j; rw [fsub_self, mul_zero]
        rw [fsum_congr K hz, fsum_zero]
      rw [hdot_eq, fdiv_eq_iff K (ne_zero_of_pos K hdenom_pos), zero_mul] at hdot0
      rw [hdot0, mul_zero] at hcheb
      have houter := (fsum_eq_zero_iff_all_zero K
        (fun i' => fsum_nonneg K (fun j' => hterm_nn i' j'))).mp hcheb
      have hinner := (fsum_eq_zero_iff_all_zero K (fun j' => hterm_nn i j')).mp (houter i)
      have hterm0 := hinner k
      rcases K.le_total (x i) (x k) with hlt | heq | hgt
      · have h1 := fsub_pos_of_lt K (E.exp_strictMono hlt)
        have h2 := fsub_pos_of_lt K hlt
        have hneg1 : fsub K (rv i) (rv k) = K.neg (fsub K (rv k) (rv i)) := by
          unfold fsub; rw [neg_add_distrib, neg_neg, K.add_comm]
        have hneg2 : fsub K (x i) (x k) = K.neg (fsub K (x k) (x i)) := by
          unfold fsub; rw [neg_add_distrib, neg_neg, K.add_comm]
        rw [hneg1, hneg2, neg_mul_neg] at hterm0
        exact absurd hterm0 (ne_zero_of_pos K (mul_pos K (mul_pos K (hw_pos i) (hw_pos k)) (mul_pos K h1 h2)))
      · exact heq
      · have h1 := fsub_pos_of_lt K (E.exp_strictMono hgt)
        have h2 := fsub_pos_of_lt K hgt
        exact absurd hterm0 (ne_zero_of_pos K (mul_pos K (mul_pos K (hw_pos i) (hw_pos k)) (mul_pos K h1 h2)))
    · intro hconst
      let i₀ : Fin r := ⟨0, hr⟩
      have hscale : torusWeights K E A β = fun i => K.mul (rv i₀) (w i) := by
        funext i
        rw [hβ_eq i, K.mul_comm (w i) (rv i)]
        congr 1
        exact congrArg E.exp (hconst i i₀)
      rw [hscale]
      exact algMoment_scale_inv K A w (rv i₀)
        (ne_zero_of_pos K (hrv_pos i₀)) (ne_zero_of_pos K hSw_pos)

end Part3

section Part4

private theorem fsum_fin2 {F : Type} (K : OrderedField F) (f : Fin 2 → F) :
    fsum K f = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  change K.add (K.add K.zero (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩) = _
  rw [K.zero_add]

private theorem p1_alg_eval {F : Type} (K : OrderedField F) (t : F) :
    algMoment K (p1Config K) (p1Point K t) ⟨0, by omega⟩ = fdiv K t (K.add K.one t) := by
  unfold algMoment
  rw [fsum_fin2, fsum_fin2]
  change fdiv K (K.add (K.mul K.one K.zero) (K.mul t K.one)) (K.add K.one t) = _
  rw [mul_zero, K.zero_add, mul_one]

private theorem p1_symp_eval {F : Type} (K : OrderedField F) (t : F) :
    sympMoment K (p1Config K) (p1Point K t) ⟨0, by omega⟩ =
      fdiv K (K.mul t t) (K.add K.one (K.mul t t)) := by
  unfold sympMoment algMoment
  rw [fsum_fin2, fsum_fin2]
  change fdiv K (K.add (K.mul (K.mul K.one K.one) K.zero) (K.mul (K.mul t t) K.one))
    (K.add (K.mul K.one K.one) (K.mul t t)) = _
  rw [mul_zero, K.zero_add, mul_one, K.one_mul]

private theorem part4_p1_witness (F : Type) (K : OrderedField F) :
    let two := K.add K.one K.one
    let zeroIdx : Fin 1 := ⟨0, by omega⟩
    algMoment K (p1Config K) (p1Point K two) zeroIdx ≠
      sympMoment K (p1Config K) (p1Point K two) zeroIdx ∧
    (∀ t : F,
      sympMoment K (p1Config K) (p1Point K t) zeroIdx =
        algMoment K (p1Config K) (p1Point K (K.mul t t)) zeroIdx) ∧
    (∀ y : F, K.lt K.zero y → K.lt y K.one →
      algMoment K (p1Config K) (p1Point K (fdiv K y (fsub K K.one y))) zeroIdx = y) ∧
    (∀ t : F, K.lt K.zero t →
      let y := algMoment K (p1Config K) (p1Point K t) zeroIdx
      K.lt K.zero y ∧ K.lt y K.one ∧ fdiv K y (fsub K K.one y) = t) := by
  dsimp only
  let two := K.add K.one K.one
  have h1pos : K.lt K.zero K.one := K.zero_lt_one
  have h2pos : K.lt K.zero two := two_pos K
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (4a) 2/3 ≠ 4/5
    rw [p1_alg_eval, p1_symp_eval]
    intro heq
    have h3pos : K.lt K.zero (K.add K.one two) :=
      lt_add_lt K h1pos h2pos |> fun h => by rwa [K.zero_add] at h
    have h4pos : K.lt K.zero (K.mul two two) := mul_pos K h2pos h2pos
    have h5pos : K.lt K.zero (K.add K.one (K.mul two two)) :=
      lt_add_lt K h1pos h4pos |> fun h => by rwa [K.zero_add] at h
    have h3ne := ne_zero_of_pos K h3pos
    have h5ne := ne_zero_of_pos K h5pos
    have hcross : K.mul two (K.add K.one (K.mul two two)) =
        K.mul (K.mul two two) (K.add K.one two) := by
      have h1 := congrArg (fun z => K.mul (K.mul z (K.add K.one two)) (K.add K.one (K.mul two two))) heq
      rw [fdiv_mul_cancel_right K h3ne, K.mul_assoc, K.mul_comm (K.add K.one two),
          ← K.mul_assoc, fdiv_mul_cancel_right K h5ne] at h1
      exact h1
    -- Cancel factor `two`: 1 + 2*2 = 2 * (1 + 2), i.e. 5 = 6, hence 0 = 1
    have h2ne := ne_zero_of_pos K h2pos
    have h56 : K.add K.one (K.mul two two) = K.mul two (K.add K.one two) := by
      have h1 := congrArg (fun z => K.mul (K.inv two) z) hcross
      rw [← K.mul_assoc (K.inv two) two (K.add K.one (K.mul two two)), inv_mul K h2ne, K.one_mul,
          ← K.mul_assoc (K.inv two) (K.mul two two) (K.add K.one two),
          ← K.mul_assoc (K.inv two) two two, inv_mul K h2ne, K.one_mul] at h1
      exact h1
    rw [K.left_distrib two K.one two, mul_one] at h56
    have h12 : K.one = two := add_cancel_right K h56
    have h01 : K.zero = K.one := add_cancel_left K (a := K.one) (by rw [add_zero]; exact h12)
    exact ne_zero_of_pos K h1pos h01.symm
  · -- (4b) μ_symp(1, t) = μ_alg(1, t²)
    intro t
    rw [p1_symp_eval, p1_alg_eval]
  · -- (4c) Right inverse: μ_alg(1, y / (1 - y)) = y for 0 < y < 1
    intro y _ hy1
    rw [p1_alg_eval]
    have h1my_pos : K.lt K.zero (fsub K K.one y) := fsub_pos_of_lt K hy1
    have h1my_ne : fsub K K.one y ≠ K.zero := ne_zero_of_pos K h1my_pos
    have hdenom : K.add K.one (fdiv K y (fsub K K.one y)) = fdiv K K.one (fsub K K.one y) := by
      have h1eq : K.one = fdiv K (fsub K K.one y) (fsub K K.one y) := by
        unfold fdiv; exact (K.mul_inv h1my_ne).symm
      calc K.add K.one (fdiv K y (fsub K K.one y))
          = K.add (fdiv K (fsub K K.one y) (fsub K K.one y)) (fdiv K y (fsub K K.one y)) :=
            congrArg (fun z => K.add z (fdiv K y (fsub K K.one y))) h1eq
        _ = fdiv K (K.add (fsub K K.one y) y) (fsub K K.one y) := fdiv_add_fdiv K _ _ _
        _ = fdiv K K.one (fsub K K.one y) := by rw [fsub_add_cancel]
    rw [hdenom]
    unfold fdiv
    rw [K.one_mul]
    have hinv_inv : K.inv (K.inv (fsub K K.one y)) = fsub K K.one y := by
      have hne_inv : K.inv (fsub K K.one y) ≠ K.zero := ne_zero_of_pos K (inv_pos K h1my_pos)
      have h1 := congrArg (fun z => K.mul (fsub K K.one y) z) (K.mul_inv hne_inv)
      rw [← K.mul_assoc, K.mul_inv h1my_ne, K.one_mul, mul_one] at h1
      exact h1
    rw [hinv_inv, K.mul_assoc, inv_mul K h1my_ne, mul_one]
  · -- (4d) Range (0, 1) and left inverse: y = t / (1 + t) ⇒ y / (1 - y) = t
    intro t ht
    rw [p1_alg_eval]
    have h1pt_pos : K.lt K.zero (K.add K.one t) :=
      lt_add_lt K h1pos ht |> fun h => by rwa [K.zero_add] at h
    have h1pt_ne : K.add K.one t ≠ K.zero := ne_zero_of_pos K h1pt_pos
    have hy_pos : K.lt K.zero (fdiv K t (K.add K.one t)) := fdiv_pos K ht h1pt_pos
    have h1my : fsub K K.one (fdiv K t (K.add K.one t)) = fdiv K K.one (K.add K.one t) := by
      apply add_cancel_right K (c := fdiv K t (K.add K.one t))
      rw [fsub_add_cancel, fdiv_add_fdiv]
      unfold fdiv
      exact (K.mul_inv h1pt_ne).symm
    have hy_lt1 : K.lt (fdiv K t (K.add K.one t)) K.one := by
      apply lt_of_fsub_pos K
      rw [h1my]
      exact fdiv_pos K h1pos h1pt_pos
    refine ⟨hy_pos, hy_lt1, ?_⟩
    rw [h1my]
    unfold fdiv
    rw [K.one_mul]
    have hinv_inv : K.inv (K.inv (K.add K.one t)) = K.add K.one t := by
      have hne_inv : K.inv (K.add K.one t) ≠ K.zero := ne_zero_of_pos K (inv_pos K h1pt_pos)
      have h1 := congrArg (fun z => K.mul (K.add K.one t) z) (K.mul_inv hne_inv)
      rw [← K.mul_assoc, K.mul_inv h1pt_ne, K.one_mul, mul_one] at h1
      exact h1
    rw [hinv_inv, K.mul_assoc, inv_mul K h1pt_ne, mul_one]

end Part4

end OMA.S_mo_385298

theorem OMA.solution : type_of% @OMA.S_mo_385298.main :=
  ⟨OMA.S_mo_385298.part1_intertwining,
   OMA.S_mo_385298.part2_convex_face,
   OMA.S_mo_385298.part3_birch,
   OMA.S_mo_385298.part4_p1_witness⟩
