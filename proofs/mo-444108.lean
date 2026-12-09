import OMAStatements.S_mo_444108

namespace OMA.P_mo_444108

open OMA.S_mo_444108

/-! ### Basic `finSum` and `delta` algebra (zero external imports) -/

private theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
    dsimp [finSum]
    rw [finSum_zero, Int.add_zero]

private theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    dsimp [finSum]
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    dsimp [finSum]
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.add_assoc, Int.add_assoc]
    congr 1
    rw [← Int.add_assoc, Int.add_comm (finSum (fun i => g i.castSucc)), Int.add_assoc]

private theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by dsimp [finSum]; exact (Int.mul_zero c).symm
  | _ + 1, c, f => by
    dsimp [finSum]
    rw [finSum_mul_left c (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => by dsimp [finSum]; exact (Int.zero_mul c).symm
  | _ + 1, f, c => by
    dsimp [finSum]
    rw [finSum_mul_right (fun i => f i.castSucc) c, Int.add_mul]

private theorem finSum_comm : ∀ {m n : Nat} (h : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => h i j)) = finSum (fun j => finSum (fun i => h i j))
  | 0, _, _ => by
    dsimp [finSum]
    exact finSum_zero.symm
  | m + 1, n, h => by
    dsimp [finSum]
    rw [finSum_comm (fun i j => h i.castSucc j), ← finSum_add]

private theorem delta_self {n : Nat} (a : Fin n) : delta a a = 1 := by
  dsimp [delta]
  rw [if_pos rfl]

private theorem delta_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : delta a b = 0 := by
  dsimp [delta]
  rw [if_neg h]

private theorem delta_symm {n : Nat} (a b : Fin n) : delta a b = delta b a := by
  dsimp [delta]
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem finSum_delta_mul : ∀ {n : Nat} (a : Fin n) (f : Fin n → Int),
    finSum (fun i => delta a i * f i) = f a
  | 0, a, _ => Fin.elim0 a
  | n + 1, a, f => by
    dsimp [finSum]
    refine Fin.lastCases ?_ ?_ a
    · have h0 : finSum (fun i : Fin n => delta (Fin.last n) i.castSucc * f i.castSucc) = 0 := by
        calc
          finSum (fun i : Fin n => delta (Fin.last n) i.castSucc * f i.castSucc)
              = finSum (fun _ : Fin n => (0 : Int)) := by
                apply finSum_congr
                intro i
                have hne : Fin.last n ≠ i.castSucc := fun heq =>
                  Nat.ne_of_lt i.isLt (congrArg Fin.val heq).symm
                rw [delta_ne hne, Int.zero_mul]
          _   = 0 := finSum_zero
      rw [h0, Int.zero_add, delta_self, Int.one_mul]
    · intro i
      have hne : i.castSucc ≠ Fin.last n := fun heq =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
      rw [delta_ne hne, Int.zero_mul, Int.add_zero]
      have hsub : finSum (fun j : Fin n => delta i.castSucc j.castSucc * f j.castSucc) =
          finSum (fun j : Fin n => delta i j * f j.castSucc) := by
        apply finSum_congr
        intro j
        congr 1
        dsimp [delta]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · have hne' : i.castSucc ≠ j.castSucc := fun heq => hij (Fin.ext (congrArg (Fin.val (n := n + 1)) heq))
          rw [if_neg hne', if_neg hij]
      rw [hsub, finSum_delta_mul i (fun j => f j.castSucc)]

private theorem finSum_mul_delta {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => f i * delta a i) = f a := by
  have h : finSum (fun i => f i * delta a i) = finSum (fun i => delta a i * f i) :=
    finSum_congr (fun i => Int.mul_comm _ _)
  rw [h, finSum_delta_mul]

private theorem finSum_delta_right_mul {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => delta i a * f i) = f a := by
  have h : finSum (fun i => delta i a * f i) = finSum (fun i => delta a i * f i) :=
    finSum_congr (fun i => by rw [delta_symm])
  rw [h, finSum_delta_mul]

private theorem fn_expand {n : Nat} (f : Fin n → Int) (x : Fin n) :
    f x = finSum (fun a => f a * delta a x) := by
  have h : finSum (fun a => f a * delta a x) = finSum (fun a => delta a x * f a) :=
    finSum_congr (fun a => Int.mul_comm _ _)
  rw [h, finSum_delta_right_mul]

/-! ### Clause 1: Bilinearity & delta-basis formula -/

private theorem conv_bilinear (X : Simp2) (f1 f2 g1 g2 : Fin X.n1 → Int) (c : Int) :
    conv X (fnAdd f1 f2) g1 = fnAdd (conv X f1 g1) (conv X f2 g1) ∧
    conv X f1 (fnAdd g1 g2) = fnAdd (conv X f1 g1) (conv X f1 g2) ∧
    conv X (fnSmul c f1) g1 = fnSmul c (conv X f1 g1) ∧
    conv X f1 (fnSmul c g1) = fnSmul c (conv X f1 g1) ∧
    ∀ a b x : Fin X.n1, conv X (delta a) (delta b) x = mult X a b x := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · funext x
    dsimp [conv, fnAdd]
    rw [← finSum_add]
    apply finSum_congr
    intro t
    rw [Int.add_mul, Int.mul_add]
  · funext x
    dsimp [conv, fnAdd]
    rw [← finSum_add]
    apply finSum_congr
    intro t
    rw [Int.mul_add, Int.mul_add]
  · funext x
    dsimp [conv, fnSmul]
    rw [← finSum_mul_left]
    apply finSum_congr
    intro t
    rw [Int.mul_assoc c, ← Int.mul_assoc (delta (X.d1 t) x) c, Int.mul_comm (delta (X.d1 t) x) c, Int.mul_assoc]
  · funext x
    dsimp [conv, fnSmul]
    rw [← finSum_mul_left]
    apply finSum_congr
    intro t
    rw [← Int.mul_assoc (f1 (X.d0 t)) c, Int.mul_comm (f1 (X.d0 t)) c, Int.mul_assoc]
    rw [← Int.mul_assoc (delta (X.d1 t) x) c, Int.mul_comm (delta (X.d1 t) x) c, Int.mul_assoc]

/-! ### Clause 2: Exact 2-Segal associativity iff criterion -/

private theorem conv_expand (X : Simp2) (f g : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X f g x = finSum (fun a => finSum (fun b => f a * g b * mult X a b x)) := by
  calc
    conv X f g x
        = finSum (fun t : Fin X.n2 =>
            delta (X.d1 t) x *
              (finSum (fun a => f a * delta a (X.d0 t)) *
               finSum (fun b => g b * delta b (X.d2 t)))) := by
          apply finSum_congr
          intro t
          rw [← fn_expand f (X.d0 t), ← fn_expand g (X.d2 t)]
    _   = finSum (fun t : Fin X.n2 =>
            finSum (fun a => finSum (fun b =>
              f a * g b * (delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t)))))) := by
          apply finSum_congr
          intro t
          rw [← finSum_mul_right, ← finSum_mul_left]
          apply finSum_congr
          intro a
          rw [← finSum_mul_left, ← finSum_mul_left]
          apply finSum_congr
          intro b
          have h : delta (X.d1 t) x * (f a * delta a (X.d0 t) * (g b * delta b (X.d2 t))) =
              f a * g b * (delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t))) := by
            rw [Int.mul_assoc (f a), ← Int.mul_assoc (delta a (X.d0 t)),
                Int.mul_comm (delta a (X.d0 t)) (g b), Int.mul_assoc (g b),
                ← Int.mul_assoc (f a) (g b)]
            rw [Int.mul_comm (delta (X.d1 t) x), Int.mul_assoc (f a * g b),
                Int.mul_comm (delta a (X.d0 t) * delta b (X.d2 t)) (delta (X.d1 t) x)]
          exact h
    _   = finSum (fun a => finSum (fun t : Fin X.n2 =>
            finSum (fun b =>
              f a * g b * (delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t)))))) :=
          finSum_comm _
    _   = finSum (fun a => finSum (fun b => finSum (fun t : Fin X.n2 =>
            f a * g b * (delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t)))))) := by
          apply finSum_congr
          intro a
          exact finSum_comm _
    _   = finSum (fun a => finSum (fun b => f a * g b * mult X a b x)) := by
          apply finSum_congr
          intro a
          apply finSum_congr
          intro b
          rw [finSum_mul_left]
          rfl

private theorem conv_assoc_left_expand (X : Simp2) (f g h : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X (conv X f g) h x =
      finSum (fun a => finSum (fun b => finSum (fun c =>
        f a * g b * h c * finSum (fun u => mult X a b u * mult X u c x)))) := by
  rw [conv_expand X (conv X f g) h x]
  calc
    finSum (fun u => finSum (fun c => conv X f g u * h c * mult X u c x))
        = finSum (fun u => finSum (fun c =>
            finSum (fun a => finSum (fun b =>
              f a * g b * h c * (mult X a b u * mult X u c x))))) := by
          apply finSum_congr; intro u
          apply finSum_congr; intro c
          rw [conv_expand X f g u]
          rw [← finSum_mul_right, ← finSum_mul_right]
          apply finSum_congr; intro a
          rw [← finSum_mul_right, ← finSum_mul_right]
          apply finSum_congr; intro b
          rw [Int.mul_assoc (f a * g b), Int.mul_comm (mult X a b u) (h c),
              ← Int.mul_assoc (f a * g b), Int.mul_assoc (f a * g b * h c)]
    _   = finSum (fun c => finSum (fun u =>
            finSum (fun a => finSum (fun b =>
              f a * g b * h c * (mult X a b u * mult X u c x))))) :=
          finSum_comm _
    _   = finSum (fun c => finSum (fun a => finSum (fun u => finSum (fun b =>
            f a * g b * h c * (mult X a b u * mult X u c x))))) := by
          apply finSum_congr; intro c; exact finSum_comm _
    _   = finSum (fun a => finSum (fun c => finSum (fun u => finSum (fun b =>
            f a * g b * h c * (mult X a b u * mult X u c x))))) :=
          finSum_comm _
    _   = finSum (fun a => finSum (fun c => finSum (fun b => finSum (fun u =>
            f a * g b * h c * (mult X a b u * mult X u c x))))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro c
          exact finSum_comm _
    _   = finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun u =>
            f a * g b * h c * (mult X a b u * mult X u c x))))) := by
          apply finSum_congr; intro a; exact finSum_comm _
    _   = finSum (fun a => finSum (fun b => finSum (fun c =>
            f a * g b * h c * finSum (fun u => mult X a b u * mult X u c x)))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          apply finSum_congr; intro c
          rw [finSum_mul_left]

private theorem conv_assoc_right_expand (X : Simp2) (f g h : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X f (conv X g h) x =
      finSum (fun a => finSum (fun b => finSum (fun c =>
        f a * g b * h c * finSum (fun v => mult X a v x * mult X b c v)))) := by
  rw [conv_expand X f (conv X g h) x]
  calc
    finSum (fun a => finSum (fun v => f a * conv X g h v * mult X a v x))
        = finSum (fun a => finSum (fun v =>
            finSum (fun b => finSum (fun c =>
              f a * g b * h c * (mult X a v x * mult X b c v))))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro v
          rw [conv_expand X g h v]
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro b
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro c
          rw [← Int.mul_assoc (f a) (g b * h c), ← Int.mul_assoc (f a) (g b),
              Int.mul_assoc (f a * g b * h c), Int.mul_comm (mult X b c v) (mult X a v x)]
    _   = finSum (fun a => finSum (fun b => finSum (fun v => finSum (fun c =>
            f a * g b * h c * (mult X a v x * mult X b c v))))) := by
          apply finSum_congr; intro a; exact finSum_comm _
    _   = finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun v =>
            f a * g b * h c * (mult X a v x * mult X b c v))))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          exact finSum_comm _
    _   = finSum (fun a => finSum (fun b => finSum (fun c =>
            f a * g b * h c * finSum (fun v => mult X a v x * mult X b c v)))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          apply finSum_congr; intro c
          rw [finSum_mul_left]

private theorem conv_assoc_iff_twoSegal (X : Simp2) :
    (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h)) ↔
    IsTwoSegalCount X := by
  constructor
  · intro hAssoc a b c x
    have heq := congrArg (fun fn => fn x) (hAssoc (delta a) (delta b) (delta c))
    have hL : conv X (conv X (delta a) (delta b)) (delta c) x =
        finSum (fun u => mult X a b u * mult X u c x) := by
      rw [conv_expand X (conv X (delta a) (delta b)) (delta c) x]
      apply finSum_congr; intro u
      rw [finSum_congr (fun d => by
        show conv X (delta a) (delta b) u * delta c d * mult X u d x =
          delta c d * (mult X a b u * mult X u d x)
        rw [Int.mul_assoc, Int.mul_comm (delta c d), ← Int.mul_assoc, Int.mul_comm _ (delta c d)]
        rfl)]
      exact finSum_delta_mul c (fun d => mult X a b u * mult X u d x)
    have hR : conv X (delta a) (conv X (delta b) (delta c)) x =
        finSum (fun v => mult X a v x * mult X b c v) := by
      rw [conv_expand X (delta a) (conv X (delta b) (delta c)) x]
      have hstep : finSum (fun d => finSum (fun v => delta a d * conv X (delta b) (delta c) v * mult X d v x)) =
          finSum (fun d => delta a d * finSum (fun v => mult X d v x * mult X b c v)) := by
        apply finSum_congr; intro d
        rw [← finSum_mul_left (delta a d)]
        apply finSum_congr; intro v
        show delta a d * conv X (delta b) (delta c) v * mult X d v x =
          delta a d * (mult X d v x * mult X b c v)
        rw [Int.mul_assoc, Int.mul_comm (conv X (delta b) (delta c) v)]; rfl
      exact hstep.trans (finSum_delta_mul a (fun d => finSum (fun v => mult X d v x * mult X b c v)))
    rw [← hL, ← hR]
    exact heq
  · intro h2S f g h
    funext x
    rw [conv_assoc_left_expand, conv_assoc_right_expand]
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    apply finSum_congr; intro c
    rw [h2S a b c x]

/-! ### Clause 3: Left-multiplication endomorphism representation -/

private theorem leftMul_hom_iff_assoc (X : Simp2) :
    (∀ f g : Fin X.n1 → Int, leftMul X (conv X f g) = fun h => leftMul X f (leftMul X g h)) ↔
    (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h)) := by
  constructor
  · intro hL f g h
    exact congrArg (fun F => F h) (hL f g)
  · intro hA f g
    funext h
    exact hA f g h

/-! ### Clause 4: Nerve of a finite monoid / 1-object groupoid -/

private theorem finFst_pairToFin {n : Nat} (a b : Fin n) : finFst (pairToFin a b) = a := by
  apply Fin.ext
  dsimp [finFst, pairToFin]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

private theorem finSnd_pairToFin {n : Nat} (a b : Fin n) : finSnd (pairToFin a b) = b := by
  apply Fin.ext
  dsimp [finSnd, pairToFin]
  rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem pairToFin_eta {n : Nat} (t : Fin (n * n)) :
    pairToFin (finFst t) (finSnd t) = t := by
  apply Fin.ext
  dsimp [pairToFin, finFst, finSnd]
  rw [Nat.mul_comm (t.val / n) n]
  exact Nat.div_add_mod t.val n

private theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → Int) :
    finSum f = finSum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  cases h
  rfl

private theorem finSum_add_split (p : Nat) : ∀ (k : Nat) (g : Fin (p + k) → Int),
    finSum g =
      finSum (fun t : Fin p => g ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩) +
      finSum (fun j : Fin k => g ⟨p + j.val, Nat.add_lt_add_left j.isLt _⟩)
  | 0, g => by
    dsimp [finSum]
    rw [Int.add_zero]
  | k + 1, g => by
    dsimp [finSum]
    rw [finSum_add_split p k (fun t => g t.castSucc), Int.add_assoc]; rfl

private theorem finSum_prod_aux : ∀ (m n : Nat) (f : Fin (m * n) → Int),
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n =>
      f ⟨i.val * n + j.val, by
        have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt (i.val * n)
        have h2 : i.val * n + n = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
        have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩))
  | 0, n, f => by
    rw [finSum_cast (Nat.zero_mul n)]
    rfl
  | m + 1, n, f => by
    rw [finSum_cast (Nat.succ_mul m n)]
    rw [finSum_add_split (m * n) n]
    dsimp [finSum]
    rw [finSum_prod_aux m n]

private theorem nerve_conv (M : FinMonoid) (f g : Fin M.n → Int) (x : Fin M.n) :
    conv (nerveSimp2 M) f g x =
      finSum (fun a : Fin M.n => finSum (fun b : Fin M.n => delta (M.mul a b) x * (f a * g b))) := by
  dsimp [conv, nerveSimp2]
  rw [finSum_prod_aux M.n M.n]
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  have hf : finFst (pairToFin a b) = a := finFst_pairToFin a b
  have hs : finSnd (pairToFin a b) = b := finSnd_pairToFin a b
  show delta (M.mul (finFst (pairToFin a b)) (finSnd (pairToFin a b))) x *
      (f (finFst (pairToFin a b)) * g (finSnd (pairToFin a b))) =
    delta (M.mul a b) x * (f a * g b)
  rw [hf, hs]

private theorem nerve_mult (M : FinMonoid) (a b x : Fin M.n) :
    mult (nerveSimp2 M) a b x = delta (M.mul a b) x := by
  have h0 : mult (nerveSimp2 M) a b x =
      finSum (fun i : Fin M.n => finSum (fun j : Fin M.n => delta (M.mul i j) x * (delta a i * delta b j))) :=
    nerve_conv M (delta a) (delta b) x
  have h1 : finSum (fun i : Fin M.n => finSum (fun j : Fin M.n => delta (M.mul i j) x * (delta a i * delta b j))) =
      finSum (fun i : Fin M.n => delta a i * delta (M.mul i b) x) := by
    apply finSum_congr; intro i
    rw [finSum_congr (fun j => by
      show delta (M.mul i j) x * (delta a i * delta b j) =
        delta a i * (delta b j * delta (M.mul i j) x)
      rw [Int.mul_comm (delta (M.mul i j) x), Int.mul_assoc])]
    rw [finSum_mul_left (delta a i) (fun j => delta b j * delta (M.mul i j) x)]
    rw [finSum_delta_mul b (fun j => delta (M.mul i j) x)]
  exact h0.trans (h1.trans (finSum_delta_mul a (fun i => delta (M.mul i b) x)))

private theorem nerve_algebra (M : FinMonoid) :
    (∀ f g h : Fin (nerveSimp2 M).n1 → Int,
      conv (nerveSimp2 M) (conv (nerveSimp2 M) f g) h =
      conv (nerveSimp2 M) f (conv (nerveSimp2 M) g h)) ∧
    (∀ f : Fin (nerveSimp2 M).n1 → Int,
      conv (nerveSimp2 M) (delta M.e) f = f ∧
      conv (nerveSimp2 M) f (delta M.e) = f) := by
  constructor
  · rw [conv_assoc_iff_twoSegal]
    intro a b c x
    dsimp [nerveSimp2] at a b c x
    have hL : finSum (fun u : Fin M.n => mult (nerveSimp2 M) a b u * mult (nerveSimp2 M) u c x) =
        delta (M.mul (M.mul a b) c) x := by
      rw [finSum_congr (fun u => by rw [nerve_mult M a b u, nerve_mult M u c x])]
      exact finSum_delta_mul (M.mul a b) (fun u => delta (M.mul u c) x)
    have hR : finSum (fun v : Fin M.n => mult (nerveSimp2 M) a v x * mult (nerveSimp2 M) b c v) =
        delta (M.mul a (M.mul b c)) x := by
      rw [finSum_congr (fun v => by rw [nerve_mult M a v x, nerve_mult M b c v, Int.mul_comm])]
      exact finSum_delta_mul (M.mul b c) (fun v => delta (M.mul a v) x)
    exact hL.trans ((congrArg (fun z => delta z x) (M.mul_assoc a b c)).trans hR.symm)
  · intro f
    dsimp [nerveSimp2] at f
    constructor
    · funext x
      dsimp [nerveSimp2] at x
      refine (nerve_conv M (delta M.e) f x).trans ?_
      have hstep : finSum (fun a : Fin M.n => finSum (fun b : Fin M.n => delta (M.mul a b) x * (delta M.e a * f b))) =
          finSum (fun a : Fin M.n => delta M.e a * finSum (fun b : Fin M.n => delta (M.mul a b) x * f b)) := by
        apply finSum_congr; intro a
        rw [← finSum_mul_left (delta M.e a)]
        apply finSum_congr; intro b
        rw [← Int.mul_assoc, Int.mul_comm (delta (M.mul a b) x) (delta M.e a), Int.mul_assoc]
      rw [hstep, finSum_delta_mul M.e (fun a => finSum (fun b => delta (M.mul a b) x * f b))]
      rw [finSum_congr (fun b => by rw [M.one_mul b])]
      exact finSum_delta_right_mul x f
    · funext x
      dsimp [nerveSimp2] at x
      refine (nerve_conv M f (delta M.e) x).trans ?_
      rw [finSum_comm]
      have hstep : finSum (fun b : Fin M.n => finSum (fun a : Fin M.n => delta (M.mul a b) x * (f a * delta M.e b))) =
          finSum (fun b : Fin M.n => delta M.e b * finSum (fun a : Fin M.n => delta (M.mul a b) x * f a)) := by
        apply finSum_congr; intro b
        rw [← finSum_mul_left (delta M.e b)]
        apply finSum_congr; intro a
        rw [Int.mul_comm (f a), ← Int.mul_assoc, Int.mul_comm (delta (M.mul a b) x), Int.mul_assoc]
      rw [hstep, finSum_delta_mul M.e (fun b => finSum (fun a => delta (M.mul a b) x * f a))]
      rw [finSum_congr (fun a => by rw [M.mul_one a])]
      exact finSum_delta_right_mul x f

/-! ### Clause 5: Concrete positive and negative witnesses -/

private theorem concrete_witnesses :
    (conv (nerveSimp2 z2Monoid) (delta ⟨1, by decide⟩) (delta ⟨1, by decide⟩) ⟨0, by decide⟩ = 1 ∧
     conv (nerveSimp2 z2Monoid) (delta ⟨1, by decide⟩) (delta ⟨1, by decide⟩) ⟨1, by decide⟩ = 0) ∧
    (¬ (∀ f g h : Fin nonAssocSimp2.n1 → Int,
         conv nonAssocSimp2 (conv nonAssocSimp2 f g) h =
         conv nonAssocSimp2 f (conv nonAssocSimp2 g h)) ∧
     ¬ (∀ f g : Fin nonAssocSimp2.n1 → Int,
         leftMul nonAssocSimp2 (conv nonAssocSimp2 f g) =
         fun h => leftMul nonAssocSimp2 f (leftMul nonAssocSimp2 g h))) := by
  have hNonAssoc : ¬ (∀ f g h : Fin nonAssocSimp2.n1 → Int,
      conv nonAssocSimp2 (conv nonAssocSimp2 f g) h =
      conv nonAssocSimp2 f (conv nonAssocSimp2 g h)) := by
    intro hA
    have heq := congrArg (fun fn => fn ⟨2, by decide⟩)
      (hA (delta ⟨0, by decide⟩) (delta ⟨0, by decide⟩) (delta ⟨0, by decide⟩))
    have h1 : conv nonAssocSimp2
        (conv nonAssocSimp2 (delta ⟨0, by decide⟩) (delta ⟨0, by decide⟩))
        (delta ⟨0, by decide⟩) ⟨2, by decide⟩ = 1 := by decide
    have h0 : conv nonAssocSimp2
        (delta ⟨0, by decide⟩)
        (conv nonAssocSimp2 (delta ⟨0, by decide⟩) (delta ⟨0, by decide⟩)) ⟨2, by decide⟩ = 0 := by decide
    rw [h1, h0] at heq
    exact absurd heq (by decide)
  refine ⟨⟨by decide, by decide⟩, hNonAssoc, ?_⟩
  intro hL
  exact hNonAssoc ((leftMul_hom_iff_assoc nonAssocSimp2).mp hL)

end OMA.P_mo_444108

theorem OMA.solution : type_of% @OMA.S_mo_444108.main :=
  ⟨OMA.P_mo_444108.conv_bilinear,
   OMA.P_mo_444108.conv_assoc_iff_twoSegal,
   OMA.P_mo_444108.leftMul_hom_iff_assoc,
   OMA.P_mo_444108.nerve_algebra,
   OMA.P_mo_444108.concrete_witnesses⟩
