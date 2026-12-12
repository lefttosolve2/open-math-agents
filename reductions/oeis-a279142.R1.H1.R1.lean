import OMAReductions.R_oeis_a279142_R1

-- Reduction oeis-a279142.R1.H1.R1 of step oeis-a279142.R1.H1
-- Credit: @ksepehr
-- Agent: codex
-- Model: gpt-6

/-!
# Rule 137, Pascal fronts and dyadic triangles

At even times the leading diagonal is a row of Pascal's triangle modulo two,
interleaved with zeros. The diagonals of length one less than a power of two
therefore start with alternating values. On the open diagonal the alternation
persists if the two endpoints next to the axes keep alternating. Each pair of
opposite values prevents the two adjacent odd sites from being born.

The diagonal at distance R-2 and the one at distance 2R-2 form matching sides
of two triangles related by translation in both time and space. One vertical
trace then suffices to transfer the entire triangle, with the previously
established axis serving as the bottom boundary. Recursively removing the
leading binary digit of a column leaves just a few sites near powers of two
to control. All three hypotheses concern sites strictly off the axis.
-/

namespace OMA.R_oeis_a279142_R1_H1_R1

open OMA.S_oeis_a279142

/-- One endpoint next to the axis at each dyadic scale. -/
def H1 : Prop := ∀ k d : ℕ, let R := 2^(k+3)
  cell 137 (R-2+d) ((R:ℤ)-3) 1 = decide (d%2=1)

/-- The vertical trace above the fourth column, excluding the diagonal and axis. -/
def H2 : Prop := ∀ k t y : ℕ, let R := 2^(k+3)
  1 ≤ y → y+7 ≤ R → y+4 ≤ t →
  cell 137 (R+t) ((R:ℤ)+4) y = cell 137 t 4 y

/-- The remaining tests in row one near a power of two. Only the phases in
which both neighbors along the axis are dark can matter for an odd site. -/
def H3 : Prop := ∀ x d : ℕ,
  (x=3 ∨ ∃ k : ℕ, x+1=2^(k+3) ∨ x=2^(k+3)+1 ∨ x=2^(k+3)+3) →
  ((x%8=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
   (x%8=7 ∧ 4≤d ∧ d%3=1) ∨ (x%8=1 ∧ 14≤d ∧ d%6=2)) →
  cell 137 (x+d) x 1 = decide (10≤d ∧ x%8≠7)

-- The following local facts are adapted to the identical A279142 rule.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a279141.R1.lean#L40-L45 (via LTS Wiki)
theorem mirrorY (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega,ih]
    ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a279141.R1.lean#L47-L53 (via LTS Wiki)
theorem swap (t : ℕ) (x y : ℤ) : cell 137 t x y = cell 137 t y x := by
  induction t generalizing x y with
  | zero => simp only [cell,and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y,ih (x+1) y,ih (x-1) y,ih x (y+1),ih x (y-1)]
    ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a279141.R1.lean#L55-L57 (via LTS Wiki)
private theorem adjacent_abs (u v : ℤ) (hl : u-1≤v) (hr : v≤u+1) : |u| ≤ |v|+1 := by
  have hv := abs_le.mp (le_refl |v|)
  exact abs_le.mpr (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a279141.R1.lean#L59-L76 (via LTS Wiki)
theorem outside (t : ℕ) (x y : ℤ) (h : (t:ℤ) < |x| + |y|) :
    cell 137 t x y = decide (t%2=1) := by
  induction t generalizing x y with
  | zero =>
    change decide (x=0 ∧ y=0) = false
    apply decide_eq_false
    rintro ⟨rfl,rfl⟩
    simp at h
  | succ t ih =>
    have xp := adjacent_abs x (x+1) (by omega) (by omega)
    have xm := adjacent_abs x (x-1) (by omega) (by omega)
    have yp := adjacent_abs y (y+1) (by omega) (by omega)
    have ym := adjacent_abs y (y-1) (by omega) (by omega)
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rcases show t%2=0 ∨ t%2=1 by omega with h | h
    · simp [h,show (t+1)%2=1 by omega]
    · simp [h,show (t+1)%2=0 by omega]; decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a279141.R1.lean#L78-L196 (via LTS Wiki)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem local_rules :
    (∀ (t : ℕ) (x y : ℤ), (x+y)%2=1 → cell 137 t x y=true →
      cell 137 t (x+1) y=true ∧ cell 137 t (x-1) y=true ∧
      cell 137 t x (y+1)=true ∧ cell 137 t x (y-1)=true) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 t x x =
      if x=0 then decide (t%2=0) else decide (t%2=1)) ∧
    (∀ t : ℕ, cell 137 t 1 0 = false) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 (t+1) x 0 =
      if x%2=0 then !cell 137 t x 0 || (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)
      else !(cell 137 t (x-1) 0 || cell 137 t (x+1) 0 || cell 137 t x 1)) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  /- On a diagonal the four neighbors occur in equal pairs, so no live cell survives. -/
  have diagonal_flip (t : ℕ) (x : ℤ) : cell 137 (t+1) x x = !cell 137 t x x := by
    rw [cell_step]
    cases h : cell 137 t x x with
    | false => exact dark_even_birth (cell_dominated t) x x (by omega) h
    | true =>
      unfold step
      rw [h,swap t (x+1) x,swap t (x-1) x]
      cases cell 137 t x (x+1) <;> cases cell 137 t x (x-1) <;> decide

  have diagonal_phase (t : ℕ) (x : ℤ) :
      cell 137 t x x = if x=0 then decide (t%2=0) else decide (t%2=1) := by
    induction t with
    | zero => by_cases h : x=0 <;> simp [cell,h]
    | succ t ih =>
      rw [diagonal_flip,ih]
      by_cases hx : x=0 <;> rcases show t%2=0 ∨ t%2=1 by omega with hp|hp <;>
        simp [hx,hp,show (t+1)%2=1-t%2 by omega]

  have first_axis_off (t : ℕ) : cell 137 t 1 0 = false := by
    cases h : cell 137 t 1 0 with
    | false => rfl
    | true =>
      obtain ⟨_,w,n,_⟩ := cell_dominated t 1 0 (by decide) h
      change cell 137 t 0 0 = true at w
      change cell 137 t 1 1 = true at n
      rw [diagonal_phase] at w n
      simp at w n
      omega

  let axisNext (x : ℤ) (c l r u : Bool) : Bool :=
    if x%2=0 then !c || (l ^^ r) else !(l || r || u)

  /- Reflection cancels the two transverse contributions in the parity test for survival. -/
  have native_axis_update (t : ℕ) (x : ℤ) :
      cell 137 (t+1) x 0 = axisNext x (cell 137 t x 0) (cell 137 t (x-1) 0)
        (cell 137 t (x+1) 0) (cell 137 t x 1) := by
    rw [cell_step]
    unfold axisNext
    by_cases hp : x%2=0
    · rw [if_pos hp]
      cases hc : cell 137 t x 0 with
      | false => simpa using dark_even_birth (cell_dominated t) x 0 (by simpa using hp) hc
      | true =>
        unfold step
        simp only [hc,zero_add,zero_sub,mirrorY t x 1]
        cases cell 137 t (x-1) 0 <;> cases cell 137 t (x+1) 0 <;> cases cell 137 t x 1 <;> decide
    · rw [if_neg hp]
      apply Bool.eq_iff_iff.mpr
      rw [odd_birth_neighbors (cell_dominated t) x 0 (by omega)]
      simp [mirrorY t x 1,and_comm,and_left_comm]
  exact ⟨cell_dominated, diagonal_phase, first_axis_off, native_axis_update⟩

theorem beyond (t : ℕ) (x y : ℤ) (h : (t:ℤ) < x + y) :
    cell 137 t x y = decide (t%2=1) := by
  apply outside
  have := le_abs_self x
  have := le_abs_self y
  omega

theorem front_step (t : ℕ) (x y : ℤ) (h : (t:ℤ)+1=x+y) :
    cell 137 (t+1) x y =
      if t%2=0 then !(cell 137 t (x-1) y || cell 137 t x (y-1))
      else cell 137 t (x-1) y ^^ cell 137 t x (y-1) := by
  simp only [cell]
  rw [beyond t x y (by omega), beyond t (x+1) y (by omega),
    beyond t x (y+1) (by omega)]
  rcases show t%2=0 ∨ t%2=1 by omega with p|p <;> rw [p] <;>
    cases cell 137 t (x-1) y <;> cases cell 137 t x (y-1) <;> decide

theorem front_pair (n : ℕ) (x y : ℤ) (h : 2*((n:ℤ)+1)=x+y) :
    cell 137 (2*(n+1)) x y =
      ((!(cell 137 (2*n) (x-2) y || cell 137 (2*n) (x-1) (y-1))) ^^
      (!(cell 137 (2*n) (x-1) (y-1) || cell 137 (2*n) x (y-2)))) := by
  rw [show 2*(n+1)=2*n+1+1 by omega, front_step (2*n+1) x y (by omega),
    if_neg (by omega), front_step (2*n) (x-1) y (by omega), if_pos (by omega),
    front_step (2*n) x (y-1) (by omega), if_pos (by omega),
    show x-1-1=x-2 by omega, show y-1-1=y-2 by omega]

theorem xor_parity (a b : ℕ) :
    (decide (a%2=1) ^^ decide (b%2=1)) = decide ((a+b)%2=1) := by
  rcases show a%2=0 ∨ a%2=1 by omega with ha|ha <;>
    rcases show b%2=0 ∨ b%2=1 by omega with hb|hb <;>
    rw [Nat.add_mod,ha,hb] <;> decide

/-- The even-time wavefront consists of a Pascal row and interleaved zeros. -/
theorem front (n : ℕ) :
    (∀ (j : ℕ) (y : ℤ), 2*(n:ℤ)=2*j+y →
      cell 137 (2*n) (2*j) y = decide (n.choose j%2=1)) ∧
    (∀ (x y : ℤ), 2*(n:ℤ)=x+y → x%2=1 → cell 137 (2*n) x y=false) := by
  induction n with
  | zero =>
    constructor
    · rintro (_|j) y h
      · have : y=0 := by omega
        subst y
        decide
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp [cell]
        omega
    · intro x y h hx
      simp [cell,show x≠0 by omega]
  | succ n ih =>
    constructor
    · rintro (_|j) y h
      · rw [front_pair n _ _ (by omega),
          outside (2*n) (2*(↑(0:ℕ):ℤ)-2) y (by have := le_abs_self y; have := abs_nonneg (2*(↑(0:ℕ):ℤ)-2); omega),
          ih.2 _ _ (by omega) (by omega), ih.1 0 _ (by omega),
          Nat.choose_zero_right, Nat.choose_zero_right, show 2*n%2=0 by omega]
        decide
      · rw [front_pair n _ _ (by omega),
          show 2*((↑(j+1 : ℕ)):ℤ)-2=2*j by omega,
          ih.1 j _ (by omega), ih.2 _ _ (by omega) (by omega),
          ih.1 (j+1) _ (by omega), Nat.choose_succ_succ, ← xor_parity]
        cases decide (n.choose j%2=1) <;> cases decide (n.choose (j+1)%2=1) <;> decide
    · intro x y h hx
      rw [front_pair n _ _ (by omega), ih.2 _ _ (by omega) (by omega),
        ih.2 x _ (by omega) hx]
      cases cell 137 (2*n) (x-1) (y-1) <;> decide

theorem pascal_full (k j : ℕ) (hj : j < 2^k) :
    (2^k-1).choose j % 2 = 1 := by
  induction k generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    subst j
    decide
  | succ k ih =>
    have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2^(k+1)-1) (k:=j)
    have hk : 0 < 2^k := by positivity
    rw [pow_succ] at hm hj ⊢
    change _ % 2 = _ % 2 at hm
    have hd : (2^k*2-1)/2=2^k-1 := by omega
    have he : (2^k*2-1)%2=1 := by omega
    have ho : Nat.choose 1 (j%2)=1 := by
      rcases show j%2=0 ∨ j%2=1 by omega with e|e <;> rw [e] <;> decide
    rw [hm,hd,he,ho,one_mul]
    exact ih _ (by omega)

theorem dyadic (k : ℕ) : 8 ≤ 2^(k+3) ∧ 2^(k+3)%8=0 := by
  have hp : 0 < 2^k := by positivity
  rw [pow_add]
  norm_num
  omega

/-- A lit site of even parity prevents births at the four adjacent odd sites. -/
theorem block_odd (t : ℕ) (x y : ℤ) (hp : (x+y)%2=1)
    (h : cell 137 t (x+1) y=true ∨ cell 137 t (x-1) y=true ∨
         cell 137 t x (y+1)=true ∨ cell 137 t x (y-1)=true) :
    cell 137 (t+1) x y=false := by
  cases hc : cell 137 t x y with
  | true =>
    obtain ⟨a,b,c,d⟩ := local_rules.1 t x y hp hc
    simp only [cell,hc,a,b,c,d]
    decide
  | false =>
    simp only [cell,hc]
    cases he : cell 137 t (x+1) y <;> cases hw : cell 137 t (x-1) y <;>
      cases hn : cell 137 t x (y+1) <;> cases hs : cell 137 t x (y-1) <;>
      first | decide | simp [he,hw,hn,hs] at h

theorem initial_diagonal (k : ℕ) (x y : ℤ)
    (hs : x+y=(2^(k+3):ℕ)- (2:ℤ)) (hx : 1≤x) (hy : 1≤y) :
    cell 137 (2^(k+3)-2) x y = decide (x%2=0) := by
  let n := 2^(k+2)-1
  have hp : 0 < 2^(k+2) := by positivity
  have he : 2^(k+3)=2^(k+2)*2 := pow_succ 2 (k+2)
  have hn : 2*n=2^(k+3)-2 := by unfold n; omega
  rw [← hn]
  rcases show x%2=0 ∨ x%2=1 by omega with h|h
  · let j := x.toNat/2
    have hj : j < 2^(k+2) := by unfold j; omega
    have hxj : x = 2*j := by unfold j; omega
    rw [h,hxj,(front n).1 j y (by omega),pascal_full _ _ hj]
    decide
  · rw [(front n).2 x y (by omega) h,h]
    decide

/-- Two consecutive points on this diagonal have opposite states. They
jointly block the two odd neighbors they have in common. -/
theorem diagonal (ha : H1) (k d : ℕ) :
    let R := 2^(k+3)
    let t := R-2+d
    (∀ x y : ℤ, 1≤x → 1≤y → x+y=(R:ℤ)-2 →
      cell 137 t x y = decide (x%2=(d:ℤ)%2)) ∧
    (∀ x y : ℤ, 2≤x → 2≤y → x+y=(R:ℤ)-2 →
      cell 137 t (x+1) y=false ∧ cell 137 t (x-1) y=false ∧
      cell 137 t x (y+1)=false ∧ cell 137 t x (y-1)=false) := by
  let R := 2^(k+3)
  have hr : 8 ≤ R ∧ R%8=0 := dyadic k
  induction d with
  | zero =>
    constructor
    · intro x y hx hy hs
      simpa using initial_diagonal k x y hs hx hy
    · intro x y hx hy hs
      change x+y=(R:ℤ)-2 at hs
      have hc : cell 137 (R-3) x y=true := by
        rw [beyond _ _ _ (by omega), decide_eq_true (by omega)]
      change cell 137 (R-2) (x+1) y=false ∧ cell 137 (R-2) (x-1) y=false ∧
        cell 137 (R-2) x (y+1)=false ∧ cell 137 (R-2) x (y-1)=false
      rw [show R-2=R-3+1 by omega]
      refine ⟨block_odd _ _ _ (by omega) (Or.inr (Or.inl ?_)),
        block_odd _ _ _ (by omega) (Or.inl ?_),
        block_odd _ _ _ (by omega) (Or.inr (Or.inr (Or.inr ?_))),
        block_odd _ _ _ (by omega) (Or.inr (Or.inr (Or.inl ?_)))⟩ <;> simpa using hc
  | succ d ih =>
    let t := R-2+d
    constructor
    · intro x y hx hy hs
      change x+y=(R:ℤ)-2 at hs
      have hend := ha k (d+1)
      by_cases h : y=1
      · subst y
        rw [show x=(R:ℤ)-3 by omega,hend]
        congr 1
        apply propext
        omega
      by_cases h' : x=1
      · subst x
        rw [swap,show y=(R:ℤ)-3 by omega,hend]
        congr 1
        apply propext
        omega
      obtain ⟨a,b,c,f⟩ := ih.2 x y (by omega) (by omega) hs
      change cell 137 (2^(k+3)-2+d+1) x y = _
      rw [cell]
      dsimp only
      rw [a,b,c,f,ih.1 x y hx hy hs]
      by_cases hv : x%2=(d:ℤ)%2
      · rw [decide_eq_true hv, decide_eq_false (by omega)]
        decide
      · rw [decide_eq_false hv, decide_eq_true (by omega)]
        decide
    · intro x y hx hy hs
      change x+y=(R:ℤ)-2 at hs
      have p := ih.1 x y (by omega) (by omega) hs
      have q := ih.1 (x+1) (y-1) (by omega) (by omega) (by omega)
      have u := ih.1 (x-1) (y+1) (by omega) (by omega) (by omega)
      change cell 137 (t+1) (x+1) y=false ∧ cell 137 (t+1) (x-1) y=false ∧
        cell 137 (t+1) x (y+1)=false ∧ cell 137 (t+1) x (y-1)=false
      refine ⟨block_odd _ _ _ (by omega) ?_,block_odd _ _ _ (by omega) ?_,
        block_odd _ _ _ (by omega) ?_,block_odd _ _ _ (by omega) ?_⟩ <;>
        simp only [t,R,add_sub_cancel_right,sub_add_cancel,p,q,u,decide_eq_true_eq] <;> omega

theorem diagonal_match (ha : H1) (k s : ℕ) (x y : ℤ)
    (hx : 1≤x) (hy : 1≤y) (hs : x+y=(2^(k+3):ℕ)-(2:ℤ))
    (ht : 2^(k+3)-2 ≤ s) :
    cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) y = cell 137 s x y := by
  obtain ⟨hr,hm⟩ := dyadic k
  have he : 2^(k+1+3) = 2^(k+3)*2 := pow_succ 2 (k+3)
  let d := s-(2^(k+3)-2)
  have p := (diagonal ha k d).1 x y hx hy hs
  have q := (diagonal ha (k+1) d).1 ((2^(k+3):ℕ)+x) y (by omega) hy (by omega)
  rw [show 2^(k+3)-2+d=s by unfold d; omega] at p
  rw [show 2^(k+1+3)-2+d=2^(k+3)+s by unfold d; omega] at q
  rw [p,q,show ((2^(k+3):ℕ)+x)%2=x%2 by omega]

theorem match_exterior (k s : ℕ) (x y : ℤ) (h : (s:ℤ)<x+y) :
    cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) y = cell 137 s x y := by
  obtain ⟨hr,hm⟩ := dyadic k
  rw [beyond _ _ _ (by omega), beyond s x y h,show (2^(k+3)+s)%2=s%2 by omega]

/-- Three matching sides carry the translated equality to the whole
triangle. The bottom side is needed only through the time in question. -/
theorem triangle (ha : H1) (hb : H2) (k s : ℕ)
    (bottom : ∀ u : ℕ, u ≤ s → ∀ x : ℤ, 4≤x →
      cell 137 (2^(k+3)+u) ((2^(k+3):ℕ)+x) 0 = cell 137 u x 0)
    (x y : ℤ) (hx : 4≤x) (hy : 0≤y) (hs : x+y≤(2^(k+3):ℕ)-(2:ℤ)) :
    cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) y = cell 137 s x y := by
  induction s generalizing x y with
  | zero => exact match_exterior k 0 x y (by omega)
  | succ s ih =>
    by_cases hout : (↑(s+1:ℕ):ℤ)<x+y
    · exact match_exterior k _ _ _ hout
    by_cases h : y=0
    · subst y
      exact bottom _ le_rfl x hx
    by_cases hd : x+y=(2^(k+3):ℕ)-(2:ℤ)
    · exact diagonal_match ha k (s+1) x y (by omega) (by omega) hd (by omega)
    by_cases hc : x=4
    · subst x
      simpa only [Int.toNat_of_nonneg hy] using hb k (s+1) y.toNat
        (by omega) (by omega) (by omega)
    have prev := ih (fun u hu => bottom u (by omega))
    rw [show 2^(k+3)+(s+1)=2^(k+3)+s+1 by omega]
    conv_lhs => rw [cell]
    conv_rhs => rw [cell]
    dsimp only
    rw [show (↑(2^(k+3):ℕ):ℤ)+x+1=↑(2^(k+3):ℕ)+(x+1) by omega,
      show (↑(2^(k+3):ℕ):ℤ)+x-1=↑(2^(k+3):ℕ)+(x-1) by omega,
      prev x y hx hy hs, prev (x+1) y (by omega) hy (by omega),
      prev (x-1) y (by omega) hy (by omega),
      prev x (y+1) hx (by omega) (by omega), prev x (y-1) hx (by omega) (by omega)]

/-- At depth two the entire odd part of the first row is lit. -/
theorem depth_two (x : ℕ) (hx : x%2=1) : cell 137 (x+2) x 1=true := by
  let n := (x+1)/2
  have hf := (front n).2 x 1 (by unfold n; omega) (by omega)
  rw [show 2*n=x+1 by unfold n; omega] at hf
  have a := local_rules.1 (x+1) (x+1) 1 (by omega)
  have b := local_rules.1 (x+1) (x-1) 1 (by omega)
  have c := local_rules.1 (x+1) x (1+1) (by omega)
  have d := local_rules.1 (x+1) x (1-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,hf] at a b c d
  have he : cell 137 (x+1) (x+1) 1 = false := by grind
  have hw : cell 137 (x+1) (x-1) 1 = false := by grind
  have hn : cell 137 (x+1) x (1+1) = false := by grind
  have hs : cell 137 (x+1) x (1-1) = false := by grind
  rw [cell]
  dsimp only
  rw [hf,he,hw,hn,hs]
  decide

theorem leading_power (n : ℕ) (h : 8≤n) :
    ∃ k : ℕ, 2^(k+3) ≤ n ∧ n < 2^(k+3)*2 := by
  have hl : 3 ≤ Nat.log 2 n :=
    Nat.log_mono_right (b:=2) h
  refine ⟨Nat.log 2 n - 3,?_⟩
  rw [Nat.sub_add_cancel hl, ← pow_succ]
  exact ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) n⟩

/-- At a fixed depth the same test, depending only on the column modulo
eight, descends to the columns nearest the powers of two. -/
theorem transfer (ha : H1) (hb : H2) (d T : ℕ)
    (bottom : ∀ k s : ℕ, 2^(k+3)+s ≤ T → ∀ x : ℤ, 4≤x →
      cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) 0 = cell 137 s x 0)
    (test : ℕ → Bool → Prop)
    (nearby : ∀ x : ℕ,
      (x=3 ∨ ∃ k : ℕ, x+3=2^(k+3) ∨ x+1=2^(k+3) ∨ x=2^(k+3)+1 ∨ x=2^(k+3)+3) →
      test (x%8) (cell 137 (x+d) x 1))
    (x : ℕ) (hx : 3≤x) (hp : x%2=1) (ht : x+d ≤ T) :
    test (x%8) (cell 137 (x+d) x 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x=3
    · exact nearby x (.inl h)
    obtain ⟨k,hk,hh⟩ := leading_power (x+3) (by omega)
    obtain ⟨hr,hm⟩ := dyadic k
    by_cases he : x≤2^(k+3)+3
    · apply nearby
      exact .inr ⟨k,by omega⟩
    let z := x-2^(k+3)
    have hz : z+2^(k+3)=x := by unfold z; omega
    have heq := triangle ha hb k (z+d) (fun u hu => bottom k u (by omega))
      z 1 (by omega) (by omega) (by omega)
    rw [show 2^(k+3)+(z+d)=x+d by omega,
        show (↑(2^(k+3):ℕ):ℤ)+z=x by omega] at heq
    rw [heq,show x%8=z%8 by omega]
    exact ih z (by omega) (by omega) (by omega) (by omega)

theorem row_one (ha : H1) (hb : H2) (hc : H3) (d T : ℕ)
    (bottom : ∀ k s : ℕ, 2^(k+3)+s ≤ T → ∀ x : ℤ, 4≤x →
      cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) 0 = cell 137 s x 0)
    (x : ℕ) (hx : 3≤x) (hp : x%2=1) (ht : x+d ≤ T) :
    (x%8=5 → 2≤d → cell 137 (x+d) x 1=decide (d%2=0)) ∧
    (((x%8=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
      (x%8=7 ∧ 4≤d ∧ d%3=1) ∨ (x%8=1 ∧ 14≤d ∧ d%6=2)) →
      cell 137 (x+d) x 1=decide (10≤d ∧ x%8≠7)) := by
  let test := fun (r : ℕ) (b : Bool) =>
    (r=5 → 2≤d → b=decide (d%2=0)) ∧
    (((r=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
      (r=7 ∧ 4≤d ∧ d%3=1) ∨ (r=1 ∧ 14≤d ∧ d%6=2)) →
      b=decide (10≤d ∧ r≠7))
  refine transfer ha hb d T bottom test ?_ x hx hp ht
  intro z hz
  unfold test
  constructor
  · intro hr hd
    rcases hz with h|⟨k,h⟩
    · omega
    obtain ⟨hr',hm⟩ := dyadic k
    have he : z+3=2^(k+3) := by omega
    have hf := ha k (d-1)
    dsimp only at hf
    rw [show 2^(k+3)-2+(d-1)=z+d by omega,
        show (↑(2^(k+3):ℕ):ℤ)-3=z by omega] at hf
    rw [hf]
    congr 1
    apply propext
    omega
  · intro hq
    apply hc z d _ hq
    rcases hz with h|⟨k,h⟩
    · exact .inl h
    obtain ⟨hr,hm⟩ := dyadic k
    exact .inr ⟨k,by omega⟩

/-- A word in the column residue and the distance behind the front.
The four even residues alternate or enter a three-cycle. -/
theorem axis_word :
    ∃ w : ℕ → ℕ → Bool,
      (∀ r : ℕ, r<8 → w r 0=decide (r%2=0)) ∧
      (∀ d : ℕ, w 1 d=false) ∧
      (∀ (r d : ℕ) (u : Bool), r<8 →
        (r%2=1 → d=2 → u=true) →
        (r=5 → 2≤d → u=decide (d%2=0)) →
        (((r=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
          (r=7 ∧ 4≤d ∧ d%3=1) ∨ (r=1 ∧ 14≤d ∧ d%6=2)) →
          u=decide (10≤d ∧ r≠7)) →
        let l := w ((r+7)%8) (d+1)
        let b := if d=0 then decide (r%2=1) else w ((r+1)%8) (d-1)
        w r (d+1) = if r%2=0 then !w r d || (l ^^ b) else !(l || b || u)) := by
  let w := fun (r d : ℕ) => decide (
    ((r=0 ∨ r=4) ∧
      (((d<3 ∨ (r=4 ∧ 10≤d)) ∧ d%2=0) ∨ (3≤d ∧ (r=0 ∨ d<10) ∧ d%3≠0))) ∨
    ((r=2 ∨ r=6) ∧
      (((d<5 ∨ (r=2 ∧ 10≤d)) ∧ d%2=0) ∨ (5≤d ∧ (r=6 ∨ d<10) ∧ d%3≠2))) ∨
    (r=3 ∧ (d=5 ∨ d=8)) ∨ (r=7 ∧ 5≤d ∧ d%3=2))
  refine ⟨w,?_,?_,?_⟩
  · intro r hr
    interval_cases r <;> decide
  · intro d
    simp [w]
  · have tail (r d : ℕ) (h : 10≤d) : w r (d+6)=w r d := by
      unfold w
      congr 1
      apply propext
      omega
    let good := fun (r d : ℕ) (u : Bool) =>
      (r%2=1 → d=2 → u=true) →
      (r=5 → 2≤d → u=decide (d%2=0)) →
      (((r=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
        (r=7 ∧ 4≤d ∧ d%3=1) ∨ (r=1 ∧ 14≤d ∧ d%6=2)) →
        u=decide (10≤d ∧ r≠7)) →
      let l := w ((r+7)%8) (d+1)
      let b := if d=0 then decide (r%2=1) else w ((r+1)%8) (d-1)
      w r (d+1) = if r%2=0 then !w r d || (l ^^ b) else !(l || b || u)
    have finite : ∀ (r : Fin 8) (d : Fin 20) (u : Bool), good r d u := by
      unfold good w
      decide +kernel
    intro r d u hr
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases h : d<20
      · exact finite ⟨r,hr⟩ ⟨d,h⟩ u
      obtain ⟨e,rfl⟩ : ∃ e : ℕ, d=e+6 := ⟨d-6,by omega⟩
      have hi := ih e (by omega)
      dsimp only at hi ⊢
      rw [if_neg (by omega : e ≠ 0)] at hi
      rw [if_neg (by omega : e+6 ≠ 0),show e+6+1=e+1+6 by omega,
        show e+6-1=e-1+6 by omega,tail r (e+1) (by omega),tail _ (e+1) (by omega),
        tail r e (by omega),tail _ (e-1) (by omega)]
      intro h2 h5 h3
      apply hi (by omega)
      · intro he hl
        rw [h5 he (by omega)]
        congr 1
        apply propext
        omega
      · intro he
        rw [h3 (by omega)]
        congr 1
        apply propext
        omega

theorem axis_tip (x : ℕ) : cell 137 x x 0 = decide (x%2=0) := by
  have he (n : ℕ) : cell 137 (2*n) (2*(n:ℤ)) 0 = true := by
    rw [(front n).1 n 0 (by omega),Nat.choose_self]
    decide
  let n := x/2
  by_cases h : x%2=0
  · rw [decide_eq_true h,show (x:ℤ)=2*(n:ℤ) by unfold n; omega,
      show x=2*n by unfold n; omega]
    exact he n
  · rw [decide_eq_false h,show x=2*n+1 by unfold n; omega,
      front_step (2*n) _ _ (by omega), if_pos (by omega),
      show (↑(2*n+1:ℕ):ℤ)-1=2*(n:ℤ) by omega,he n]
    rfl

/-- A word valid on the axis up to time T supplies the bottom sides of
every translated triangle contained in that time interval. -/
theorem bottom_sides (w : ℕ → ℕ → Bool) (T : ℕ)
    (hw : ∀ t : ℕ, t<T+1 → ∀ x : ℕ, 1≤x → x≤t →
      cell 137 t x 0=w (x%8) (t-x)) (k s : ℕ) (ht : 2^(k+3)+s ≤ T)
    (x : ℤ) (hx : 4≤x) :
    cell 137 (2^(k+3)+s) ((2^(k+3):ℕ)+x) 0 = cell 137 s x 0 := by
  obtain ⟨hr,hm⟩ := dyadic k
  by_cases h : (s:ℤ) < x
  · exact match_exterior k s x 0 (by omega)
  let z := x.toNat
  have hz : x=z := by unfold z; omega
  rw [hz, ← Int.natCast_add,
    hw _ (by omega) _ (by omega) (by omega), hw _ (by omega) _ (by omega) (by omega),
    show (2^(k+3)+z)%8=z%8 by omega, Nat.add_sub_add_left]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a279142_R1.H1 := by
  intro ha hb hc
  obtain ⟨w,init,first,step⟩ := axis_word
  have axis (T : ℕ) : ∀ x : ℕ, 1≤x → x≤T → cell 137 T x 0=w (x%8) (T-x) := by
    induction T using Nat.strong_induction_on with
    | h T ih =>
      intro x hx hxt
      by_cases h : T=x
      · subst T
        rw [axis_tip,Nat.sub_self,init _ (by omega),show x%8%2=x%2 by omega]
      by_cases h1 : x=1
      · subst x
        rw [Int.natCast_one,local_rules.2.2.1,show 1%8=1 by decide,first]
      obtain ⟨d,rfl⟩ : ∃ d, T=x+d+1 := ⟨T-x-1,by omega⟩
      have bottom := bottom_sides w (x+d) ih
      have prev := ih (x+d) (by omega)
      have hleft : cell 137 (x+d) ((x:ℤ)-1) 0=w ((x%8+7)%8) (d+1) := by
        rw [show (x:ℤ)-1=↑(x-1:ℕ) by omega,prev _ (by omega) (by omega),
          show (x-1)%8=(x%8+7)%8 by omega,show x+d-(x-1)=d+1 by omega]
      have hright : cell 137 (x+d) ((x:ℤ)+1) 0 =
          if d=0 then decide (x%8%2=1) else w ((x%8+1)%8) (d-1) := by
        by_cases hd : d=0
        · rw [if_pos hd,beyond _ _ _ (by omega),show (x+d)%2=x%8%2 by omega]
        · rw [if_neg hd,show (x:ℤ)+1=↑(x+1:ℕ) by omega,prev _ (by omega) (by omega),
            show (x+1)%8=(x%8+1)%8 by omega,show x+d-(x+1)=d-1 by omega]
      have hs := step (x%8) d (cell 137 (x+d) x 1) (by omega)
      have h2 : x%8%2=1 → d=2 → cell 137 (x+d) x 1=true := by
        rintro hp rfl
        exact depth_two x (by omega)
      have hu : x%2=1 →
          (x%8=5 → 2≤d → cell 137 (x+d) x 1=decide (d%2=0)) ∧
          (((x%8=3 ∧ (d=4 ∨ d=7 ∨ (10≤d ∧ d%2=0))) ∨
            (x%8=7 ∧ 4≤d ∧ d%3=1) ∨ (x%8=1 ∧ 14≤d ∧ d%6=2)) →
            cell 137 (x+d) x 1=decide (10≤d ∧ x%8≠7)) :=
        fun hp => row_one ha hb hc d (x+d) bottom x (by omega) hp le_rfl
      specialize hs h2 (fun h5 => (hu (by omega)).1 h5)
        (fun h3 => (hu (by omega)).2 h3)
      rw [local_rules.2.2.2,prev x hx (by omega),hleft,hright,
        show x+d-x=d by omega,show x+d+1-x=d+1 by omega]
      simp only [show (x:ℤ)%2=0 ↔ x%8%2=0 by omega]
      exact hs.symm
  intro t x ht hx hxt
  rw [axis _ _ (by omega) (by omega),axis t x hx hxt,
    show (x+8)%8=x%8 by omega,Nat.add_sub_add_right]

end OMA.R_oeis_a279142_R1_H1_R1
