import OMAStatements.S_oeis_a279142

/-! The arithmetic implication follows the public reduction proposed in PR #144595. We restrict both hypotheses to even sites using parity dominance and reconstruction of odd axis cells. -/

open OMA.S_oeis_a279142

set_option maxHeartbeats 3000000 in
/-- The even positions of both axial hypotheses suffice for the full two axial hypotheses.
The exterior induction is adapted from the public reduction in lefttosolve2/open-math-agents PR 144595. -/
private theorem axis137_even_suffices
    (evenShift : ∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t → x % 2 = 0 →
      cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0)
    (evenCenter : ∀ t x : ℕ, 12 ≤ t → 1 ≤ x → x ≤ 8 → x % 2 = 0 →
      cell 137 (t+6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0) :
    (∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t →
      cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0) ∧
    (∀ t x : ℕ, 12 ≤ t → x ≤ 8 →
      cell 137 (t+6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0) := by
  let value := cell 137

  let adj (x y u v : ℤ) : Prop :=
    (u=x+1 ∧ v=y) ∨ (u=x-1 ∧ v=y) ∨ (u=x ∧ v=y+1) ∨ (u=x ∧ v=y-1)

  let around (t : ℕ) (x y : ℤ) (b : Bool) : Prop :=
    value t (x+1) y = b ∧ value t (x-1) y = b ∧
    value t x (y+1) = b ∧ value t x (y-1) = b

  have all_adj (t : ℕ) (x y : ℤ) (b : Bool) : around t x y b ↔
      ∀ u v, adj x y u v → value t u v = b := by
    constructor
    · rintro ⟨he,hw,hn,hs⟩ u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> assumption
    · intro h
      exact ⟨h _ _ (by unfold adj; omega), h _ _ (by unfold adj; omega),
        h _ _ (by unfold adj; omega), h _ _ (by unfold adj; omega)⟩

  let dominates (t : ℕ) := ∀ x y u v, (x+y)%2=1 → adj x y u v →
      value t x y = true → value t u v = true

  have even_off {t : ℕ} {x y : ℤ} (h : dominates t) (he : (x+y)%2=0)
      (hc : value t x y = false) : around t x y false := by
    apply (all_adj ..).2
    intro u v ha
    cases hb : value t u v with
    | false => rfl
    | true =>
      have ho : (u+v)%2=1 := by unfold adj at ha; omega
      have hr : adj u v x y := by unfold adj at ha ⊢; omega
      have := h u v x y ho hr hb
      simp_all

  have odd_form {t : ℕ} {x y : ℤ} (h : dominates t) (ho : (x+y)%2=1) :
      value (t+1) x y = !(value t (x+1) y || value t (x-1) y ||
        value t x (y+1) || value t x (y-1)) := by
    have hc : value t x y = true → around t x y true := fun hc =>
      (all_adj ..).2 (fun u v ha => h x y u v ho ha hc)
    have localRule (c e w n s : Bool) (H : c=true → e=true ∧ w=true ∧ n=true ∧ s=true) :
        (137:ℕ).testBit (c.toNat+2*(e.toNat+w.toNat+n.toNat+s.toNat)) = !(e||w||n||s) := by
      cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> first | rfl | simp_all
    exact localRule _ _ _ _ _ hc

  have dominance (t : ℕ) : dominates t := by
    induction t with
    | zero =>
      intro x y u v ho _ hc
      simp only [value, cell, decide_eq_true_eq] at hc
      omega
    | succ t ih =>
      intro x y u v ho ha hc
      rw [odd_form ih ho] at hc
      have zeroes : around t x y false := by simpa [around, and_assoc] using hc
      have hu := (all_adj ..).1 zeroes u v ha
      have he : (u+v)%2=0 := by unfold adj at ha; omega
      obtain ⟨hE,hW,hN,hS⟩ := even_off ih he hu
      change (137:ℕ).testBit ((value t u v).toNat+2*((value t (u+1) v).toNat+
        (value t (u-1) v).toNat+(value t u (v+1)).toNat+(value t u (v-1)).toNat))=true
      rw [hu,hE,hW,hN,hS]
      rfl

  have odd_update (t : ℕ) (x y : ℤ) (ho : (x+y)%2=1) :
      value (t+1) x y = !(value t (x+1) y || value t (x-1) y ||
        value t x (y+1) || value t x (y-1)) := odd_form (dominance t) ho

  have even_update (t : ℕ) (x y : ℤ) (he : (x+y)%2=0) :
      value (t+1) x y = xor (xor (xor (xor (!(value t x y)) (value t (x+1) y))
        (value t (x-1) y)) (value t x (y+1))) (value t x (y-1)) := by
    have localRule (c e w n s : Bool) (H : c=false → e=false ∧ w=false ∧ n=false ∧ s=false) :
        (137:ℕ).testBit (c.toNat+2*(e.toNat+w.toNat+n.toNat+s.toNat)) =
        xor (xor (xor (xor (!c) e) w) n) s := by
      cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> first | rfl | simp_all
    exact localRule _ _ _ _ _ (even_off (dominance t) he)

  have swap_xy (t : ℕ) (x y : ℤ) : value t x y = value t y x := by
    induction t generalizing x y with
    | zero =>
      simp [value, cell, and_comm]
    | succ t ih =>
      change (137:ℕ).testBit ((value t x y).toNat+2*((value t (x+1) y).toNat+
        (value t (x-1) y).toNat+(value t x (y+1)).toNat+(value t x (y-1)).toNat)) = _
      change _ = (137:ℕ).testBit ((value t y x).toNat+2*((value t (y+1) x).toNat+
        (value t (y-1) x).toNat+(value t y (x+1)).toNat+(value t y (x-1)).toNat))
      rw [ih x y, ih (x+1) y, ih (x-1) y, ih x (y+1), ih x (y-1)]
      congr 2
      omega

  have diagonal_toggle (t : ℕ) (x : ℤ) : value (t+1) x x = !(value t x x) := by
    rw [even_update t x x (by omega), swap_xy t (x+1) x, swap_xy t (x-1) x]
    cases value t x x <;> cases value t x (x+1) <;> cases value t x (x-1) <;> rfl

  have opposite_diagonals (t : ℕ) : value t 1 1 = !(value t 0 0) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [diagonal_toggle, diagonal_toggle, ih]

  have first_neighbor_dark (t : ℕ) : value t 1 0 = false := by
    cases t with
    | zero => rfl
    | succ t =>
      rw [odd_update t 1 0 (by decide)]
      change (!(value t 2 0 || value t 0 0 || value t 1 1 || value t 1 (-1))) = false
      rw [opposite_diagonals]
      cases value t 0 0 <;> cases value t 2 0 <;> rfl

  have reflect_y (t : ℕ) (x y : ℤ) : value t x (-y) = value t x y := by
    induction t generalizing x y with
    | zero => simp [value, cell]
    | succ t ih =>
      change (137:ℕ).testBit ((value t x (-y)).toNat+2*((value t (x+1) (-y)).toNat+
        (value t (x-1) (-y)).toNat+(value t x (-y+1)).toNat+(value t x (-y-1)).toNat)) = _
      change _ = (137:ℕ).testBit ((value t x y).toNat+2*((value t (x+1) y).toNat+
        (value t (x-1) y).toNat+(value t x (y+1)).toNat+(value t x (y-1)).toNat))
      rw [show -y+1=-(y-1) by omega, show -y-1=-(y+1) by omega]
      simp only [ih]
      congr 2
      omega

  have axis_even (t : ℕ) (x : ℤ) (he : x%2=0) :
      value (t+1) x 0 = xor (xor (!(value t x 0)) (value t (x+1) 0)) (value t (x-1) 0) := by
    rw [even_update t x 0 (by simpa using he)]
    change xor (xor _ (value t x 1)) (value t x (-1)) = _
    rw [reflect_y t x 1]
    cases value t x 1 <;> simp

  have recover_odd (t : ℕ) (x : ℤ) (he : x%2=0) :
      value t (x+1) 0 = xor (xor (!(value t x 0)) (value t (x-1) 0)) (value (t+1) x 0) := by
    rw [axis_even t x he]
    have inv (a b c : Bool) : b = xor (xor a c) (xor (xor a b) c) := by
      cases a <;> cases b <;> cases c <;> rfl
    exact inv _ _ _

  let Six (x : ℤ) : Prop := ∀ t : ℕ, 12 ≤ t → value (t+6) x 0 = value t x 0

  have central_period_iff :
      (∀ x : ℕ, x ≤ 8 → Six x) ↔ Six 2 ∧ Six 4 ∧ Six 6 ∧ Six 8 := by
    constructor
    · intro h
      exact ⟨h 2 (by decide),h 4 (by decide),h 6 (by decide),h 8 (by decide)⟩
    rintro ⟨e2,e4,e6,e8⟩
    have extOdd (x : ℤ) (he : x%2=0) (prev : Six (x-1)) (e : Six x) : Six (x+1) := by
      intro t ht
      rw [recover_odd (t+6) x he, recover_odd t x he, e t ht, prev t ht,
        show t+6+1=t+1+6 by omega, e (t+1) (by omega)]
    have p0 : Six 0 := by
      intro t _
      change value (t+1+1+1+1+1+1) 0 0 = _
      simp only [diagonal_toggle, Bool.not_not]
    have p1 : Six 1 := by intro t _; simp only [first_neighbor_dark]
    have p3 : Six 3 := extOdd 2 (by decide) p1 e2
    have p5 : Six 5 := extOdd 4 (by decide) p3 e4
    have p7 : Six 7 := extOdd 6 (by decide) p5 e6
    intro x hx
    interval_cases x <;> assumption

  let ax (t x : ℕ) := value t (x:ℤ) 0

  have axis_rule (t x : ℕ) (he : (x+1)%2=0) :
      ax (t+1) (x+1) = xor (xor (!(ax t (x+1))) (ax t (x+2))) (ax t x) := by
    have h := even_update t ((x:ℤ)+1) 0 (by omega)
    simp only [zero_add, zero_sub, add_sub_cancel_right, reflect_y] at h
    change ax (t+1) (x+1) = xor (xor (xor (xor (!(ax t (x+1))) (ax t (x+2))) (ax t x))
      (value t ((x:ℤ)+1) 1)) (value t ((x:ℤ)+1) 1) at h
    rw [h]
    cases value t ((x:ℤ)+1) 1 <;> cases (xor (xor (!(ax t (x+1))) (ax t (x+2))) (ax t x)) <;> rfl

  have outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs+j.natAbs) :
      value t i j = decide (t%2=1) := by
    induction t generalizing i j with
    | zero =>
      have h0 : ¬(i=0 ∧ j=0) := by omega
      simp [value,cell,h0]
    | succ t ih =>
      change (137:ℕ).testBit ((value t i j).toNat+2*((value t (i+1) j).toNat+
        (value t (i-1) j).toNat+(value t i (j+1)).toNat+(value t i (j-1)).toNat)) = _
      rw [ih i j (by omega),ih (i+1) j (by omega),ih (i-1) j (by omega),
        ih i (j+1) (by omega),ih i (j-1) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one t with ht|ht
      · have ht1 : (t+1)%2=1 := by omega
        simp only [ht,ht1]
        decide
      · have ht1 : (t+1)%2=0 := by omega
        simp only [ht,ht1]
        decide

  have outside_shift (t x : ℕ) (h : t < x) : ax (t+8) (x+8) = ax t x := by
    dsimp only [ax]
    rw [outside (t+8) _ _ (by simp; omega),outside t _ _ (by simp; omega)]
    rw [show (t+8)%2=t%2 by omega]

  have cancel_last (a b c d : Bool) (h : xor (xor a b) c = xor (xor a b) d) :
      c = d := by
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide

  have right_shift_of_even (T : ℕ)
      (evenShift : ∀ t x : ℕ, T ≤ t → 0 < x → x ≤ t → x%2=0 →
        ax (t+8) (x+8) = ax t x) :
      ∀ t x : ℕ, T ≤ t → 0 < x → x ≤ t → ax (t+8) (x+8) = ax t x := by
    have evenAll (t x : ℕ) (ht : T ≤ t) (hx : 0<x) (he : x%2=0) :
        ax (t+8) (x+8) = ax t x := by
      by_cases h : x ≤ t
      · exact evenShift t x ht hx h he
      · exact outside_shift t x (by omega)
    intro t x ht hx _
    let rec go (y : ℕ) (hy : 0 < y) : ax (t+8) (y+8) = ax t y := by
      by_cases far : t < y
      · exact outside_shift t y far
      by_cases he : y%2=0
      · exact evenAll t y ht hy he
      have he' : (y+1)%2=0 := by omega
      have h := axis_rule (t+8) (y+8) (by omega)
      have h' := axis_rule t y he'
      rw [show t+8+1=t+1+8 by omega, show y+8+1=y+1+8 by omega,
        show y+8+2=y+2+8 by omega,
        evenAll (t+1) (y+1) (by omega) (by omega) he',
        evenAll t (y+1) ht (by omega) he', go (y+2) (by omega), h'] at h
      exact cancel_last _ _ _ _ h.symm
    termination_by t+1-y
    decreasing_by omega
    exact go x hx

  exact ⟨right_shift_of_even 4 evenShift, fun t x ht hx =>
      central_period_iff.mpr ⟨fun s hs => evenCenter s 2 hs (by decide) (by decide) (by decide),
        fun s hs => evenCenter s 4 hs (by decide) (by decide) (by decide),
        fun s hs => evenCenter s 6 hs (by decide) (by decide) (by decide),
        fun s hs => evenCenter s 8 hs (by decide) (by decide) (by decide)⟩ x hx t ht⟩

open OMA.S_oeis_a279142

-- Arithmetic proof adapted from @tarnhold, Left to Solve PR #144595.
open PowerSeries in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem arithmetic_of_patterns
    (shift : ∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t →
      cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0)
    (center : ∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t+6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0) :
    type_of% @OMA.S_oeis_a279142.main := by
  let stepRule137 (c e w n s : Bool) : Bool :=
    if c then decide ((e.toNat + w.toNat + n.toNat + s.toNat) % 2 = 1)
    else !(e || w || n || s)

  have stepRule137_eq (c e w n s : Bool) :
      (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
        stepRule137 c e w n s := by
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

  have cell137_step (t : ℕ) (i j : ℤ) :
      cell 137 (t + 1) i j =
        stepRule137 (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
          (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) :=
    stepRule137_eq _ _ _ _ _

  have cell137_neg_fst (t : ℕ) (i j : ℤ) :
      cell 137 t (-i) j = cell 137 t i j := by
    induction t generalizing i j with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell]
      rw [show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega,
        ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
      congr 1
      omega

  have cell137_neg_snd (t : ℕ) (i j : ℤ) :
      cell 137 t i (-j) = cell 137 t i j := by
    induction t generalizing i j with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell]
      rw [show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega,
        ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
      congr 1
      omega

  have cell137_comm (t : ℕ) (i j : ℤ) :
      cell 137 t j i = cell 137 t i j := by
    induction t generalizing i j with
    | zero => simp [cell, and_comm]
    | succ t ih =>
      simp only [cell]
      rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
      congr 1
      omega

  have cell137_abs (t : ℕ) (i j : ℤ) :
      cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
    rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
    · conv_lhs => rw [hi, hj]
    · conv_lhs => rw [hi, hj]; rw [cell137_neg_snd]
    · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst]
    · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst, cell137_neg_snd]

  have cell137_ext (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
      cell 137 t i j = decide (t % 2 = 1) := by
    induction t generalizing i j with
    | zero =>
      have h0 : ¬(i = 0 ∧ j = 0) := by omega
      simp [cell, h0]
    | succ t ih =>
      rw [cell137_step, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · have ht1 : (t + 1) % 2 = 1 := by omega
        simp [stepRule137, ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [stepRule137, ht, ht1]

  let octMask : ℕ → ℕ → ℕ := fun
    | 0, 0 => 1
    | 2, 0 => 5
    | 3, 1 => 2
    | 4, 0 => 21
    | 5, 1 => 10
    | 5, 2 => 12
    | 6, 0 => 85
    | 6, 1 => 8
    | 6, 2 => 16
    | 7, 1 => 34
    | 7, 2 => 4
    | 7, 3 => 8
    | 8, 0 => 349
    | 8, 1 => 8
    | 8, 2 => 16
    | 9, 0 => 20
    | 9, 1 => 170
    | 9, 2 => 196
    | 9, 3 => 104
    | 9, 4 => 48
    | 10, 0 => 1345
    | 10, 1 => 128
    | 10, 2 => 272
    | 11, 0 => 28
    | 11, 1 => 558
    | 11, 2 => 68
    | 11, 3 => 232
    | 11, 4 => 240
    | 11, 5 => 96
    | 12, 0 => 5589
    | 12, 1 => 128
    | 12, 2 => 336
    | 12, 4 => 256
    | 13, 0 => 320
    | 13, 1 => 2730
    | 13, 2 => 3076
    | 13, 3 => 1704
    | 13, 4 => 112
    | 13, 5 => 224
    | 13, 6 => 192
    | 14, 0 => 21525
    | 14, 1 => 2048
    | 14, 2 => 4432
    | 14, 3 => 544
    | 14, 4 => 1280
    | 14, 6 => 256
    | 15, 0 => 448
    | 15, 1 => 8874
    | 15, 2 => 1028
    | 15, 3 => 2184
    | 15, 4 => 80
    | 15, 5 => 736
    | 15, 6 => 64
    | 15, 7 => 128
    | 16, 0 => 89429
    | 16, 1 => 2176
    | 16, 2 => 4432
    | 16, 3 => 544
    | 16, 4 => 1344
    | 16, 5 => 128
    | 16, 6 => 256
    | 17, 0 => 5120
    | 17, 1 => 43562
    | 17, 2 => 50180
    | 17, 3 => 26760
    | 17, 4 => 12304
    | 17, 5 => 6688
    | 17, 6 => 3136
    | 17, 7 => 1664
    | 17, 8 => 768
    | _, _ => 0

  let modelCell (t x y : ℕ) : Bool :=
    if t < x + y then decide (t % 2 = 1)
    else (octMask t (min x y)).testBit (max x y)

  have modelCell_comm (t x y : ℕ) : modelCell t y x = modelCell t x y := by
    simp only [modelCell, Nat.add_comm y x, min_comm y x, max_comm y x]

  let predStep (t x y : ℕ) : Bool :=
    stepRule137
      (modelCell t x y)
      (modelCell t (x + 1) y)
      (modelCell t (if x = 0 then 1 else x - 1) y)
      (modelCell t x (y + 1))
      (modelCell t x (if y = 0 then 1 else y - 1))

  have modelCell_step_valid :
      ∀ t : Fin 17, ∀ x : Fin 18, ∀ y : Fin 10,
        x.1 + y.1 ≤ t.1 + 1 → y.1 ≤ x.1 →
        predStep t.1 x.1 y.1 = modelCell (t.1 + 1) x.1 y.1 := by
    decide

  have natAbs_pred_nat (k : ℕ) :
      ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
    cases k <;> simp

  have cell137_eq_model (t : ℕ) (ht : t ≤ 17) (i j : ℤ) :
      cell 137 t i j = modelCell t i.natAbs j.natAbs := by
    induction t generalizing i j with
    | zero =>
      rw [cell137_abs]
      set u := i.natAbs
      set v := j.natAbs
      by_cases h0 : 0 < u + v
      · rw [cell137_ext 0 (u : ℤ) (v : ℤ) (by simpa using h0)]
        simp [modelCell, h0]
      · have hu : u = 0 := by omega
        have hv : v = 0 := by omega
        rw [hu, hv]
        decide
    | succ t ih =>
      rw [cell137_abs]
      set u := i.natAbs
      set v := j.natAbs
      by_cases hout : t + 1 < u + v
      · rw [cell137_ext (t + 1) (u : ℤ) (v : ℤ) (by simpa using hout)]
        simp [modelCell, hout]
      · suffices hmain : ∀ x y : ℕ, x + y ≤ t + 1 → y ≤ x →
            cell 137 (t + 1) (x : ℤ) (y : ℤ) = modelCell (t + 1) x y by
          rcases le_total v u with hvu | huv
          · exact hmain u v (by omega) hvu
          · rw [← cell137_comm, ← modelCell_comm]
            exact hmain v u (by omega) huv
        intro x y hxy hyx
        rw [cell137_step, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
        have hx1 : ((x : ℤ) + 1).natAbs = x + 1 := by omega
        have hy1 : ((y : ℤ) + 1).natAbs = y + 1 := by omega
        simp only [Int.natAbs_natCast, hx1, hy1, natAbs_pred_nat]
        exact modelCell_step_valid ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hxy hyx

  let aModel (n : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (n + 1), if modelCell n k 0 then (10 : ℤ) ^ (n - k) else 0

  have a_eq_aModel (n : ℕ) (hn : n ≤ 17) : a n = aModel n := by
    unfold a aModel
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cell137_eq_model n hn (k : ℤ) 0]
    simp

  let aInit : ℕ → ℤ := fun
    | 0 => 1
    | 1 => 0
    | 2 => 101
    | 3 => 0
    | 4 => 10101
    | 5 => 0
    | 6 => 1010101
    | 7 => 0
    | 8 => 101110101
    | 9 => 10100000
    | 10 => 10000010101
    | 11 => 1110000000
    | 12 => 1010101110101
    | 13 => 10100000
    | 14 => 101010000010101
    | 15 => 1110000000
    | _ => 0

  have a_eq_aInit (n : ℕ) (hn : n < 16) : a n = aInit n := by
    rw [a_eq_aModel n (by omega)]
    have hcheck : ∀ m : Fin 16, aModel m.1 = aInit m.1 := by decide
    exact hcheck ⟨n, hn⟩

  let headWeight (t : ℕ) : ℤ :=
    (∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0 then (10 : ℤ) ^ (8 - x) else 0) -
      (if cell 137 t 0 0 then 1 else 0)

  let headWeightModel (t : ℕ) : ℤ :=
    (∑ x ∈ Finset.range 9, if modelCell (t + 8) x 0 then (10 : ℤ) ^ (8 - x) else 0) -
      (if modelCell t 0 0 then 1 else 0)

  have headWeight_eq_model (t : ℕ) (ht : t ≤ 9) :
      headWeight t = headWeightModel t := by
    unfold headWeight headWeightModel
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [cell137_eq_model (t + 8) (by omega) (x : ℤ) 0]
      simp
    · rw [cell137_eq_model t (by omega) 0 0]
      simp

  let cycWeight (n : ℕ) : ℤ :=
    match n % 6 with
    | 0 => 101009999
    | 1 => 111
    | 2 => 101010100
    | 3 => 0
    | 4 => 101010110
    | _ => 101

  have headWeight_base (t : ℕ) (ht4 : 4 ≤ t) (ht9 : t ≤ 9) :
      headWeight t = cycWeight t := by
    rw [headWeight_eq_model t ht9]
    interval_cases t <;> decide

  have origin_period6_small (t : ℕ) (ht4 : 4 ≤ t) (ht11 : t < 12) :
      cell 137 (t + 6) 0 0 = cell 137 t 0 0 := by
    rw [cell137_eq_model (t + 6) (by omega) 0 0, cell137_eq_model t (by omega) 0 0]
    simp only [Int.natAbs_zero]
    interval_cases t <;> decide

  have headWeight_step6
      (h₂ : ∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t + 6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (t : ℕ) (ht : 4 ≤ t) :
      headWeight (t + 6) = headWeight t := by
    unfold headWeight
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx8 : x ≤ 8 := by
        have := Finset.mem_range.mp hx
        omega
      rw [show t + 6 + 8 = (t + 8) + 6 by omega, h₂ (t + 8) x (by omega) hx8]
    · by_cases ht12 : 12 ≤ t
      · exact congrArg (fun b : Bool => if b then (1 : ℤ) else 0)
          (by simpa using h₂ t 0 ht12 (by omega))
      · exact congrArg (fun b : Bool => if b then (1 : ℤ) else 0)
          (origin_period6_small t ht (by omega))

  have headWeight_eq_cyc
      (h₂ : ∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t + 6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (t : ℕ) (ht : 4 ≤ t) :
      headWeight t = cycWeight t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht9 : t ≤ 9
      · exact headWeight_base t ht ht9
      · have hprev := ih (t - 6) (by omega) (by omega)
        have hstep := headWeight_step6 h₂ (t - 6) (by omega)
        rw [show t - 6 + 6 = t by omega] at hstep
        have hmod : cycWeight (t - 6) = cycWeight t := by
          unfold cycWeight
          rw [show (t - 6) % 6 = t % 6 by omega]
        rw [hstep, hprev, hmod]

  have a_shift8
      (h₁ : ∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t →
        cell 137 (t + 8) ((x + 8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (h₂ : ∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t + 6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (t : ℕ) (ht : 4 ≤ t) :
      a (t + 8) - a t = (10 : ℤ) ^ t * cycWeight t := by
    rw [← headWeight_eq_cyc h₂ t ht]
    unfold a headWeight
    rw [show t + 8 + 1 = 9 + t by omega, Finset.sum_range_add,
      Finset.sum_range_succ' (fun k => if cell 137 t (k : ℤ) 0 then (10 : ℤ) ^ (t - k) else 0)]
    have htail :
        (∑ j ∈ Finset.range t,
          if cell 137 (t + 8) ((9 + j : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t + 8 - (9 + j)) else 0) =
        ∑ j ∈ Finset.range t,
          if cell 137 t ((j + 1 : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t - (j + 1)) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show 9 + j = (j + 1) + 8 by omega, h₁ t (j + 1) ht (by omega) (by omega),
        show t + 8 - ((j + 1) + 8) = t - (j + 1) by omega]
    have hhead :
        (∑ x ∈ Finset.range 9,
          if cell 137 (t + 8) (x : ℤ) 0 then (10 : ℤ) ^ (t + 8 - x) else 0) =
        (10 : ℤ) ^ t *
          ∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0 then (10 : ℤ) ^ (8 - x) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show t + 8 - x = t + (8 - x) by omega, pow_add]
      split <;> simp
    have h0 :
        (if cell 137 t (0 : ℕ) 0 then (10 : ℤ) ^ (t - 0) else 0) =
        (10 : ℤ) ^ t * (if cell 137 t 0 0 then 1 else 0) := by
      simp only [Nat.cast_zero, Nat.sub_zero]
      split <;> simp
    rw [htail, hhead, h0]
    ring

  have cycWeight_rec (t : ℕ) :
      cycWeight (t + 4) = -cycWeight (t + 3) + cycWeight (t + 1) + cycWeight t := by
    have hm : t % 6 < 6 := Nat.mod_lt _ (by decide)
    generalize hr : t % 6 = r at hm
    unfold cycWeight
    rw [show (t + 4) % 6 = (r + 4) % 6 by omega,
        show (t + 3) % 6 = (r + 3) % 6 by omega,
        show (t + 1) % 6 = (r + 1) % 6 by omega, hr]
    interval_cases r <;> decide

  have a_recurrence
      (h₁ : ∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t →
        cell 137 (t + 8) ((x + 8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (h₂ : ∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t + 6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0)
      (n : ℕ) (hn : 16 ≤ n) :
      (a n : ℚ) = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) +
        a (n - 8) + 10 * a (n - 9) - 1000 * a (n - 11) - 10000 * a (n - 12) := by
    set t := n - 12
    have ht : 4 ≤ t := by omega
    have s4 := a_shift8 h₁ h₂ (t + 4) (by omega)
    have s3 := a_shift8 h₁ h₂ (t + 3) (by omega)
    have s1 := a_shift8 h₁ h₂ (t + 1) (by omega)
    have s0 := a_shift8 h₁ h₂ t ht
    rw [show t + 4 + 8 = n by omega, show t + 4 = n - 8 by omega] at s4
    rw [show t + 3 + 8 = n - 1 by omega, show t + 3 = n - 9 by omega] at s3
    rw [show t + 1 + 8 = n - 3 by omega, show t + 1 = n - 11 by omega] at s1
    rw [show t + 8 = n - 4 by omega] at s0
    have hcomb :
        (a n - a (n - 8)) + 10 * (a (n - 1) - a (n - 9)) -
          1000 * (a (n - 3) - a (n - 11)) - 10000 * (a (n - 4) - a t) = 0 := by
      rw [s4, s3, s1, s0,
        show n - 8 = t + 4 by omega, show n - 9 = t + 3 by omega,
        show n - 11 = t + 1 by omega, cycWeight_rec t]
      simp only [pow_add]
      ring
    have hz : a n = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) +
        a (n - 8) + 10 * a (n - 9) - 1000 * a (n - 11) - 10000 * a t := by
      linarith
    exact_mod_cast hz

  have a_gf
      (hrec : ∀ n : ℕ, 16 ≤ n → (a n : ℚ) =
        -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) +
        a (n - 8) + 10 * a (n - 9) - 1000 * a (n - 11) - 10000 * a (n - 12)) :
      PowerSeries.mk (fun n => (a n : ℚ)) *
        (10000 * X ^ 12 + 1000 * X ^ 11 - 10 * X ^ 9 - X ^ 8 - 10000 * X ^ 4 - 1000 * X ^ 3 + 10 * X + 1 :
          PowerSeries ℚ) =
      -11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13 + 100000 * X ^ 12 +
        11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6 + 10 * X ^ 5 + 101 * X ^ 4 +
        10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 := by
    set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ)) with hF
    have hlhs :
        F * (10000 * X ^ 12 + 1000 * X ^ 11 - 10 * X ^ 9 - X ^ 8 - 10000 * X ^ 4 - 1000 * X ^ 3 + 10 * X + 1 :
          PowerSeries ℚ) =
        F + (10 : ℤ) • (F * X ^ 1) + (-1000 : ℤ) • (F * X ^ 3) + (-10000 : ℤ) • (F * X ^ 4) +
          (-1 : ℤ) • (F * X ^ 8) + (-10 : ℤ) • (F * X ^ 9) + (1000 : ℤ) • (F * X ^ 11) +
          (10000 : ℤ) • (F * X ^ 12) := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    have hrhs :
        (-11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13 + 100000 * X ^ 12 +
          11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6 + 10 * X ^ 5 + 101 * X ^ 4 +
          10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) =
        (-11100000000000 : ℤ) • X ^ 15 + (-100000000000 : ℤ) • X ^ 14 + (11100000 : ℤ) • X ^ 13 +
          (100000 : ℤ) • X ^ 12 + (11100000 : ℤ) • X ^ 9 + (100100 : ℤ) • X ^ 8 +
          (10 : ℤ) • X ^ 7 + (101 : ℤ) • X ^ 6 + (10 : ℤ) • X ^ 5 + (101 : ℤ) • X ^ 4 +
          (10 : ℤ) • X ^ 3 + (101 : ℤ) • X ^ 2 + (10 : ℤ) • X ^ 1 + (1 : ℤ) • X ^ 0 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [hlhs, hrhs]
    ext n
    simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
    simp only [zsmul_eq_mul]
    by_cases hn : 16 ≤ n
    · have hr := hrec n hn
      simp only [show 1 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
        show 8 ≤ n by omega, show 9 ≤ n by omega, show 11 ≤ n by omega, show 12 ≤ n by omega,
        show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega,
        show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega,
        show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show n ≠ 1 by omega, show n ≠ 0 by omega, ite_true, ite_false]
      push_cast
      linarith
    · rw [a_eq_aInit n (by omega), a_eq_aInit (n - 1) (by omega), a_eq_aInit (n - 3) (by omega),
        a_eq_aInit (n - 4) (by omega), a_eq_aInit (n - 8) (by omega), a_eq_aInit (n - 9) (by omega),
        a_eq_aInit (n - 11) (by omega), a_eq_aInit (n - 12) (by omega)]
      interval_cases n <;> norm_num [aInit]
  exact ⟨a_recurrence shift center, a_gf (a_recurrence shift center)⟩

namespace OMA.R_oeis_a279142_R1

/-- Eight-step propagation at the positive even coordinates of the right axis. -/
def H1 : Prop :=
  ∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t → x % 2 = 0 →
    OMA.S_oeis_a279142.cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = OMA.S_oeis_a279142.cell 137 t (x : ℤ) 0

/-- Six-step return at the four central positive even coordinates 2, 4, 6 and 8. -/
def H2 : Prop :=
  ∀ t x : ℕ, 12 ≤ t → 1 ≤ x → x ≤ 8 → x % 2 = 0 →
    OMA.S_oeis_a279142.cell 137 (t+6) (x : ℤ) 0 = OMA.S_oeis_a279142.cell 137 t (x : ℤ) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279142.main := by
  intro hs hc
  obtain ⟨shift, center⟩ := axis137_even_suffices hs hc
  exact arithmetic_of_patterns shift center

end OMA.R_oeis_a279142_R1
