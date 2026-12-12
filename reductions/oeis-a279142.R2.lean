import OMAStatements.S_oeis_a279142

/-!
# Rule 137 on the right half-axis

The hypotheses compare the automaton at a single pair of times for each dyadic
scale and specify two sets of bits one row above the horizontal axis. At depth
`d = t - x`, the row conditions need only be checked for `t < 3*(d+1)`.
The proof propagates the dyadic comparison, reconstructs the axial word, and
derives its decimal recurrence and generating function.

The finite-front certificate is adapted from the merged A279141.R1 reduction.
Its sparse row-one conditions are used here on the bounded time interval.
The even/odd local rules and the final decimal argument build on the public
work of zebramaster and tarnhold in PRs 193384 and 144595. The dyadic
comparison was observed by sunidhiashtekar in note 1732645.
-/

-- uses note #1291789
-- uses note #1292302

namespace A279142Front
open OMA.S_oeis_a279142


set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem certificate :
    (∀ t x : ℕ, 1≤x → x≤t → t≤x+11 → cell 137 t x 0 = (if t < x+10 then
        (#[373,160,21,896] : Array ℕ)[t%4]!.testBit (t-x)
      else
        (if t%2=0 then 1398228 else 82368 : ℕ).testBit ((x+8*t)%24))) ∧
    (∀ i j : ℤ, |j| < i → cell 137 24 (i+8) j = cell 137 16 i j) := by
  let formula (t x : ℕ) : Bool :=
    if t < x+10 then
      (#[373,160,21,896] : Array ℕ)[t%4]!.testBit (t-x)
    else
      (if t%2=0 then 1398228 else 82368 : ℕ).testBit ((x+8*t)%24)
  change (∀ t x : ℕ, 1≤x → x≤t → t≤x+11 → cell 137 t x 0 = formula t x) ∧ _
  let edgePhase (t : ℕ) : ℕ := if t < 16 then t else 16 + (t-16)%16
  let edgeFrames : Array ℕ := #[
    0x1,
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffcfffe,
    0x10000000500000001,
    0xfffffffffffffffffffffffffffffffffffffffefffcfffafff0fffafffcfffe,
    0x100000001000000150000000100000001,
    0xfffffffffffffffffffffffefffcfffefffcffeaffc0ffeafffcfffefffcfffe,
    0x1000000050002001100080055000800110002000500000001,
    0xfffffffefffcfffafff0ffe8ffc4ffa2ff00ffa2ffc4ffe8fff0fffafffcfffe,
    0x100000005000300110008015d00080011000300050000000100000001,
    0xfffcfffafff1ffeaffc5feaafc14feaaffc5ffeafff1fffafffcfffefffcfffe,
    0x400000110008005410080011000000004000000010002000500000001,
    0xfff1feebfc47fa2ef01cfa2efc47feebfff1fffafffcfff8fff0fffafffcfffe,
    0x151008015d5008001510000010500000005000300150000000100000001,
    0xfc04eaaac140eaaafc04feaafc70fefafff1ffeaffc1ffeafffcfffefffcfffe,
    0x800541508001151022005050008010400000054000800110002000500000001,
    0x1c0a2aac404e88af050fae2fc71feabff01ffa2ffc4ffe8fff0fffafffcfffe,
    0x880115102200545008801150022005500080011000300050000000100000001,
    0xc404e88af010fa22fc40fe88ff00ffa2ffc5ffeafff1fffafffcfffefffcfffe,
    0x220054500880115002300550008001000000004000000010002000500000001,
    0xf010fa22fc41fe8aff01ffa2ffc7ffebfff1fffafffcfff8fff0fffafffcfffe,
    0x88011400200054000a00150000000500000005000300150000000100000001,
    0xfc41fe8bff01ffa0ffc0ffeafff0fffafff1ffeaffc1ffeafffcfffefffcfffe,
    0x220055000e0015000000050008000400000054000800110002000500000001,
    0xff04ffaaffc4ffeafff0ffe2fff1ffabff01ffa2ffc4ffe8fff0fffafffcfffe,
    0x1100000015002800550022015500080011000300050000000100000001,
    0xffc4ffeaffc0ff82ff00fe88fc00fea2ffc5ffeafff1fffafffcfffefffcfffe,
    0x20001500380075002305550088011000000004000000010002000500000001,
    0xffd0ff8aff41faaaf001fa22fc47feebfff1fffafffcfff8fff0fffafffcfffe,
    0x20041402001554008a01550000010500000005000300150000000100000001,
    0xf1c1e8abc001ea20fc00feaafc70fefafff1ffeaffc1ffeafffcfffefffcfffe,
    0x2825555088e1155022005050008010400000054000800110002000500000001,
    0x4a22ac404e88af050fae2fc71feabff01ffa2ffc4ffe8fff0fffafffcfffe]
  let edgeRow (s : ℕ) (u y : ℤ) : Bool :=
    if u < 0 ∨ y < -15 ∨ 15 < y then decide (s%2=1)
    else if s=0 then decide (u=0 ∧ y=0)
    else edgeFrames[s]!.testBit (16*u.toNat + y.natAbs)
  let edgeUpdate (s : ℕ) (u y : ℤ) : Bool :=
    (137 : ℕ).testBit ((edgeRow s (u-1) y).toNat + 2*((edgeRow s (u-2) y).toNat +
      (edgeRow s u y).toNat + (edgeRow s (u-1) (y+1)).toNat +
      (edgeRow s (u-1) (y-1)).toNat))
  have edge_transition (s : Fin 32) (u y : ℤ) (hu : u ≤ 15) :
      edgeUpdate s u y = edgeRow (if s.val=31 then 16 else s.val+1) u y := by
    by_cases inner : 0 ≤ u ∧ -16 ≤ y ∧ y ≤ 16
    · let i : Fin 16 := ⟨u.toNat,by omega⟩
      let j : Fin 33 := ⟨(y+16).toNat,by omega⟩
      have hi : (i:ℤ) = u := by dsimp [i]; omega
      have hj : (j:ℤ)-16 = y := by dsimp [j]; omega
      have checked (q : Fin 32) : ∀ (v : Fin 16) (w : Fin 33),
          edgeUpdate q v ((w:ℤ)-16) = edgeRow (if q.val=31 then 16 else q.val+1) v ((w:ℤ)-16) := by
        fin_cases q <;> decide +kernel
      simpa only [hi,hj] using checked s i j
    · have off (q : ℕ) (v z : ℤ) (h : v < 0 ∨ z < -15 ∨ 15 < z) : edgeRow q v z = decide (q%2=1) := if_pos h
      simp only [edgeUpdate, off _ _ _ (show u-1<0 ∨ y < -15 ∨ 15<y by omega),
        off _ _ _ (show u<0 ∨ y < -15 ∨ 15<y by omega),
        off _ _ _ (show u-2<0 ∨ y < -15 ∨ 15<y by omega),
        off _ _ _ (show u-1<0 ∨ y+1 < -15 ∨ 15<y+1 by omega),
        off _ _ _ (show u-1<0 ∨ y-1 < -15 ∨ 15<y-1 by omega)]
      fin_cases s <;> decide
  have edge_live (t : ℕ) (u y : ℤ) (hu : u ≤ 15) :
      cell 137 t ((t:ℤ)-u) y = edgeRow (edgePhase t) u y := by
    induction t generalizing u y with
    | zero =>
      simp only [edgePhase,show 0<16 by decide,if_true,edgeRow,Nat.cast_zero,zero_sub,cell,neg_eq_zero]
      split_ifs with h
      · change decide (_ = 0 ∧ _ = 0) = false
        apply decide_eq_false; omega
      · rfl
    | succ t ih =>
      have hbound : edgePhase t < 32 := by unfold edgePhase; split <;> omega
      have hnext : edgePhase (t+1) = if edgePhase t=31 then 16 else edgePhase t+1 := by
        simp only [edgePhase]; split_ifs <;> omega
      rw [hnext,cell]
      dsimp only
      have ab : ((t+1:ℕ):ℤ)-u = (t:ℤ)-(u-1) := by omega
      have ar : ((t+1:ℕ):ℤ)-u+1 = (t:ℤ)-(u-2) := by omega
      have al : ((t+1:ℕ):ℤ)-u-1 = (t:ℤ)-u := by omega
      rw [ar,al,ab,ih (u-1) y (by omega),ih u y hu,ih (u-2) y (by omega),
        ih (u-1) (y+1) (by omega),ih (u-1) (y-1) (by omega)]
      exact edge_transition ⟨_,hbound⟩ u y hu
  constructor
  · intro t x hx hxt ht
    let r : Fin 32 := ⟨edgePhase t, by unfold edgePhase; split <;> omega⟩
    let j : Fin 12 := ⟨t-x, by omega⟩
    have hr : r.val = edgePhase t := rfl
    have hj : j.val = t-x := rfl
    have htj : j.val < r.val := by rw [hj,hr]; unfold edgePhase; split <;> omega
    have hxy : (x:ℤ) = (t:ℤ)-(j:ℤ) := by omega
    rw [hxy, edge_live t j 0 (by omega), ← hr]
    have checked : ∀ (s : Fin 32) (v : Fin 12), v.val<s.val →
        edgeRow s v 0 = formula s (s.val-v.val) := by decide +kernel
    rw [checked r j htj]
    have hper : t = r.val + 16*((t-16)/16) := by
      rw [hr]; unfold edgePhase; split <;> omega
    have h4 : r.val%4=t%4 := by omega
    have h2 : r.val%2=t%2 := by omega
    have h24 : (r.val-j.val+8*r.val)%24=(x+8*t)%24 := by omega
    have hsub : r.val-(r.val-j.val) = t-x := by omega
    simp only [formula,h4,h2,h24,hsub]
    split_ifs <;> first | rfl | omega
  · intro i j h
    let d : ℤ := 16-i
    have hd : d≤15 := by dsimp [d]; have := abs_nonneg j; omega
    have hj := le_abs_self j
    have hj' := neg_le_abs j
    have eq₀ : i = ((16:ℕ):ℤ)-d := by dsimp [d]; omega
    have eq₁ : i+8 = ((24:ℕ):ℤ)-d := by dsimp [d]; omega
    rw [eq₁, edge_live 24 d j hd, eq₀, edge_live 16 d j hd]
    change edgeRow 24 d j = edgeRow 16 d j
    by_cases neg : d<0
    · have off (q : ℕ) : edgeRow q d j = decide (q%2=1) := if_pos (Or.inl neg)
      rw [off,off]
    · let v : Fin 16 := ⟨d.toNat, by omega⟩
      have hi : i≤16 := by dsimp [d] at neg; omega
      let w : Fin 31 := ⟨(j+15).toNat, by omega⟩
      have hv : (v:ℤ)=d := by dsimp [v]; omega
      have hw : (w:ℤ)-15=j := by dsimp [w]; omega
      have table : ∀ (a : Fin 16) (b : Fin 31), (a:ℤ)+ |(b:ℤ)-15| < 16 →
          edgeRow 24 a ((b:ℤ)-15) = edgeRow 16 a ((b:ℤ)-15) := by decide +kernel
      have hregion : (v:ℤ)+ |(w:ℤ)-15| < 16 := by rw [hv,hw]; dsimp [d]; omega
      simpa only [hv,hw] using table v w hregion

theorem axis (t x : ℕ) (hx : 1≤x) (hxt : x≤t) (ht : t≤x+11) :
    cell 137 t x 0 = (if t < x+10 then
        (#[373,160,21,896] : Array ℕ)[t%4]!.testBit (t-x)
      else
        (if t%2=0 then 1398228 else 82368 : ℕ).testBit ((x+8*t)%24)) := certificate.1 t x hx hxt ht

theorem base (i j : ℤ) (h : |j| < i) :
    cell 137 24 (i+8) j = cell 137 16 i j := certificate.2 i j h

end A279142Front

open OMA.S_oeis_a279142
namespace A279142Axis

/- The parity and reflection argument is adapted from the public reduction in PR 193384. -/
set_option maxHeartbeats 3000000 in
theorem laws :
    (∀ t, cell 137 t 0 0 = decide (t%2=0)) ∧
    (∀ t, cell 137 t 1 0 = false) ∧
    (∀ (t : ℕ) (x : ℤ), x%2=0 → cell 137 (t+1) x 0 =
      xor (xor (!(cell 137 t x 0)) (cell 137 t (x+1) 0)) (cell 137 t (x-1) 0)) ∧
    (∀ (t : ℕ) (x : ℤ), x%2=1 → cell 137 (t+1) x 0 =
      !(cell 137 t (x+1) 0 || cell 137 t (x-1) 0 || cell 137 t x 1)) := by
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


  refine ⟨?_, first_neighbor_dark, ?_, ?_⟩
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change value t 0 0 = decide (t%2=0) at ih
      change value (t+1) 0 0 = decide ((t+1)%2=0)
      rw [diagonal_toggle, ih]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h, show (t+1)%2=1 by omega]
      · simp [h, show (t+1)%2=0 by omega]
  · intro t x hx
    exact axis_even t x hx
  · intro t x hx
    change value (t+1) x 0 = !(value t (x+1) 0 || value t (x-1) 0 || value t x 1)
    rw [odd_update t x 0 (by omega)]
    simp only [zero_add, zero_sub, reflect_y]
    cases value t (x+1) 0 <;> cases value t (x-1) 0 <;> cases value t x 1 <;> rfl

/- Only the specified bits immediately above the axis can affect the proposed interior word. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem axis_patterns
    (dark : ∀ t x : ℕ, 2 ≤ x → x+11 ≤ t → (x+8*t)%24=23 → cell 137 t x 1=false)
    (lit : ∀ t x : ℕ, 2 ≤ x → x+11 ≤ t → t%2=1 →
       ((x+8*t)%24=1 ∨ x%8=3 ∨ (x+8*t)%24=21) → cell 137 t x 1=true) :
    (∀ t x : ℕ, 4 ≤ t → 1 ≤ x → x ≤ t →
      cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0) ∧
    (∀ t x : ℕ, 12 ≤ t → x ≤ 8 → cell 137 (t+6) (x : ℤ) 0 = cell 137 t (x : ℤ) 0) := by
  let formula (t x : ℕ) : Bool :=
    if t < x+10 then
      (#[373,160,21,896] : Array ℕ)[t%4]!.testBit (t-x)
    else
      (if t%2=0 then 1398228 else 82368 : ℕ).testBit ((x+8*t)%24)
  obtain ⟨origin, first, even, odd⟩ := laws
  let bit (p r : ℕ) : Bool := (if p=0 then 1398228 else 82368 : ℕ).testBit r
  have transition : ∀ (p : Fin 2) (r : Fin 24) (b : Bool),
      (r.val=23 → b=false) →
      (p.val=1 → (r.val=1 ∨ r.val%8=3 ∨ r.val=21) → b=true) →
      bit ((p.val+1)%2) ((r.val+8)%24) =
        (if r.val%2=0 then
          xor (xor (!(bit p r)) (bit p ((r.val+1)%24))) (bit p ((r.val+23)%24))
         else !(bit p ((r.val+1)%24) || bit p ((r.val+23)%24) || b)) := by
    decide +kernel
  have atOne : ∀ k : Fin 6, bit (k.val%2) ((1+8*k.val)%24)=false := by decide +kernel
  have mature (t : ℕ) : ∀ x : ℕ, 1 ≤ x → x+10 ≤ t →
      cell 137 t x 0 = bit (t%2) ((x+8*t)%24) := by
    induction t with
    | zero => omega
    | succ t ih =>
      intro x hx ht
      by_cases edge : t+1 ≤ x+11
      · simpa [formula, show ¬t+1<x+10 by omega, bit] using
          A279142Front.axis (t+1) x hx (by omega) edge
      by_cases one : x = 1
      · subst x
        rw [show ((1:ℕ):ℤ)=1 by rfl, first]
        exact (by simpa only [show ((t+1)%6)%2=(t+1)%2 by omega,
            show (1+8*((t+1)%6))%24=(1+8*(t+1))%24 by omega] using
            (atOne ⟨(t+1)%6,by omega⟩).symm)
      let r := (x+8*t)%24
      let p := t%2
      have rr : r < 24 := Nat.mod_lt _ (by decide)
      have pp : p < 2 := Nat.mod_lt _ (by decide)
      have chk := transition ⟨p,pp⟩ ⟨r,rr⟩ (cell 137 t x 1)
        (fun h => dark t x (by omega) (by omega) h)
        (fun h h' => lit t x (by omega) (by omega) h (by dsimp [r] at h'; omega))
      have rp : (x+1+8*t)%24=(r+1)%24 := by dsimp [r]; omega
      have rm : (x-1+8*t)%24=(r+23)%24 := by dsimp [r]; omega
      have rn : (x+8*(t+1))%24=(r+8)%24 := by dsimp [r]; omega
      have pn : (t+1)%2=(p+1)%2 := by dsimp [p]; omega
      rw [rn,pn,chk]
      have xp : (x:ℤ)+1 = ((x+1:ℕ):ℤ) := by omega
      have xm : (x:ℤ)-1 = ((x-1:ℕ):ℤ) := by omega
      by_cases h : r%2=0
      · rw [if_pos h,even t x (by dsimp [r] at h; omega), xp,xm,
            ih x hx (by omega),ih (x+1) (by omega) (by omega),ih (x-1) (by omega) (by omega),
            rp,rm]
      · rw [if_neg h,odd t x (by dsimp [r] at h; omega), xp,xm,
            ih (x+1) (by omega) (by omega),ih (x-1) (by omega) (by omega),rp,rm]
  have full (t x : ℕ) (hx : 1≤x) (hxt : x≤t) :
      cell 137 t x 0 = formula t x := by
    by_cases h : t≤x+11
    · exact A279142Front.axis t x hx hxt h
    · simpa [formula, show ¬t<x+10 by omega, bit] using mature t x hx (by omega)
  constructor
  · intro t x _ hx hxt
    rw [full (t+8) (x+8) (by omega) (by omega), full t x hx hxt]
    simp only [formula, show (t+8<x+8+10) ↔ t<x+10 by omega,
      show (t+8)%4=t%4 by omega, show t+8-(x+8) = t-x by omega,
      show (t+8)%2=t%2 by omega, show (x+8+8*(t+8))%24=(x+8*t)%24 by omega]
  · intro t x ht hx
    by_cases zero : x=0
    · subst x
      simp only [Nat.cast_zero,origin,show (t+6)%2=t%2 by omega]
    rw [full (t+6) x (by omega) (by omega), full t x (by omega) (by omega)]
    by_cases deep : x+10 ≤ t
    · simp only [formula, if_neg (show ¬t+6<x+10 by omega),
        if_neg (show ¬t<x+10 by omega),show (t+6)%2=t%2 by omega,
        show (x+8*(t+6))%24=(x+8*t)%24 by omega]
    have near : ∀ (s : Fin 18) (j : Fin 9), 12 ≤ s.val → 0 < j.val →
        formula (s.val+6) j = formula s j := by decide +kernel
    exact near ⟨t,by omega⟩ ⟨x,by omega⟩ ht (Nat.pos_of_ne_zero zero)

end A279142Axis


namespace A279142Dyadic

open OMA.S_oeis_a279142

theorem propagate (P : ℕ)
    (seam : ∀ (i j : ℤ), |j| < i →
      cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j)
    (t : ℕ) (ht : 2*P ≤ t) (i j : ℤ) (hw : (t:ℤ)-i+|j| < 2*(P:ℤ)) :
    cell 137 (t+P) (i+(P:ℤ)) j = cell 137 t i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction m generalizing i j with
  | zero =>
    simp only [Nat.add_zero] at *
    exact seam i j (by omega)
  | succ m ih =>
    have hjp : |j+1| ≤ |j|+1 := by simpa using abs_add_le j (1:ℤ)
    have hjm : |j-1| ≤ |j|+1 := by simpa [sub_eq_add_neg] using abs_add_le j (-1:ℤ)
    have c := ih i j (by omega)
    have e := ih (i+1) j (by omega)
    have w := ih (i-1) j (by omega)
    have n := ih i (j+1) (by omega)
    have s := ih i (j-1) (by omega)
    rw [show 2*P+(m+1)+P = (2*P+m+P)+1 by omega,
        show 2*P+(m+1) = (2*P+m)+1 by omega]
    simp only [cell,show i+(P:ℤ)+1 = (i+1)+(P:ℤ) by omega,
      show i+(P:ℤ)-1=(i-1)+(P:ℤ) by omega,c,e,w,n,s]

private theorem scale (n : ℕ) (hn : 8≤n) :
    ∃ k : ℕ, 8*2^k≤n ∧ n<2*(8*2^k) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ n hn ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases h : n+1 < 2*(8*2^k)
    · exact ⟨k, by omega, h⟩
    · refine ⟨k+1, ?_, ?_⟩ <;> simp only [pow_succ] <;> omega

theorem compress
    (seam : ∀ k : ℕ, let P : ℕ := 8*2^k
                       ∀ (i j : ℤ), |j| < i →
                         cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j)
    (t x d : ℕ) (hd : 11≤d) (hx : 2≤x) (htx : t=x+d) :
    ∃ t' x' : ℕ, 2≤x' ∧ t'=x'+d ∧ t'<3*(d+1) ∧
      (x'+8*t')%24=(x+8*t)%24 ∧ t'%2=t%2 ∧ x'%2=x%2 ∧
      cell 137 t x 1 = cell 137 t' x' 1 := by
  obtain ⟨k,hlo,hhi⟩ := scale (d+1) (by omega)
  let P : ℕ := 8*2^k
  change P≤d+1 at hlo
  change d+1<2*P at hhi
  have hP : P=8*2^k := rfl
  have hp : 0<P := by omega
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases h : t<3*P
    · exact ⟨t,x,hx,htx,by omega,rfl,rfl,rfl,rfl⟩
    · have ht : 2*P≤t-P := by omega
      have hxp : 2≤x-P := by omega
      have hmove := propagate P (seam k) (t-P) ht (x-P : ℕ) 1 (by
        simp only [abs_one]; omega)
      have heq : ↑(x-P : ℕ)+(P:ℤ)=(x:ℤ) := by omega
      rw [show t-P+P=t by omega, heq] at hmove
      obtain ⟨s,y,hy,hs,hb,hz,hst,hyx,hm⟩ :=
        ih (t-P) (by omega) (x-P) hxp (by omega)
      exact ⟨s,y,hy,hs,hb,by omega,by omega,by omega,hmove.trans hm⟩

theorem assemble
    (band : ∀ k : ℕ, let P : ℕ := 8*2^k
                       ∀ (i j : ℤ), |j| < i → (k=0 ∨ i≤|j|+(P:ℤ)) →
                         cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j) :
    ∀ k : ℕ, let P : ℕ := 8*2^k
             ∀ (i j : ℤ), |j| < i →
               cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j := by
  intro k
  induction k with
  | zero => exact fun i j h => band 0 i j h (Or.inl rfl)
  | succ k ih =>
    dsimp only at ih ⊢
    intro i j h
    let Q := 8*2^k
    have hscale : 8*2^(k+1)=Q+Q := by simp only [Q,pow_succ]; omega
    by_cases inner : i≤|j|+((8*2^(k+1) : ℕ):ℤ)
    · exact band (k+1) i j h (Or.inr inner)
    · rw [hscale] at inner ⊢
      have step₁ := propagate Q ih (2*(Q+Q)) (by omega) i j (by omega)
      have step₂ := propagate Q ih (2*(Q+Q)+Q) (by omega) (i+(Q:ℤ)) j (by omega)
      rw [show 2*(Q+Q)+(Q+Q)=(2*(Q+Q)+Q)+Q by omega,
          show i+((Q+Q:ℕ):ℤ)=(i+(Q:ℤ))+(Q:ℤ) by omega]
      exact step₂.trans step₁

end A279142Dyadic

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


namespace OMA.R_oeis_a279142_R2

open OMA.S_oeis_a279142

private theorem background (t : ℕ) (i j : ℤ) (h : t < i.natAbs+j.natAbs) :
    cell 137 t i j = decide (t%2=1) := by
  induction t generalizing i j with
  | zero =>
    have h0 : ¬(i=0 ∧ j=0) := by omega
    simp [cell,h0]
  | succ t ih =>
    simp only [cell,ih i j (by omega),ih (i+1) j (by omega),ih (i-1) j (by omega),
      ih i (j+1) (by omega),ih i (j-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp only [h,show (t+1)%2=1 by omega]
      decide
    · simp only [h,show (t+1)%2=0 by omega]
      decide

/-- At each dyadic scale only one pair of stages, on a finite triangle, is compared. -/
def H1 : Prop := ∀ k : ℕ, let P : ℕ := 16*2^k
  ∀ i j : ℤ, |j| < i → i≤|j|+(P:ℤ) → i.natAbs+j.natAbs ≤ 2*P →
    cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j

/-- One dark residue on the row above the axis, for a linearly bounded range of stages per depth. -/
def H2 : Prop := ∀ t x : ℕ, 2 ≤ x → x+11 ≤ t → t < 3*(t-x+1) →
  (x+8*t)%24=23 → cell 137 t x 1=false

/-- At odd stages the five required lit residues use the same bounded range. -/
def H3 : Prop := ∀ t x : ℕ, 2 ≤ x → x+11 ≤ t → t < 3*(t-x+1) → t%2=1 →
  ((x+8*t)%24=1 ∨ x%8=3 ∨ (x+8*t)%24=21) → cell 137 t x 1=true

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a279142.main := by
  intro seam dark lit
  have whole : ∀ k : ℕ, let P : ℕ := 8*2^k
                         ∀ i j : ℤ, |j| < i →
                           cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j := by
    apply A279142Dyadic.assemble
    intro k
    cases k with
    | zero =>
      dsimp only
      intro i j hj _
      exact A279142Front.base i j hj
    | succ k =>
      dsimp only
      intro i j hj band
      have hk : 8*2^(k+1) = 16*2^k := by rw [pow_succ]; omega
      rw [hk] at band ⊢
      have bi : i≤|j|+((16*2^k : ℕ):ℤ) := by rcases band with e | e <;> omega
      by_cases h : i.natAbs+j.natAbs ≤ 2*(16*2^k)
      · exact seam k i j hj bi h
      · have hi : 0 ≤ i := le_trans (abs_nonneg j) hj.le
        let P : ℕ := 16*2^k
        change cell 137 (2*P+P) (i+(P:ℤ)) j = cell 137 (2*P) i j
        have out : 2*P < i.natAbs+j.natAbs := Nat.lt_of_not_ge h
        have out' : 2*P+P < (i+(P:ℤ)).natAbs+j.natAbs := by
          rw [Int.natAbs_add_of_nonneg hi (Int.natCast_nonneg P),Int.natAbs_natCast]
          omega
        rw [background _ _ _ out', background _ _ _ out]
        rw [decide_eq_decide]
        dsimp [P]
        omega
  suffices h : _ ∧ _ from arithmetic_of_patterns h.1 h.2
  apply A279142Axis.axis_patterns
  · intro t x hx hd hr
    obtain ⟨s,y,hy,hs,hb,hr',_,_,eq⟩ :=
      A279142Dyadic.compress whole t x (t-x) (by omega) hx (by omega)
    exact eq.trans (dark s y hy (by omega) (by omega) (hr'.trans hr))
  · intro t x hx hd hp hr
    obtain ⟨s,y,hy,hs,hb,hr',hp',_,eq⟩ :=
      A279142Dyadic.compress whole t x (t-x) (by omega) hx (by omega)
    exact eq.trans (lit s y hy (by omega) (by omega) (hp'.trans hp) (by omega))

end OMA.R_oeis_a279142_R2
