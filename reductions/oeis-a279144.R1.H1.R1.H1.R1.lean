import OMAReductions.R_oeis_a279144_R1_H1_R1

/-!
Rule 137.  Reduction of oeis-a279144.R1.H1.R1.H1 by @manolosake.

The proof calculates the whole strip of rows 0 through 4 by induction.
The first four columns are exceptional. After them the strip has spatial
period 16 at any fixed depth t-x, with six depth phases. Only two kinds
of input are needed from row 5. At odd columns the exterior is irrelevant
except at x = 9, 17, ... once every six generations.

The moving-front certificate, reflection lemmas and table validation below
are adapted from @nodex0's parent reduction, which credits @thehalvo
(notes 574379, 575601, 575628 and 575640).
-/
namespace OMA.R_oeis_a279144_R1_H1_R1_H1_R1

open OMA.S_oeis_a279144

/-- Dark exterior cells next to the even columns. -/
def H1 : Prop := ∀ t x : ℕ, x % 2 = 0 → x + 16 ≤ t → cell 137 t (x : ℤ) 5 = false

/-- At the sparse holes in the interior blocking pattern the exterior supplies light. -/
def H2 : Prop := ∀ t x : ℕ, 9 ≤ x → x % 8 = 1 → x + 16 ≤ t → (t-x) % 6 = 0 →
    cell 137 t (x : ℤ) 5 = true

section Strip

set_option maxHeartbeats 2400000 in
theorem rowFour (darkRow : H1) (litRow : H2) :
    ∀ t x : ℕ, x+15 ≤ t → cell 137 (t+2) x 4 = cell 137 t x 4 := by
  -- Moving front

  let update (c e w n s : Bool) : Bool :=
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

  have reflectY (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
    induction t generalizing i j with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell, show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega, ih]
      congr 1
      omega

  have reflectX (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
    induction t generalizing i j with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell, show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega, ih]
      congr 1
      omega

  let phase (t : ℕ) : ℕ := if t < 25 then t else 25 + (t - 25) % 32

  let nextPhase (p : ℕ) : ℕ := if p = 56 then 25 else p + 1

  have phase_lt (t : ℕ) : phase t < 57 := by unfold phase; split <;> omega

  have phase_succ (t : ℕ) : phase (t + 1) = nextPhase (phase t) := by
    unfold phase nextPhase
    split <;> split <;> split <;> omega

  let masks : Array ℕ := #[
    0x1,
    0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007f0000fc0001f00003c0000600000000000,
    0x10000000000500000000001,
    0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007e0000f00001a0000000000200000000000,
    0x100000000001000000000150000000000100000000001,
    0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007fe000ff0001fe0003f00006a0000000000a0000300000600000000000,
    0x1000000000050000080001100002000055000020000110000080000500000000001,
    0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07ffe00fff001ffa003fc0007e8000f10001a200000000022000010000080000000000200000000000,
    0x1000000000010000000000500000c000110000200015d0000200001100000c000050000000000100000000001,
    0xfffffdfffff3ffffc7fffe0ffff01fffe03fff007ffa00ffc401fea003f14006aa000050000aa0003140006a0000c40001a0000300000600000000000,
    0x100000000005000008000010000000000400000000110000200005410002000011000000000004000000000010000080000500000000001,
    0xfffff1ffffa3fffc07fff80ffff01fffa03ffc407eeb00f11c01a2e0000700022e00011c000eb0003c40007a0000f0000180000000000200000000000,
    0x1500000c000050000000010500000000151000200015d500020000151000000001050000000000500000c000150000000000100000000001,
    0xffff05fffea3fffc47fefa0ff1c01feaa03f01006aaa00050000aaa003010006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
    0x10400002000505000880011510020000541500200001151000880005050000200010400000000054000020000110000080000500000000001,
    0xfff1c5ffae23fc1407e88a0f10101a2aa000700022aa0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
    0x220005450008800115100220015d55002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
    0xffc041fe88a3f10106aa2a0050000aa2a0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
    0x88011151020200541d502020011151000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
    0xf11011a2eaa00750022eaa0110100e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
    0x208015d4150208001555100088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
    0x50700aa8aa3000106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
    0x200a011575108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
    0x10141088a8a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
    0x88080555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
    0xc00041a0a223071046be8a01fc140ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
    0x3a220141140800805005400002810015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
    0xf151058be8b01fc042ffa001ff000ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
    0x82089500550200381405500028010045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
    0x1dc10a3faa307c106be0a01fc400fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
    0x22220115051080b805044500008010455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
    0x1015108a8aa01c5402fb8a01c4000a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
    0x8880050505022a8010555008a0c055d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
    0xc14141a200a314004688aa0c05141a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
    0x23e80107540088000541400202801155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
    0xf14005e8aab3c07047a2a00f10001e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
    0x8208055550022380115500088000545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
    0xfc0011fa22a3f10107e88a0fc0401fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
    0x22000115100088000545000220001150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
    0xff1011fe88a3fc0407fa220ff1001fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
    0x880005450002200011500008c0005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
    0xffc041ffa223ff1047fe8a0ffc141ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
    0x220001140000800005400002800015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
    0xfff105ffe8b3ffc047ffa00fff001ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
    0x88000550000380005500028000045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
    0xfffc11fffaa3ffc107fe0a0ffc401fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
    0x20000051000b800044500008000455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
    0xfff511ff8aa3fc5407fb8a0fc4001a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
    0x80001505002a8004555008a0c155d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
    0xff0141fa00a3c4004688aa0005140a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
    0x3e80047540088005541402202811155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
    0xfc4005a8aab000704222a00110000e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
    0x88209555550222381515500088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
    0x10a222a3010106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
    0x2222011515108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
    0x1010108888a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
    0x88880555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001]

  let entry (p : ℕ) (d j : ℤ) : Bool :=
    if d < (j.natAbs : ℤ) then decide (p % 2 = 1)
    else (masks[p]?.getD 0).testBit (22 * d.toNat + j.natAbs)

  have tableInitial : ∀ d : Fin 22, ∀ j : Fin 22,
      entry 0 (d.val : ℤ) (j.val : ℤ) = decide (d.val = 0 ∧ j.val = 0) := by decide +kernel

  have tableStep : ∀ q : Fin 57, ∀ d : Fin 22, ∀ j : Fin 22,
      entry (nextPhase q.val) (d.val : ℤ) (j.val : ℤ) =
        update (entry q.val (d.val-1 : ℤ) j.val) (entry q.val (d.val-2 : ℤ) j.val)
          (entry q.val d.val j.val) (entry q.val (d.val-1 : ℤ) (j.val+1 : ℤ))
          (entry q.val (d.val-1 : ℤ) (j.val-1 : ℤ)) := by decide +kernel

  have entry_neg (q : ℕ) (d j : ℤ) : entry q d (-j) = entry q d j := by simp [entry]

  let LocalStep (q : ℕ) (d j : ℤ) : Prop :=
    entry (nextPhase q) d j = update (entry q (d-1) j) (entry q (d-2) j)
      (entry q d j) (entry q (d-1) (j+1)) (entry q (d-1) (j-1))

  have flipStep (q : ℕ) (d j : ℤ) : LocalStep q d (-j) ↔ LocalStep q d j := by
    have swap (a b c e f : Bool) : update a b c e f = update a b c f e := by
      unfold update
      congr 1
      omega
    simp only [LocalStep, show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega, entry_neg]
    rw [swap _ _ _ (entry q (d-1) (j-1))]

  have localStep (q : ℕ) (hq : q < 57) (d j : ℤ) (hd : d ≤ 21) : LocalStep q d j := by
    by_cases hout : d < (j.natAbs : ℤ)
    · have h1 : d-1 < (j.natAbs : ℤ) := by omega
      have h2 : d-2 < (j.natAbs : ℤ) := by omega
      have hp : d-1 < ((j+1).natAbs : ℤ) := by omega
      have hm : d-1 < ((j-1).natAbs : ℤ) := by omega
      have parity : nextPhase q % 2 = (q+1) % 2 := by unfold nextPhase; split <;> omega
      simp only [LocalStep, entry, if_pos hout, if_pos h1, if_pos h2, if_pos hp, if_pos hm, parity]
      by_cases h : q % 2 = 1
      · simp only [h, decide_true, show (q+1)%2 ≠ 1 by omega, decide_false]; decide
      · simp only [h, decide_false, show (q+1)%2 = 1 by omega, decide_true]; decide
    · have hpos (y : ℤ) (hy : 0 ≤ y) (hyd : y ≤ d) : LocalStep q d y := by
        have tab := tableStep ⟨q,hq⟩ ⟨d.toNat,by omega⟩ ⟨y.toNat,by omega⟩
        simpa only [LocalStep, show (d.toNat : ℤ) = d by omega, show (y.toNat : ℤ) = y by omega]
          using tab
      by_cases hy : 0 ≤ j
      · exact hpos j hy (by omega)
      · exact (flipStep q d j).mp (hpos (-j) (by omega) (by omega))

  have entryZero (d j : ℤ) (hd : d ≤ 21) : entry 0 d j = decide (d = 0 ∧ j = 0) := by
    by_cases hout : d < (j.natAbs : ℤ)
    · have h : ¬ (d = 0 ∧ j = 0) := by omega
      simp only [entry, if_pos hout, h, decide_false]; rfl
    · have h0 := tableInitial ⟨d.toNat,by omega⟩ ⟨j.natAbs,by omega⟩
      have e : (d.toNat : ℤ) = d := by omega
      have hj : entry 0 d (j.natAbs : ℤ) = entry 0 d j := by simp only [entry, Int.natAbs_natCast]
      have he : (d.toNat = 0 ∧ j.natAbs = 0) ↔ (d=0 ∧ j=0) := by omega
      simpa only [e,hj,he] using h0

  let position (t : ℕ) (d j : ℤ) : Bool := cell 137 t ((t : ℤ)-d) j

  have position_succ (t : ℕ) (d j : ℤ) :
      position (t+1) d j = update (position t (d-1) j) (position t (d-2) j)
        (position t d j) (position t (d-1) (j+1)) (position t (d-1) (j-1)) := by
    simp only [position, cell, update, Nat.cast_succ, show (t : ℤ)+1-d = t-(d-1) by omega,
      show (t : ℤ)-(d-1)+1 = t-(d-2) by omega, show (t : ℤ)-(d-1)-1 = t-d by omega]

  /- The half plane at depth at most 21 behind the right tip, read off the table. -/
  have front (t : ℕ) (d j : ℤ) (hd : d ≤ 21) :
      position t d j = entry (phase t) d j := by
    induction t generalizing d j with
    | zero =>
      rw [show phase 0 = 0 by decide, entryZero d j hd]
      simp [position, cell]
    | succ t ih =>
      rw [position_succ, ih (d-1) j (by omega), ih (d-2) j (by omega), ih d j hd,
        ih (d-1) (j+1) (by omega), ih (d-1) (j-1) (by omega), phase_succ]
      exact (localStep (phase t) (phase_lt t) d j hd).symm

  -- Interior phases

  /- One six-bit word for each column. The bit index is depth modulo six. -/
  let tile : Array (Array ℕ) := #[
    #[21,0,21,0,21,0,27,36,54,0,21,0,21,0,27,36,54,0,21,0],
    #[0,21,0,21,0,21,0,45,0,54,0,21,0,21,0,45,0,54,0,21],
    #[21,0,42,0,21,0,21,0,45,18,27,0,21,0,21,0,45,18,27,0],
    #[0,21,0,21,0,42,0,21,0,54,0,21,0,21,0,21,0,54,0,21],
    #[21,0,21,0,42,0,21,0,21,0,21,0,42,0,21,0,21,0,21,0]]

  let col (x : ℕ) := if x < 4 then x else 4 + (x-4)%16
  let pat (x d y : ℕ) : Bool :=
    (((tile[y]?).getD #[])[col x]?.getD 0).testBit (d%6)

  have seedTable : ∀ q : Fin 57, ∀ a : Fin 2, ∀ j : Fin 5,
      15 + a.val ≤ q.val →
      entry q.val (↑(15+a.val : ℕ)) j.val = pat (q.val-(15+a.val)) (15+a.val) j.val := by
    decide +kernel

  have seed (t x y : ℕ) (hy : y ≤ 4) (hl : x+15 ≤ t) (hu : t ≤ x+16) :
      cell 137 t x y = pat x (t-x) y := by
    have hq : t-x ≤ phase t := by unfold phase; split <;> omega
    have tab := seedTable ⟨phase t,phase_lt t⟩ ⟨t-x-15,by omega⟩ ⟨y,by omega⟩ (by dsimp; omega)
    simp only [show 15+(t-x-15) = t-x by omega] at tab
    have hc : col (phase t-(t-x)) = col x := by unfold phase col; split_ifs <;> omega
    have hv := front t (↑(t-x : ℕ)) (↑y) (by omega)
    unfold position at hv
    rw [show (t:ℤ)-↑(t-x : ℕ) = x by omega, tab] at hv
    unfold pat at hv ⊢
    rw [hc] at hv
    exact hv

  let back (x : ℕ) := if x = 0 then 1 else x-1
  let side (x d : ℕ) := if x = 0 then d+5 else d+1

  have transitions : ∀ i : Fin 21, ∀ r : Fin 6, ∀ j : Fin 5, ∀ b : Bool,
      (i.val%2 = 0 → b = false) →
      (9 ≤ i.val → i.val%8 = 1 → r.val = 0 → b = true) →
      pat i.val (r.val+1) j.val =
        update (pat i.val r.val j.val) (pat (i.val+1) (r.val+5) j.val)
          (pat (back i.val) (side i.val r.val) j.val)
          (if j.val = 4 then b else pat i.val r.val (j.val+1))
          (pat i.val r.val (back j.val)) := by
    decide +kernel

  have twoTable : ∀ i : Fin 20, ∀ r : Fin 6,
      pat i.val (r.val+2) 4 = pat i.val r.val 4 := by decide +kernel

  have pat_eq {x x' d d' : ℕ} (y : ℕ) (hx : col x = col x') (hd : d%6 = d'%6) :
      pat x d y = pat x' d' y := by unfold pat; rw [hx,hd]

  have propagate (t x y : ℕ) (hy : y ≤ 4) (h : x+16 ≤ t)
      (b : Bool) (he : x%2 = 0 → b = false)
      (ho : 9 ≤ x → x%8 = 1 → (t-x)%6 = 0 → b = true) :
      pat x (t+1-x) y =
        update (pat x (t-x) y) (pat (x+1) (t-(x+1)) y)
          (pat (back x) (t-back x) y)
          (if y = 4 then b else pat x (t-x) (y+1))
          (pat x (t-x) (back y)) := by
    let i := if x < 5 then x else 5+(x-5)%16
    have hi : i < 21 := by unfold i; split <;> omega
    have hi8 : i%8 = x%8 := by unfold i; split <;> omega
    have hc : col i = col x := by unfold col i; split_ifs <;> omega
    have hr : col (i+1) = col (x+1) := by unfold col i; split_ifs <;> omega
    have hl : col (back i) = col (back x) := by unfold back col i; split_ifs <;> omega
    have hz : i = 0 ↔ x = 0 := by unfold i; split <;> omega
    have hi' : i ≤ x := by unfold i; split <;> omega
    have k := transitions ⟨i,hi⟩ ⟨(t-x)%6,by omega⟩ ⟨y,by omega⟩ b
      (fun hx => he (by dsimp at hx; omega))
      (fun h₁ h₂ h₃ => ho (by dsimp at h₁; omega) (by dsimp at h₂; omega) h₃)
    dsimp only at k
    have hside : side i ((t-x)%6)%6 = (t-back x)%6 := by
      unfold side back; split_ifs <;> omega
    rw [pat_eq y hc (show ((t-x)%6+1)%6 = (t+1-x)%6 by omega),
        pat_eq y hc (show ((t-x)%6)%6 = (t-x)%6 by omega),
        pat_eq y hr (show ((t-x)%6+5)%6 = (t-(x+1))%6 by omega),
        pat_eq y hl hside,
        pat_eq (y+1) hc (show ((t-x)%6)%6 = (t-x)%6 by omega),
        pat_eq (back y) hc (show ((t-x)%6)%6 = (t-x)%6 by omega)] at k
    exact k

  have advance (t x y : ℕ) :
      cell 137 (t+1) x y =
        update (cell 137 t x y) (cell 137 t (↑(x+1 : ℕ)) y)
          (cell 137 t (back x) y) (cell 137 t x (↑(y+1 : ℕ))) (cell 137 t x (back y)) := by
    have hw : cell 137 t ((x:ℤ)-1) y = cell 137 t (back x) y := by
      cases x with
      | zero => exact reflectX t 1 y
      | succ x => rw [show ((x+1:ℕ):ℤ)-1 = (back (x+1):ℤ) by simp [back]]
    have hs : cell 137 t x ((y:ℤ)-1) = cell 137 t x (back y) := by
      cases y with
      | zero => exact reflectY t x 1
      | succ y => rw [show ((y+1:ℕ):ℤ)-1 = (back (y+1):ℤ) by simp [back]]
    simp only [cell,update,Nat.cast_succ,hw,hs]

  have strip (dark : H1) (lit : H2) (t x y : ℕ) (hy : y ≤ 4) (hd : x+15 ≤ t) :
      cell 137 t x y = pat x (t-x) y := by
    induction t generalizing x y with
    | zero => omega
    | succ t ih =>
      by_cases h : t+1 ≤ x+16
      · exact seed _ _ _ hy hd h
      have hx : x+16 ≤ t := by omega
      have hw : back x+15 ≤ t := by unfold back; split <;> omega
      have hs : back y ≤ 4 := by unfold back; split <;> omega
      have hn : cell 137 t x (↑(y+1 : ℕ)) =
          if y = 4 then cell 137 t x 5 else pat x (t-x) (y+1) := by
        split
        · subst y; rfl
        · exact ih x (y+1) (by omega) (by omega)
      rw [advance, ih x y hy (by omega), ih (x+1) y hy (by omega),
          ih (back x) y hy hw, hn, ih x (back y) hs (by omega)]
      exact (propagate t x y hy hx (cell 137 t x 5)
        (fun e => dark t x e hx) (fun a b c => lit t x a b hx c)).symm

  -- Row four has period two.
  intro t x h
  change cell 137 (t+2) x (↑(4 : ℕ)) = cell 137 t x (↑(4 : ℕ))
  rw [strip darkRow litRow (t+2) x 4 (by decide) (by omega), strip darkRow litRow t x 4 (by decide) h]
  have hc : col x < 20 := by unfold col; split <;> omega
  have he : col (col x) = col x := by unfold col; split_ifs <;> omega
  have a := twoTable ⟨col x,hc⟩ ⟨(t-x)%6,by omega⟩
  exact (pat_eq 4 he (show ((t-x)%6+2)%6 = (t+2-x)%6 by omega)).symm.trans
    (a.trans (pat_eq 4 he (show ((t-x)%6)%6 = (t-x)%6 by omega)))

end Strip

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H1_R1.H1 := by
  intro dark lit t x _ h
  exact rowFour dark lit t x h

end OMA.R_oeis_a279144_R1_H1_R1_H1_R1
