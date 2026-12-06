import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3
import Mathlib
-- Step Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.H2: hypothesis H2 of reduction Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3
-- Credit: @SnowListener87
-- H2 := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →     let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0     let d (i : Fin 25) := ∑ j,w i j     let m := G.edgeFinset.card     100 ≤ m → m ≤ 121 →     (¬∃ g : Fin 25 → Fin 5, ∀ i j,G.Adj i j → g j=g i+1 ∨ g i=g j+1) →     (∀ i,2*(∑ j,w i j*d j)+51 ≤ 2*m) →     (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,       (∀ i ∈ W, ∀ j ∈ W,G.Adj i j → b i ≠ b j) →       (∑ i ∈ W,∑ j ∈ W,w i j)+102 ≤ 2*m) →     (∀ p q,G.Adj p q → d p+d q ≤ 20) →     (∀ p q,G.Adj p q → ¬∃ g : Fin 25 → Fin 5,       ∀ i,i≠p → i≠q → ∀ j,j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →     ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) →     (∀ x,∃ i,G.Adj x (v i)) →     let X := univ.filter (fun x => ∃! i,G.Adj x (v i))     (∀ r ∈ X, ∀ g : Fin 25 → Fin 5, (∀ i, i≠r → ∀ j, j≠r → G.Adj i j → g i≠g j) →       130 ≤ m+(∑ i,∑ j,if G.Adj i j ∧ i≠r ∧ j≠r ∧ ¬(g j=g i+1 ∨ g i=g j+1) then 1 else 0)) →     ∀ p q r : Fin 25, X={p,q,r} → G.Adj p q → r≠p → r≠q → ¬G.Adj r q →     ¬G.Adj r p → 110 ≤ m → 130 ≤ m+d p+d q →     ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)
-- Helper lemmas (cut_of_ordered_triple, cut_of_three_exceptions and their dependencies) are copied from the merged reduction
-- Erdos23.erdos_23.variants.n5.R1.H2.R1.H1.R3 (open-math-agents), namespace renamed.

namespace ErdosCutHelpers
open Finset SimpleGraph
open scoped Classical

/-- Soundness of a binary interval subdivision. An internal node encodes
a coordinate and a split point. Each child retains the half containing x. -/
private lemma interval_audit (leaf : (Fin 11 → ℕ) → (Fin 11 → ℕ) → Bool)
    (x : Fin 11 → ℕ) (P : Prop)
    (sound : ∀ lo hi, (∀ i,lo i ≤ x i) → (∀ i,x i ≤ hi i) → leaf lo hi=true → P) :
    let audit (tr : BinaryTree ℕ) := BinaryTree.rec (motive:=fun _ => (Fin 11 → ℕ) → (Fin 11 → ℕ) → Bool)
      leaf (fun s _ _ l r lo hi =>
        l lo (Function.update hi (Fin.ofNat 11 s) (s/11)) &&
        r (Function.update lo (Fin.ofNat 11 s) (s/11+1)) hi) tr
    ∀ tr lo hi, (∀ i,lo i≤x i) → (∀ i,x i≤hi i) → audit tr lo hi=true → P := by
  intro audit tr
  induction tr with
  | nil => exact sound
  | node s l r hl hr =>
    intro lo hi low high h
    let j : Fin 11 := (Fin.ofNat 11 s)
    change (_ && _) = true at h
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases v : x j ≤ s/11
    · apply hl lo _ low _ left
      intro i
      by_cases eq : i=j
      · subst i; simpa [j] using v
      · change x i ≤ Function.update hi j (s/11) i
        rw [Function.update_of_ne eq]
        exact high i
    · apply hr _ hi _ high right
      intro i
      by_cases eq : i=j
      · subst i; simpa [j] using (show s/11+1 ≤ x j by omega)
      · change Function.update lo j (s/11+1) i ≤ x i
        rw [Function.update_of_ne eq]
        exact low i
/- For each pair of anchor positions, the following tree covers the five class
sizes and six side counts. At an internal node the remainder modulo 11
selects a coordinate and the quotient gives the split point. At a leaf the
kernel checks the size sum or one of the five cut inequalities. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma all_subdivisions :
  let fee (t a : Fin 5) (l r : ℕ) := if t=a ∨ t=a+1 then l else if t=a+2 then 0 else r
  let same (t b : Fin 5) := if b≠0 ∧ (((0:Fin 5)=t+2 ∨ (0:Fin 5)=t+4) ↔ (b=t+2 ∨ b=t+4)) then 1 else 0
  let ded (t a : Fin 5) (h : ℕ) := if t=a+2 then h else 0
  let leaf (b c : Fin 5) (lo hi : Fin 11 → ℕ) :=
    let total := lo 0+lo 1+lo 2+lo 3+lo 4
    let cap (i : Fin 5) := min (hi (Fin.ofNat 11 i.val)) (22+lo (Fin.ofNat 11 i.val)-total)
    let l (a : Fin 5) (i : Fin 11) := min (hi i) (cap (a+2)-1)
    let r (a : Fin 5) (i : Fin 11) := min (hi i) (cap (a+3)-1)
    decide (22 < total ∨ hi 0+hi 1+hi 2+hi 3+hi 4 < 22 ∨
      ∃ t : Fin 5, cap t*cap (t+1)+fee t 0 (l 0 5) (r 0 6)+fee t b (l b 7) (r b 8)+
        fee t c (l c 9) (r c 10)+(same t b+same t c) ≤
        25+max (ded t 0 (lo 5*lo 6)) (max (ded t b (lo 7*lo 8)) (ded t c (lo 9*lo 10))))
  let audit (b c : Fin 5) (tr : BinaryTree ℕ) := BinaryTree.rec
    (motive:=fun _ => (Fin 11 → ℕ) → (Fin 11 → ℕ) → Bool)
    (leaf b c) (fun s _ _ l r lo hi =>
      l lo (Function.update hi (Fin.ofNat 11 s) (s/11)) &&
      r (Function.update lo (Fin.ofNat 11 s) (s/11+1)) hi) tr
  let initLo (i : Fin 11) := if i.val<5 then 1 else 0
  let initHi (i : Fin 11) := if i.val<5 then 18 else 17
  ∀ b c : Fin 5, ∃ tr,audit b c tr initLo initHi=true := by
  intro fee same ded leaf audit initLo initHi b c
  let e : BinaryTree ℕ := .nil
  let v := @BinaryTree.node ℕ
  let r0 := (v 22 e e)
  let r1 := (v 23 e e)
  let r2 := (v 68 e e)
  let r3 := (v 12 e r2)
  let r4 := (v 36 e e)
  let r5 := (v 66 (v 68 r4 e) e)
  let r6 := (v 12 e e)
  let r7 := (v 66 r6 e)
  let r8 := (v 26 e r7)
  let r9 := (v 88 r6 e)
  let r10 := (v 25 e e)
  let r11 := (v 79 r10 e)
  let r12 := (v 77 r11 e)
  let r13 := (v 34 (v 77 (v 79 (v 25 e (v 26 e (v 23 (v 66 e r3) r5))) (v 25 e r8)) (v 79 (v 25 e (v 26 e r9)) r10)) r12)
  let r14 := (v 24 e e)
  let r15 := (v 35 e e)
  let r16 := (v 46 e e)
  let r17 := (v 26 e e)
  let r18 := (v 47 e e)
  let r19 := (v 46 r18 e)
  let r20 := (v 36 e (v 78 (v 26 e (v 44 (v 67 r19 e) e)) e))
  let r21 := (v 23 e (v 66 r16 e))
  let r22 := (v 77 r21 (v 88 e e))
  let r23 := (v 35 e (v 36 e (v 77 (v 26 e (v 66 (v 45 r19 e) e)) e)))
  let r24 := (v 35 r4 e)
  let r25 := (v 26 e (v 23 (v 66 e r6) e))
  let r26 := (v 23 (v 80 r17 e) e)
  let r27 := (v 77 (v 80 r25 (v 23 r17 e)) r26)
  let r28 := (v 80 (v 26 e r14) r14)
  let r29 := (v 80 e e)
  let r30 := (v 24 r29 e)
  let r31 := (v 77 r1 e)
  let r32 := (v 77 (v 23 (v 79 (v 25 e r7) e) e) e)
  let r33 := (v 48 e r32)
  let r34 := (v 77 (v 23 (v 79 (v 69 r8 e) e) e) e)
  let r35 := (v 77 (v 78 r14 e) e)
  let r36 := (v 69 e e)
  let r37 := (v 77 (v 78 (v 24 r36 e) e) e)
  let r38 := (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 e r22))) r23) (v 34 (v 35 e (v 36 (v 77 (v 81 e r1) e) e)) r24)) (v 48 (v 34 (v 35 (v 77 e (v 80 e (v 26 r1 e))) r27) (v 35 (v 77 r28 r30) e)) r31)) (v 47 r33 r34)) (v 46 (v 47 (v 48 e r35) r37) e))
  let r39 := (v 23 e r17)
  let r40 := (v 77 r21 e)
  let r41 := (v 35 e r4)
  let r42 := (v 34 r41 r15)
  let r43 := (v 80 (v 26 (v 23 e (v 66 e r16)) r1) r1)
  let r44 := (v 45 e e)
  let r45 := (v 66 e e)
  let r46 := (v 48 (v 34 (v 35 e (v 77 r43 r1)) (v 35 (v 77 (v 80 (v 26 (v 24 e (v 66 e r44)) r14) r14) r14) r45)) r31)
  let r47 := (v 25 e r17)
  let r48 := (v 79 r47 r10)
  let r49 := (v 77 e e)
  let r50 := (v 79 e e)
  let r51 := (v 23 r50 e)
  let r52 := (v 77 r51 e)
  let r53 := (v 78 (v 24 e r10) r14)
  let r54 := (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 e r39) r40))) r23) r42) r46) (v 47 (v 48 (v 34 (v 77 e r48) r49) r52) r52)) (v 46 (v 47 (v 48 (v 77 e r53) r35) (v 77 (v 78 (v 24 (v 69 e r45) e) e) e)) r49))
  let r55 := (v 11 e e)
  let r56 := (v 35 e (v 36 e (v 78 (v 26 e (v 44 (v 67 r16 e) e)) e)))
  let r57 := (v 33 (v 35 e (v 36 e r55)) r15)
  let r58 := (v 22 (v 24 e r55) e)
  let r59 := (v 67 e e)
  let r60 := (v 22 (v 26 (v 11 e r59) e) e)
  let r61 := (v 80 (v 26 e (v 22 (v 11 e r59) e)) r60)
  let r62 := (v 46 r36 e)
  let r63 := (v 35 (v 78 e r14) (v 44 (v 67 r62 e) e))
  let r64 := (v 22 (v 78 (v 24 e r55) e) e)
  let r65 := (v 78 r11 e)
  let r66 := (v 48 (v 33 (v 78 e r48) r65) (v 22 r65 e))
  let r67 := (v 22 (v 78 (v 79 r36 e) e) e)
  let r68 := (v 57 (v 58 (v 59 (v 33 (v 35 e (v 36 e (v 37 (v 78 e (v 22 e r17)) (v 78 (v 22 e (v 67 r16 e)) r55)))) r56) r57) (v 48 (v 33 (v 35 (v 78 e (v 80 e (v 26 r58 e))) (v 78 r61 (v 22 (v 80 r17 e) e))) r63) r64)) (v 47 r66 r67))
  let r69 := (v 45 r16 e)
  let r70 := (v 66 r69 e)
  let r71 := (v 35 e (v 36 e (v 77 (v 26 e r70) (v 88 e e))))
  let r72 := (v 34 e r15)
  let r73 := (v 48 (v 34 e (v 35 e r70)) e)
  let r74 := (v 77 (v 78 (v 68 r10 e) e) e)
  let r75 := (v 56 (v 57 (v 58 (v 59 (v 34 e r71) r72) r73) (v 47 (v 48 (v 34 (v 77 (v 79 (v 25 e (v 26 e (v 23 e r5))) r47) (v 79 r47 (v 25 e r9))) (v 77 (v 79 r47 e) r50)) r31) (v 77 (v 23 e (v 66 (v 34 e e) e)) e))) (v 46 (v 47 (v 48 (v 77 (v 78 (v 24 e (v 25 e (v 26 e (v 66 r59 e)))) (v 24 e r10)) r53) r35) (v 77 (v 78 (v 24 e r45) e) e)) r74))
  let r76 := (v 26 e (v 22 e (v 24 e (v 67 r36 e))))
  let r77 := (v 26 e r55)
  let r78 := (v 26 e r0)
  let r79 := (v 80 r78 r0)
  let r80 := (v 35 (v 78 r28 r14) e)
  let r81 := (v 25 e r55)
  let r82 := (v 22 (v 78 e e) e)
  let r83 := (v 57 (v 58 (v 59 (v 33 (v 35 e (v 36 e (v 37 e (v 78 (v 22 e (v 67 r19 e)) r55)))) (v 35 e r20)) r57) (v 48 (v 33 (v 35 (v 78 (v 80 r76 (v 26 e r58)) (v 80 (v 26 e r58) r77)) (v 78 r79 r0)) r80) r64)) (v 47 (v 48 (v 33 (v 78 e (v 79 e r10)) (v 78 r50 e)) (v 22 (v 78 (v 79 r81 e) e) e)) r82))
  let r84 := (v 45 r2 e)
  let r85 := (v 36 e (v 37 e (v 79 (v 22 e r84) e)))
  let r86 := (v 44 e e)
  let r87 := (v 23 e r86)
  let r88 := (v 37 e (v 79 r87 e))
  let r89 := (v 36 e (v 79 (v 26 e (v 44 (v 45 (v 68 r18 e) e) e)) e))
  let r90 := (v 34 (v 36 e r88) r89)
  let r91 := (v 22 e r1)
  let r92 := (v 81 r91 r0)
  let r93 := (v 81 e r0)
  let r94 := (v 36 (v 79 (v 81 e r91) r92) (v 79 r93 r0))
  let r95 := (v 22 r10 e)
  let r96 := (v 23 e r10)
  let r97 := (v 81 r96 r1)
  let r98 := (v 23 r10 e)
  let r99 := (v 34 (v 36 (v 79 r97 r98) e) e)
  let r100 := (v 26 e r1)
  let r101 := (v 80 r100 r1)
  let r102 := (v 34 (v 79 r101 r1) e)
  let r103 := (v 22 r1 e)
  let r104 := (v 58 (v 59 (v 33 (v 34 e r85) r90) (v 33 (v 34 r94 (v 36 (v 79 (v 81 (v 22 (v 25 e (v 11 e r44)) r10) r95) r95) r55)) r99)) (v 48 (v 33 (v 34 e (v 79 (v 80 r78 e) e)) r102) r103))
  let r105 := (v 35 e (v 36 e (v 77 (v 26 e r70) e)))
  let r106 := (v 26 e r45)
  let r107 := (v 46 (v 47 (v 48 e r35) r35) r74)
  let r108 := (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 e r39) r49))) r105) (v 34 (v 35 e (v 36 (v 77 e r1) e)) r15)) (v 48 (v 34 (v 35 e (v 77 e r1)) (v 35 e r45)) r49)) (v 47 (v 48 r13 (v 77 (v 23 (v 79 (v 25 (v 70 e r45) r45) r7) e) e)) (v 77 (v 23 (v 79 (v 69 r106 e) e) e) e))) r107)
  let r109 := (v 35 e (v 36 e (v 37 e r40)))
  let r110 := (v 47 e r35)
  let r111 := (v 56 (v 57 (v 58 (v 59 (v 34 r109 r105) r42) (v 48 (v 34 (v 35 e (v 77 r43 r1)) (v 35 (v 77 (v 80 e r14) r14) r45)) r31)) (v 47 r33 (v 77 (v 23 (v 79 (v 69 r8 r7) e) e) e))) (v 46 r110 e))
  let r112 := (v 26 e r86)
  let r113 := (v 81 (v 22 e r14) r0)
  let r114 := (v 81 (v 22 e r10) r0)
  let r115 := (v 35 (v 36 (v 78 e r14) e) e)
  let r116 := (v 80 (v 26 e r14) (v 24 r17 e))
  let r117 := (v 24 (v 80 r17 e) e)
  let r118 := (v 47 (v 48 (v 33 e r65) r0) r0)
  let r119 := (v 57 (v 58 (v 59 (v 33 e (v 35 (v 36 e (v 37 e (v 78 (v 24 e (v 44 (v 67 r18 e) e)) e))) (v 36 (v 37 e (v 78 (v 25 e r86) e)) (v 78 r112 e)))) (v 33 (v 35 (v 36 (v 78 e r93) (v 78 r113 r0)) (v 36 (v 78 r114 r0) e)) r115)) (v 48 (v 33 e (v 35 (v 78 r116 r117) e)) r0)) r118)
  let r120 := (v 80 r78 r17)
  let r121 := (v 47 (v 48 e (v 22 r65 e)) r0)
  let r122 := (v 57 (v 58 (v 59 (v 33 (v 35 e (v 36 e (v 37 e (v 78 (v 22 e (v 67 r16 e)) e)))) r56) r57) (v 48 (v 33 (v 35 (v 78 (v 80 r76 r78) r120) (v 78 r79 e)) r80) r64)) r121)
  let r123 := (v 31 e (v 32 e e))
  let r124 := (v 36 e (v 37 e (v 78 (v 22 e (v 67 r19 e)) e)))
  let r125 := (v 36 (v 78 r114 r95) e)
  let r126 := (v 57 (v 58 (v 59 (v 33 (v 35 e r124) (v 35 e r20)) (v 33 (v 35 (v 36 e (v 78 e e)) r125) r24)) (v 48 (v 33 (v 35 (v 78 e r120) (v 78 (v 80 r78 e) r0)) r80) r82)) (v 47 (v 48 (v 33 e r65) (v 22 r65 e)) r0))
  let r127 := (v 36 e (v 78 (v 81 (v 22 e r14) (v 22 r14 e)) (v 22 r14 e)))
  let r128 := (v 13 e e)
  let r129 := (v 26 e (v 24 (v 44 (v 67 e r128) r59) e))
  let r130 := (v 57 (v 58 (v 59 (v 33 e (v 35 (v 36 e (v 37 e (v 78 (v 24 e (v 44 r59 e)) e))) r20)) (v 33 (v 35 r127 (v 36 (v 78 e r95) e)) r24)) (v 48 (v 33 e (v 35 (v 78 (v 80 r129 (v 24 r17 e)) r117) e)) (v 22 (v 78 r14 e) (v 33 r59 e)))) r121)
  let r131 := (v 22 e r44)
  let r132 := (v 44 r84 e)
  let r133 := (v 58 (v 59 (v 33 (v 34 e (v 36 e (v 37 e (v 79 r131 e)))) (v 34 (v 36 (v 37 e (v 79 e r96)) (v 37 (v 79 e r39) r50)) (v 36 (v 37 e (v 79 (v 25 e r132) e)) (v 79 (v 26 e r132) e)))) (v 33 (v 34 e (v 36 (v 79 r114 r0) e)) (v 34 (v 36 (v 79 e r1) e) e))) (v 48 (v 33 (v 34 e (v 79 r29 e)) (v 34 (v 79 e r1) e)) r0))
  let r134 := (v 59 (v 34 e r105) r72)
  let r135 := (v 48 r13 (v 77 (v 23 (v 79 (v 25 e r45) e) e) e))
  let r136 := (v 69 (v 26 (v 66 e r3) r45) r45)
  let r137 := (v 46 r110 r74)
  let r138 := (v 56 (v 57 (v 58 r134 r73) (v 47 r135 (v 77 (v 23 (v 79 r136 r45) (v 66 (v 34 e e) e)) r9))) r137)
  let r139 := (v 23 (v 123 r10 e) e)
  let r140 := (v 77 r139 e)
  let r141 := (v 56 (v 57 (v 58 r134 (v 48 (v 34 (v 35 e (v 77 (v 80 e r1) r1)) r15) r31)) (v 47 (v 48 (v 34 (v 77 (v 79 e (v 25 e r106)) (v 79 e r10)) (v 77 r50 e)) r52) r52)) (v 46 r110 (v 77 (v 78 r2 e) e)))
  let r142 := (v 79 r112 e)
  let r143 := (v 36 (v 37 e (v 79 (v 25 e r86) e)) r142)
  let r144 := (v 34 e (v 36 (v 79 e r0) e))
  let r145 := (v 58 (v 59 (v 33 e (v 34 (v 36 (v 37 e (v 79 (v 23 e (v 25 e (v 44 e r2))) r96)) r88) r143)) (v 33 r144 (v 34 (v 36 (v 79 r97 r1) e) r86))) (v 48 (v 33 e r102) r0))
  let r146 := (v 24 e (v 44 e (v 67 r36 e)))
  let r147 := (v 57 (v 58 (v 59 (v 33 e (v 35 e r20)) (v 33 r41 r15)) (v 48 (v 33 (v 35 (v 78 (v 80 (v 26 e (v 22 e (v 24 e r59))) r78) r120) (v 78 r79 e)) (v 35 (v 78 (v 80 (v 26 r146 r14) r14) r14) r86)) r0)) r118)
  let r148 := (v 33 e (v 35 e (v 36 e (v 78 r112 e))))
  let r149 := (v 22 (v 78 r14 e) e)
  let r150 := (v 57 (v 58 (v 59 r148 (v 33 (v 35 r127 (v 36 (v 78 (v 81 e r95) e) e)) r24)) (v 48 (v 33 e (v 35 (v 78 r116 e) e)) r149)) r121)
  let r151 := (v 33 e (v 34 e e))
  let r152 := (v 17 e e)
  let r153 := (v 34 e (v 35 e (v 37 e (v 80 r131 e))))
  let r154 := (v 80 r87 e)
  let r155 := (v 44 r44 e)
  let r156 := (v 34 r15 e)
  let r157 := (v 59 (v 33 r153 (v 34 (v 35 e (v 37 (v 80 e r39) r154)) (v 35 (v 37 (v 80 e (v 24 e r17)) (v 80 (v 24 e r155) e)) (v 80 (v 26 e (v 44 (v 45 r62 e) e)) e)))) (v 33 (v 34 e (v 35 (v 80 e r0) e)) r156))
  let r158 := (v 16 e e)
  let r159 := (v 30 e e)
  let r160 := (v 29 e r159)
  let r161 := (v 58 (v 59 (v 33 e r90) (v 33 (v 34 (v 36 (v 79 e r93) (v 79 e r0)) (v 36 (v 79 (v 81 e r95) r95) e)) r99)) (v 48 (v 33 e (v 34 (v 79 (v 80 r100 e) r1) e)) r0))
  let r162 := (v 133 r15 e)
  let r163 := (v 59 (v 33 (v 133 r41 r15) r162) e)
  let r164 := (v 58 r163 (v 22 (v 122 r30 e) e))
  let r165 := (v 121 r1 e)
  let r166 := (v 132 (v 34 (v 35 e (v 36 e r165)) r15) r156)
  let r167 := (v 36 (v 79 e r92) (v 79 e r0))
  let r168 := (v 34 r167 (v 36 (v 79 r114 r0) e))
  let r169 := (v 34 (v 134 r4 e) e)
  let r170 := (v 23 (v 123 e e) e)
  let r171 := (v 56 (v 156 (v 58 (v 59 (v 33 e r169) (v 22 r170 e)) r0) e) e)
  let r172 := (v 156 (v 58 (v 59 (v 33 e (v 34 (v 134 (v 36 (v 37 e r170) e) e) e)) r0) r0) e)
  let r173 := (v 134 (v 36 e (v 37 e r0)) r4)
  let r174 := (v 34 r173 (v 134 r4 e))
  let r175 := (v 59 (v 33 r174 r169) (v 22 (v 23 (v 123 r81 e) e) e))
  let r176 := (v 59 (v 33 (v 35 (v 36 e (v 37 e (v 78 e (v 22 e r14)))) r124) (v 35 (v 36 e (v 37 e (v 78 e e))) r20)) (v 33 (v 35 (v 36 e (v 78 e (v 22 r14 e))) r125) r24))
  let r177 := (v 44 r69 e)
  let r178 := (v 35 e (v 25 e r177))
  let r179 := (v 121 (v 23 r11 e) e)
  let r180 := (v 57 (v 58 (v 59 r148 (v 33 r41 r15)) (v 48 (v 33 (v 35 (v 78 (v 80 e r78) (v 80 e r17)) (v 78 (v 80 e r0) e)) (v 35 (v 78 (v 80 e r14) r14) e)) r0)) r118)
  let r181 := (v 59 (v 132 r72 (v 34 e e)) e)
  let r182 := (v 22 (v 122 r14 e) e)
  let r183 := (v 77 (v 122 r14 e) e)
  let r184 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 (v 133 (v 35 (v 36 e (v 37 e r182)) r4) r24) (v 133 r24 e)) r182) (v 22 (v 122 (v 24 (v 80 r77 e) e) e) e)) r0) e) r183)
  let r185 := (v 33 e e)
  let r186 := (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 r174 (v 34 (v 134 (v 36 (v 37 e r139) r1) e) e)) (v 22 r170 r185)) (v 22 r170 e)) r0) r0) r140)
  let r187 := (v 22 (v 23 (v 81 (v 11 e r6) e) e) e)
  let r188 := (v 36 (v 79 e r95) r55)
  let r189 := (v 44 r6 e)
  let r190 := (v 34 (v 36 (v 79 e r98) r189) e)
  let r191 := (v 33 (v 34 (v 36 (v 79 e (v 81 e (v 22 (v 23 r81 e) e))) (v 79 (v 81 r91 r103) r187)) r188) r190)
  let r192 := (v 45 e r16)
  let r193 := (v 34 e (v 35 e (v 37 (v 80 (v 22 e (v 26 e r192)) (v 22 e (v 26 r192 e))) (v 80 r131 e))))
  let r194 := (v 134 (v 36 (v 37 e r0) e) e)
  let r195 := (v 34 (v 134 (v 36 (v 37 e r139) e) e) e)
  let r196 := (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 (v 34 r173 r194) r195) (v 22 r170 e)) r0) r0) r0) r140)
  let r197 := (v 44 e r6)
  let r198 := (v 22 (v 23 (v 79 e r55) r55) r185)
  let r199 := (v 48 (v 33 (v 34 (v 79 e (v 80 (v 26 e (v 22 e r6)) r17)) (v 79 r79 e)) (v 34 (v 79 (v 80 (v 26 e (v 23 r197 e)) r1) r26) e)) r198)
  let r200 := (v 48 (v 33 (v 34 (v 79 e r120) (v 79 r79 e)) (v 34 (v 79 (v 80 (v 26 (v 23 e (v 44 e (v 68 r36 e))) r1) r1) (v 23 (v 80 (v 26 r197 e) e) e)) r86)) r0)
  let r201 := (v 23 (v 25 (v 81 e e) e) e)
  let r202 := (v 33 (v 34 r167 (v 36 (v 79 (v 81 (v 22 e r10) r95) r0) r55)) (v 34 (v 36 (v 79 r97 r201) e) e))
  let r203 := (v 46 e r18)
  let r204 := (v 34 e (v 35 e (v 36 e (v 37 e (v 22 e (v 45 e r203))))))
  let r205 := (v 57 (v 58 (v 158 r151 e) e) r0)
  let r206 := (v 34 e (v 35 e (v 36 e (v 81 r131 e))))
  let r207 := (v 33 r72 (v 34 e e))
  let r208 := (v 35 e (v 36 e (v 81 (v 23 e (v 44 r16 e)) e)))
  let r209 := (v 48 (v 33 (v 34 (v 79 e (v 80 e r17)) (v 79 (v 80 e r0) e)) (v 34 (v 79 (v 80 (v 26 e (v 23 r197 e)) (v 23 (v 26 r197 e) e)) r26) e)) r0)
  let r210 := (v 22 (v 122 e e) e)
  let r211 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 (v 133 (v 35 e (v 36 e r210)) r15) r162) e) (v 22 (v 122 (v 24 e r55) e) e)) r210) e) e)
  let r212 := (v 81 (v 22 e (v 25 (v 45 e r2) e)) r0)
  let r213 := (v 33 (v 34 e (v 36 (v 79 r212 r0) e)) (v 34 (v 36 (v 79 (v 81 (v 23 e (v 25 (v 44 e r2) e)) r1) r1) e) r132))
  let r214 := (v 36 e (v 37 e (v 79 (v 22 e (v 45 (v 68 r18 e) e)) e)))
  let r215 := (v 35 e (v 80 (v 26 e r177) e))
  let r216 := (v 59 (v 33 r153 (v 34 (v 35 e (v 37 e r29)) r215)) (v 33 r72 r156))
  let r217 := (v 121 (v 78 r14 e) e)
  let r218 := (v 154 (v 56 (v 57 (v 58 (v 59 (v 132 (v 34 (v 35 e (v 36 e (v 121 (v 23 (v 26 (v 110 e r6) e) e) e))) r15) r156) r165) r165) r179) r217) e)
  let r219 := (v 34 (v 35 e r1) e)
  let r220 := (v 55 (v 56 (v 57 (v 58 (v 158 (v 33 e r219) e) e) r0) r0) r31)
  let r221 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 e r219) e) e) r0) r0) r31)
  let r222 := (v 24 e (v 25 e (v 26 e (v 66 (v 67 r15 e) e))))
  let r223 := (v 46 (v 47 (v 48 (v 77 (v 78 r222 (v 24 e r10)) r53) r35) r37) r74)
  let r224 := (v 18 e e)
  let r225 := (v 28 e e)
  let r226 := (v 19 e e)
  let r227 := (v 58 e e)
  let r228 := (v 66 (v 34 (v 68 r227 e) e) e)
  let r229 := (v 47 r135 (v 77 (v 23 (v 79 r136 r7) r228) r9))
  let r230 := (v 48 (v 33 (v 34 (v 79 e r120) (v 79 (v 80 r78 (v 22 r17 e)) r0)) (v 34 (v 79 r101 r26) r86)) r103)
  let r231 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 r72 (v 34 (v 35 (v 135 (v 37 e r1) e) r1) (v 24 (v 124 e e) e))) r0) r0) r0) r0) (v 77 (v 23 r14 e) e))
  let r232 := (v 158 (v 33 (v 34 (v 35 e (v 36 e r103)) r15) r156) e)
  let r233 := (v 55 (v 56 (v 57 (v 58 r232 r103) (v 22 (v 23 (v 79 r81 e) e) e)) e) e)
  let r234 := (v 48 (v 34 (v 35 e (v 77 r43 (v 23 (v 80 (v 26 (v 88 e r6) e) e) e))) (v 35 (v 77 e r14) r45)) r31)
  let r235 := (v 57 (v 157 (v 59 r151 e) e) r0)
  let r236 := (v 33 (v 34 e (v 79 r29 e)) r102)
  let r237 := (v 34 (v 35 e (v 36 e (v 81 r87 e))) r178)
  let r238 := (v 55 (v 56 (v 57 (v 58 (v 158 (v 33 (v 34 e (v 35 e r95)) r156) e) r0) (v 22 (v 23 r50 r55) e)) r149) r31)
  let r239 := (v 34 e (v 35 e r0))
  let r240 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 r239 (v 34 (v 35 e r1) r14)) r0) r0) r103) (v 22 (v 78 e e) r185)) r31)
  let r241 := (v 26 e r155)
  let r242 := (v 59 (v 33 e (v 34 e (v 35 (v 37 (v 80 (v 24 e (v 26 e (v 44 e r44))) (v 24 e r17)) (v 80 (v 24 e r86) e)) (v 80 r241 e)))) r151)
  let r243 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 e (v 34 e r14)) e) e) r0) r0) r31)
  let r244 := (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 (v 34 e (v 134 r4 e)) (v 34 (v 134 (v 36 (v 37 e r1) r1) e) (v 123 e e))) r0) r0) r0) r0) r140)
  let r245 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 (v 34 e (v 35 (v 135 (v 37 e r0) e) r0)) (v 34 r15 r14)) r0) r0) r0) r149) r31)
  let r246 := (v 34 e (v 35 e (v 37 (v 80 e (v 22 e r17)) (v 80 r131 e))))
  let r247 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e (v 133 (v 35 (v 36 (v 37 e (v 122 e e)) e) e) e)) r0) r0) e) e) r183)
  let r248 := (v 55 (v 56 (v 57 (v 58 (v 158 (v 33 (v 34 (v 35 e (v 36 e r0)) r15) r156) e) r0) (v 22 r51 e)) r149) e)
  let r249 := (v 23 (v 25 e r197) r10)
  let r250 := (v 33 r168 (v 34 (v 36 (v 79 (v 81 r249 r98) r201) r86) e))
  let r251 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e (v 133 (v 35 (v 36 e (v 122 r14 e)) e) e)) r0) r0) e) e) r183)
  let r252 := (v 32 e r152)
  let r253 := (v 35 (v 78 (v 80 r76 r78) (v 80 r78 r77)) (v 78 r79 r0))
  let r254 := (v 46 e (v 47 e (v 27 (v 28 e r160) r225)))
  let r255 := (v 35 e (v 36 e (v 81 (v 22 e r69) r55)))
  let r256 := (v 154 (v 56 (v 57 (v 58 (v 59 (v 132 (v 34 (v 35 e (v 36 e (v 121 (v 23 r17 e) e))) r15) r156) e) r165) r179) e) e)
  let r257 := (v 34 (v 134 (v 36 e (v 23 (v 123 r17 e) e)) e) e)
  let r258 := (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 e r257) r0) r0) e) e) r140)
  let r259 := (v 157 (v 59 (v 33 r239 (v 34 e e)) e) e)
  let r260 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 (v 133 (v 35 e (v 36 e r0)) r15) r162) r182) r182) r0) e) e)
  let r261 := (v 31 e r158)
  let r262 := (v 22 e (v 23 e (v 68 e r18)))
  let r263 := (v 90 e e)
  let r264 := (v 34 (v 36 e (v 37 e (v 79 r262 (v 22 e (v 23 (v 12 e r263) e))))) r214)
  let r265 := (v 33 e (v 34 (v 36 e (v 37 e (v 79 (v 23 e (v 44 r2 e)) r86))) (v 36 e r142)))
  let r266 := (v 79 (v 25 e (v 26 e (v 88 (v 12 r2 e) e))) r10)
  let r267 := (v 36 e (v 37 e (v 79 e r91)))
  let r268 := (v 34 r267 r85)
  let r269 := (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 e (v 34 e (v 24 (v 124 r17 e) e))) r0) e) r0) r0) r31)
  let r270 := (v 33 (v 34 e (v 35 e (v 36 (v 81 e (v 22 e r10)) (v 81 r131 e)))) (v 34 r208 r178))
  let r271 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e (v 133 r24 e)) r182) r0) e) e) r49)
  let r272 := (v 132 r42 r156)
  let r273 := (v 121 (v 23 r14 e) e)
  let r274 := (v 154 (v 56 (v 57 (v 58 (v 59 r272 r165) r273) e) e) e)
  let r275 := (v 154 (v 56 (v 57 (v 58 (v 59 r166 e) r165) (v 121 r51 e)) r217) e)
  let r276 := (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 e r169) r0) r0) e) e) r140)
  let r277 := (v 27 e (v 28 r160 e))
  let r278 := (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 e r277)))))))
  let r279 := (v 12 r263 e)
  let r280 := (v 27 e (v 28 e (v 29 e (v 30 e (v 31 e (v 32 e (v 49 (v 50 (v 51 e e) e) e)))))))
  let r281 := (v 30 e r123)
  let r282 := (v 29 r281 r159)
  let r283 := (v 47 r135 (v 77 (v 23 (v 79 (v 69 r106 r45) e) e) r9))
  let r284 := (v 34 e (v 35 e (v 25 e r155)))
  let r285 := (v 55 (v 56 (v 156 (v 58 r175 (v 22 (v 23 (v 123 r29 e) e) e)) e) e) e)
  let r286 := (v 16 e r226)
  let r287 := (v 17 e r224)
  let r288 := (v 57 (v 58 r181 e) (v 121 r51 e))
  let r289 := (v 154 (v 56 r288 r217) e)
  let r290 := (v 33 (v 34 (v 35 e (v 36 e (v 81 e r91))) r255) (v 34 r208 r15))
  let r291 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e r162) r182) r0) e) e) e)
  let r292 := (v 57 (v 58 r181 r165) (v 121 r51 e))
  let r293 := (v 55 (v 56 (v 57 (v 58 (v 158 (v 33 e (v 34 e r14)) e) e) r0) r0) r31)
  let r294 := (v 33 (v 34 (v 35 e (v 80 r93 e)) (v 35 (v 80 e r0) e)) r156)
  let r295 := (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e r162) e) r0) e) e) e)
  let r296 := (v 33 e (v 34 e (v 35 (v 36 e (v 81 (v 24 e r86) e)) (v 25 e r155))))
  let r297 := (v 154 (v 56 (v 57 (v 58 (v 59 r272 e) r165) e) e) e)
  let r298 := (v 46 (v 47 e (v 77 (v 78 (v 24 e (v 66 (v 67 r15 e) e)) e) e)) r74)
  let r299 := (v 55 (v 56 (v 57 (v 58 (v 158 r207 e) r103) (v 22 r51 e)) e) e)
  let r300 := (v 59 (v 33 e (v 34 e (v 35 e (v 80 r241 r86)))) r151)
  let r301 := (v 38 e (v 40 e (v 42 e (v 28 e (v 30 e (v 32 e (v 60 e e)))))))
  let r302 := (v 35 e (v 36 e (v 37 e (v 44 (v 45 r203 r16) r69))))
  let r303 := (v 34 r94 (v 36 (v 79 (v 81 (v 22 e r10) r95) r95) e))
  let r304 := (v 154 (v 56 (v 57 (v 58 (v 59 r166 r165) r165) r179) e) e)
  let r305 := (v 32 r152 r152)
  let r306 := (v 31 r158 r158)
  let r307 := (v 24 e (v 26 (v 44 e r44) e))
  let r308 := (v 37 (v 80 e r307) r29)
  let r309 := (v 154 (v 56 (v 57 (v 58 (v 59 r166 e) r165) r179) e) e)
  let r310 := (v 32 e (v 27 e e))
  let r311 := (v 30 e (v 31 e (v 16 e r224)))
  let r312 := (v 29 e (v 32 e (v 17 e r226)))
  let r313 := (v 55 (v 56 (v 57 (v 58 (v 158 r207 e) e) r103) e) e)
  let r314 := (v 27 e r225)
  let r315 := (v 29 e (v 30 r123 e))
  let r316 := (v 34 (v 35 e (v 36 (v 77 (v 81 e r1) r1) e)) r24)
  let r317 := (v 79 (v 25 e (v 26 e (v 23 e (v 66 r2 e)))) r47)
  let r318 := (v 33 (v 34 e (v 35 (v 80 r93 r0) e)) r156)
  let r319 := (v 55 (v 155 (v 57 r164 r210) e) e)
  let r320 := (v 33 r168 (v 34 (v 36 (v 79 e r98) e) e))
  let r321 := (v 45 (v 46 e r36) r62)
  let r322 := (v 32 e r158)
  let r323 := (v 31 e r152)
  let r324 := (v 154 (v 56 (v 57 (v 58 r181 e) r179) e) e)
  let r325 := (v 48 (v 33 e (v 34 (v 79 r101 e) e)) r0)
  let r326 := (v 19 e (v 20 e e))
  let r327 := (v 56 r235 r82)
  let r328 := (v 18 e (v 21 e e))
  let r329 := (v 28 e (v 30 e r261))
  let r330 := (v 27 e (v 29 e r252))
  let r331 := (v 55 (v 56 (v 57 r259 r103) r64) e)
  let r332 := (v 29 e (v 32 e r286))
  let r333 := (v 30 e (v 31 e r287))
  let r334 := (v 12 e (v 68 r4 e))
  let r335 := (v 56 r205 r82)
  let r336 := (v 46 e (v 28 e (v 30 e (v 27 e e))))
  let r337 := (v 33 (v 34 e r255) (v 34 e r178))
  let r338 := (v 59 (v 33 e (v 34 e r215)) r151)
  let r339 := (v 31 e r225)
  let r340 := (v 26 e (v 44 e (v 45 r254 r16)))
  let r341 := (v 29 e r123)
  let r342 := (v 17 r224 e)
  let r343 := (v 47 e (v 48 e (v 28 r160 r160)))
  let r344 := (v 16 r226 e)
  let r345 := (v 55 (v 155 (v 57 r164 e) e) e)
  let r346 := (v 23 (v 26 e (v 88 e r6)) r17)
  let r347 := (v 25 e (v 26 e (v 66 r279 e)))
  let r348 := (v 18 (v 21 e e) e)
  let r349 := (v 19 (v 20 e e) e)
  let r350 := (v 25 e (v 88 e e))
  let r351 := (v 23 e (v 26 (v 44 e r16) e))
  let r352 := (v 23 e (v 26 (v 88 e r16) e))
  let r353 := (v 55 (v 56 r235 r0) r31)
  let r354 := (v 29 e e)
  let r355 := (v 11 r6 e)
  let r356 := (v 29 r123 r123)
  let r357 := (v 30 e r152)
  let r358 := (v 55 (v 56 r172 r0) r140)
  let r359 := (v 29 e r158)
  let r360 := (v 30 r123 r123)
  fin_cases b <;> fin_cases c
  · -- Anchor positions (0, 0, 0).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 e (v 59 (v 33 r193 (v 34 (v 35 e (v 37 (v 80 (v 23 e (v 26 (v 44 e (v 46 e (v 69 e (v 15 e (v 39 e (v 41 e (v 43 e (v 27 e e)))))))) (v 44 e (v 46 e (v 28 (v 30 e (v 32 e (v 27 e r354))) (v 30 r310 (v 32 (v 27 e e) (v 27 e e)))))))) (v 23 e (v 26 (v 44 e (v 46 e (v 39 e (v 41 e (v 43 e (v 27 e (v 29 e (v 31 e (v 61 e e))))))))) e))) r154)) (v 35 e (v 80 (v 26 (v 44 (v 45 (v 46 e (v 69 e (v 15 e (v 39 e (v 41 e (v 43 e (v 27 r354 e))))))) (v 46 (v 69 e (v 15 e (v 39 e (v 41 e (v 43 e (v 16 r224 e)))))) r36)) r321) (v 44 (v 45 (v 46 e (v 28 e (v 30 e (v 32 e (v 27 r354 e))))) e) e)) r177)))) (v 33 r72 r156))) (v 58 (v 59 (v 33 (v 34 (v 36 e (v 37 e (v 79 r262 (v 22 e (v 23 (v 12 (v 90 e r18) (v 90 r18 e)) e))))) r214) (v 34 (v 36 e (v 37 (v 79 (v 23 (v 26 e (v 44 e (v 12 e (v 68 e (v 47 e (v 38 e (v 40 e (v 42 e r225)))))))) (v 26 e (v 44 e (v 68 (v 47 e (v 27 (v 29 e (v 31 e (v 28 e r159))) (v 29 r339 (v 31 r225 r225)))) e)))) (v 23 (v 26 e (v 44 e (v 12 (v 90 (v 47 e r301) e) e))) r17)) (v 79 (v 23 (v 44 (v 12 e (v 68 e (v 47 (v 48 e (v 38 e (v 40 e (v 42 e (v 17 r226 e))))) (v 38 e (v 40 e (v 42 e (v 28 r159 e))))))) r3) (v 44 (v 68 (v 47 e (v 27 e (v 29 e (v 31 e (v 28 r159 e))))) e) e)) (v 44 r279 e)))) r89)) (v 33 (v 34 (v 36 (v 79 e (v 81 (v 22 e (v 23 (v 25 e r279) e)) r0)) (v 79 r92 (v 22 (v 23 (v 81 (v 11 e r279) e) e) e))) (v 36 (v 79 e r0) r55)) r190)) (v 48 (v 33 (v 34 (v 79 (v 80 (v 26 e (v 22 e (v 23 e r2))) (v 26 (v 22 e (v 23 e r2)) r0)) (v 80 (v 26 e (v 22 (v 23 (v 11 e (v 12 (v 90 e r36) r263)) r55) r279)) (v 26 (v 22 (v 23 (v 11 (v 12 e (v 90 e (v 91 e e))) (v 12 (v 90 e (v 91 e (v 49 e (v 50 e (v 51 e (v 52 e (v 53 e (v 54 e (v 71 e (v 72 e (v 73 e (v 74 e (v 75 e (v 76 e (v 82 e e))))))))))))))) r263)) (v 11 r263 e)) r279) r355))) (v 79 (v 80 (v 26 e (v 22 (v 11 e r84) e)) (v 22 (v 26 (v 11 e r84) e) e)) (v 22 r29 e))) (v 34 (v 79 (v 80 (v 26 (v 23 (v 44 (v 12 e (v 68 e (v 69 e (v 15 e (v 38 e (v 39 e (v 40 e (v 41 e (v 42 e (v 43 e (v 60 e e))))))))))) (v 12 e (v 68 e r36))) (v 44 (v 68 (v 69 e (v 15 e (v 39 e (v 41 e (v 43 e (v 27 e (v 29 e (v 31 e (v 49 (v 61 e e) e))))))))) r36) (v 68 r36 e))) (v 23 (v 44 (v 12 e (v 68 e r301)) r6) r280)) (v 23 (v 26 (v 44 r3 r6) e) e)) (v 23 (v 80 (v 26 (v 44 (v 12 (v 90 e r36) (v 90 r36 e)) (v 12 (v 90 r36 e) e)) e) e) e)) (v 44 (v 45 (v 68 r36 e) e) e))) r198))) (v 57 (v 58 e (v 48 (v 33 (v 35 (v 78 (v 80 e (v 26 (v 22 e (v 24 e r59)) r0)) (v 80 e (v 26 r0 e))) (v 78 r61 (v 22 r29 e))) (v 35 (v 78 (v 80 e r14) e) (v 44 (v 67 r62 e) e))) r82)) (v 47 (v 48 e r0) r67))) (v 56 (v 57 (v 58 e (v 48 (v 34 (v 35 e (v 77 (v 80 (v 26 (v 23 e (v 66 (v 46 e (v 69 (v 15 e (v 28 e (v 30 e r310))) e)) r16)) r1) r1) r1)) (v 35 e r70)) e)) (v 47 r33 (v 77 (v 23 (v 79 (v 69 (v 26 (v 66 (v 12 e (v 68 (v 58 e (v 15 e r280)) r227)) (v 12 e (v 68 r227 e))) (v 66 (v 12 e (v 27 e (v 29 e r339))) e)) r7) (v 66 (v 12 (v 90 r227 e) e) e)) r228) r9))) (v 46 r110 e))) (v 55 (v 56 (v 57 r227 (v 22 r51 e)) e) e)) (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 r239 r219) e) e) (v 22 (v 23 (v 79 e r355) r55) r185)) r82) e)) (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 r174 r257) (v 22 r139 e)) (v 22 (v 23 (v 123 (v 80 r77 (v 11 (v 12 (v 112 (v 91 e e) e) e) e)) e) e) r185)) e) e) e)) (v 55 (v 155 (v 57 (v 58 e r182) e) e) e)) (v 154 (v 56 (v 57 r227 e) e) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 0, 1).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 r204 (v 34 r278 (v 35 e (v 36 e (v 37 e (v 44 (v 45 r254 r16) r69)))))) r290) (v 59 (v 33 r246 (v 34 (v 35 e (v 37 (v 80 (v 23 e (v 26 e (v 44 e (v 46 e (v 28 e (v 30 e (v 31 e (v 27 e (v 29 e (v 50 (v 52 e e) e)))))))))) r39) r154)) (v 35 r308 (v 80 (v 26 e (v 44 (v 45 (v 46 (v 69 (v 37 e (v 28 r311 (v 30 r261 r261))) e) e) e) r329)) r86)))) r294)) (v 58 (v 59 (v 33 r264 (v 34 (v 36 e (v 37 e (v 79 (v 23 (v 44 e r3) (v 44 (v 68 (v 47 (v 48 e r330) (v 27 e (v 29 e r225))) e) e)) r189))) r89)) r191) r199)) r122) r111) r233) r240) r285) r345) r297) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 0, 2).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 r278 r302)) (v 33 e r237)) (v 59 (v 33 e (v 34 (v 35 e (v 37 (v 80 (v 23 e (v 26 e (v 44 e r336))) r351) r154)) (v 35 e (v 80 (v 26 e (v 44 r69 (v 28 e (v 30 e r322)))) r86)))) (v 33 e r156))) (v 58 (v 59 (v 33 e (v 34 (v 36 e (v 37 e (v 79 (v 23 (v 44 e (v 12 e (v 68 e (v 38 e (v 40 e r252))))) (v 44 r2 (v 27 r312 (v 29 r252 r305)))) r189))) (v 36 e r142))) r250) r209)) r180) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 32 e (v 27 (v 28 e r160) r225)))) r16))) r346) r22))) r105) r42) r234) (v 47 (v 48 (v 34 (v 77 (v 79 (v 25 e (v 26 e (v 23 (v 66 (v 12 e (v 68 (v 36 e (v 37 e r330)) r4)) r334) r5))) r347) r266) r12) r32) (v 77 (v 23 (v 79 (v 69 (v 26 e (v 66 (v 12 e (v 27 e (v 29 e (v 32 e r225)))) e)) r7) e) e) e))) r137)) r220) r221) r276) r295) r256) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 0, 3).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 r340 (v 44 r192 r69)))))) (v 33 e r72)) (v 59 (v 33 e (v 34 e (v 35 e (v 80 (v 26 (v 44 e (v 45 (v 46 (v 69 e (v 15 e (v 39 e (v 41 e r261)))) r36) r62)) (v 44 r44 (v 28 r311 (v 30 r261 r306)))) r155)))) r151)) (v 58 (v 59 (v 33 e (v 34 (v 36 e (v 37 (v 79 (v 23 e (v 26 e (v 44 e (v 68 (v 47 e (v 27 e (v 29 e r225))) e)))) (v 23 (v 26 e r197) r17)) (v 79 (v 23 e (v 44 e (v 27 e (v 29 e r323)))) r86))) r89)) r320) r200)) r147) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 31 e r277))) r16))) r352) r40))) r71) r42) (v 48 (v 34 (v 35 e (v 77 (v 80 (v 26 (v 23 e (v 66 (v 46 e (v 69 (v 15 e (v 28 e (v 30 e (v 31 e (v 27 e e))))) e)) r16)) r1) r1) r1)) (v 35 e (v 66 (v 45 (v 46 (v 69 (v 15 e r329) e) e) e) e))) r31)) r229) r298)) (v 55 (v 56 r205 e) e)) r353) r258) r251) r309) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 0, 4).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 r204 (v 34 e (v 35 e (v 36 e (v 37 r340 (v 44 (v 45 (v 46 e (v 47 e r277)) r16) r69)))))) (v 33 r206 r72)) (v 59 (v 33 r193 (v 34 e (v 35 e (v 80 (v 26 (v 44 e r321) (v 44 (v 45 r336 r329) e)) r177)))) r207)) (v 58 (v 59 (v 33 r268 (v 34 (v 36 (v 37 e (v 79 e r249)) (v 37 (v 79 (v 23 e (v 26 e (v 44 e (v 68 (v 47 e (v 27 e (v 29 e (v 32 e (v 28 e (v 30 e (v 49 (v 51 e e) e))))))) e)))) r39) (v 79 (v 23 e (v 44 r2 r330)) r86))) (v 36 (v 37 e r50) (v 79 (v 26 e (v 44 (v 45 (v 68 (v 47 (v 37 e (v 27 r312 (v 29 r252 r252))) e) e) e) e)) e)))) r202) r230)) r68) r138) r313) r331) r186) r211) r324) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 1, 0).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 r204 (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 e (v 27 e (v 28 r341 e))))))))) (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 e (v 27 (v 28 e r356) r225))) r16) r69)))))) r290) (v 59 (v 33 r246 (v 34 (v 35 e (v 37 (v 80 (v 23 e (v 26 e (v 44 e (v 46 e (v 28 e (v 29 e (v 32 e (v 27 e (v 31 e (v 50 (v 51 e r226) e)))))))))) r39) r154)) (v 35 r308 (v 80 (v 26 e (v 44 (v 45 (v 46 (v 69 (v 37 e (v 28 r332 (v 29 e (v 32 r158 r158)))) e) e) e) (v 28 e (v 29 e r322)))) r86)))) r294)) (v 58 (v 59 (v 33 r264 (v 34 (v 36 e (v 37 e (v 79 (v 23 (v 44 e r3) (v 44 (v 68 (v 47 (v 48 e (v 27 e (v 31 e r357))) (v 27 e r339)) e) e)) r189))) r89)) r191) r199)) r122) r111) r233) r240) r285) r345) r297) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 1, 1).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 (v 34 e (v 35 e (v 36 e (v 37 e (v 22 e (v 45 (v 46 e (v 47 e (v 48 e r314))) (v 46 (v 47 e (v 48 e (v 28 e r282))) r18))))))) (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 (v 46 e (v 47 e (v 48 e r277))) r203))))) (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 (v 47 e (v 48 e (v 28 r315 r315))) r18) r19) (v 45 r19 e))))))) (v 33 (v 34 (v 35 e (v 36 e (v 81 (v 22 e (v 23 e r203)) (v 22 (v 23 e (v 11 e r16)) r1)))) (v 35 e (v 36 e (v 81 (v 22 (v 11 e (v 45 (v 46 e (v 47 (v 70 e (v 41 e (v 43 e (v 27 e r342)))) e)) r19)) (v 45 (v 46 (v 47 e (v 30 e (v 32 e (v 28 r354 r354)))) (v 30 e (v 32 e (v 27 r287 r152)))) e)) (v 11 r69 e))))) (v 34 r208 r178))) (v 59 (v 33 (v 34 e (v 35 (v 37 e (v 80 (v 22 e (v 24 e (v 45 e (v 69 (v 48 e (v 28 e (v 29 e (v 31 e (v 30 e (v 32 e (v 16 (v 50 e (v 51 e e)) e))))))) e)))) (v 22 e (v 24 (v 45 e r128) e)))) (v 37 e (v 80 (v 22 e r69) e)))) (v 34 (v 35 (v 37 e (v 80 e (v 23 e r14))) (v 37 e (v 80 (v 23 e (v 44 r16 e)) e))) (v 35 (v 37 (v 80 e (v 24 (v 26 e (v 44 e r44)) r17)) (v 80 (v 24 e (v 44 (v 45 (v 69 e (v 39 e (v 40 e (v 42 e (v 19 e (v 21 e r158)))))) (v 28 e (v 29 e (v 31 e r226)))) e)) r155)) (v 80 (v 26 e (v 44 (v 45 (v 46 (v 69 (v 37 e (v 28 e (v 29 r261 (v 31 r158 r286)))) e) e) e) e)) e)))) (v 33 (v 34 (v 35 (v 80 e (v 81 e r103)) (v 80 (v 81 r91 (v 22 (v 23 (v 11 e r6) e) e)) r103)) (v 35 (v 80 (v 81 (v 22 (v 24 e (v 11 e r44)) r14) (v 22 r14 e)) (v 22 (v 24 (v 81 e e) e) e)) r55)) (v 34 (v 35 (v 80 e r1) r189) e)))) (v 58 (v 59 (v 33 (v 34 r267 r214) (v 34 (v 36 e (v 37 e (v 79 (v 23 (v 44 e r3) (v 44 (v 68 r18 e) e)) r189))) r4)) (v 33 (v 34 (v 36 (v 79 e (v 81 e (v 22 (v 23 (v 25 e r355) e) e))) (v 79 (v 81 (v 22 (v 23 e (v 11 e r2)) (v 23 r3 (v 27 e (v 30 e r252)))) (v 22 (v 23 (v 11 r3 r6) e) e)) r187)) r188) r190)) (v 48 r236 (v 22 (v 23 (v 79 (v 80 (v 70 e r55) e) e) r55) r185)))) (v 57 (v 58 (v 59 (v 33 (v 35 e r124) r41) r57) (v 48 (v 33 (v 35 (v 78 (v 80 e (v 26 e (v 22 e (v 67 r128 e)))) (v 80 e r17)) (v 78 r29 e)) (v 35 (v 78 (v 80 r129 (v 24 r17 e)) r30) e)) (v 22 (v 78 (v 24 (v 80 (v 70 (v 11 e (v 67 e r128)) r55) r55) r55) r55) (v 33 r59 e)))) r121)) (v 56 (v 57 (v 58 (v 59 (v 34 r109 r41) r42) (v 48 (v 34 (v 35 (v 77 (v 80 e r100) (v 80 e (v 26 r1 e))) (v 77 (v 80 r25 r1) r26)) (v 35 (v 77 r116 r14) e)) (v 77 (v 23 r14 e) e))) (v 47 r33 r34)) (v 46 (v 47 e r37) e))) (v 55 (v 56 (v 57 (v 58 r232 (v 22 (v 23 r14 e) e)) (v 22 (v 23 (v 79 (v 25 e r355) e) e) e)) e) e)) (v 55 (v 56 (v 57 (v 157 (v 59 (v 33 (v 34 e (v 35 (v 135 (v 37 e r0) e) e)) (v 34 (v 35 (v 135 (v 37 e r1) e) e) (v 24 (v 124 r17 e) e))) r103) r0) r0) r82) (v 77 (v 23 e r45) e))) (v 55 (v 56 (v 156 (v 58 r175 r0) e) e) e)) (v 55 (v 155 (v 57 (v 58 r163 r0) e) e) e)) (v 154 (v 56 (v 57 (v 58 (v 59 r272 e) r273) e) e) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 1, 2).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 (v 48 e (v 27 e (v 30 (v 31 r252 (v 32 e e)) (v 31 r252 (v 32 e e))))) (v 27 e (v 28 (v 29 e (v 32 e r226)) e))))))))) (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 r343 (v 47 (v 48 e (v 27 (v 30 e (v 31 r287 (v 17 r348 r348))) (v 30 (v 31 r152 r152) (v 31 r152 (v 17 (v 18 (v 21 (v 38 e (v 6 e e)) e) e) e))))) e)) r19) (v 45 (v 46 (v 47 e (v 28 r332 (v 29 e r322))) e) e))))))) r270) r157) (v 58 (v 59 r265 (v 33 r303 (v 34 (v 36 (v 79 (v 81 (v 23 (v 25 e r197) (v 25 e (v 27 e (v 30 e (v 31 e (v 21 e (v 49 e r152))))))) r98) r98) r86) e))) r325)) r150) r38) r238) r231) (v 55 r171 e)) r291) r274) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 1, 3).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e r357)) e)) (v 46 (v 47 e (v 28 e (v 29 (v 32 e (v 16 r326 e)) (v 32 r344 r344)))) e)) (v 45 (v 46 (v 47 e (v 28 (v 29 e (v 31 e (v 16 e (v 19 (v 21 e e) e)))) (v 29 e r306))) e) e))))))) (v 33 r206 r237)) (v 59 (v 33 e (v 34 e (v 35 (v 37 (v 80 (v 24 e (v 26 e (v 44 e (v 45 e (v 28 e r341))))) (v 24 e r17)) (v 80 (v 24 e (v 44 (v 45 e (v 28 e (v 29 e (v 32 e r326)))) e)) e)) (v 80 (v 26 e (v 44 r44 (v 28 e (v 29 e (v 31 e (v 16 e (v 21 e e))))))) e)))) r318)) r161) r130) r54) r248) r269) (v 55 r171 r49)) r271) r275) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 1, 4).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 (v 34 e (v 35 e (v 36 e (v 37 e (v 22 e (v 45 e (v 46 r343 (v 47 (v 48 e (v 27 r281 r281)) e)))))))) (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e (v 30 r252 r252))) r314)) (v 46 (v 47 e (v 28 e (v 29 e r306))) e)) r69)))))) r337) r216) r104) r83) r141) r299) r245) r196) r319) (v 154 (v 56 r292 e) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 2, 0).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 e (v 27 e (v 28 r281 e))))))))) r302)) (v 33 e r237)) (v 59 (v 33 e (v 34 (v 35 e (v 37 (v 80 (v 23 e (v 26 e (v 44 e (v 46 e (v 28 e r310))))) r351) r154)) (v 35 e (v 80 (v 26 e (v 44 r69 (v 28 e (v 32 e (v 30 e r158))))) r86)))) (v 33 e r156))) (v 58 (v 59 (v 33 e (v 34 (v 36 e (v 37 e (v 79 (v 23 (v 44 e (v 12 e (v 68 e (v 38 e (v 42 e r357))))) (v 44 r2 (v 27 (v 31 e (v 30 e r287)) (v 31 r357 (v 30 r152 r152))))) r189))) (v 36 e r142))) r250) r209)) r180) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 30 e (v 27 (v 28 e r123) r225)))) r16))) r346) r22))) r105) r42) r234) (v 47 (v 48 (v 34 (v 77 (v 79 (v 25 e (v 26 e (v 23 (v 66 (v 12 e (v 68 (v 36 e (v 37 e (v 27 e (v 30 e r323)))) r4)) r334) r5))) r347) r266) r12) r32) (v 77 (v 23 (v 79 (v 69 (v 26 e (v 66 (v 12 e (v 27 e (v 30 e r339))) e)) r7) e) e) e))) r137)) r220) r221) r276) r295) r256) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 2, 1).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 (v 48 e (v 27 e (v 29 (v 30 e r305) r159))) (v 27 e (v 28 (v 30 e (v 31 e r224)) e))))))))) (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 (v 47 e (v 48 e (v 28 r356 r356))) (v 47 (v 48 e (v 27 (v 29 (v 32 e (v 17 e r326)) (v 32 e (v 17 r226 r226))) (v 29 r305 (v 32 r152 (v 17 (v 19 (v 20 (v 38 e (v 6 e e)) e) e) e))))) e)) r19) (v 45 (v 46 (v 47 e (v 28 r311 (v 30 e r261))) e) e))))))) r270) r157) (v 58 (v 59 r265 (v 33 r303 (v 34 (v 36 (v 79 (v 81 (v 23 (v 25 e r197) (v 25 e (v 27 e (v 29 e (v 32 e (v 19 e (v 49 e r152))))))) r98) r98) r86) e))) r325)) r150) r38) r238) r231) (v 55 r171 e)) r291) r274) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 2, 2).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 (v 35 e (v 36 e (v 37 e (v 23 e (v 44 e (v 46 e (v 47 (v 48 e (v 27 e (v 29 (v 30 e (v 31 (v 32 e r342) (v 32 e e))) r159))) r314))))))) (v 35 e (v 36 e (v 37 e (v 44 (v 45 r203 r19) (v 45 (v 46 (v 47 (v 48 e r160) (v 28 e (v 30 e r322))) e) e))))))) (v 33 e (v 34 (v 35 e (v 36 (v 81 (v 23 e (v 25 e (v 44 e (v 46 e (v 29 e (v 31 e (v 27 e r159))))))) (v 23 e (v 25 (v 44 e r16) e))) (v 81 r87 e))) (v 35 e (v 25 (v 81 e r177) (v 44 (v 45 (v 46 e (v 29 e (v 31 e (v 27 e r226)))) e) e)))))) (v 59 (v 33 e (v 34 (v 35 e (v 37 e r154)) (v 35 e (v 80 r112 e)))) (v 33 e r156))) (v 58 (v 59 (v 33 e (v 34 (v 36 (v 37 e (v 79 (v 23 e (v 25 e (v 44 e (v 68 (v 48 e (v 27 e r315)) e)))) r249)) (v 37 e (v 79 r87 r86))) r143)) (v 33 r144 (v 34 (v 36 (v 79 (v 81 (v 23 e (v 25 (v 44 e (v 68 (v 14 e e) e)) e)) r1) (v 23 (v 25 (v 81 r197 e) e) e)) e) (v 44 (v 45 (v 68 (v 14 e e) e) e) e)))) (v 48 (v 33 e (v 34 (v 79 (v 80 r100 e) e) e)) r0))) (v 57 (v 58 (v 59 r148 (v 33 (v 35 (v 36 (v 78 (v 81 e (v 22 e r14)) r93) (v 78 r113 r0)) (v 36 (v 78 r93 r0) e)) (v 35 (v 36 (v 78 (v 81 e r14) e) e) e))) (v 48 (v 33 e (v 35 (v 78 (v 80 (v 26 e r14) e) e) e)) r0)) (v 47 (v 48 e r0) e))) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 e (v 77 (v 23 (v 66 e (v 12 e (v 46 e (v 41 e (v 43 e (v 27 e r152)))))) (v 66 (v 46 e (v 30 (v 32 e (v 27 e r152)) (v 32 (v 27 e r152) (v 27 r287 r152)))) e)) r9)))) r23) (v 34 (v 35 (v 36 (v 77 e (v 81 e r1)) (v 77 e r1)) (v 36 (v 77 (v 81 (v 23 (v 25 e (v 66 e r6)) r10) (v 23 (v 25 (v 66 e r6) e) e)) r201) r45)) (v 35 (v 36 (v 77 (v 81 e r14) e) e) e))) (v 48 (v 34 (v 35 (v 77 e (v 80 r100 (v 26 r1 e))) r27) (v 35 (v 77 r28 r14) e)) r31)) (v 47 (v 48 (v 34 (v 77 (v 79 (v 25 e (v 26 e (v 23 (v 66 (v 12 e (v 68 (v 36 e (v 37 e (v 27 e (v 30 e (v 32 e r287))))) r4)) r334) r5))) (v 25 e r8)) r266) r12) (v 77 (v 23 (v 79 (v 25 (v 70 e r7) (v 66 (v 12 e (v 27 e (v 30 e (v 32 e r354)))) e)) e) e) e)) r34)) r107)) r220) r221) (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 e r195) r0) r0) e) e) r140)) (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e r162) r0) r0) e) e) e)) (v 154 (v 56 (v 57 (v 58 (v 59 r272 r273) r273) r179) e) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 2, 3).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 e (v 46 (v 47 (v 48 e (v 29 e (v 32 e (v 16 e r152)))) e) e)) (v 45 (v 46 (v 47 e (v 28 (v 30 e (v 31 e (v 16 e r348))) (v 30 e r306))) (v 27 r333 (v 30 r323 r323))) e))))))) r296) r242) r145) r119) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 30 e (v 31 e r314)))) r16))) r39) (v 77 (v 23 e (v 66 (v 46 e (v 30 e (v 31 e (v 27 e r342)))) e)) e)))) (v 35 e (v 36 e (v 77 (v 26 e (v 66 (v 45 (v 46 (v 47 e (v 30 e (v 31 e (v 28 e (v 16 (v 21 e e) e))))) e) e) e)) e)))) r316) r46) r283) r223)) r293) r243) (v 55 (v 56 r172 e) r140)) r247) r218) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 2, 4).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e (v 29 (v 32 e (v 17 r326 e)) (v 32 (v 17 r226 e) (v 17 r226 e))))) e)) (v 46 (v 47 e (v 28 e r261)) e)) (v 45 (v 46 e (v 27 (v 30 e (v 32 e r287)) (v 30 r252 r252))) e))))))) (v 33 e (v 34 e r178))) r338) (v 58 (v 59 (v 33 e (v 34 (v 36 (v 37 e (v 79 (v 23 e (v 25 e (v 44 e (v 68 (v 48 e (v 27 e (v 32 e r160))) e)))) r96)) (v 37 e (v 79 (v 23 e (v 44 e (v 27 e (v 32 e (v 30 e r287))))) e))) (v 36 (v 37 e (v 79 (v 25 e (v 44 (v 45 (v 68 (v 48 e (v 27 e (v 32 e (v 29 e r226)))) e) e) e)) e)) (v 79 r241 e)))) r213) (v 48 r236 r0))) r126) r108) (v 55 r335 r49)) (v 55 r327 r49)) r358) r260) r304) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 3, 0).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 e (v 45 (v 46 e (v 47 e (v 27 (v 28 e r341) r225))) r16))) (v 44 r192 r69)))))) (v 33 e r72)) (v 59 (v 33 e (v 34 e (v 35 e (v 80 (v 26 (v 44 e (v 45 (v 46 (v 69 e (v 15 e (v 39 e (v 43 e r359)))) r36) r62)) (v 44 r44 (v 28 (v 32 e (v 29 e r286)) (v 32 r359 (v 29 r158 r158))))) r155)))) r151)) (v 58 (v 59 (v 33 e (v 34 (v 36 e (v 37 (v 79 (v 23 e (v 26 e (v 44 e (v 68 (v 47 e (v 27 e r339)) e)))) (v 23 (v 26 e r197) r17)) (v 79 (v 23 e (v 44 e (v 27 e (v 31 e (v 29 e r152))))) r86))) r89)) r320) r200)) r147) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 29 e (v 27 e (v 28 r123 e))))) r16))) r352) r40))) r71) r42) (v 48 (v 34 (v 35 e (v 77 (v 80 (v 26 (v 23 e (v 66 (v 46 e (v 69 (v 15 e (v 28 e (v 29 e r310))) e)) r16)) r1) r1) r1)) (v 35 e (v 66 (v 45 (v 46 (v 69 (v 15 e (v 28 e (v 29 e r322))) e) e) e) e))) r31)) r229) r298)) (v 55 (v 56 r205 e) e)) r353) r258) r251) r309) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 3, 1).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e r252)) e)) (v 46 (v 47 e (v 28 e (v 30 (v 31 e (v 16 r328 e)) (v 31 (v 16 r224 e) (v 16 r224 e))))) e)) (v 45 (v 46 (v 47 e (v 28 (v 29 e (v 31 e r286)) (v 29 r261 r261))) e) e))))))) (v 33 r206 r237)) (v 59 (v 33 e (v 34 e (v 35 (v 37 (v 80 (v 24 e (v 26 e (v 44 e (v 45 e (v 28 e (v 31 e r160)))))) (v 24 e r17)) (v 80 (v 24 e (v 44 (v 45 e (v 28 e (v 31 e (v 30 e r224)))) e)) e)) (v 80 (v 26 e (v 44 r44 (v 28 e (v 31 e (v 29 e r286))))) e)))) r318)) r161) r130) r54) r248) r269) (v 55 r171 r49)) r271) r275) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 3, 2).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 e (v 46 (v 47 (v 48 e (v 30 e (v 31 e (v 16 e r152)))) e) e)) (v 45 (v 46 (v 47 e (v 28 r332 (v 29 r322 r322))) (v 27 (v 29 e (v 32 e (v 17 e r349))) (v 29 e r305))) e))))))) r296) r242) r145) r119) (v 56 (v 57 (v 58 (v 59 (v 34 (v 35 e (v 36 e (v 37 (v 77 (v 23 e (v 26 e (v 66 (v 46 e (v 47 e (v 29 e (v 32 e r314)))) r16))) r39) (v 77 (v 23 e (v 66 (v 46 e (v 29 e (v 32 e (v 27 e (v 17 (v 20 e e) e))))) e)) e)))) (v 35 e (v 36 e (v 77 (v 26 e (v 66 (v 45 (v 46 (v 47 e (v 29 e (v 32 e (v 28 e r344)))) e) e) e)) e)))) r316) r46) r283) r223)) r293) r243) (v 55 (v 56 r172 e) r140)) r247) r218) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 3, 3).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 e (v 45 (v 46 e (v 47 e r314)) (v 46 (v 47 e (v 28 e (v 29 e (v 30 (v 31 e (v 32 r344 e)) e)))) e)))) (v 44 r192 (v 45 (v 46 e (v 27 e (v 29 e r323))) r160))))))) (v 33 e r284)) (v 59 (v 33 e (v 34 e (v 35 (v 37 (v 80 (v 24 e (v 26 e (v 44 e (v 45 e (v 28 e r282))))) r307) (v 80 (v 24 e r86) e)) (v 80 r241 r86)))) r151)) (v 58 (v 59 (v 33 e (v 34 e (v 36 e (v 79 r241 e)))) r151) (v 48 r151 r0))) (v 57 (v 58 (v 59 (v 33 e (v 35 (v 36 e (v 37 (v 78 (v 24 e (v 26 e (v 44 e (v 67 (v 47 e (v 30 e (v 32 e (v 28 e r354)))) e)))) (v 24 (v 26 e (v 44 e (v 89 r128 e))) r17)) (v 78 (v 24 e (v 44 (v 67 (v 47 e (v 30 e (v 32 e (v 28 e r224)))) e) e)) (v 44 (v 89 r128 e) e)))) r20)) (v 33 (v 35 (v 36 (v 78 e r113) (v 78 e r0)) (v 36 (v 78 r114 r0) e)) r115)) (v 48 (v 33 e (v 35 (v 78 (v 80 r129 (v 24 (v 26 (v 44 e r59) e) e)) r117) e)) (v 22 e r185))) r118)) (v 56 (v 57 (v 58 (v 59 (v 34 e (v 35 e (v 36 e (v 77 (v 26 (v 66 e (v 45 (v 46 (v 47 e (v 15 e (v 40 e (v 42 e (v 28 e r158))))) r18) r19)) (v 66 (v 45 (v 46 (v 47 e (v 29 (v 31 e (v 28 e r158)) (v 31 (v 28 e r158) (v 28 r286 r158)))) e) e) e)) (v 88 (v 45 r19 e) e))))) r72) (v 48 (v 34 e (v 35 (v 77 (v 80 (v 26 (v 24 e (v 66 (v 45 e (v 69 (v 15 e (v 28 e (v 29 e (v 31 e r159)))) e)) r44)) r14) r14) r14) (v 66 (v 45 (v 46 (v 69 (v 15 e (v 28 e (v 29 e (v 31 e r286)))) e) e) e) e))) r31)) (v 47 (v 48 (v 34 (v 77 r317 (v 79 (v 25 e (v 26 (v 23 e (v 88 e e)) e)) r350)) (v 77 (v 79 r47 e) r11)) r31) (v 77 (v 23 e (v 66 (v 34 r2 e) e)) e))) (v 46 (v 47 (v 48 (v 77 (v 78 r222 (v 24 (v 25 e (v 26 e (v 66 (v 89 e e) e))) r10)) (v 78 (v 24 e r350) (v 24 r350 e))) r35) (v 77 (v 78 (v 24 (v 69 (v 26 (v 66 (v 67 e (v 13 e r227)) (v 67 e r128)) (v 66 r59 e)) (v 66 r59 e)) (v 66 (v 67 (v 35 r227 e) e) e)) (v 66 (v 89 r128 e) e)) (v 88 r59 e))) r74))) (v 55 (v 56 r205 r0) e)) r243) (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 e (v 34 (v 134 (v 36 e r1) e) e)) r0) r0) e) e) r140)) (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 e (v 133 (v 35 (v 36 e (v 122 (v 24 r17 e) e)) e) e)) r0) r0) e) e) (v 77 (v 122 (v 24 r10 e) e) e))) (v 154 (v 56 r292 r217) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 3, 4).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 e (v 45 (v 46 e (v 47 e (v 27 (v 28 e (v 29 e (v 32 e r226))) r225))) (v 46 (v 47 e (v 28 e (v 29 e (v 30 r306 e)))) e)))) (v 44 (v 45 e (v 46 (v 47 e (v 28 (v 30 (v 31 e (v 16 e r328)) (v 31 e (v 16 r224 r224))) (v 30 r306 (v 31 r158 (v 16 (v 18 (v 21 (v 5 e e) e) e) e))))) (v 27 r360 r360))) (v 45 (v 46 e (v 27 r312 (v 29 e r252))) e))))))) (v 33 e r284)) r300) r133) (v 57 (v 58 r176 (v 48 (v 33 r253 (v 35 (v 78 (v 80 (v 26 r146 (v 24 e (v 28 e (v 30 e (v 31 e (v 18 e r158)))))) r14) r30) r86)) r82)) (v 47 r66 r0))) r75) (v 55 r335 e)) (v 55 r327 e)) r244) r184) r289) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 4, 0).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 r204 (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 e (v 45 (v 46 e (v 47 e (v 27 (v 28 e r281) r225))) r16))) (v 44 (v 45 (v 46 e (v 47 e (v 27 e (v 28 r360 e)))) r16) r69)))))) (v 33 r206 r72)) (v 59 (v 33 r193 (v 34 e (v 35 e (v 80 (v 26 (v 44 e r321) (v 44 (v 45 (v 46 e (v 28 e r310)) (v 28 e (v 32 e r359))) e)) r177)))) r207)) (v 58 (v 59 (v 33 r268 (v 34 (v 36 (v 37 e (v 79 e r249)) (v 37 (v 79 (v 23 e (v 26 e (v 44 e (v 68 (v 47 e (v 27 e (v 30 e (v 31 e (v 28 e (v 32 e (v 49 r224 e))))))) e)))) r39) (v 79 (v 23 e (v 44 r2 (v 27 e (v 30 e r323)))) r86))) (v 36 (v 37 e r50) (v 79 (v 26 e (v 44 (v 45 (v 68 (v 47 (v 37 e (v 27 r333 (v 30 e (v 31 r152 r152)))) e) e) e) e)) e)))) r202) r230)) r68) r138) r313) r331) r186) r211) r324) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 4, 1).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 (v 34 e (v 35 e (v 36 e (v 37 e (v 22 e (v 45 e (v 46 (v 47 e (v 48 e (v 28 r341 r341))) (v 47 (v 48 e (v 27 r160 r160)) e)))))))) (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e (v 30 e r305))) r314)) (v 46 (v 47 e (v 28 e (v 29 r261 r261))) e)) r69)))))) r337) r216) r104) r83) r141) r299) r245) r196) r319) (v 154 (v 56 r292 e) e)) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 4, 2).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 e (v 44 (v 45 (v 46 e (v 47 (v 48 e (v 27 e (v 30 (v 31 e (v 17 r328 e)) (v 31 r342 r342)))) e)) (v 46 (v 47 e (v 28 e r359)) e)) (v 45 (v 46 e (v 27 (v 30 e (v 32 e (v 17 e (v 18 (v 20 e e) e)))) (v 30 e r305))) e))))))) (v 33 e (v 34 e r178))) r338) (v 58 (v 59 (v 33 e (v 34 (v 36 (v 37 e (v 79 (v 23 e (v 25 e (v 44 e (v 68 (v 48 e (v 27 e r281)) e)))) r96)) (v 37 e (v 79 (v 23 e (v 44 e (v 27 e (v 30 e (v 32 e (v 17 e (v 20 e e))))))) e))) (v 36 (v 37 e (v 79 (v 25 e (v 44 (v 45 (v 68 (v 48 e (v 27 e (v 30 e (v 31 e r328)))) e) e) e)) e)) (v 79 r241 e)))) r213) (v 48 r236 r0))) r126) r108) (v 55 r335 r49)) (v 55 r327 r49)) r358) r260) r304) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 4, 3).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 e (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 e (v 45 (v 46 e (v 47 e (v 27 (v 28 e (v 30 e (v 31 e r224))) r225))) (v 46 (v 47 e (v 28 e (v 29 (v 31 e (v 32 r158 e)) (v 31 e (v 32 r158 e))))) e)))) (v 44 (v 45 e (v 46 (v 47 e (v 28 (v 29 e (v 32 r286 (v 16 r349 r349))) (v 29 (v 32 r158 r158) (v 32 r158 (v 16 (v 19 (v 20 (v 5 e e) e) e) e))))) (v 27 r160 r160))) (v 45 (v 46 e (v 27 r333 (v 30 e r323))) e))))))) (v 33 e r284)) r300) r133) (v 57 (v 58 r176 (v 48 (v 33 r253 (v 35 (v 78 (v 80 (v 26 r146 (v 24 e (v 28 e (v 29 e (v 32 e (v 20 e r158)))))) r14) r30) r86)) r82)) (v 47 r66 r0))) r75) (v 55 r335 e)) (v 55 r327 e)) r244) r184) r289) , ?_⟩
    decide +kernel
  · -- Anchor positions (0, 4, 4).
    refine ⟨ (v 99 (v 100 (v 101 (v 102 (v 103 (v 55 (v 56 (v 57 (v 58 (v 59 (v 33 (v 34 e (v 35 e (v 36 e (v 37 e (v 22 e (v 45 e (v 46 e (v 47 (v 48 e (v 27 e r315)) r314)))))))) (v 34 e (v 35 e (v 36 e (v 37 (v 26 e (v 44 (v 45 e r254) r192)) (v 44 (v 45 e (v 46 e (v 27 r282 r282))) r44)))))) (v 33 r206 r284)) (v 59 (v 33 r246 (v 34 e (v 35 e (v 80 (v 26 (v 44 e r192) r155) r155)))) r207)) (v 58 (v 59 (v 33 (v 34 e (v 36 (v 37 e (v 79 (v 22 e (v 25 e (v 45 e (v 68 (v 48 e (v 27 e (v 30 e (v 32 e (v 29 e (v 31 e (v 49 e (v 17 (v 52 e e) e)))))))) e)))) (v 22 e (v 25 (v 45 e r263) e)))) (v 37 e (v 79 r131 e)))) (v 34 (v 36 (v 37 e (v 79 e (v 23 e (v 25 (v 44 e r263) e)))) (v 37 e r50)) (v 36 (v 37 (v 79 e r47) (v 79 (v 25 e (v 44 (v 45 (v 68 (v 48 e (v 27 e (v 30 e (v 32 e r224)))) (v 38 e (v 41 e (v 43 e (v 18 e (v 20 e (v 60 e r152))))))) e) e)) (v 44 (v 45 r263 e) e))) (v 79 (v 26 e (v 44 (v 45 (v 68 (v 47 (v 37 e (v 27 e (v 30 r252 (v 32 r152 r287)))) e) e) e) e)) e)))) (v 33 (v 34 e (v 36 (v 79 r212 (v 22 (v 25 (v 81 e e) e) e)) e)) (v 34 (v 36 (v 79 e r1) e) r132))) (v 48 (v 33 (v 34 e (v 79 r79 r0)) (v 34 (v 79 e r1) r86)) r0))) (v 57 (v 58 (v 59 (v 33 (v 35 e (v 36 e (v 37 (v 78 (v 22 e (v 26 e (v 67 e r16))) (v 22 (v 26 e (v 11 e (v 89 r16 e))) r17)) (v 78 (v 22 (v 11 e (v 67 r203 (v 46 (v 47 e (v 40 e (v 42 e (v 28 e r344)))) e))) (v 67 (v 46 (v 47 e (v 29 e (v 31 e (v 28 r286 r158)))) (v 29 e (v 31 e (v 27 r159 r159)))) e)) (v 11 (v 89 e e) e))))) (v 35 e r20)) r57) (v 48 (v 33 (v 35 (v 78 e (v 80 e (v 26 (v 22 (v 24 e (v 11 (v 89 e e) e)) e) e))) (v 78 (v 80 (v 26 (v 22 e (v 67 e r62)) (v 22 (v 11 e (v 67 r16 e)) (v 28 e (v 29 e r261)))) r60) (v 22 (v 80 (v 26 (v 11 (v 89 e r62) (v 89 r62 e)) e) e) e))) r63) r64)) (v 47 (v 48 (v 33 (v 78 (v 79 (v 25 e (v 26 e (v 22 e (v 67 (v 68 r4 e) e)))) r47) (v 79 (v 25 e r77) r10)) (v 78 r48 e)) (v 22 (v 78 (v 79 (v 25 (v 70 e r55) r55) r55) e) e)) (v 22 (v 78 (v 79 (v 69 r77 e) e) r55) r185)))) (v 56 (v 57 (v 58 (v 59 (v 34 e (v 35 e (v 36 e (v 77 (v 26 e (v 66 r44 e)) e)))) r72) (v 48 (v 34 e (v 35 e (v 66 r44 e))) e)) (v 47 (v 48 (v 34 (v 77 r317 r48) (v 77 r48 e)) r31) (v 77 (v 23 e r45) e))) r137)) (v 55 (v 56 (v 57 (v 58 (v 158 r207 e) e) r0) e) e)) (v 55 (v 56 (v 57 r259 r0) r64) e)) (v 55 (v 56 (v 156 (v 58 (v 59 (v 33 (v 34 e r194) (v 34 (v 134 (v 36 (v 37 e r1) e) e) (v 123 (v 25 r17 e) e))) r103) r0) r0) r82) (v 77 (v 23 (v 123 (v 25 r106 e) e) e) e))) (v 55 (v 155 (v 57 (v 58 (v 59 (v 33 (v 133 (v 35 e (v 36 e (v 22 (v 122 r17 e) e))) r15) r162) e) (v 22 (v 122 (v 24 e (v 11 (v 111 r15 e) e)) e) e)) (v 22 (v 122 r11 e) e)) e) e)) (v 154 (v 56 r288 e) e)) , ?_⟩
    decide +kernel
set_option maxHeartbeats 1600000 in
/-- Numeric consequence of the five class sizes summing to 22. Each pair
of side counts is bounded by the corresponding class sizes less one. -/
lemma capacity_bound (n : Fin 5 → ℕ) (positive : ∀ i,1 ≤ n i)
    (total : (∑ i,n i)=22) (b c : Fin 5)
    (lp rp lq rq lr rr : ℕ)
    (hp : lp<n 2 ∧ rp<n 3) (hq : lq<n (b+2) ∧ rq<n (b+3))
    (hr : lr<n (c+2) ∧ rr<n (c+3)) :
  let fee (t a : Fin 5) (l r : ℕ) := if t=a ∨ t=a+1 then l else if t=a+2 then 0 else r
  let same (t b : Fin 5) := if b≠0 ∧ (((0:Fin 5)=t+2 ∨ (0:Fin 5)=t+4) ↔ (b=t+2 ∨ b=t+4)) then 1 else 0
  let ded (t a : Fin 5) (h : ℕ) := if t=a+2 then h else 0
  ∃ t : Fin 5, n t*n (t+1)+fee t 0 lp rp+fee t b lq rq+fee t c lr rr+(same t b+same t c) ≤
    25+max (ded t 0 (lp*rp)) (max (ded t b (lq*rq)) (ded t c (lr*rr))) := by
  intro fee same ded
  let leaf (b c : Fin 5) (lo hi : Fin 11 → ℕ) :=
    let total := lo 0+lo 1+lo 2+lo 3+lo 4
    let cap (i : Fin 5) := min (hi (Fin.ofNat 11 i.val)) (22+lo (Fin.ofNat 11 i.val)-total)
    let l (a : Fin 5) (i : Fin 11) := min (hi i) (cap (a+2)-1)
    let r (a : Fin 5) (i : Fin 11) := min (hi i) (cap (a+3)-1)
    decide (22 < total ∨ hi 0+hi 1+hi 2+hi 3+hi 4 < 22 ∨
      ∃ t : Fin 5, cap t*cap (t+1)+fee t 0 (l 0 5) (r 0 6)+fee t b (l b 7) (r b 8)+
        fee t c (l c 9) (r c 10)+(same t b+same t c) ≤
        25+max (ded t 0 (lo 5*lo 6)) (max (ded t b (lo 7*lo 8)) (ded t c (lo 9*lo 10))))
  let audit (b c : Fin 5) (tr : BinaryTree ℕ) := BinaryTree.rec
    (motive:=fun _ => (Fin 11 → ℕ) → (Fin 11 → ℕ) → Bool)
    (leaf b c) (fun s _ _ l r lo hi =>
      l lo (Function.update hi (Fin.ofNat 11 s) (s/11)) &&
      r (Function.update lo (Fin.ofNat 11 s) (s/11+1)) hi) tr
  let initLo (i : Fin 11) := if i.val<5 then 1 else 0
  let initHi (i : Fin 11) := if i.val<5 then 18 else 17
  obtain ⟨tr,test⟩ : ∃ tr, audit b c tr initLo initHi=true := by
    exact all_subdivisions b c
  let x : Fin 11 → ℕ := ![n 0,n 1,n 2,n 3,n 4,lp,rp,lq,rq,lr,rr]
  have sum : n 0+n 1+n 2+n 3+n 4=22 := by simpa only [Fin.sum_univ_five] using total
  have pos0 := positive 0; have pos1 := positive 1; have pos2 := positive 2
  have pos3 := positive 3; have pos4 := positive 4
  have maxN (i) : n i ≤ 18 := by
    fin_cases i
    · change n 0 ≤ 18; omega
    · change n 1 ≤ 18; omega
    · change n 2 ≤ 18; omega
    · change n 3 ≤ 18; omega
    · change n 4 ≤ 18; omega
  have initLow (i) : initLo i ≤ x i := by fin_cases i <;> simp [initLo,x,positive]
  have initHigh (i) : x i ≤ initHi i := by
    have u := maxN (b+2); have v := maxN (b+3)
    have w := maxN (c+2); have y := maxN (c+3)
    fin_cases i
    · change n 0 ≤ 18; exact maxN _
    · change n 1 ≤ 18; exact maxN _
    · change n 2 ≤ 18; exact maxN _
    · change n 3 ≤ 18; exact maxN _
    · change n 4 ≤ 18; exact maxN _
    · change lp ≤ 17; omega
    · change rp ≤ 17; omega
    · change lq ≤ 17; omega
    · change rq ≤ 17; omega
    · change lr ≤ 17; omega
    · change rr ≤ 17; omega
  apply interval_audit (leaf b c) x _ _ tr initLo initHi initLow initHigh test
  intro lo hi low high accepted
  let tot := lo 0+lo 1+lo 2+lo 3+lo 4
  let cap (i : Fin 5) := min (hi (Fin.ofNat 11 i.val)) (22+lo (Fin.ofNat 11 i.val)-tot)
  have compare (i : Fin 5) : n i ≤ cap i := by
    have l0 : lo 0 ≤ n 0 := low 0; have l1 : lo 1 ≤ n 1 := low 1
    have l2 : lo 2 ≤ n 2 := low 2; have l3 : lo 3 ≤ n 3 := low 3
    have l4 : lo 4 ≤ n 4 := low 4
    have ix (j : Fin 5) : x (Fin.ofNat 11 j.val)=n j := by fin_cases j <;> rfl
    apply le_min (by simpa only [ix] using high (Fin.ofNat 11 i.val))
    fin_cases i
    · change n 0 ≤ 22+lo 0-(lo 0+lo 1+lo 2+lo 3+lo 4); omega
    · change n 1 ≤ 22+lo 1-(lo 0+lo 1+lo 2+lo 3+lo 4); omega
    · change n 2 ≤ 22+lo 2-(lo 0+lo 1+lo 2+lo 3+lo 4); omega
    · change n 3 ≤ 22+lo 3-(lo 0+lo 1+lo 2+lo 3+lo 4); omega
    · change n 4 ≤ 22+lo 4-(lo 0+lo 1+lo 2+lo 3+lo 4); omega
  have lowTotal : tot≤22 := calc
    _ ≤ n 0+n 1+n 2+n 3+n 4 := by
      dsimp only [tot]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (low 0) (low 1))
        (low 2)) (low 3)) (low 4)
    _ = 22 := sum
  have highTotal : 22 ≤ hi 0+hi 1+hi 2+hi 3+hi 4 := by
    rw [←sum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (high 0) (high 1))
      (high 2)) (high 3)) (high 4)
  dsimp only [leaf] at accepted
  rw [decide_eq_true_eq] at accepted
  rcases accepted with h|h|⟨t,ht⟩
  · exact ((not_lt_of_ge lowTotal) h).elim
  · exact ((not_lt_of_ge highTotal) h).elim
  refine ⟨t,?_⟩
  have mono (a : Fin 5) {j k J K : ℕ} (u : j ≤ J) (v : k ≤ K) : fee t a j k ≤ fee t a J K := by
    dsimp only [fee]; split_ifs <;> omega
  have small {v : ℕ} {j : Fin 11} {k : Fin 5} (u : v ≤ hi j) (h : v<n k) : v ≤ min (hi j) (cap k-1) :=
    le_min u (by have e := compare k; omega)
  have dmono (a : Fin 5) {u v : ℕ} (h : u ≤ v) : ded t a u ≤ ded t a v := by
    dsimp only [ded]; split_ifs <;> omega
  have x1 := mono 0 (small (j:=5) (high 5 : lp ≤ hi 5) hp.1) (small (j:=6) (high 6 : rp ≤ hi 6) hp.2)
  have x2 := mono b (small (j:=7) (high 7 : lq ≤ hi 7) hq.1) (small (j:=8) (high 8 : rq ≤ hi 8) hq.2)
  have x3 := mono c (small (j:=9) (high 9 : lr ≤ hi 9) hr.1) (small (j:=10) (high 10 : rr ≤ hi 10) hr.2)
  have x0 := Nat.mul_le_mul (compare t) (compare (t+1))
  have dm := max_le_max (dmono 0 (Nat.mul_le_mul (low 5 : _≤lp) (low 6 : _≤rp)))
    (max_le_max (dmono b (Nat.mul_le_mul (low 7 : _≤lq) (low 8 : _≤rq)))
      (dmono c (Nat.mul_le_mul (low 9 : _≤lr) (low 10 : _≤rr))))
  change cap t*cap (t+1)+_+_+_+_ ≤ _ at ht
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add x0 x1) x2) x3) _).trans
    (ht.trans (Nat.add_le_add_left dm _))

set_option maxHeartbeats 2000000 in
/-- Bound a cut by the five ordinary class sizes and the two side neighborhoods
of each exceptional vertex. The class at index t and its successor form the
only monochromatic ordinary boundary. -/
lemma layer_cut (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (O : Finset (Fin 25)) (g : Fin 25 → Fin 5) (z : Fin 3 → Fin 25)
    (a : Fin 3 → Fin 5) (inj : Function.Injective z)
    (out : ∀ u,z u ∉ O) (cover : ∀ i,i∉O → ∃ u,z u=i)
    (coreMap : ∀ i ∈ O,∀ j ∈ O,G.Adj i j → g j=g i+1 ∨ g i=g j+1)
    (side : ∀ u i,i∈O → G.Adj (z u) i → g i=a u ∨ g i=a u+2 ∨ g i=a u+3)
    (special : ∀ u v,G.Adj (z u) (z v) → (u=0 ∧ (v=1 ∨ v=2)) ∨ (v=0 ∧ (u=1 ∨ u=2)))
    (separate : ∀ u v,G.Adj (z u) (z v) → a u≠a v)
    (t : Fin 5) :
    let A (k : Fin 5) := O.filter (fun i => g i=k)
    let N (u : Fin 3) (k : Fin 5) := (A (a u+k)).filter (G.Adj (z u))
    let fee (u : Fin 3) := if t=a u ∨ t=a u+1 then (N u 2).card else
      if t=a u+2 then 0 else (N u 3).card
    let same (u : Fin 3) := if a u≠a 0 ∧ ((a 0=t+2 ∨ a 0=t+4) ↔ (a u=t+2 ∨ a u=t+4)) then 1 else 0
    let missing (u : Fin 3) := if t=a u+2 then (N u 2).card*(N u 3).card else 0
    (A t).card*(A (t+1)).card+fee 0+fee 1+fee 2+(same 1+same 2) ≤
      25+max (missing 0) (max (missing 1) (missing 2)) →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j, if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  intro A N fee same missing bound
  let white (k : Fin 5) := decide (k=t+2 ∨ k=t+4)
  let owner (i : Fin 25) : Fin 3 := if i=z 0 then 0 else if i=z 1 then 1 else 2
  have own (u : Fin 3) : owner (z u)=u := by fin_cases u <;> simp [owner,inj.eq_iff]
  let f (i : Fin 25) := if i∈O then white (g i) else !(white (a (owner i)))
  have fc {i} (hi : i∈O) : f i=white (g i) := if_pos hi
  have fz (u) : f (z u) = !(white (a u)) := by simp [f,out u,own]
  let W (u : Fin 3) := if t=a u ∨ t=a u+1 then N u 2 else if t=a u+2 then ∅ else N u 3
  have wc (u) : (W u).card=fee u := by
    dsimp only [fee,W]
    split_ifs <;> simp
  have ordinaryRule : ∀ k u v : Fin 5, (v=u+1 ∨ u=v+1) →
      (decide (u=k+2 ∨ u=k+4) = decide (v=k+2 ∨ v=k+4)) →
      (u=k ∧ v=k+1) ∨ (v=k ∧ u=k+1) := by decide +kernel
  have sideRule : ∀ k a c : Fin 5, (c=a ∨ c=a+2 ∨ c=a+3) →
      decide (c=k+2 ∨ c=k+4) ≠ decide (a=k+2 ∨ a=k+4) →
      (if k=a ∨ k=a+1 then c=a+2 else if k=a+2 then False else c=a+3) := by decide +kernel
  have whenSide {u i} (hi : i∈O) (h : G.Adj (z u) i) (eq : f (z u)=f i) : i∈W u := by
    have different : white (g i)≠white (a u) := by
      rw [fz,fc hi] at eq
      intro e
      rw [e] at eq
      cases hs : white (a u) <;> simp [hs] at eq
    have rule := sideRule t (a u) (g i) (side u i hi h) different
    by_cases l : t=a u ∨ t=a u+1
    · simp only [l,if_true] at rule
      simp [W,l,N,A,hi,h,rule]
    by_cases r : t=a u+2
    · simp [r] at rule
    · simp only [l,r,if_false] at rule
      simp [W,l,r,N,A,hi,h,rule]
  let rect (U V : Finset (Fin 25)) (i j : Fin 25) : ℕ :=
    if i∈U then if j∈V then 1 else 0 else 0
  have rectSum (U V : Finset (Fin 25)) : (∑ i,∑ j,rect U V i j)=U.card*V.card := by
    simp only [rect]
    simp_rw [← Finset.ite_sum_zero]
    simp
  let block (i j : Fin 25) := if G.Adj i j then rect (A t) (A (t+1)) i j else 0
  let pair (i j : Fin 25) := rect {z 0} {z 1} i j * same 1 + rect {z 0} {z 2} i j * same 2
  let loss (i j : Fin 25) := block i j + (∑ u, rect {z u} (W u) i j) + pair i j
  have between {i j} (hi : i∈O) (hj : j∈O) (h : G.Adj i j) (hl : g i=t ∧ g j=t+1) :
      1 ≤ loss i j := by
    have b : block i j=1 := by simp [block,rect,A,h,hi,hj,hl.1,hl.2]
    dsimp only [loss]; omega
  have incident {u i} (hi : i∈O) (h : G.Adj (z u) i) (eq : f (z u)=f i) : 1≤loss (z u) i := by
    have one : rect {z u} (W u) (z u) i=1 := by simp [rect,whenSide hi h eq]
    have le := Finset.single_le_sum (s:=univ) (f:=fun v : Fin 3 => rect {z v} (W v) (z u) i)
      (fun _ _ => Nat.zero_le _) (mem_univ u)
    dsimp only [loss]; omega
  have zz (u : Fin 3) (leaf : u=1 ∨ u=2) (adj : G.Adj (z 0) (z u))
      (eq : f (z 0)=f (z u)) : 1≤loss (z 0) (z u) := by
    have he : white (a 0)=white (a u) := by simpa only [fz,Bool.not_not] using congrArg Bool.not eq
    have eqv : (a 0=t+2 ∨ a 0=t+4) ↔ (a u=t+2 ∨ a u=t+4) := by
      simpa only [white,decide_eq_decide] using he
    have h : same u=1 := by simp [same,(separate 0 u adj).symm,eqv]
    have b : 1≤pair (z 0) (z u) := by
      rcases leaf with rfl|rfl <;> simp [pair,rect,h,inj.eq_iff]
    dsimp only [loss]; omega
  have charge (i j : Fin 25) :
      (if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ loss i j+loss j i := by
    split_ifs with h
    · obtain ⟨ij,eq⟩ := h
      by_cases hi : i∈O
      · by_cases hj : j∈O
        · have rule := ordinaryRule t (g i) (g j) (coreMap i hi j hj ij) (by simpa only [fc hi,fc hj] using eq)
          rcases rule with l|l
          · have e := between hi hj ij l; omega
          · have e := between hj hi ij.symm l; omega
        · obtain ⟨u,rfl⟩ := cover j hj
          have e := incident hi ij.symm eq.symm; omega
      · obtain ⟨u,rfl⟩ := cover i hi
        by_cases hj : j∈O
        · have e := incident hj ij eq; omega
        · obtain ⟨v,rfl⟩ := cover j hj
          rcases special u v ij with ⟨rfl,leaf⟩|⟨rfl,leaf⟩
          · have e := zz v leaf ij eq; omega
          · have e := zz u leaf ij.symm eq.symm; omega
    · exact Nat.zero_le _
  let B := ∑ i,∑ j,block i j
  have cap (u : Fin 3) : B+missing u ≤ (A t).card*(A (t+1)).card := by
    by_cases pos : t=a u+2
    · have shift : t+1=a u+3 := by rw [pos]; abel
      have cell (i j : Fin 25) :
          block i j + rect (N u 2) (N u 3) i j ≤ rect (A t) (A (t+1)) i j := by
        by_cases a1 : i∈N u 2
        · by_cases a2 : j∈N u 3
          · have hi := mem_filter.mp a1
            have hj := mem_filter.mp a2
            have no : ¬G.Adj i j := fun ij => tri _ (is3Clique_triple_iff.mpr ⟨hi.2,hj.2,ij⟩)
            have left : i∈A t := pos ▸ hi.1
            have right : j∈A (t+1) := shift ▸ hj.1
            simp [block,no,rect,a1,a2,left,right]
          · simp only [rect,a2,if_false,ite_self,add_zero]
            dsimp only [block,rect]; split_ifs <;> omega
        · simp only [rect,a1,if_false,add_zero]
          dsimp only [block,rect]; split_ifs <;> omega
      have total := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => cell i j))
      simpa only [B,sum_add_distrib,rectSum,missing,pos,if_true] using total
    · have cell (i j : Fin 25) : block i j ≤ rect (A t) (A (t+1)) i j := by
        dsimp only [block]; split_ifs <;> omega
      have total := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => cell i j))
      simpa only [B,missing,pos,if_false,add_zero,rectSum] using total
  have maxCap : B+max (missing 0) (max (missing 1) (missing 2)) ≤ (A t).card*(A (t+1)).card := by
    have a := cap 0; have b := cap 1; have c := cap 2; omega
  have sumPair : (∑ i,∑ j,pair i j)=same 1+same 2 := by simp only [pair,sum_add_distrib,←sum_mul,rectSum,card_singleton,one_mul]
  have count : (∑ i,∑ j,loss i j)=B+fee 0+fee 1+fee 2+(same 1+same 2) := by
    simp only [loss,Fin.sum_univ_three,sum_add_distrib,rectSum,sumPair,card_singleton,one_mul,wc,B]
    omega
  have transpose : (∑ i,∑ j,loss j i)=∑ i,∑ j,loss i j := sum_comm
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => charge i j))
  simp only [sum_add_distrib,transpose,count] at h
  exact ⟨f,by omega⟩

/-- The two-neighbor classification on the pentagon, restricted to the
complement of the vertices with a unique cycle neighbor. -/
lemma pentagon_profiles {V : Type*} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : Fin 5 → V) (cycle : ∀ i, G.Adj (v i) (v (i+1)))
    (dom : ∀ x, ∃ i, G.Adj x (v i)) :
    ∃ g : V → Fin 5, (∀ x, ¬(∃! j, G.Adj x (v j)) → ∀ i,
      G.Adj x (v i) ↔ (i=g x+1 ∨ g x=i+1)) ∧ ∀ x, ¬(∃! i, G.Adj x (v i)) →
      ∀ y, ¬(∃! i, G.Adj y (v i)) →
        G.Adj x y → g y=g x+1 ∨ g x=g y+1 := by
  classical
  let S (x : V) := univ.filter (fun i : Fin 5 => G.Adj x (v i))
  have mem (x : V) (i : Fin 5) : i ∈ S x ↔ G.Adj x (v i) := by simp [S]
  have classify : ∀ T : Finset (Fin 5), 2 ≤ T.card → (∀ i ∈ T, i+1 ∉ T) →
      ∃ a : Fin 5, ∀ i, i ∈ T ↔ (i=a+1 ∨ a=i+1) := by decide +kernel
  have common : ∀ a b : Fin 5, ¬(b=a+1 ∨ a=b+1) →
      ∃ i, (i=a+1 ∨ a=i+1) ∧ (i=b+1 ∨ b=i+1) := by decide +kernel
  have label (x : V) : ∃ a : Fin 5, ∀ i, ¬(∃! j, G.Adj x (v j)) →
      (i ∈ S x ↔ (i=a+1 ∨ a=i+1)) := by
    by_cases single : ∃! i, G.Adj x (v i)
    · exact ⟨0, fun _ h => (h single).elim⟩
    · obtain ⟨i,hi⟩ := dom x
      have pos : 0 < (S x).card := Finset.card_pos.mpr ⟨i,(mem x i).mpr hi⟩
      have two : 2 ≤ (S x).card := by
        by_contra! small
        obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (S x).card = 1 by omega)
        apply single
        have eq (k : Fin 5) : G.Adj x (v k) ↔ k = j := by rw [← mem,hj,mem_singleton]
        exact ⟨j,(eq j).mpr rfl,fun k hk => (eq k).mp hk⟩
      obtain ⟨a,ha⟩ := classify (S x) two
        (fun j hj hk => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem x j).mp hj,(mem x _).mp hk,cycle j⟩))
      exact ⟨a,fun i _ => ha i⟩
  choose g hg using label
  refine ⟨g,fun x hx i => (mem x i).symm.trans (hg x i hx),fun x hx y hy xy => ?_⟩
  by_contra hn
  obtain ⟨i,hi,hj⟩ := common _ _ hn
  exact tri _ (is3Clique_triple_iff.mpr
    ⟨xy,(mem x i).mp ((hg x i hx).mpr hi),(mem y i).mp ((hg y i hy).mpr hj)⟩)


set_option maxHeartbeats 1600000 in
/-- Order the exceptions so that the last two are nonadjacent. The first
can be incident with both exceptional edges. -/
lemma cut_of_ordered_triple (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (cycle : ∀ i,G.Adj (v i) (v (i+1))) (dom : ∀ x,∃ i,G.Adj x (v i))
    (p q r : Fin 25) (pq : p≠q) (rp : r≠p) (rq : r≠q)
    (noQ : ¬G.Adj r q)
    (exceptions : ∀ x, (∃! k,G.Adj x (v k)) ↔ x=p ∨ x=q ∨ x=r) :
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  let z : Fin 3 → Fin 25 := ![p,q,r]
  have inj : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,pq,pq.symm,rp,rp.symm,rq,rq.symm]
  have ex (u : Fin 3) : ∃! k,G.Adj (z u) (v k) := (exceptions _).mpr (by fin_cases u <;> simp [z])
  choose a ha hu using ex
  let V (k : Fin 5) := v (k+a 0)
  let A (u : Fin 3) := a u-a 0
  have A0 : A 0=0 := sub_self _
  have separate (u w : Fin 3) (h : G.Adj (z u) (z w)) : A u≠A w := by
    intro e
    have eq : a u = a w := by
      simpa only [A,sub_add_cancel] using congrArg (fun k : Fin 5 => k+a 0) e
    exact tri _ (is3Clique_triple_iff.mpr ⟨h,ha u,by simpa only [eq] using ha w⟩)
  have unique (u : Fin 3) (k : Fin 5) : G.Adj (z u) (V k) ↔ k=A u := by
    constructor
    · intro h
      exact eq_sub_iff_add_eq.mpr (hu u (k+a 0) h)
    · rintro rfl
      simpa only [V,A,sub_add_cancel] using ha u
  have cyc (k : Fin 5) : G.Adj (V k) (V (k+1)) := by
    simpa only [V,add_right_comm] using cycle (k+a 0)
  have hits (x) : ∃ i,G.Adj x (V i) := by
    obtain ⟨k,h⟩ := dom x
    exact ⟨k-a 0,by simpa only [V,sub_add_cancel] using h⟩
  let X := ({p,q,r} : Finset (Fin 25))
  let O := Xᶜ
  have out (u) : z u ∉ O := by fin_cases u <;> simp [z,O,X]
  have cover (i) (h : i∉O) : ∃ u,z u=i := by
    have h' : i=p ∨ i=q ∨ i=r := by
      have mem : i∈X := by simpa only [O,mem_compl,not_not] using h
      simpa [X] using mem
    rcases h' with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  have reg {x} (hx : x∈O) : ¬∃! i,G.Adj x (V i) := by
    rintro ⟨i,hi,only⟩
    have old : ∃! k,G.Adj x (v k) := by
      refine ⟨i+a 0,hi,fun k hk => ?_⟩
      have kEq := only (k-a 0) (by simpa only [V,sub_add_cancel] using hk)
      exact (sub_eq_iff_eq_add.mp kEq)
    have mem := (exceptions x).mp old
    exact (mem_compl.mp hx) (by simpa [X] using mem)
  have prev (k : Fin 5) : G.Adj (V k) (V (k+4)) := by
    have eq : k+4+1=k := by omega
    simpa only [eq] using (cyc (k+4)).symm
  have cycleIn (k : Fin 5) : V k ∈ O := by
    by_contra h
    obtain ⟨u,eu⟩ := cover _ h
    have x := (unique u (k+1)).mp (eu ▸ cyc k)
    have y := (unique u (k+4)).mp (eu ▸ prev k)
    omega
  obtain ⟨g,prof,maps⟩ := pentagon_profiles G tri V cyc hits
  have fixed (k : Fin 5) : g (V k)=k := by
    have h := (prof _ (reg (cycleIn k)) _).mp (cyc k)
    have j := (prof _ (reg (cycleIn k)) _).mp (prev k)
    omega
  let C (k : Fin 5) := O.filter (fun i => g i=k)
  let N (u : Fin 3) (k : Fin 5) := (C (A u+k)).filter (G.Adj (z u))
  let n (k) := (C k).card
  have head (k : Fin 5) : V k ∈ C k := mem_filter.mpr ⟨cycleIn k,fixed k⟩
  have pos (k) : 1 ≤ n k := card_pos.mpr ⟨_,head k⟩
  have total : (∑ k,n k)=22 := calc
    _ = O.card := by
      simpa [n,C] using Finset.sum_card_fiberwise_eq_card_filter O univ g
    _ = 22 := by
      change Xᶜ.card=22
      rw [Finset.card_compl]
      simp [X,pq,rp.symm,rq.symm]
  have strict (u : Fin 3) (k : Fin 5) (nz : k≠0) : (N u k).card<n (A u+k) := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _,?_⟩
    intro eq
    have mem : V (A u+k)∈N u k := eq ▸ head _
    have ea := (unique u _).mp (mem_filter.mp mem).2
    exact nz (by omega)
  have pairBound (u : Fin 3) : (N u 2).card<n (A u+2) ∧ (N u 3).card<n (A u+3) :=
    ⟨strict u 2 (by decide),strict u 3 (by decide)⟩
  have adjSides (u i) (hi : i∈O) (zi : G.Adj (z u) i) : g i=A u ∨ g i=A u+2 ∨ g i=A u+3 := by
    have no : ¬(A u=g i+1 ∨ g i=A u+1) := fun h => tri _ (is3Clique_triple_iff.mpr
      ⟨zi,(unique u _).mpr rfl,(prof i (reg hi) _).mpr h⟩)
    omega
  have special (u w : Fin 3) (h : G.Adj (z u) (z w)) :
      (u=0 ∧ (w=1 ∨ w=2)) ∨ (w=0 ∧ (u=1 ∨ u=2)) := by
    have nq : ¬G.Adj q r := fun e => noQ e.symm
    fin_cases u <;> fin_cases w <;> first | decide | exact (G.loopless.irrefl _ h).elim | exact (noQ h).elim | exact (nq h).elim
  obtain ⟨t,ht⟩ := capacity_bound n pos total (A 1) (A 2)
    (N 0 2).card (N 0 3).card (N 1 2).card (N 1 3).card (N 2 2).card (N 2 3).card
    (by simpa only [A0,zero_add] using pairBound 0) (pairBound 1) (pairBound 2)
  apply layer_cut G tri O g z A inj out cover (fun i hi j hj => maps i (reg hi) j (reg hj))
    adjSides special separate t
  change n t*n (t+1)+_+_+_+_ ≤ _
  dsimp only at ht
  simpa only [N,C,A0,zero_add] using ht

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

/-- In a triangle-free graph any three distinct vertices have a nonadjacent pair.
Permuting the exceptions puts that pair at the ends of the possible path. -/
lemma cut_of_three_exceptions (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (cycle : ∀ i,G.Adj (v i) (v (i+1))) (dom : ∀ x,∃ i,G.Adj x (v i))
    (p q r : Fin 25) (pq : p≠q) (rp : r≠p) (rq : r≠q)
    (exceptions : ∀ x, (∃! k,G.Adj x (v k)) ↔ x=p ∨ x=q ∨ x=r) :
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  by_cases qr : G.Adj r q
  · by_cases pr : G.Adj r p
    · have miss : ¬G.Adj p q := fun adj => tri _ (is3Clique_triple_iff.mpr ⟨pr,qr,adj⟩)
      apply cut_of_ordered_triple G tri v cycle dom r q p rq rp.symm pq miss
      intro x
      rw [exceptions]; tauto
    · apply cut_of_ordered_triple G tri v cycle dom q p r pq.symm rq rp pr
      intro x
      rw [exceptions]; tauto
  · exact cut_of_ordered_triple G tri v cycle dom p q r pq rp rq qr exceptions

end ErdosCutHelpers

open Finset in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3.H2 := by
  classical
  intro G tri w d m _ _ _ _ _ _ _ v cycle dom X _ p q r hX hpq rp rq _ _ _ _
  have ex : ∀ x, (∃! k, G.Adj x (v k)) ↔ x = p ∨ x = q ∨ x = r := by
    intro x
    have : x ∈ X ↔ x ∈ ({p,q,r} : Finset (Fin 25)) := by rw [hX]
    simpa [X] using this
  exact ErdosCutHelpers.cut_of_three_exceptions G tri v cycle dom p q r (G.ne_of_adj hpq) rp rq ex

