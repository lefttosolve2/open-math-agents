import OMAStatements.S_mo_497283
import Mathlib

namespace OMA.P497283

open OMA.S_mo_497283

def lit : List (ℕ × ℕ) :=
  [(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0, 56), (8, 0), (11, 24), (15, 56), (16, 0), (19, 24), (23, 56), (24, 0), (27, 24), (31, 56), (32, 0), (32, 12), (32, 20), (32, 24), (32, 36), (32, 44), (32, 52), (32, 56), (40, 0), (43, 24), (47, 56), (48, 0), (51, 24), (55, 56), (56, 0), (56, 15), (56, 23), (56, 24), (56, 39), (56, 47), (56, 55), (56, 56)]

theorem lit_eq : cells.map runs = lit := by decide +kernel

theorem rl_cons (c : ℕ × ℕ) (rest chosen : List (ℕ × ℕ)) : rookList (c :: rest) chosen =
    List.zipWith (· + ·) (rookList rest chosen)
      (if chosen.all (fun d => c.1 != d.1 && c.2 != d.2) then
        0 :: (rookList rest (c :: chosen)).take 7
      else [0, 0, 0, 0, 0, 0, 0, 0]) := rfl

theorem n0 : rookList (lit.drop 14) [] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n1 : rookList (lit.drop 14) [(23, 56)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n2 : rookList (lit.drop 13) [] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n0, n1]
  decide +kernel

theorem n3 : rookList (lit.drop 14) [(19, 24)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n4 : rookList (lit.drop 14) [(23, 56), (19, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n5 : rookList (lit.drop 13) [(19, 24)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n3, n4]
  decide +kernel

theorem n6 : rookList (lit.drop 12) [] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n2, n5]
  decide +kernel

theorem n7 : rookList (lit.drop 14) [(16, 0)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n8 : rookList (lit.drop 14) [(23, 56), (16, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n9 : rookList (lit.drop 13) [(16, 0)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n7, n8]
  decide +kernel

theorem n10 : rookList (lit.drop 14) [(19, 24), (16, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n11 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n12 : rookList (lit.drop 13) [(19, 24), (16, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n10, n11]
  decide +kernel

theorem n13 : rookList (lit.drop 12) [(16, 0)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n9, n12]
  decide +kernel

theorem n14 : rookList (lit.drop 11) [] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n6, n13]
  decide +kernel

theorem n15 : rookList (lit.drop 14) [(15, 56)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n16 : rookList (lit.drop 13) [(15, 56)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n15]
  decide +kernel

theorem n17 : rookList (lit.drop 14) [(19, 24), (15, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n18 : rookList (lit.drop 13) [(19, 24), (15, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n17]
  decide +kernel

theorem n19 : rookList (lit.drop 12) [(15, 56)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n16, n18]
  decide +kernel

theorem n20 : rookList (lit.drop 14) [(16, 0), (15, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n21 : rookList (lit.drop 13) [(16, 0), (15, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n20]
  decide +kernel

theorem n22 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n23 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n22]
  decide +kernel

theorem n24 : rookList (lit.drop 12) [(16, 0), (15, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n21, n23]
  decide +kernel

theorem n25 : rookList (lit.drop 11) [(15, 56)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n19, n24]
  decide +kernel

theorem n26 : rookList (lit.drop 10) [] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n14, n25]
  decide +kernel

theorem n27 : rookList (lit.drop 14) [(11, 24)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n28 : rookList (lit.drop 14) [(23, 56), (11, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n29 : rookList (lit.drop 13) [(11, 24)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n27, n28]
  decide +kernel

theorem n30 : rookList (lit.drop 12) [(11, 24)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n29]
  decide +kernel

theorem n31 : rookList (lit.drop 14) [(16, 0), (11, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n32 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n33 : rookList (lit.drop 13) [(16, 0), (11, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n31, n32]
  decide +kernel

theorem n34 : rookList (lit.drop 12) [(16, 0), (11, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n33]
  decide +kernel

theorem n35 : rookList (lit.drop 11) [(11, 24)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n30, n34]
  decide +kernel

theorem n36 : rookList (lit.drop 14) [(15, 56), (11, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n37 : rookList (lit.drop 13) [(15, 56), (11, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n36]
  decide +kernel

theorem n38 : rookList (lit.drop 12) [(15, 56), (11, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n37]
  decide +kernel

theorem n39 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n40 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n39]
  decide +kernel

theorem n41 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n40]
  decide +kernel

theorem n42 : rookList (lit.drop 11) [(15, 56), (11, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n38, n41]
  decide +kernel

theorem n43 : rookList (lit.drop 10) [(11, 24)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n35, n42]
  decide +kernel

theorem n44 : rookList (lit.drop 9) [] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n26, n43]
  decide +kernel

theorem n45 : rookList (lit.drop 14) [(8, 0)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n46 : rookList (lit.drop 14) [(23, 56), (8, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n47 : rookList (lit.drop 13) [(8, 0)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n45, n46]
  decide +kernel

theorem n48 : rookList (lit.drop 14) [(19, 24), (8, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n49 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n50 : rookList (lit.drop 13) [(19, 24), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n48, n49]
  decide +kernel

theorem n51 : rookList (lit.drop 12) [(8, 0)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n47, n50]
  decide +kernel

theorem n52 : rookList (lit.drop 11) [(8, 0)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n51]
  decide +kernel

theorem n53 : rookList (lit.drop 14) [(15, 56), (8, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n54 : rookList (lit.drop 13) [(15, 56), (8, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n53]
  decide +kernel

theorem n55 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n56 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n55]
  decide +kernel

theorem n57 : rookList (lit.drop 12) [(15, 56), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n54, n56]
  decide +kernel

theorem n58 : rookList (lit.drop 11) [(15, 56), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n57]
  decide +kernel

theorem n59 : rookList (lit.drop 10) [(8, 0)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n52, n58]
  decide +kernel

theorem n60 : rookList (lit.drop 14) [(11, 24), (8, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n61 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n62 : rookList (lit.drop 13) [(11, 24), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n60, n61]
  decide +kernel

theorem n63 : rookList (lit.drop 12) [(11, 24), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n62]
  decide +kernel

theorem n64 : rookList (lit.drop 11) [(11, 24), (8, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n63]
  decide +kernel

theorem n65 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n66 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n65]
  decide +kernel

theorem n67 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n66]
  decide +kernel

theorem n68 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n67]
  decide +kernel

theorem n69 : rookList (lit.drop 10) [(11, 24), (8, 0)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n64, n68]
  decide +kernel

theorem n70 : rookList (lit.drop 9) [(8, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n59, n69]
  decide +kernel

theorem n71 : rookList (lit.drop 8) [] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n44, n70]
  decide +kernel

theorem n72 : rookList (lit.drop 14) [(0, 56)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n73 : rookList (lit.drop 13) [(0, 56)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n72]
  decide +kernel

theorem n74 : rookList (lit.drop 14) [(19, 24), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n75 : rookList (lit.drop 13) [(19, 24), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n74]
  decide +kernel

theorem n76 : rookList (lit.drop 12) [(0, 56)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n73, n75]
  decide +kernel

theorem n77 : rookList (lit.drop 14) [(16, 0), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n78 : rookList (lit.drop 13) [(16, 0), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n77]
  decide +kernel

theorem n79 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n80 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n79]
  decide +kernel

theorem n81 : rookList (lit.drop 12) [(16, 0), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n78, n80]
  decide +kernel

theorem n82 : rookList (lit.drop 11) [(0, 56)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n76, n81]
  decide +kernel

theorem n83 : rookList (lit.drop 10) [(0, 56)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n82]
  decide +kernel

theorem n84 : rookList (lit.drop 14) [(11, 24), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n85 : rookList (lit.drop 13) [(11, 24), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n84]
  decide +kernel

theorem n86 : rookList (lit.drop 12) [(11, 24), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n85]
  decide +kernel

theorem n87 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n88 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n87]
  decide +kernel

theorem n89 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n88]
  decide +kernel

theorem n90 : rookList (lit.drop 11) [(11, 24), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n86, n89]
  decide +kernel

theorem n91 : rookList (lit.drop 10) [(11, 24), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n90]
  decide +kernel

theorem n92 : rookList (lit.drop 9) [(0, 56)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n83, n91]
  decide +kernel

theorem n93 : rookList (lit.drop 14) [(8, 0), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n94 : rookList (lit.drop 13) [(8, 0), (0, 56)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n93]
  decide +kernel

theorem n95 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n96 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n95]
  decide +kernel

theorem n97 : rookList (lit.drop 12) [(8, 0), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n94, n96]
  decide +kernel

theorem n98 : rookList (lit.drop 11) [(8, 0), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n97]
  decide +kernel

theorem n99 : rookList (lit.drop 10) [(8, 0), (0, 56)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n98]
  decide +kernel

theorem n100 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n101 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n100]
  decide +kernel

theorem n102 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n101]
  decide +kernel

theorem n103 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n102]
  decide +kernel

theorem n104 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 56)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n103]
  decide +kernel

theorem n105 : rookList (lit.drop 9) [(8, 0), (0, 56)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n99, n104]
  decide +kernel

theorem n106 : rookList (lit.drop 8) [(0, 56)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n92, n105]
  decide +kernel

theorem n107 : rookList (lit.drop 7) [] = [1, 32, 370, 1922, 4475, 3750, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n71, n106]
  decide +kernel

theorem n108 : rookList (lit.drop 14) [(0, 48)] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n109 : rookList (lit.drop 14) [(23, 56), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n110 : rookList (lit.drop 13) [(0, 48)] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n108, n109]
  decide +kernel

theorem n111 : rookList (lit.drop 14) [(19, 24), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n112 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n113 : rookList (lit.drop 13) [(19, 24), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n111, n112]
  decide +kernel

theorem n114 : rookList (lit.drop 12) [(0, 48)] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n110, n113]
  decide +kernel

theorem n115 : rookList (lit.drop 14) [(16, 0), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n116 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n117 : rookList (lit.drop 13) [(16, 0), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n115, n116]
  decide +kernel

theorem n118 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n119 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n120 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n118, n119]
  decide +kernel

theorem n121 : rookList (lit.drop 12) [(16, 0), (0, 48)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n117, n120]
  decide +kernel

theorem n122 : rookList (lit.drop 11) [(0, 48)] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n114, n121]
  decide +kernel

theorem n123 : rookList (lit.drop 14) [(15, 56), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n124 : rookList (lit.drop 13) [(15, 56), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n123]
  decide +kernel

theorem n125 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n126 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n125]
  decide +kernel

theorem n127 : rookList (lit.drop 12) [(15, 56), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n124, n126]
  decide +kernel

theorem n128 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n129 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n128]
  decide +kernel

theorem n130 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n131 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n130]
  decide +kernel

theorem n132 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n129, n131]
  decide +kernel

theorem n133 : rookList (lit.drop 11) [(15, 56), (0, 48)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n127, n132]
  decide +kernel

theorem n134 : rookList (lit.drop 10) [(0, 48)] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n122, n133]
  decide +kernel

theorem n135 : rookList (lit.drop 14) [(11, 24), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n136 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n137 : rookList (lit.drop 13) [(11, 24), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n135, n136]
  decide +kernel

theorem n138 : rookList (lit.drop 12) [(11, 24), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n137]
  decide +kernel

theorem n139 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n140 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n141 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n139, n140]
  decide +kernel

theorem n142 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n141]
  decide +kernel

theorem n143 : rookList (lit.drop 11) [(11, 24), (0, 48)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n138, n142]
  decide +kernel

theorem n144 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n145 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n144]
  decide +kernel

theorem n146 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n145]
  decide +kernel

theorem n147 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n148 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n147]
  decide +kernel

theorem n149 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n148]
  decide +kernel

theorem n150 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n146, n149]
  decide +kernel

theorem n151 : rookList (lit.drop 10) [(11, 24), (0, 48)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n143, n150]
  decide +kernel

theorem n152 : rookList (lit.drop 9) [(0, 48)] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n134, n151]
  decide +kernel

theorem n153 : rookList (lit.drop 14) [(8, 0), (0, 48)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n154 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n155 : rookList (lit.drop 13) [(8, 0), (0, 48)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n153, n154]
  decide +kernel

theorem n156 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n157 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n158 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n156, n157]
  decide +kernel

theorem n159 : rookList (lit.drop 12) [(8, 0), (0, 48)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n155, n158]
  decide +kernel

theorem n160 : rookList (lit.drop 11) [(8, 0), (0, 48)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n159]
  decide +kernel

theorem n161 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n162 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n161]
  decide +kernel

theorem n163 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n164 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n163]
  decide +kernel

theorem n165 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n162, n164]
  decide +kernel

theorem n166 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n165]
  decide +kernel

theorem n167 : rookList (lit.drop 10) [(8, 0), (0, 48)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n160, n166]
  decide +kernel

theorem n168 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 48)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n169 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n170 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n168, n169]
  decide +kernel

theorem n171 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n170]
  decide +kernel

theorem n172 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 48)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n171]
  decide +kernel

theorem n173 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n174 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n173]
  decide +kernel

theorem n175 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n174]
  decide +kernel

theorem n176 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0), (0, 48)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n175]
  decide +kernel

theorem n177 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 48)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n172, n176]
  decide +kernel

theorem n178 : rookList (lit.drop 9) [(8, 0), (0, 48)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n167, n177]
  decide +kernel

theorem n179 : rookList (lit.drop 8) [(0, 48)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n152, n178]
  decide +kernel

theorem n180 : rookList (lit.drop 7) [(0, 48)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n179]
  decide +kernel

theorem n181 : rookList (lit.drop 6) [] = [1, 33, 401, 2268, 6205, 7625, 3125, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n107, n180]
  decide +kernel

theorem n182 : rookList (lit.drop 14) [(0, 40)] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n183 : rookList (lit.drop 14) [(23, 56), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n184 : rookList (lit.drop 13) [(0, 40)] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n182, n183]
  decide +kernel

theorem n185 : rookList (lit.drop 14) [(19, 24), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n186 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n187 : rookList (lit.drop 13) [(19, 24), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n185, n186]
  decide +kernel

theorem n188 : rookList (lit.drop 12) [(0, 40)] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n184, n187]
  decide +kernel

theorem n189 : rookList (lit.drop 14) [(16, 0), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n190 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n191 : rookList (lit.drop 13) [(16, 0), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n189, n190]
  decide +kernel

theorem n192 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n193 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n194 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n192, n193]
  decide +kernel

theorem n195 : rookList (lit.drop 12) [(16, 0), (0, 40)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n191, n194]
  decide +kernel

theorem n196 : rookList (lit.drop 11) [(0, 40)] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n188, n195]
  decide +kernel

theorem n197 : rookList (lit.drop 14) [(15, 56), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n198 : rookList (lit.drop 13) [(15, 56), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n197]
  decide +kernel

theorem n199 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n200 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n199]
  decide +kernel

theorem n201 : rookList (lit.drop 12) [(15, 56), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n198, n200]
  decide +kernel

theorem n202 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n203 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n202]
  decide +kernel

theorem n204 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n205 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n204]
  decide +kernel

theorem n206 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n203, n205]
  decide +kernel

theorem n207 : rookList (lit.drop 11) [(15, 56), (0, 40)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n201, n206]
  decide +kernel

theorem n208 : rookList (lit.drop 10) [(0, 40)] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n196, n207]
  decide +kernel

theorem n209 : rookList (lit.drop 14) [(11, 24), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n210 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n211 : rookList (lit.drop 13) [(11, 24), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n209, n210]
  decide +kernel

theorem n212 : rookList (lit.drop 12) [(11, 24), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n211]
  decide +kernel

theorem n213 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n214 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n215 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n213, n214]
  decide +kernel

theorem n216 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n215]
  decide +kernel

theorem n217 : rookList (lit.drop 11) [(11, 24), (0, 40)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n212, n216]
  decide +kernel

theorem n218 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n219 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n218]
  decide +kernel

theorem n220 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n219]
  decide +kernel

theorem n221 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n222 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n221]
  decide +kernel

theorem n223 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n222]
  decide +kernel

theorem n224 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n220, n223]
  decide +kernel

theorem n225 : rookList (lit.drop 10) [(11, 24), (0, 40)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n217, n224]
  decide +kernel

theorem n226 : rookList (lit.drop 9) [(0, 40)] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n208, n225]
  decide +kernel

theorem n227 : rookList (lit.drop 14) [(8, 0), (0, 40)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n228 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n229 : rookList (lit.drop 13) [(8, 0), (0, 40)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n227, n228]
  decide +kernel

theorem n230 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n231 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n232 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n230, n231]
  decide +kernel

theorem n233 : rookList (lit.drop 12) [(8, 0), (0, 40)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n229, n232]
  decide +kernel

theorem n234 : rookList (lit.drop 11) [(8, 0), (0, 40)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n233]
  decide +kernel

theorem n235 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n236 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n235]
  decide +kernel

theorem n237 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n238 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n237]
  decide +kernel

theorem n239 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n236, n238]
  decide +kernel

theorem n240 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n239]
  decide +kernel

theorem n241 : rookList (lit.drop 10) [(8, 0), (0, 40)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n234, n240]
  decide +kernel

theorem n242 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 40)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n243 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n244 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n242, n243]
  decide +kernel

theorem n245 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n244]
  decide +kernel

theorem n246 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 40)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n245]
  decide +kernel

theorem n247 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n248 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n247]
  decide +kernel

theorem n249 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n248]
  decide +kernel

theorem n250 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0), (0, 40)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n249]
  decide +kernel

theorem n251 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 40)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n246, n250]
  decide +kernel

theorem n252 : rookList (lit.drop 9) [(8, 0), (0, 40)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n241, n251]
  decide +kernel

theorem n253 : rookList (lit.drop 8) [(0, 40)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n226, n252]
  decide +kernel

theorem n254 : rookList (lit.drop 7) [(0, 40)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n253]
  decide +kernel

theorem n255 : rookList (lit.drop 6) [(0, 40)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n254]
  decide +kernel

theorem n256 : rookList (lit.drop 5) [] = [1, 34, 432, 2614, 7935, 11500, 6250, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n181, n255]
  decide +kernel

theorem n257 : rookList (lit.drop 14) [(0, 32)] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n258 : rookList (lit.drop 14) [(23, 56), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n259 : rookList (lit.drop 13) [(0, 32)] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n257, n258]
  decide +kernel

theorem n260 : rookList (lit.drop 14) [(19, 24), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n261 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n262 : rookList (lit.drop 13) [(19, 24), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n260, n261]
  decide +kernel

theorem n263 : rookList (lit.drop 12) [(0, 32)] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n259, n262]
  decide +kernel

theorem n264 : rookList (lit.drop 14) [(16, 0), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n265 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n266 : rookList (lit.drop 13) [(16, 0), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n264, n265]
  decide +kernel

theorem n267 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n268 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n269 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n267, n268]
  decide +kernel

theorem n270 : rookList (lit.drop 12) [(16, 0), (0, 32)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n266, n269]
  decide +kernel

theorem n271 : rookList (lit.drop 11) [(0, 32)] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n263, n270]
  decide +kernel

theorem n272 : rookList (lit.drop 14) [(15, 56), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n273 : rookList (lit.drop 13) [(15, 56), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n272]
  decide +kernel

theorem n274 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n275 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n274]
  decide +kernel

theorem n276 : rookList (lit.drop 12) [(15, 56), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n273, n275]
  decide +kernel

theorem n277 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n278 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n277]
  decide +kernel

theorem n279 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n280 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n279]
  decide +kernel

theorem n281 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n278, n280]
  decide +kernel

theorem n282 : rookList (lit.drop 11) [(15, 56), (0, 32)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n276, n281]
  decide +kernel

theorem n283 : rookList (lit.drop 10) [(0, 32)] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n271, n282]
  decide +kernel

theorem n284 : rookList (lit.drop 14) [(11, 24), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n285 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n286 : rookList (lit.drop 13) [(11, 24), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n284, n285]
  decide +kernel

theorem n287 : rookList (lit.drop 12) [(11, 24), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n286]
  decide +kernel

theorem n288 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n289 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n290 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n288, n289]
  decide +kernel

theorem n291 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n290]
  decide +kernel

theorem n292 : rookList (lit.drop 11) [(11, 24), (0, 32)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n287, n291]
  decide +kernel

theorem n293 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n294 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n293]
  decide +kernel

theorem n295 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n294]
  decide +kernel

theorem n296 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n297 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n296]
  decide +kernel

theorem n298 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n297]
  decide +kernel

theorem n299 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n295, n298]
  decide +kernel

theorem n300 : rookList (lit.drop 10) [(11, 24), (0, 32)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n292, n299]
  decide +kernel

theorem n301 : rookList (lit.drop 9) [(0, 32)] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n283, n300]
  decide +kernel

theorem n302 : rookList (lit.drop 14) [(8, 0), (0, 32)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n303 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n304 : rookList (lit.drop 13) [(8, 0), (0, 32)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n302, n303]
  decide +kernel

theorem n305 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n306 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n307 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n305, n306]
  decide +kernel

theorem n308 : rookList (lit.drop 12) [(8, 0), (0, 32)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n304, n307]
  decide +kernel

theorem n309 : rookList (lit.drop 11) [(8, 0), (0, 32)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n308]
  decide +kernel

theorem n310 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n311 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n310]
  decide +kernel

theorem n312 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n313 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n312]
  decide +kernel

theorem n314 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n311, n313]
  decide +kernel

theorem n315 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n314]
  decide +kernel

theorem n316 : rookList (lit.drop 10) [(8, 0), (0, 32)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n309, n315]
  decide +kernel

theorem n317 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 32)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n318 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n319 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n317, n318]
  decide +kernel

theorem n320 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n319]
  decide +kernel

theorem n321 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 32)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n320]
  decide +kernel

theorem n322 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n323 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n322]
  decide +kernel

theorem n324 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n323]
  decide +kernel

theorem n325 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0), (0, 32)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n324]
  decide +kernel

theorem n326 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 32)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n321, n325]
  decide +kernel

theorem n327 : rookList (lit.drop 9) [(8, 0), (0, 32)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n316, n326]
  decide +kernel

theorem n328 : rookList (lit.drop 8) [(0, 32)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n301, n327]
  decide +kernel

theorem n329 : rookList (lit.drop 7) [(0, 32)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n328]
  decide +kernel

theorem n330 : rookList (lit.drop 6) [(0, 32)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n329]
  decide +kernel

theorem n331 : rookList (lit.drop 5) [(0, 32)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n330]
  decide +kernel

theorem n332 : rookList (lit.drop 4) [] = [1, 35, 463, 2960, 9665, 15375, 9375, 0] := by
  rw [show lit.drop 4 = (0, 32) :: lit.drop 5 from rfl, rl_cons, n256, n331]
  decide +kernel

theorem n333 : rookList (lit.drop 14) [(0, 24)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n334 : rookList (lit.drop 14) [(23, 56), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n335 : rookList (lit.drop 13) [(0, 24)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n333, n334]
  decide +kernel

theorem n336 : rookList (lit.drop 12) [(0, 24)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n335]
  decide +kernel

theorem n337 : rookList (lit.drop 14) [(16, 0), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n338 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n339 : rookList (lit.drop 13) [(16, 0), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n337, n338]
  decide +kernel

theorem n340 : rookList (lit.drop 12) [(16, 0), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n339]
  decide +kernel

theorem n341 : rookList (lit.drop 11) [(0, 24)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n336, n340]
  decide +kernel

theorem n342 : rookList (lit.drop 14) [(15, 56), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n343 : rookList (lit.drop 13) [(15, 56), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n342]
  decide +kernel

theorem n344 : rookList (lit.drop 12) [(15, 56), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n343]
  decide +kernel

theorem n345 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n346 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n345]
  decide +kernel

theorem n347 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n346]
  decide +kernel

theorem n348 : rookList (lit.drop 11) [(15, 56), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n344, n347]
  decide +kernel

theorem n349 : rookList (lit.drop 10) [(0, 24)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n341, n348]
  decide +kernel

theorem n350 : rookList (lit.drop 9) [(0, 24)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n349]
  decide +kernel

theorem n351 : rookList (lit.drop 14) [(8, 0), (0, 24)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n352 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n353 : rookList (lit.drop 13) [(8, 0), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n351, n352]
  decide +kernel

theorem n354 : rookList (lit.drop 12) [(8, 0), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n353]
  decide +kernel

theorem n355 : rookList (lit.drop 11) [(8, 0), (0, 24)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n354]
  decide +kernel

theorem n356 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n357 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n356]
  decide +kernel

theorem n358 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n357]
  decide +kernel

theorem n359 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 24)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n358]
  decide +kernel

theorem n360 : rookList (lit.drop 10) [(8, 0), (0, 24)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n355, n359]
  decide +kernel

theorem n361 : rookList (lit.drop 9) [(8, 0), (0, 24)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n360]
  decide +kernel

theorem n362 : rookList (lit.drop 8) [(0, 24)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n350, n361]
  decide +kernel

theorem n363 : rookList (lit.drop 7) [(0, 24)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n362]
  decide +kernel

theorem n364 : rookList (lit.drop 6) [(0, 24)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n363]
  decide +kernel

theorem n365 : rookList (lit.drop 5) [(0, 24)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n364]
  decide +kernel

theorem n366 : rookList (lit.drop 4) [(0, 24)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 4 = (0, 32) :: lit.drop 5 from rfl, rl_cons, n365]
  decide +kernel

theorem n367 : rookList (lit.drop 3) [] = [1, 36, 487, 3152, 10265, 16000, 9375, 0] := by
  rw [show lit.drop 3 = (0, 24) :: lit.drop 4 from rfl, rl_cons, n332, n366]
  decide +kernel

theorem n368 : rookList (lit.drop 14) [(0, 16)] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n369 : rookList (lit.drop 14) [(23, 56), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n370 : rookList (lit.drop 13) [(0, 16)] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n368, n369]
  decide +kernel

theorem n371 : rookList (lit.drop 14) [(19, 24), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n372 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n373 : rookList (lit.drop 13) [(19, 24), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n371, n372]
  decide +kernel

theorem n374 : rookList (lit.drop 12) [(0, 16)] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n370, n373]
  decide +kernel

theorem n375 : rookList (lit.drop 14) [(16, 0), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n376 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n377 : rookList (lit.drop 13) [(16, 0), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n375, n376]
  decide +kernel

theorem n378 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n379 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n380 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n378, n379]
  decide +kernel

theorem n381 : rookList (lit.drop 12) [(16, 0), (0, 16)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n377, n380]
  decide +kernel

theorem n382 : rookList (lit.drop 11) [(0, 16)] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n374, n381]
  decide +kernel

theorem n383 : rookList (lit.drop 14) [(15, 56), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n384 : rookList (lit.drop 13) [(15, 56), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n383]
  decide +kernel

theorem n385 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n386 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n385]
  decide +kernel

theorem n387 : rookList (lit.drop 12) [(15, 56), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n384, n386]
  decide +kernel

theorem n388 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n389 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n388]
  decide +kernel

theorem n390 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n391 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n390]
  decide +kernel

theorem n392 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n389, n391]
  decide +kernel

theorem n393 : rookList (lit.drop 11) [(15, 56), (0, 16)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n387, n392]
  decide +kernel

theorem n394 : rookList (lit.drop 10) [(0, 16)] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n382, n393]
  decide +kernel

theorem n395 : rookList (lit.drop 14) [(11, 24), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n396 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n397 : rookList (lit.drop 13) [(11, 24), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n395, n396]
  decide +kernel

theorem n398 : rookList (lit.drop 12) [(11, 24), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n397]
  decide +kernel

theorem n399 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n400 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n401 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n399, n400]
  decide +kernel

theorem n402 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n401]
  decide +kernel

theorem n403 : rookList (lit.drop 11) [(11, 24), (0, 16)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n398, n402]
  decide +kernel

theorem n404 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n405 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n404]
  decide +kernel

theorem n406 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n405]
  decide +kernel

theorem n407 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n408 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n407]
  decide +kernel

theorem n409 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n408]
  decide +kernel

theorem n410 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n406, n409]
  decide +kernel

theorem n411 : rookList (lit.drop 10) [(11, 24), (0, 16)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n403, n410]
  decide +kernel

theorem n412 : rookList (lit.drop 9) [(0, 16)] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n394, n411]
  decide +kernel

theorem n413 : rookList (lit.drop 14) [(8, 0), (0, 16)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n414 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n415 : rookList (lit.drop 13) [(8, 0), (0, 16)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n413, n414]
  decide +kernel

theorem n416 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n417 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n418 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n416, n417]
  decide +kernel

theorem n419 : rookList (lit.drop 12) [(8, 0), (0, 16)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n415, n418]
  decide +kernel

theorem n420 : rookList (lit.drop 11) [(8, 0), (0, 16)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n419]
  decide +kernel

theorem n421 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n422 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n421]
  decide +kernel

theorem n423 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n424 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n423]
  decide +kernel

theorem n425 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n422, n424]
  decide +kernel

theorem n426 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n425]
  decide +kernel

theorem n427 : rookList (lit.drop 10) [(8, 0), (0, 16)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n420, n426]
  decide +kernel

theorem n428 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 16)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n429 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n430 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n428, n429]
  decide +kernel

theorem n431 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n430]
  decide +kernel

theorem n432 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 16)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n431]
  decide +kernel

theorem n433 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n434 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n433]
  decide +kernel

theorem n435 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n434]
  decide +kernel

theorem n436 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0), (0, 16)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n435]
  decide +kernel

theorem n437 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 16)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n432, n436]
  decide +kernel

theorem n438 : rookList (lit.drop 9) [(8, 0), (0, 16)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n427, n437]
  decide +kernel

theorem n439 : rookList (lit.drop 8) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n412, n438]
  decide +kernel

theorem n440 : rookList (lit.drop 7) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n439]
  decide +kernel

theorem n441 : rookList (lit.drop 6) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n440]
  decide +kernel

theorem n442 : rookList (lit.drop 5) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n441]
  decide +kernel

theorem n443 : rookList (lit.drop 4) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 4 = (0, 32) :: lit.drop 5 from rfl, rl_cons, n442]
  decide +kernel

theorem n444 : rookList (lit.drop 3) [(0, 16)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 3 = (0, 24) :: lit.drop 4 from rfl, rl_cons, n443]
  decide +kernel

theorem n445 : rookList (lit.drop 2) [] = [1, 37, 518, 3498, 11995, 19875, 12500, 0] := by
  rw [show lit.drop 2 = (0, 16) :: lit.drop 3 from rfl, rl_cons, n367, n444]
  decide +kernel

theorem n446 : rookList (lit.drop 14) [(0, 8)] = [1, 25, 214, 774, 1215, 675, 0, 0] := by
  decide +kernel

theorem n447 : rookList (lit.drop 14) [(23, 56), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n448 : rookList (lit.drop 13) [(0, 8)] = [1, 26, 234, 902, 1515, 900, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n446, n447]
  decide +kernel

theorem n449 : rookList (lit.drop 14) [(19, 24), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n450 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n451 : rookList (lit.drop 13) [(19, 24), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n449, n450]
  decide +kernel

theorem n452 : rookList (lit.drop 12) [(0, 8)] = [1, 27, 255, 1045, 1880, 1200, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n448, n451]
  decide +kernel

theorem n453 : rookList (lit.drop 14) [(16, 0), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n454 : rookList (lit.drop 14) [(23, 56), (16, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n455 : rookList (lit.drop 13) [(16, 0), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n453, n454]
  decide +kernel

theorem n456 : rookList (lit.drop 14) [(19, 24), (16, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n457 : rookList (lit.drop 14) [(23, 56), (19, 24), (16, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n458 : rookList (lit.drop 13) [(19, 24), (16, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n456, n457]
  decide +kernel

theorem n459 : rookList (lit.drop 12) [(16, 0), (0, 8)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n455, n458]
  decide +kernel

theorem n460 : rookList (lit.drop 11) [(0, 8)] = [1, 28, 277, 1204, 2320, 1600, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n452, n459]
  decide +kernel

theorem n461 : rookList (lit.drop 14) [(15, 56), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n462 : rookList (lit.drop 13) [(15, 56), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n461]
  decide +kernel

theorem n463 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n464 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n463]
  decide +kernel

theorem n465 : rookList (lit.drop 12) [(15, 56), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n462, n464]
  decide +kernel

theorem n466 : rookList (lit.drop 14) [(16, 0), (15, 56), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n467 : rookList (lit.drop 13) [(16, 0), (15, 56), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n466]
  decide +kernel

theorem n468 : rookList (lit.drop 14) [(19, 24), (16, 0), (15, 56), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n469 : rookList (lit.drop 13) [(19, 24), (16, 0), (15, 56), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n468]
  decide +kernel

theorem n470 : rookList (lit.drop 12) [(16, 0), (15, 56), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n467, n469]
  decide +kernel

theorem n471 : rookList (lit.drop 11) [(15, 56), (0, 8)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n465, n470]
  decide +kernel

theorem n472 : rookList (lit.drop 10) [(0, 8)] = [1, 29, 299, 1363, 2760, 2000, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n460, n471]
  decide +kernel

theorem n473 : rookList (lit.drop 14) [(11, 24), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n474 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n475 : rookList (lit.drop 13) [(11, 24), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n473, n474]
  decide +kernel

theorem n476 : rookList (lit.drop 12) [(11, 24), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n475]
  decide +kernel

theorem n477 : rookList (lit.drop 14) [(16, 0), (11, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n478 : rookList (lit.drop 14) [(23, 56), (16, 0), (11, 24), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n479 : rookList (lit.drop 13) [(16, 0), (11, 24), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n477, n478]
  decide +kernel

theorem n480 : rookList (lit.drop 12) [(16, 0), (11, 24), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n479]
  decide +kernel

theorem n481 : rookList (lit.drop 11) [(11, 24), (0, 8)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n476, n480]
  decide +kernel

theorem n482 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n483 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n482]
  decide +kernel

theorem n484 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n483]
  decide +kernel

theorem n485 : rookList (lit.drop 14) [(16, 0), (15, 56), (11, 24), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n486 : rookList (lit.drop 13) [(16, 0), (15, 56), (11, 24), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n485]
  decide +kernel

theorem n487 : rookList (lit.drop 12) [(16, 0), (15, 56), (11, 24), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n486]
  decide +kernel

theorem n488 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n484, n487]
  decide +kernel

theorem n489 : rookList (lit.drop 10) [(11, 24), (0, 8)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n481, n488]
  decide +kernel

theorem n490 : rookList (lit.drop 9) [(0, 8)] = [1, 30, 322, 1538, 3275, 2500, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n472, n489]
  decide +kernel

theorem n491 : rookList (lit.drop 14) [(8, 0), (0, 8)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n492 : rookList (lit.drop 14) [(23, 56), (8, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n493 : rookList (lit.drop 13) [(8, 0), (0, 8)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n491, n492]
  decide +kernel

theorem n494 : rookList (lit.drop 14) [(19, 24), (8, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n495 : rookList (lit.drop 14) [(23, 56), (19, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n496 : rookList (lit.drop 13) [(19, 24), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n494, n495]
  decide +kernel

theorem n497 : rookList (lit.drop 12) [(8, 0), (0, 8)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n493, n496]
  decide +kernel

theorem n498 : rookList (lit.drop 11) [(8, 0), (0, 8)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n497]
  decide +kernel

theorem n499 : rookList (lit.drop 14) [(15, 56), (8, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n500 : rookList (lit.drop 13) [(15, 56), (8, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n499]
  decide +kernel

theorem n501 : rookList (lit.drop 14) [(19, 24), (15, 56), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n502 : rookList (lit.drop 13) [(19, 24), (15, 56), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n501]
  decide +kernel

theorem n503 : rookList (lit.drop 12) [(15, 56), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n500, n502]
  decide +kernel

theorem n504 : rookList (lit.drop 11) [(15, 56), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n503]
  decide +kernel

theorem n505 : rookList (lit.drop 10) [(8, 0), (0, 8)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n498, n504]
  decide +kernel

theorem n506 : rookList (lit.drop 14) [(11, 24), (8, 0), (0, 8)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n507 : rookList (lit.drop 14) [(23, 56), (11, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n508 : rookList (lit.drop 13) [(11, 24), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n506, n507]
  decide +kernel

theorem n509 : rookList (lit.drop 12) [(11, 24), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n508]
  decide +kernel

theorem n510 : rookList (lit.drop 11) [(11, 24), (8, 0), (0, 8)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n509]
  decide +kernel

theorem n511 : rookList (lit.drop 14) [(15, 56), (11, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n512 : rookList (lit.drop 13) [(15, 56), (11, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n511]
  decide +kernel

theorem n513 : rookList (lit.drop 12) [(15, 56), (11, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n512]
  decide +kernel

theorem n514 : rookList (lit.drop 11) [(15, 56), (11, 24), (8, 0), (0, 8)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n513]
  decide +kernel

theorem n515 : rookList (lit.drop 10) [(11, 24), (8, 0), (0, 8)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n510, n514]
  decide +kernel

theorem n516 : rookList (lit.drop 9) [(8, 0), (0, 8)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n505, n515]
  decide +kernel

theorem n517 : rookList (lit.drop 8) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n490, n516]
  decide +kernel

theorem n518 : rookList (lit.drop 7) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n517]
  decide +kernel

theorem n519 : rookList (lit.drop 6) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n518]
  decide +kernel

theorem n520 : rookList (lit.drop 5) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n519]
  decide +kernel

theorem n521 : rookList (lit.drop 4) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 4 = (0, 32) :: lit.drop 5 from rfl, rl_cons, n520]
  decide +kernel

theorem n522 : rookList (lit.drop 3) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 3 = (0, 24) :: lit.drop 4 from rfl, rl_cons, n521]
  decide +kernel

theorem n523 : rookList (lit.drop 2) [(0, 8)] = [1, 31, 346, 1730, 3875, 3125, 0, 0] := by
  rw [show lit.drop 2 = (0, 16) :: lit.drop 3 from rfl, rl_cons, n522]
  decide +kernel

theorem n524 : rookList (lit.drop 1) [] = [1, 38, 549, 3844, 13725, 23750, 15625, 0] := by
  rw [show lit.drop 1 = (0, 8) :: lit.drop 2 from rfl, rl_cons, n445, n523]
  decide +kernel

theorem n525 : rookList (lit.drop 14) [(0, 0)] = [1, 20, 128, 300, 225, 0, 0, 0] := by
  decide +kernel

theorem n526 : rookList (lit.drop 14) [(23, 56), (0, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n527 : rookList (lit.drop 13) [(0, 0)] = [1, 21, 143, 365, 300, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n525, n526]
  decide +kernel

theorem n528 : rookList (lit.drop 14) [(19, 24), (0, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n529 : rookList (lit.drop 14) [(23, 56), (19, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n530 : rookList (lit.drop 13) [(19, 24), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n528, n529]
  decide +kernel

theorem n531 : rookList (lit.drop 12) [(0, 0)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n527, n530]
  decide +kernel

theorem n532 : rookList (lit.drop 11) [(0, 0)] = [1, 22, 159, 440, 400, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n531]
  decide +kernel

theorem n533 : rookList (lit.drop 14) [(15, 56), (0, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n534 : rookList (lit.drop 13) [(15, 56), (0, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n533]
  decide +kernel

theorem n535 : rookList (lit.drop 14) [(19, 24), (15, 56), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n536 : rookList (lit.drop 13) [(19, 24), (15, 56), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n535]
  decide +kernel

theorem n537 : rookList (lit.drop 12) [(15, 56), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n534, n536]
  decide +kernel

theorem n538 : rookList (lit.drop 11) [(15, 56), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n537]
  decide +kernel

theorem n539 : rookList (lit.drop 10) [(0, 0)] = [1, 23, 175, 515, 500, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n532, n538]
  decide +kernel

theorem n540 : rookList (lit.drop 14) [(11, 24), (0, 0)] = [1, 15, 65, 75, 0, 0, 0, 0] := by
  decide +kernel

theorem n541 : rookList (lit.drop 14) [(23, 56), (11, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n542 : rookList (lit.drop 13) [(11, 24), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n540, n541]
  decide +kernel

theorem n543 : rookList (lit.drop 12) [(11, 24), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n542]
  decide +kernel

theorem n544 : rookList (lit.drop 11) [(11, 24), (0, 0)] = [1, 16, 75, 100, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n543]
  decide +kernel

theorem n545 : rookList (lit.drop 14) [(15, 56), (11, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n546 : rookList (lit.drop 13) [(15, 56), (11, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 13 = (23, 56) :: lit.drop 14 from rfl, rl_cons, n545]
  decide +kernel

theorem n547 : rookList (lit.drop 12) [(15, 56), (11, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 12 = (19, 24) :: lit.drop 13 from rfl, rl_cons, n546]
  decide +kernel

theorem n548 : rookList (lit.drop 11) [(15, 56), (11, 24), (0, 0)] = [1, 10, 25, 0, 0, 0, 0, 0] := by
  rw [show lit.drop 11 = (16, 0) :: lit.drop 12 from rfl, rl_cons, n547]
  decide +kernel

theorem n549 : rookList (lit.drop 10) [(11, 24), (0, 0)] = [1, 17, 85, 125, 0, 0, 0, 0] := by
  rw [show lit.drop 10 = (15, 56) :: lit.drop 11 from rfl, rl_cons, n544, n548]
  decide +kernel

theorem n550 : rookList (lit.drop 9) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 9 = (11, 24) :: lit.drop 10 from rfl, rl_cons, n539, n549]
  decide +kernel

theorem n551 : rookList (lit.drop 8) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 8 = (8, 0) :: lit.drop 9 from rfl, rl_cons, n550]
  decide +kernel

theorem n552 : rookList (lit.drop 7) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 7 = (0, 56) :: lit.drop 8 from rfl, rl_cons, n551]
  decide +kernel

theorem n553 : rookList (lit.drop 6) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 6 = (0, 48) :: lit.drop 7 from rfl, rl_cons, n552]
  decide +kernel

theorem n554 : rookList (lit.drop 5) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 5 = (0, 40) :: lit.drop 6 from rfl, rl_cons, n553]
  decide +kernel

theorem n555 : rookList (lit.drop 4) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 4 = (0, 32) :: lit.drop 5 from rfl, rl_cons, n554]
  decide +kernel

theorem n556 : rookList (lit.drop 3) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 3 = (0, 24) :: lit.drop 4 from rfl, rl_cons, n555]
  decide +kernel

theorem n557 : rookList (lit.drop 2) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 2 = (0, 16) :: lit.drop 3 from rfl, rl_cons, n556]
  decide +kernel

theorem n558 : rookList (lit.drop 1) [(0, 0)] = [1, 24, 192, 600, 625, 0, 0, 0] := by
  rw [show lit.drop 1 = (0, 8) :: lit.drop 2 from rfl, rl_cons, n557]
  decide +kernel

theorem n559 : rookList (lit.drop 0) [] = [1, 39, 573, 4036, 14325, 24375, 15625, 0] := by
  rw [show lit.drop 0 = (0, 0) :: lit.drop 1 from rfl, rl_cons, n524, n558]
  decide +kernel

end OMA.P497283

open OMA.S_mo_497283 OMA.P497283 in
theorem OMA.solution : type_of% @OMA.S_mo_497283.main := by
  rw [lit_eq]
  exact n559
