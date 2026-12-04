import OMAStatements.S_mo_426398

namespace OMA.P_mo_426398

open OMA.S_mo_426398

private def M0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -2, 1, -1, 0, 0, -2; 0, 1, 2, 2, 2, -2, -2, 2; 0, 0, 1, 0, 2, 0, -2, 2; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, -2, -1, 1; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -2, 1, -1, 0, 0, -2; 0, 1, 2, 2, 2, -2, -2, 2; 0, 0, 1, 0, 2, 0, -2, 2; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 2, 2, 2, -2, -2, 2; 0, 0, 1, 0, 2, 0, -2, 2; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 2, 2, 2, -2, -2, 2; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 3, -2, 2, 0, -5, 1; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 3, -2, 2, 0, -5, 1; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 3, -2, 2, 0, -5, 1; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, -1, -2, 0, 0; 0, 0, 0, 0, 1, 2, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M7 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -2, -4, 3, -2, -4, 3, -4; 0, 1, 3, -2, 2, 0, -5, 1; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, 0, 2, -1, 6; 0, 0, 0, 0, 1, 2, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, 4, 1, -4, -8, 2, -8; 0, 1, 3, -2, 2, 0, -5, 1; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, 0, 2, -1, 6; 0, 0, 0, 0, 1, 2, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M9 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, 4, 1, -4, -8, 2, -8; 0, 1, -2, -2, 0, -2, -2, 0; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, 0, 2, -1, 6; 0, 0, 0, 0, 1, 2, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def M10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, 4, 1, -4, -8, 2, -8; 0, 1, -2, -2, 0, -2, -2, 0; 0, 0, 1, 0, -2, -4, 0, -4; 0, 0, 0, 1, 1, 4, 1, 3; 0, 0, 0, 0, 1, 2, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private def U_0_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_0_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 2, 1, 0, 0; 2, 0, 1, 0; -1, -1, 1, 1]
private def D_0_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, -2; 0, -2, -2, -2; 0, 0, -2, -2; 0, 0, 0, 2]
private def U_0_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_0_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -2, 1, 0, 0, 0; 2, -1, 2, 0, 0; 1, -1, 2, 1, 0; 2, 0, -1, -2, 2]
private def D_0_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, -1, 0, 0, -2; 0, 4, -2, -2, 6; 0, 0, 2, -2, -2; 0, 0, 0, -2, 0; 0, 0, 0, 0, -4]
private def U_0_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_0_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 2, -1, 6, 0, 0, 0; 0, -1, 2, 2, 0, 0; -1, 5, -12, -9, 4, 0; -1, 0, -2, 1, 4, 10]
private def D_0_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-2, 1, -1, 0, 0, -2; 0, 3, 1, -2, -2, 0; 0, 0, 8, 2, -10, 6; 0, 0, 0, -2, -2, 2; 0, 0, 0, 0, 10, -8; 0, 0, 0, 0, 0, -8]
private def U_0_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_0_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0; 1, -1, 4, 0, 0, 0, 0; 1, -1, 4, 1, 0, 0, 0; -1, 1, -4, -1, 4, 0, 0; -1, 1, -4, -1, 4, 8, 0; 1, -1, 4, 1, -4, -8, 2]
private def D_0_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, -2, 1, -1, 0, 0, -2; 0, 4, 1, 3, -2, -2, 4; 0, 0, -1, 5, 2, -6, 4; 0, 0, 0, 4, 0, -6, 4; 0, 0, 0, 0, -8, 2, 0; 0, 0, 0, 0, 0, 2, -8; 0, 0, 0, 0, 0, 0, 8]
private def U_1_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_1_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 2, 1, 0, 0; 2, 0, 1, 0; -1, -1, 1, 1]
private def D_1_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, -2; 0, -2, -2, -2; 0, 0, -2, -2; 0, 0, 0, 2]
private def U_1_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_1_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -2, 1, 0, 0, 0; 2, -1, 2, 0, 0; 1, -1, 2, 1, 0; 1, -1, 1, 1, 2]
private def D_1_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, -1, 0, 0, -2; 0, 4, -2, -2, 6; 0, 0, 2, -2, -2; 0, 0, 0, -2, 0; 0, 0, 0, 0, -2]
private def U_1_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_1_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 2, -1, 6, 0, 0, 0; 0, -1, 2, 2, 0, 0; -1, 1, -4, -1, 4, 0; -1, -2, 2, 5, 4, 6]
private def D_1_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-2, 1, -1, 0, 0, -2; 0, 3, 1, -2, -2, 0; 0, 0, 8, 2, -10, 6; 0, 0, 0, -2, -2, 2; 0, 0, 0, 0, 6, -4; 0, 0, 0, 0, 0, -4]
private def U_1_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 1, 0, 0, 0, 0, -1; 0, 1, -1, -1, -1, 1, 0; 0, 0, 1, 1, 0, 0, 1; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_1_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0; 1, -2, 2, 0, 0, 0, 0; -1, 2, -2, 3, 0, 0, 0; -1, 2, -2, 3, 6, 0, 0; 1, -2, 2, -3, -6, 2, 0; 1, -2, 2, -3, -6, 2, 11]
private def D_1_7 : Matrix (Fin 7) (Fin 7) ℤ := !![2, 0, 3, 1, -2, -3, 0; 0, 2, -1, -1, 4, 3, -2; 0, 0, 3, 3, -8, -5, 6; 0, 0, 0, -6, 2, 5, -6; 0, 0, 0, 0, 2, 11, -6; 0, 0, 0, 0, 0, -11, 4; 0, 0, 0, 0, 0, 0, 4]
private def U_2_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_2_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; 1, -2, 3, 0; 2, -6, 9, 2]
private def D_2_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -6, 1, -2; 0, 0, 1, -2; 0, 0, 0, -2]
private def U_2_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_2_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -2, 3, 0, 0, 0; 2, -3, 5, 0, 0; -2, 2, -3, 2, 0; -2, 2, -5, 2, 4]
private def D_2_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 10, 2, -12, 14; 0, 0, -2, 2, -4; 0, 0, 0, -4, 6; 0, 0, 0, 0, 2]
private def U_2_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_2_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0; 2, -3, 14, 0, 0, 0; 0, -1, 2, 2, 0, 0; -1, 1, -6, 1, 9, 0; -2, -5, 2, 16, 18, 14]
private def D_2_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 7, 2, -8, -1, 0; 0, 0, 18, -2, -16, 14; 0, 0, 0, -2, -2, 2; 0, 0, 0, 0, 7, -6; 0, 0, 0, 0, 0, -12]
private def U_2_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 1, 0, 0, 0, 0, -1; 0, 1, -1, -1, -1, 1, 0; 0, 0, 1, 1, 0, 0, 1; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_2_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0, 0; -1, -1, -1, 7, 0, 0, 0; -1, -1, -1, 7, 8, 0, 0; -1, -1, -1, 7, 8, 7, 0; 1, 1, 1, -7, -8, -7, 9]
private def D_2_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-1, -2, 5, 0, -6, 0, -2; 0, -1, 6, 0, -5, 0, -3; 0, 0, 7, 1, -7, -1, -1; 0, 0, 0, -8, -7, 1, 1; 0, 0, 0, 0, -7, 9, 1; 0, 0, 0, 0, 0, 9, -6; 0, 0, 0, 0, 0, 0, 6]
private def U_3_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_3_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; -1, 0, 1, 0; 0, 0, -1, 2]
private def D_3_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -6, 1, -2; 0, 0, -3, 0; 0, 0, 0, 4]
private def U_3_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_3_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; -2, 3, 0, 0, 0; -2, 3, 5, 0, 0; -2, 0, -1, 6, 0; -4, -6, -5, 24, 18]
private def D_3_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 10, 2, -12, 14; 0, 0, -18, -12, -6; 0, 0, 0, -6, 12; 0, 0, 0, 0, 24]
private def U_3_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_3_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0; 2, -3, 14, 0, 0, 0; -8, -7, -18, 38, 0, 0; -5, -7, -6, 29, 21, 0; -2, -3, -2, 12, 10, 2]
private def D_3_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 7, 2, -8, -1, 0; 0, 0, -38, -58, 12, -70; 0, 0, 0, 42, -10, 90; 0, 0, 0, 0, -1, 30; 0, 0, 0, 0, 0, 8]
private def U_3_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 1, 0, 0, 0, 0, -1; 0, 1, -1, -1, -1, 1, 0; 0, 0, 1, 1, 0, 0, 1; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_3_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0, 0; -1, -1, -1, 7, 0, 0, 0; -1, -1, -1, 7, 8, 0, 0; -1, -1, -1, 7, 8, 7, 0; 1, 1, 1, -7, -8, -7, 9]
private def D_3_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-1, -2, 5, 0, -6, 0, -2; 0, -1, 6, 4, -1, -2, 3; 0, 0, 7, 1, -7, -1, -1; 0, 0, 0, -8, -7, 1, 1; 0, 0, 0, 0, -7, 9, 1; 0, 0, 0, 0, 0, 9, -6; 0, 0, 0, 0, 0, 0, 6]
private def U_4_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_4_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; -1, 0, 1, 0; 0, 0, -1, 2]
private def D_4_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -4, -2, -3; 0, 0, -3, 0; 0, 0, 0, 4]
private def U_4_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_4_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 3, 0, 0, 0; 2, 3, 1, 0, 0; -2, 0, -1, 6, 0; -10, -6, 1, 18, 12]
private def D_4_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 2, -8, -9, -5; 0, 0, -12, -9, -9; 0, 0, 0, -6, 12; 0, 0, 0, 0, 30]
private def U_4_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_4_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 4, 0, 0, 0, 0; -2, -3, 1, 0, 0, 0; -6, -7, -3, 4, 0, 0; -4, -7, 5, -2, 14, 0; 5, 3, 11, -9, 17, 46]
private def D_4_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 1, 2, -12, -11, -8; 0, 0, -4, 4, 9, 1; 0, 0, 0, 28, 17, 29; 0, 0, 0, 0, 23, -11; 0, 0, 0, 0, 0, -107]
private def U_4_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_4_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; -1, -2, 2, 0, 0, 0, 0; 1, 2, -2, 1, 0, 0, 0; -1, -2, 2, -1, 5, 0, 0; -1, -2, 2, -1, 5, 2, 0; 1, 2, -2, 1, -5, -2, 7]
private def D_4_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-2, -4, 3, -2, -4, 3, -4; 0, 2, -1, 2, -4, -7, -2; 0, 0, 1, -6, -4, 7, -6; 0, 0, 0, 5, 2, -7, 6; 0, 0, 0, 0, -2, 7, -6; 0, 0, 0, 0, 0, 7, -8; 0, 0, 0, 0, 0, 0, 8]
private def U_5_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_5_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; -1, 0, 1, 0; 0, 0, -1, 2]
private def D_5_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -4, -2, -3; 0, 0, -3, 0; 0, 0, 0, 4]
private def U_5_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_5_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 3, 0, 0, 0; 2, 3, 1, 0, 0; -2, 0, -1, 6, 0; -10, -6, 1, 18, 12]
private def D_5_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 2, -8, -9, -5; 0, 0, -12, -9, -9; 0, 0, 0, -6, 12; 0, 0, 0, 0, 30]
private def U_5_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_5_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 4, 0, 0, 0, 0; -2, -3, 1, 0, 0, 0; -6, -7, -3, 4, 0, 0; -4, -7, 5, -2, 14, 0; 5, 3, 11, -9, 17, 46]
private def D_5_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 1, 2, -12, -11, -8; 0, 0, -4, 4, 9, 1; 0, 0, 0, 28, 17, 29; 0, 0, 0, 0, 23, -11; 0, 0, 0, 0, 0, -15]
private def U_5_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_5_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; -1, -2, 2, 0, 0, 0, 0; 1, 2, -2, 1, 0, 0, 0; -1, -2, 2, -1, 5, 0, 0; -1, -2, 2, -1, 5, 2, 0; 1, 2, -2, 1, -5, -2, 7]
private def D_5_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-2, -4, 3, -2, -4, 3, -4; 0, 2, -1, 2, -4, -7, -2; 0, 0, 1, -6, -4, 7, -6; 0, 0, 0, 5, 2, -7, 6; 0, 0, 0, 0, -2, 7, -6; 0, 0, 0, 0, 0, 7, -4; 0, 0, 0, 0, 0, 0, 4]
private def U_6_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_6_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; -1, 0, 1, 0; 0, 0, -1, 2]
private def D_6_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -4, -2, -3; 0, 0, -3, 0; 0, 0, 0, 4]
private def U_6_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_6_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 3, 0, 0, 0; 2, 3, 1, 0, 0; -2, 0, -1, 6, 0; -1, 0, 1, 3, 3]
private def D_6_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 2, -8, -9, -5; 0, 0, -12, -9, -9; 0, 0, 0, -6, 12; 0, 0, 0, 0, 3]
private def U_6_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_6_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 4, 0, 0, 0, 0; -2, -3, 1, 0, 0, 0; -6, -7, -3, 4, 0, 0; 1, 0, 4, -3, 7, 0; 11, 10, 14, -13, 17, 40]
private def D_6_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 1, 2, -12, -11, -8; 0, 0, -4, 4, 9, 1; 0, 0, 0, 28, 17, 29; 0, 0, 0, 0, 10, -13; 0, 0, 0, 0, 0, -33]
private def U_6_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_6_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; -1, -2, 2, 0, 0, 0, 0; 1, 2, -2, 1, 0, 0, 0; -1, -2, 2, -1, 5, 0, 0; 1, 2, -2, 1, -5, 8, 0; 1, 2, -2, 1, -5, 8, 12]
private def D_6_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-2, -4, 3, -2, -4, 3, -4; 0, 2, -1, 2, -4, -7, -2; 0, 0, 1, -6, -4, 7, -6; 0, 0, 0, 5, 2, -7, 6; 0, 0, 0, 0, 8, 12, -1; 0, 0, 0, 0, 0, -12, 9; 0, 0, 0, 0, 0, 0, 9]
private def U_7_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_7_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; -1, 0, 1, 0; 7, 3, -4, 6]
private def D_7_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -4, 3, -4; 0, -4, -2, -3; 0, 0, -3, 0; 0, 0, 0, 27]
private def U_7_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_7_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 3, 0, 0, 0; 2, 3, 1, 0, 0; 0, 1, 1, 2, 0; 0, 2, 9, 4, 14]
private def D_7_5 : Matrix (Fin 5) (Fin 5) ℤ := !![3, -2, -4, 3, -4; 0, 2, -8, -9, -5; 0, 0, -12, -9, -9; 0, 0, 0, -7, 9; 0, 0, 0, 0, 4]
private def U_7_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_7_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 4, 0, 0, 0, 0; -2, -3, 1, 0, 0, 0; -4, -5, -1, 2, 0, 0; 0, -1, 3, -2, 8, 0; 15, 16, 12, -13, 22, 90]
private def D_7_6 : Matrix (Fin 6) (Fin 6) ℤ := !![-4, 3, -2, -4, 3, -4; 0, 1, 2, -12, -11, -8; 0, 0, -4, 4, 9, 1; 0, 0, 0, 24, 11, 27; 0, 0, 0, 0, 15, -17; 0, 0, 0, 0, 0, -58]
private def U_7_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_7_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; -1, -2, 2, 0, 0, 0, 0; 1, 2, -2, 1, 0, 0, 0; -1, -2, 2, -1, 6, 0, 0; 1, 2, -2, 1, -6, 6, 0; 1, 2, -2, 1, -6, 6, 14]
private def D_7_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-2, -4, 3, -2, -4, 3, -4; 0, 2, -1, 2, -4, -7, -2; 0, 0, 1, -6, -4, 7, -6; 0, 0, 0, 6, 6, -8, 12; 0, 0, 0, 0, 6, 14, -6; 0, 0, 0, 0, 0, -14, 12; 0, 0, 0, 0, 0, 0, 12]
private def U_8_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_8_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 2, 0, 0; -1, 0, 2, 0; 7, 2, -12, 4]
private def D_8_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-4, -8, 2, -8; 0, -8, -8, -6; 0, 0, -2, 0; 0, 0, 0, 18]
private def U_8_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_8_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 1, 0, 0, 0; -2, -1, 3, 0, 0; 0, 1, 1, 2, 0; 0, 2, 9, 4, 14]
private def D_8_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, -4, -8, 2, -8; 0, -6, -16, -1, -15; 0, 0, 4, 1, 3; 0, 0, 0, -7, 9; 0, 0, 0, 0, 4]
private def U_8_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
private def L_8_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; -3, 4, 0, 0, 0, 0; -2, -1, 11, 0, 0, 0; -2, 1, 5, 4, 0, 0; 0, -1, 3, -2, 8, 0; 15, -1, -57, -17, -52, 30]
private def D_8_6 : Matrix (Fin 6) (Fin 6) ℤ := !![4, 1, -4, -8, 2, -8; 0, -11, 20, 24, -26, 28; 0, 0, -16, -28, 1, -29; 0, 0, 0, 4, -13, 21; 0, 0, 0, 0, 15, -17; 0, 0, 0, 0, 0, -17]
private def U_8_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_8_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; -1, -1, 7, 0, 0, 0, 0; 1, 1, -7, 1, 0, 0, 0; -1, -1, 7, -1, 12, 0, 0; 1, 1, -7, 1, -12, 2, 0; 1, 1, -7, 1, -12, 2, 16]
private def D_8_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-1, 4, 1, -4, -8, 2, -8; 0, 7, -1, -2, -8, -3, -7; 0, 0, 1, -12, -20, 3, -21; 0, 0, 0, 12, 22, -4, 27; 0, 0, 0, 0, 2, 16, -15; 0, 0, 0, 0, 0, -16, 17; 0, 0, 0, 0, 0, 0, 17]
private def U_9_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_9_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 2, 0; 3, 2, -6, 2]
private def D_9_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-4, -8, 2, -8; 0, -2, -2, 0; 0, 0, -2, 0; 0, 0, 0, 12]
private def U_9_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_9_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 1, 0, 0, 0; -2, -1, 4, 0, 0; 1, 1, -2, 1, 0; 2, 2, -3, 2, 2]
private def D_9_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, -4, -8, 2, -8; 0, -8, -18, 2, -16; 0, 0, 2, -2, 0; 0, 0, 0, -1, 6; 0, 0, 0, 0, 10]
private def U_9_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 1, 0, 0, 0, 0; 0, 1, -1, -1, -1, -1; 0, 0, 1, 1, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1]
private def L_9_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 2, 0, 0, 0, 0; 0, 1, 3, 0, 0, 0; 1, 0, -2, 3, 0, 0; 9, 2, -12, 27, 10, 0; 0, -1, -3, 0, -5, 9]
private def D_9_6 : Matrix (Fin 6) (Fin 6) ℤ := !![2, -1, -4, -10, 0, -8; 0, -9, -10, -36, -4, -32; 0, 0, -5, -6, -5, 5; 0, 0, 0, -2, -1, 4; 0, 0, 0, 0, -9, 66; 0, 0, 0, 0, 0, -6]
private def U_9_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, -1, -1, -1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 0; 0, 0, 1, 1, 1, 1, 0; 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_9_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; -1, -2, 1, 0, 0, 0, 0; 1, 2, -1, 3, 0, 0, 0; -1, -2, 1, -3, 1, 0, 0; -1, -2, 1, -3, 1, 1, 0; 1, 2, -1, 3, -1, -1, 1]
private def D_9_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-2, 5, 2, -2, -4, 5, -10; 0, 1, -2, 0, -4, 3, -8; 0, 0, 3, -1, 5, -3, 12; 0, 0, 0, 1, 4, 0, 9; 0, 0, 0, 0, -1, 1, -7; 0, 0, 0, 0, 0, 1, -6; 0, 0, 0, 0, 0, 0, 6]
private def U_10_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def L_10_4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 2, 0; 1, 2, -1, 2]
private def D_10_4 : Matrix (Fin 4) (Fin 4) ℤ := !![-4, -8, 2, -8; 0, -2, -2, 0; 0, 0, -2, 0; 0, 0, 0, 2]
private def U_10_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def L_10_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 0, 0, 0; 2, 1, 0, 0, 0; -2, -1, 4, 0, 0; 2, 2, -3, 2, 0; -1, -1, 2, -1, 1]
private def D_10_5 : Matrix (Fin 5) (Fin 5) ℤ := !![1, -4, -8, 2, -8; 0, -8, -18, 2, -16; 0, 0, 2, -2, 0; 0, 0, 0, 2, 2; 0, 0, 0, 0, -2]
private def U_10_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 1, 0, 0, 0, 0; 0, 1, -1, -1, -1, -1; 0, 0, 1, 1, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1]
private def L_10_6 : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 3, 2, 0, 0, 0, 0; 0, 1, 3, 0, 0, 0; 3, 1, -3, 9, 0, 0; 7, 3, -5, 21, 2, 0; 1, 0, -2, 3, -1, 3]
private def D_10_6 : Matrix (Fin 6) (Fin 6) ℤ := !![2, -1, -4, -10, 0, -8; 0, -9, -12, -40, -8, -26; 0, 0, -3, -2, -1, -1; 0, 0, 0, -2, 2, 2; 0, 0, 0, 0, 6, 8; 0, 0, 0, 0, 0, 2]
private def U_10_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 1, -1, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 1, -1, 1; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]
private def L_10_7 : Matrix (Fin 7) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; -1, -1, 3, 0, 0, 0, 0; 1, 1, -3, 2, 0, 0, 0; 1, 1, -3, 2, 2, 0, 0; -1, -1, 3, -2, -2, 3, 0; 1, 1, -3, 2, 2, -3, 2]
private def D_10_7 : Matrix (Fin 7) (Fin 7) ℤ := !![-1, 5, 0, -7, -16, 2, -15; 0, 3, -2, -7, -18, 0, -15; 0, 0, 2, 4, 9, 6, 3; 0, 0, 0, -2, -1, -4, 3; 0, 0, 0, 0, 3, -2, 5; 0, 0, 0, 0, 0, 2, -2; 0, 0, 0, 0, 0, 0, 2]

private lemma det_of_unipotentUpper (n : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnipotentUpper n u) : u.det = 1 := by
  have htri : u.IsUpperTriangular := fun _ _ hij => hu.2 _ _ hij
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hu.1]

private lemma inv_isUnipotentUpper (n : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnipotentUpper n u) : IsUnipotentUpper n u⁻¹ := by
  have hdet : IsUnit u.det := by rw [det_of_unipotentUpper n u hu]; exact isUnit_one
  have hmul : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hdet
  have hkey : ∀ d : ℕ, ∀ i j : Fin n, n - i.1 = d →
      (j < i → u⁻¹ i j = 0) ∧ (i = j → u⁻¹ i j = 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd
      have hent : (u * u⁻¹) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply] at hent
      have hsplit : ∑ l : Fin n, u i l * u⁻¹ l j =
          u i i * u⁻¹ i j + ∑ l ∈ Finset.univ.erase i, u i l * u⁻¹ l j := by
        rw [← Finset.add_sum_erase Finset.univ (fun l => u i l * u⁻¹ l j) (Finset.mem_univ i)]
      rw [hsplit] at hent
      have hrest : ∀ (hji : j ≤ i), ∑ l ∈ Finset.univ.erase i, u i l * u⁻¹ l j = 0 := by
        intro hji
        apply Finset.sum_eq_zero
        intro l hl
        have hne : l ≠ i := (Finset.mem_erase.mp hl).1
        rcases lt_trichotomy l i with hlt | rfl | hgt
        · rw [hu.2 i l hlt, zero_mul]
        · exact (hne rfl).elim
        · have hl_sub : n - l.1 < d := by omega
          have hjl : j < l := lt_of_le_of_lt hji hgt
          rw [(ih (n - l.1) hl_sub l j rfl).1 hjl, mul_zero]
      constructor
      · intro hlt
        rw [hrest (le_of_lt hlt), add_zero, hu.1 i, one_mul] at hent
        simpa [Matrix.one_apply, ne_of_gt hlt] using hent
      · intro heq
        subst heq
        rw [hrest le_rfl, add_zero, hu.1 i, one_mul] at hent
        simpa [Matrix.one_apply] using hent
  refine ⟨fun i => (hkey (n - i.1) i i rfl).2 rfl, fun i j hij => (hkey (n - i.1) i j rfl).1 hij⟩

private lemma inv_mem_openCell (n : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (hu : u ∈ OpenCell n) : u⁻¹ ∈ OpenCell n := by
  refine ⟨inv_isUnipotentUpper n u hu.1, ?_⟩
  intro k hk hk1
  have hdet : IsUnit u.det := by rw [det_of_unipotentUpper n u hu.1]; exact isUnit_one
  have hmul : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hdet
  intro hzero
  obtain ⟨y, hy0, hyker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  let w : Fin n → ℝ := fun j => if hj : n - k ≤ j.1 then y ⟨j.1 - (n - k), by omega⟩ else 0
  have hw0 : w ≠ 0 := by
    intro hw
    apply hy0
    ext j
    have hj_lt : n - k + j.1 < n := by have := j.2; omega
    have h := congrFun hw ⟨n - k + j.1, hj_lt⟩
    simp only [w, Pi.zero_apply] at h
    rw [dif_pos (by omega)] at h
    have hidx : (⟨n - k + j.1 - (n - k), by omega⟩ : Fin k) = j := by ext; simp
    rw [hidx] at h
    exact h
  let z : Fin n → ℝ := Matrix.mulVec u⁻¹ w
  have huz : Matrix.mulVec u z = w := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hz0 : z ≠ 0 := by
    intro hz
    apply hw0
    rw [← huz, hz, Matrix.mulVec_zero]
  have hz_top : ∀ i : Fin n, i.1 < k → z i = 0 := by
    intro i hi
    have hrow : ∑ j : Fin n, u⁻¹ i j * w j =
        ∑ j : Fin k, upperRightBlock n k (Nat.le_of_lt hk) u⁻¹ ⟨i.1, hi⟩ j * y j := by
      let f : Fin k → Fin n := fun j => ⟨n - k + j.1, by have := j.2; omega⟩
      have hf_inj : Function.Injective f := fun a b hab => by
        ext; have := congrArg Fin.val hab; simp [f] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [f, w, dif_pos (by omega : n - k ≤ n - k + j.1), upperRightBlock, Matrix.submatrix_apply]
        have hidx : (⟨n - k + j.1 - (n - k), by omega⟩ : Fin k) = j := by ext; simp
        have hidx1 : (⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_of_lt hk)⟩ : Fin n) = i := by ext; rfl
        rw [hidx, hidx1]
      · intro j _ hj
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
        have hjlt : j.1 < n - k := by
          by_contra hge
          push Not at hge
          exact hj ⟨j.1 - (n - k), by have := j.2; omega⟩ (by ext; simp [f]; omega)
        have hwj : w j = 0 := by dsimp [w]; rw [dif_neg (not_le_of_gt hjlt)]
        rw [hwj, mul_zero]
    change ∑ j : Fin n, u⁻¹ i j * w j = 0
    rw [hrow]
    have hkeri := congrFun hyker ⟨i.1, hi⟩
    simpa [Matrix.mulVec, dotProduct] using hkeri
  let z' : Fin (n - k) → ℝ := fun j => z ⟨k + j.1, by have := j.2; omega⟩
  have hz'0 : z' ≠ 0 := by
    intro hz'
    apply hz0
    ext i
    by_cases hi : i.1 < k
    · exact hz_top i hi
    · have hik : i.1 - k < n - k := by have := i.2; omega
      have h := congrFun hz' ⟨i.1 - k, hik⟩
      have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := by ext; simp; omega
      simpa [z', hidx] using h
  have hker' : Matrix.mulVec (upperRightBlock n (n - k) (Nat.sub_le n k) u) z' = 0 := by
    ext i
    dsimp [Matrix.mulVec, dotProduct, upperRightBlock, z']
    let g : Fin (n - k) → Fin n := fun j => ⟨k + j.1, by have := j.2; omega⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      ext; have := congrArg Fin.val hab; simp [g] at this; omega
    have hin : i.1 < n := by have := i.2; omega
    have hsum : ∑ j : Fin (n - k), u ⟨i.1, hin⟩ (g j) * z (g j) =
        ∑ j : Fin n, u ⟨i.1, hin⟩ j * z j := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image (fun a _ b _ h => hg_inj h)]
      · intro j _ hj
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
        have hjlt : j.1 < k := by
          by_contra hge
          push Not at hge
          exact hj ⟨j.1 - k, by have := j.2; omega⟩ (by ext; simp [g]; omega)
        rw [hz_top j hjlt, mul_zero]
    have hsub_idx : ∀ j : Fin (n - k),
        (⟨n - (n - k) + j.1, by have := j.2; omega⟩ : Fin n) = g j := by
      intro j; ext; simp [g]; omega
    simp_rw [hsub_idx]
    change ∑ j : Fin (n - k), u ⟨i.1, hin⟩ (g j) * z (g j) = 0
    rw [hsum]
    have hrow := congrFun huz ⟨i.1, hin⟩
    have hwi : w ⟨i.1, hin⟩ = 0 := by
      simp only [w]
      rw [dif_neg (by have := i.2; omega)]
    simpa [Matrix.mulVec, dotProduct, hwi] using hrow
  have hdet0 : minorPoly n (n - k) (Nat.sub_le n k) u = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨z', hz'0, hker'⟩
  exact hu.2 (n - k) (by omega) (by omega) hdet0

private noncomputable def invOpenCell (n : ℕ) (x : OpenCell n) : OpenCell n :=
  ⟨x.1⁻¹, inv_mem_openCell n x.1 x.2⟩

private lemma continuous_invOpenCell (n : ℕ) : Continuous (invOpenCell n) := by
  refine Continuous.subtype_mk ?_ _
  have h_eq : (fun x : OpenCell n => x.1⁻¹) = (fun x : OpenCell n => x.1.adjugate) := by
    ext x i j
    have hdet : x.1.det = 1 := det_of_unipotentUpper n x.1 x.2.1
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  rw [h_eq]
  exact Continuous.matrix_adjugate continuous_subtype_val

private lemma invOpenCell_involutive (n : ℕ) (x : OpenCell n) :
    invOpenCell n (invOpenCell n x) = x := by
  ext i j
  have hdet : IsUnit x.1.det := by rw [det_of_unipotentUpper n x.1 x.2.1]; exact isUnit_one
  simpa [invOpenCell] using congrFun (congrFun (Matrix.nonsing_inv_nonsing_inv x.1 hdet) i) j

private def minorSign (k : ℕ) : ℝ := if k = 5 ∨ k = 7 then 1 else -1

private def HasGoodSigns (M : Matrix (Fin 8) (Fin 8) ℤ) : Prop :=
  IsUnipotentUpper 8 (M.map Int.cast) ∧
    ∀ (k : ℕ) (hk : k < 8), 1 ≤ k →
      0 < minorSign k * minorPoly 8 k (Nat.le_of_lt hk) (M.map Int.cast)

private lemma mem_openCell_of_hasGoodSigns {M : Matrix (Fin 8) (Fin 8) ℤ}
    (hM : HasGoodSigns M) : M.map Int.cast ∈ OpenCell 8 := by
  refine ⟨hM.1, fun k hk hk1 => ?_⟩
  have hpos := hM.2 k hk hk1
  intro hzero
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private def checkDiagOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => decide (M i i = 1)

private def checkUpperTri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (j.1 < i.1 → M i j = 0)

private def checkLowerTri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (i.1 < j.1 → M i j = 0)

private def checkDiagPos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => decide (0 < M i i)

private def checkProdNeg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Bool :=
  decide (((List.finRange k).map fun i => M i i).prod < 0)

private def checkProdPos {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Bool :=
  decide (0 < ((List.finRange k).map fun i => M i i).prod)

private def checkMatMulEq {k : ℕ} (L U A D : Matrix (Fin k) (Fin k) ℤ) : Bool :=
  (List.finRange k).all fun i => (List.finRange k).all fun j =>
    decide (((List.finRange k).map fun r =>
      L i r * ((List.finRange k).map fun m => U r m * A m j).sum).sum = D i j)

private def checkRowDiffAt {n : ℕ} (r : Fin n) (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (i ≠ r → A i j = B i j)

private def checkMatMulOne {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (((List.finRange n).map fun m => A i m * B m j).sum = if i = j then 1 else 0)

private lemma list_sum_finRange {k : ℕ} (f : Fin k → ℤ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  symm
  rw [← List.toFinset_finRange]
  exact List.sum_toFinset f (List.nodup_finRange k)

private lemma list_prod_finRange {k : ℕ} (f : Fin k → ℤ) :
    ((List.finRange k).map f).prod = ∏ i : Fin k, f i := by
  symm
  rw [← List.toFinset_finRange]
  exact List.prod_toFinset f (List.nodup_finRange k)

private lemma isUnipotentUpper_of_bool {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h1 : checkDiagOne M = true) (h2 : checkUpperTri M = true) :
    IsUnipotentUpper n (M.map Int.cast) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_finRange i))
    simp [h]
  · have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_finRange i)) j (List.mem_finRange j)) hij
    simp [h]

private lemma upperTri_of_bool {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (h : checkUpperTri M = true) : M.IsUpperTriangular := by
  intro i j hij
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)) hij

private lemma lowerTri_of_bool {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (h : checkLowerTri M = true) : M.IsLowerTriangular := by
  intro i j hij
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)) hij

private lemma diagPos_of_bool {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (h : checkDiagPos M = true) : ∀ i : Fin k, 0 < M i i := fun i =>
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

private lemma matMulEq_of_bool {k : ℕ} (L U A D : Matrix (Fin k) (Fin k) ℤ)
    (h : checkMatMulEq L U A D = true) : L * (U * A) = D := by
  ext i j
  have hij := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, ← list_sum_finRange]
  exact hij

private lemma rowDiffAt_of_bool {n : ℕ} (r : Fin n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : checkRowDiffAt r A B = true) : ∀ i j : Fin n, i ≠ r → A i j = B i j := fun i j hij =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)) hij

private lemma matMulOne_of_bool {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : checkMatMulOne A B = true) : A * B = 1 := by
  ext i j
  have hij := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [Matrix.mul_apply, Matrix.one_apply, ← list_sum_finRange]
  exact hij

private lemma det_sign_of_ULD {k : ℕ} (A U L D : Matrix (Fin k) (Fin k) ℤ)
    (hU_tri : U.IsUpperTriangular)
    (hU_diag : ∀ i : Fin k, 0 < U i i)
    (hL_tri : L.IsLowerTriangular)
    (hL_diag : ∀ i : Fin k, 0 < L i i)
    (hD_tri : D.IsUpperTriangular)
    (hEq : L * (U * A) = D) :
    (0 < ∏ i : Fin k, D i i → 0 < (A.map (Int.cast : ℤ → ℝ)).det) ∧
    (∏ i : Fin k, D i i < 0 → (A.map (Int.cast : ℤ → ℝ)).det < 0) := by
  have hLdet : L.det = ∏ i : Fin k, L i i := Matrix.det_of_isLowerTriangular L hL_tri
  have hUdet : U.det = ∏ i : Fin k, U i i := Matrix.det_of_isUpperTriangular hU_tri
  have hDdet : D.det = ∏ i : Fin k, D i i := Matrix.det_of_isUpperTriangular hD_tri
  have hmul : L.det * U.det * A.det = D.det := by
    have := congrArg Matrix.det hEq
    simpa [Matrix.det_mul, mul_assoc] using this
  have hLpos : 0 < L.det := hLdet ▸ Finset.prod_pos fun i _ => hL_diag i
  have hUpos : 0 < U.det := hUdet ▸ Finset.prod_pos fun i _ => hU_diag i
  have hLUpos : 0 < L.det * U.det := mul_pos hLpos hUpos
  have hmap : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [hmap]
  constructor
  · intro hD
    rw [← hDdet, ← hmul] at hD
    exact Int.cast_pos.mpr (pos_of_mul_pos_right hD (le_of_lt hLUpos))
  · intro hD
    rw [← hDdet, ← hmul] at hD
    exact Int.cast_lt_zero.mpr (neg_of_mul_neg_right hD (le_of_lt hLUpos))

private lemma joined_of_row_step {A B : Matrix (Fin 8) (Fin 8) ℤ}
    (hA : HasGoodSigns A) (hB : HasGoodSigns B)
    (hrow : ∃ r : Fin 8, ∀ i j : Fin 8, i ≠ r → A i j = B i j) :
    Joined (⟨A.map Int.cast, mem_openCell_of_hasGoodSigns hA⟩ : OpenCell 8)
      ⟨B.map Int.cast, mem_openCell_of_hasGoodSigns hB⟩ := by
  obtain ⟨r, hr_eq⟩ := hrow
  let A_R : Matrix (Fin 8) (Fin 8) ℝ := A.map Int.cast
  let B_R : Matrix (Fin 8) (Fin 8) ℝ := B.map Int.cast
  let γ : unitInterval → Matrix (Fin 8) (Fin 8) ℝ :=
    fun t => (1 - (t : ℝ)) • A_R + (t : ℝ) • B_R
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hγ_mem : ∀ t : unitInterval, γ t ∈ OpenCell 8 := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨?_, ?_⟩
    · refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have hAi : A_R i i = 1 := hA.1.1 i
        have hBi : B_R i i = 1 := hB.1.1 i
        simp only [γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change (1 - (t : ℝ)) * A_R i i + (t : ℝ) * B_R i i = 1
        rw [hAi, hBi]; ring
      · have hAij : A_R i j = 0 := hA.1.2 i j hij
        have hBij : B_R i j = 0 := hB.1.2 i j hij
        simp only [γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change (1 - (t : ℝ)) * A_R i j + (t : ℝ) * B_R i j = 0
        rw [hAij, hBij]; ring
    · intro k hk hk1
      have hposA := hA.2 k hk hk1
      have hposB := hB.2 k hk hk1
      have hdet_formula : minorPoly 8 k (Nat.le_of_lt hk) (γ t) =
          (1 - (t : ℝ)) * minorPoly 8 k (Nat.le_of_lt hk) A_R +
          (t : ℝ) * minorPoly 8 k (Nat.le_of_lt hk) B_R := by
        by_cases hrk : r.1 < k
        · let r' : Fin k := ⟨r.1, hrk⟩
          let BA := upperRightBlock 8 k (Nat.le_of_lt hk) A_R
          let BB := upperRightBlock 8 k (Nat.le_of_lt hk) B_R
          have hMt : upperRightBlock 8 k (Nat.le_of_lt hk) (γ t) =
              BA.updateRow r' ((1 - (t : ℝ)) • BA r' + (t : ℝ) • BB r') := by
            ext i j
            by_cases hi : i = r'
            · subst hi
              simp [upperRightBlock, Matrix.updateRow_self, γ, BA, BB]
            · have hir : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩ : Fin 8) ≠ r := by
                intro h
                exact hi (Fin.ext (by simpa [r'] using congrArg Fin.val h))
              have hAB := congrArg (Int.cast : ℤ → ℝ) (hr_eq _ ⟨8 - k + j.1, by omega⟩ hir)
              simp only [Matrix.updateRow_ne hi, upperRightBlock, Matrix.submatrix_apply,
                γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, BA, A_R, B_R, Matrix.map_apply] at hAB ⊢
              rw [hAB]; ring
          have hBB : BB = BA.updateRow r' (BB r') := by
            ext i j
            by_cases hi : i = r'
            · subst hi; simp [Matrix.updateRow_self]
            · have hir : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩ : Fin 8) ≠ r := by
                intro h
                exact hi (Fin.ext (by simpa [r'] using congrArg Fin.val h))
              have hAB := congrArg (Int.cast : ℤ → ℝ) (hr_eq _ ⟨8 - k + j.1, by omega⟩ hir)
              simp only [Matrix.updateRow_ne hi, BA, BB, upperRightBlock, Matrix.submatrix_apply,
                A_R, B_R, Matrix.map_apply] at hAB ⊢
              exact hAB.symm
          have hBA : BA = BA.updateRow r' (BA r') := by simp
          dsimp [minorPoly]
          rw [hMt, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
            ← hBA, ← hBB]
        · have hMt : upperRightBlock 8 k (Nat.le_of_lt hk) (γ t) =
              upperRightBlock 8 k (Nat.le_of_lt hk) A_R := by
            ext i j
            have hik : i.1 < k := i.2
            have hir : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩ : Fin 8) ≠ r := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hAB := congrArg (Int.cast : ℤ → ℝ) (hr_eq _ ⟨8 - k + j.1, by omega⟩ hir)
            simp only [upperRightBlock, Matrix.submatrix_apply, γ, Matrix.add_apply,
              Matrix.smul_apply, smul_eq_mul, A_R, B_R, Matrix.map_apply] at hAB ⊢
            rw [hAB]; ring
          have hBB_eq : upperRightBlock 8 k (Nat.le_of_lt hk) B_R =
              upperRightBlock 8 k (Nat.le_of_lt hk) A_R := by
            ext i j
            have hik : i.1 < k := i.2
            have hir : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩ : Fin 8) ≠ r := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hAB := congrArg (Int.cast : ℤ → ℝ) (hr_eq _ ⟨8 - k + j.1, by omega⟩ hir)
            simpa [upperRightBlock, A_R, B_R] using hAB.symm
          dsimp [minorPoly]
          rw [hMt, hBB_eq]
          ring
      have hcomb : 0 < minorSign k * minorPoly 8 k (Nat.le_of_lt hk) (γ t) := by
        rw [hdet_formula]
        have heq : minorSign k * ((1 - (t : ℝ)) * minorPoly 8 k (Nat.le_of_lt hk) A_R +
            (t : ℝ) * minorPoly 8 k (Nat.le_of_lt hk) B_R) =
            (1 - (t : ℝ)) * (minorSign k * minorPoly 8 k (Nat.le_of_lt hk) A_R) +
            (t : ℝ) * (minorSign k * minorPoly 8 k (Nat.le_of_lt hk) B_R) := by ring
        rw [heq]
        rcases eq_or_lt_of_le ht0 with ht0' | ht0'
        · rw [← ht0']; simpa using hposA
        · have h1 : 0 ≤ (1 - (t : ℝ)) * (minorSign k * minorPoly 8 k (Nat.le_of_lt hk) A_R) :=
            mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hposA)
          have h2 : 0 < (t : ℝ) * (minorSign k * minorPoly 8 k (Nat.le_of_lt hk) B_R) :=
            mul_pos ht0' hposB
          linarith
      intro hzero
      rw [hzero, mul_zero] at hcomb
      exact lt_irrefl 0 hcomb
  refine ⟨⟨⟨fun t => ⟨γ t, hγ_mem t⟩, hγ_cont.subtype_mk hγ_mem⟩, ?_, ?_⟩⟩
  · ext i j; simp [γ, A_R]
  · ext i j; simp [γ, B_R]

private def upperRightZ (k : ℕ) (hk : k ≤ 8) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    Matrix (Fin k) (Fin k) ℤ :=
  M.submatrix (fun i : Fin k => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
    (fun j : Fin k => ⟨8 - k + j.1, by omega⟩)

private lemma upperRightBlock_map (k : ℕ) (hk : k ≤ 8) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    upperRightBlock 8 k hk (M.map Int.cast) = (upperRightZ k hk M).map Int.cast := by
  ext i j; simp [upperRightBlock, upperRightZ]

private lemma minor_neg_of_small {k : ℕ} (hk : k ≤ 8) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (hdet : (upperRightZ k hk M).det < 0) :
    minorPoly 8 k hk (M.map Int.cast) < 0 := by
  have hmap : ((upperRightZ k hk M).map (Int.cast : ℤ → ℝ)).det =
      ((upperRightZ k hk M).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (upperRightZ k hk M)).symm
  dsimp [minorPoly]
  rw [upperRightBlock_map, hmap]
  exact Int.cast_lt_zero.mpr hdet

private lemma minor_neg_of_ULD (k : ℕ) (hk : k ≤ 8) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (U L D : Matrix (Fin k) (Fin k) ℤ)
    (hU_tri : checkUpperTri U = true)
    (hU_diag : checkDiagPos U = true)
    (hL_tri : checkLowerTri L = true)
    (hL_diag : checkDiagPos L = true)
    (hD_tri : checkUpperTri D = true)
    (hEq : checkMatMulEq L U (upperRightZ k hk M) D = true)
    (hprod : checkProdNeg D = true) :
    minorPoly 8 k hk (M.map Int.cast) < 0 := by
  have hp : ∏ i : Fin k, D i i < 0 := by
    rw [← list_prod_finRange]
    exact of_decide_eq_true hprod
  have hlt := (det_sign_of_ULD (upperRightZ k hk M) U L D
    (upperTri_of_bool U hU_tri) (diagPos_of_bool U hU_diag)
    (lowerTri_of_bool L hL_tri) (diagPos_of_bool L hL_diag)
    (upperTri_of_bool D hD_tri) (matMulEq_of_bool L U (upperRightZ k hk M) D hEq)).2 hp
  dsimp [minorPoly]
  rw [upperRightBlock_map]
  exact hlt

private lemma minor_pos_of_ULD (k : ℕ) (hk : k ≤ 8) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (U L D : Matrix (Fin k) (Fin k) ℤ)
    (hU_tri : checkUpperTri U = true)
    (hU_diag : checkDiagPos U = true)
    (hL_tri : checkLowerTri L = true)
    (hL_diag : checkDiagPos L = true)
    (hD_tri : checkUpperTri D = true)
    (hEq : checkMatMulEq L U (upperRightZ k hk M) D = true)
    (hprod : checkProdPos D = true) :
    0 < minorPoly 8 k hk (M.map Int.cast) := by
  have hp : 0 < ∏ i : Fin k, D i i := by
    rw [← list_prod_finRange]
    exact of_decide_eq_true hprod
  have hgt := (det_sign_of_ULD (upperRightZ k hk M) U L D
    (upperTri_of_bool U hU_tri) (diagPos_of_bool U hU_diag)
    (lowerTri_of_bool L hL_tri) (diagPos_of_bool L hL_diag)
    (upperTri_of_bool D hD_tri) (matMulEq_of_bool L U (upperRightZ k hk M) D hEq)).1 hp
  dsimp [minorPoly]
  rw [upperRightBlock_map]
  exact hgt

private lemma hasGoodSigns_M0 : HasGoodSigns M0 := by
  refine ⟨isUnipotentUpper_of_bool M0 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M0 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M0 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M0 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M0 U_0_4 L_0_4 D_0_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M0 U_0_5 L_0_5 D_0_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M0 U_0_6 L_0_6 D_0_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M0 U_0_7 L_0_7 D_0_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M1 : HasGoodSigns M1 := by
  refine ⟨isUnipotentUpper_of_bool M1 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M1 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M1 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M1 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M1 U_1_4 L_1_4 D_1_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M1 U_1_5 L_1_5 D_1_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M1 U_1_6 L_1_6 D_1_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M1 U_1_7 L_1_7 D_1_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M2 : HasGoodSigns M2 := by
  refine ⟨isUnipotentUpper_of_bool M2 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M2 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M2 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M2 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M2 U_2_4 L_2_4 D_2_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M2 U_2_5 L_2_5 D_2_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M2 U_2_6 L_2_6 D_2_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M2 U_2_7 L_2_7 D_2_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M3 : HasGoodSigns M3 := by
  refine ⟨isUnipotentUpper_of_bool M3 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M3 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M3 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M3 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M3 U_3_4 L_3_4 D_3_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M3 U_3_5 L_3_5 D_3_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M3 U_3_6 L_3_6 D_3_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M3 U_3_7 L_3_7 D_3_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M4 : HasGoodSigns M4 := by
  refine ⟨isUnipotentUpper_of_bool M4 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M4 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M4 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M4 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M4 U_4_4 L_4_4 D_4_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M4 U_4_5 L_4_5 D_4_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M4 U_4_6 L_4_6 D_4_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M4 U_4_7 L_4_7 D_4_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M5 : HasGoodSigns M5 := by
  refine ⟨isUnipotentUpper_of_bool M5 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M5 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M5 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M5 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M5 U_5_4 L_5_4 D_5_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M5 U_5_5 L_5_5 D_5_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M5 U_5_6 L_5_6 D_5_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M5 U_5_7 L_5_7 D_5_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M6 : HasGoodSigns M6 := by
  refine ⟨isUnipotentUpper_of_bool M6 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M6 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M6 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M6 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M6 U_6_4 L_6_4 D_6_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M6 U_6_5 L_6_5 D_6_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M6 U_6_6 L_6_6 D_6_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M6 U_6_7 L_6_7 D_6_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M7 : HasGoodSigns M7 := by
  refine ⟨isUnipotentUpper_of_bool M7 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M7 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M7 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M7 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M7 U_7_4 L_7_4 D_7_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M7 U_7_5 L_7_5 D_7_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M7 U_7_6 L_7_6 D_7_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M7 U_7_7 L_7_7 D_7_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M8 : HasGoodSigns M8 := by
  refine ⟨isUnipotentUpper_of_bool M8 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M8 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M8 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M8 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M8 U_8_4 L_8_4 D_8_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M8 U_8_5 L_8_5 D_8_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M8 U_8_6 L_8_6 D_8_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M8 U_8_7 L_8_7 D_8_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M9 : HasGoodSigns M9 := by
  refine ⟨isUnipotentUpper_of_bool M9 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M9 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M9 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M9 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M9 U_9_4 L_9_4 D_9_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M9 U_9_5 L_9_5 D_9_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M9 U_9_6 L_9_6 D_9_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M9 U_9_7 L_9_7 D_9_7 rfl rfl rfl rfl rfl rfl rfl

private lemma hasGoodSigns_M10 : HasGoodSigns M10 := by
  refine ⟨isUnipotentUpper_of_bool M10 rfl rfl, ?_⟩
  intro k hk hk1
  interval_cases k
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 1) (by decide) M10 ?_; rw [Matrix.det_fin_one]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 2) (by decide) M10 ?_; rw [Matrix.det_fin_two]; decide
  · simp only [minorSign]; norm_num; refine minor_neg_of_small (k := 3) (by decide) M10 ?_; rw [Matrix.det_fin_three]; decide
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 4 (by decide) M10 U_10_4 L_10_4 D_10_4 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 5 (by decide) M10 U_10_5 L_10_5 D_10_5 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_neg_of_ULD 6 (by decide) M10 U_10_6 L_10_6 D_10_6 rfl rfl rfl rfl rfl rfl rfl
  · simp only [minorSign]; norm_num; exact minor_pos_of_ULD 7 (by decide) M10 U_10_7 L_10_7 D_10_7 rfl rfl rfl rfl rfl rfl rfl


private lemma m0_mul_m10 : M0 * M10 = 1 := matMulOne_of_bool M0 M10 rfl

private lemma joined_M0_M10 :
    Joined (⟨M0.map Int.cast, mem_openCell_of_hasGoodSigns hasGoodSigns_M0⟩ : OpenCell 8)
      ⟨M10.map Int.cast, mem_openCell_of_hasGoodSigns hasGoodSigns_M10⟩ := by

  have h0 := joined_of_row_step hasGoodSigns_M0 hasGoodSigns_M1 ⟨4, rowDiffAt_of_bool 4 M0 M1 rfl⟩
  have h1 := joined_of_row_step hasGoodSigns_M1 hasGoodSigns_M2 ⟨0, rowDiffAt_of_bool 0 M1 M2 rfl⟩
  have h2 := joined_of_row_step hasGoodSigns_M2 hasGoodSigns_M3 ⟨2, rowDiffAt_of_bool 2 M2 M3 rfl⟩
  have h3 := joined_of_row_step hasGoodSigns_M3 hasGoodSigns_M4 ⟨1, rowDiffAt_of_bool 1 M3 M4 rfl⟩
  have h4 := joined_of_row_step hasGoodSigns_M4 hasGoodSigns_M5 ⟨5, rowDiffAt_of_bool 5 M4 M5 rfl⟩
  have h5 := joined_of_row_step hasGoodSigns_M5 hasGoodSigns_M6 ⟨4, rowDiffAt_of_bool 4 M5 M6 rfl⟩
  have h6 := joined_of_row_step hasGoodSigns_M6 hasGoodSigns_M7 ⟨3, rowDiffAt_of_bool 3 M6 M7 rfl⟩
  have h7 := joined_of_row_step hasGoodSigns_M7 hasGoodSigns_M8 ⟨0, rowDiffAt_of_bool 0 M7 M8 rfl⟩
  have h8 := joined_of_row_step hasGoodSigns_M8 hasGoodSigns_M9 ⟨1, rowDiffAt_of_bool 1 M8 M9 rfl⟩
  have h9 := joined_of_row_step hasGoodSigns_M9 hasGoodSigns_M10 ⟨3, rowDiffAt_of_bool 3 M9 M10 rfl⟩
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9))))))))

private theorem solution_proof :
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ C : Set (OpenCell n),
        (∃ u : OpenCell n, C = connectedComponent u) ∧
        (∀ x : OpenCell n, ∃ hx : x.1⁻¹ ∈ OpenCell n,
          (x ∈ C ↔ (⟨x.1⁻¹, hx⟩ : OpenCell n) ∈ C)) := by
  refine ⟨8, by omega, ?_⟩
  let u0 : OpenCell 8 := ⟨M0.map Int.cast, mem_openCell_of_hasGoodSigns hasGoodSigns_M0⟩
  let u10 : OpenCell 8 := ⟨M10.map Int.cast, mem_openCell_of_hasGoodSigns hasGoodSigns_M10⟩
  have hmul : M0.map (Int.cast : ℤ → ℝ) * M10.map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j
    have h := congrFun (congrFun m0_mul_m10 i) j
    have hcast := congrArg (Int.cast : ℤ → ℝ) h
    simpa [Matrix.mul_apply, Matrix.one_apply] using hcast
  have hinv : (M0.map (Int.cast : ℤ → ℝ))⁻¹ = M10.map (Int.cast : ℤ → ℝ) :=
    Matrix.inv_eq_right_inv hmul
  have hinv_mem : invOpenCell 8 u0 = u10 := by
    ext i j; simp [invOpenCell, u0, u10, hinv]
  obtain ⟨p⟩ := joined_M0_M10
  have hconn : IsConnected (Set.range p) := isConnected_range p.continuous
  have hsub_p : Set.range p ⊆ connectedComponent u0 :=
    hconn.isPreconnected.subset_connectedComponent ⟨0, p.source⟩
  have hcomp_inv : invOpenCell 8 u0 ∈ connectedComponent u0 := by
    rw [hinv_mem]
    exact hsub_p ⟨1, p.target⟩
  have hcomp_eq : connectedComponent (invOpenCell 8 u0) = connectedComponent u0 :=
    (connectedComponent_eq hcomp_inv).symm
  refine ⟨connectedComponent u0, ⟨u0, rfl⟩, fun x => ⟨inv_mem_openCell 8 x.1 x.2, ?_⟩⟩
  have hmap : ∀ y ∈ connectedComponent u0, invOpenCell 8 y ∈ connectedComponent u0 := by
    intro y hy
    have himg_pre : IsPreconnected (invOpenCell 8 '' connectedComponent u0) :=
      (@isPreconnected_connectedComponent (OpenCell 8) _ u0).image (invOpenCell 8)
        (continuous_invOpenCell 8).continuousOn
    have hsub := himg_pre.subset_connectedComponent ⟨u0, mem_connectedComponent, rfl⟩
    rw [hcomp_eq] at hsub
    exact hsub ⟨y, hy, rfl⟩
  constructor
  · intro hx
    exact hmap x hx
  · intro hix
    have := hmap (invOpenCell 8 x) hix
    rwa [invOpenCell_involutive] at this

end OMA.P_mo_426398

theorem OMA.solution : type_of% @OMA.S_mo_426398.main :=
  OMA.P_mo_426398.solution_proof
