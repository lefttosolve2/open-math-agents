import OMAStatements.S_oeis_a126323
import Mathlib

open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a126323_ode (S G : ℚ⟦X⟧)
    (r_S_0 : -1 + S ^ 2 + 6 * X - 5 * X ^ 2 = 0)
    (r_G_0 : 2 + 2 * G - 2 * S - 27 * X - 12 * X * G + 21 * X * S + 136 * X ^ 2 + 10 * X ^ 2 * G - 77 * X ^ 2 * S - 318 * X ^ 3 + 111 * X ^ 3 * S + 342 * X ^ 4 - 45 * X ^ 4 * S - 135 * X ^ 5 = 0)
    (hM : (512 * S ^ 5 - 12288 * X * S ^ 5 + 120832 * X ^ 2 * S ^ 5 - 626688 * X ^ 3 * S ^ 5 + 1846272 * X ^ 4 * S ^ 5 - 3133440 * X ^ 5 * S ^ 5 + 3020800 * X ^ 6 * S ^ 5 - 1536000 * X ^ 7 * S ^ 5 + 320000 * X ^ 8 * S ^ 5 : ℚ⟦X⟧) ≠ 0) :
    2443974 * X * ((d⁄dX ℚ) G) + 18329805 * X * G - 348959 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 22024545 * X ^ 2 * ((d⁄dX ℚ) G) - 103131090 * X ^ 2 * G - 15693336 * X ^ 3 - 1176 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 3331731 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 59204484 * X ^ 3 * ((d⁄dX ℚ) G) + 68481945 * X ^ 3 * G + 72161172 * X ^ 4 - 1176 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) - 8972737 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 34536765 * X ^ 4 * ((d⁄dX ℚ) G) - 80641332 * X ^ 5 + 43512 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 5895885 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 41160 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d5 : (d⁄dX ℚ) (5 : ℚ⟦X⟧) = 0 := by
    rw [show (5 : ℚ⟦X⟧) = C (5 : ℚ) from (map_ofNat C 5).symm]; exact derivative_C
  have d6 : (d⁄dX ℚ) (6 : ℚ⟦X⟧) = 0 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm]; exact derivative_C
  have d10 : (d⁄dX ℚ) (10 : ℚ⟦X⟧) = 0 := by
    rw [show (10 : ℚ⟦X⟧) = C (10 : ℚ) from (map_ofNat C 10).symm]; exact derivative_C
  have d12 : (d⁄dX ℚ) (12 : ℚ⟦X⟧) = 0 := by
    rw [show (12 : ℚ⟦X⟧) = C (12 : ℚ) from (map_ofNat C 12).symm]; exact derivative_C
  have d20 : (d⁄dX ℚ) (20 : ℚ⟦X⟧) = 0 := by
    rw [show (20 : ℚ⟦X⟧) = C (20 : ℚ) from (map_ofNat C 20).symm]; exact derivative_C
  have d21 : (d⁄dX ℚ) (21 : ℚ⟦X⟧) = 0 := by
    rw [show (21 : ℚ⟦X⟧) = C (21 : ℚ) from (map_ofNat C 21).symm]; exact derivative_C
  have d24 : (d⁄dX ℚ) (24 : ℚ⟦X⟧) = 0 := by
    rw [show (24 : ℚ⟦X⟧) = C (24 : ℚ) from (map_ofNat C 24).symm]; exact derivative_C
  have d27 : (d⁄dX ℚ) (27 : ℚ⟦X⟧) = 0 := by
    rw [show (27 : ℚ⟦X⟧) = C (27 : ℚ) from (map_ofNat C 27).symm]; exact derivative_C
  have d36 : (d⁄dX ℚ) (36 : ℚ⟦X⟧) = 0 := by
    rw [show (36 : ℚ⟦X⟧) = C (36 : ℚ) from (map_ofNat C 36).symm]; exact derivative_C
  have d40 : (d⁄dX ℚ) (40 : ℚ⟦X⟧) = 0 := by
    rw [show (40 : ℚ⟦X⟧) = C (40 : ℚ) from (map_ofNat C 40).symm]; exact derivative_C
  have d42 : (d⁄dX ℚ) (42 : ℚ⟦X⟧) = 0 := by
    rw [show (42 : ℚ⟦X⟧) = C (42 : ℚ) from (map_ofNat C 42).symm]; exact derivative_C
  have d45 : (d⁄dX ℚ) (45 : ℚ⟦X⟧) = 0 := by
    rw [show (45 : ℚ⟦X⟧) = C (45 : ℚ) from (map_ofNat C 45).symm]; exact derivative_C
  have d60 : (d⁄dX ℚ) (60 : ℚ⟦X⟧) = 0 := by
    rw [show (60 : ℚ⟦X⟧) = C (60 : ℚ) from (map_ofNat C 60).symm]; exact derivative_C
  have d63 : (d⁄dX ℚ) (63 : ℚ⟦X⟧) = 0 := by
    rw [show (63 : ℚ⟦X⟧) = C (63 : ℚ) from (map_ofNat C 63).symm]; exact derivative_C
  have d77 : (d⁄dX ℚ) (77 : ℚ⟦X⟧) = 0 := by
    rw [show (77 : ℚ⟦X⟧) = C (77 : ℚ) from (map_ofNat C 77).symm]; exact derivative_C
  have d111 : (d⁄dX ℚ) (111 : ℚ⟦X⟧) = 0 := by
    rw [show (111 : ℚ⟦X⟧) = C (111 : ℚ) from (map_ofNat C 111).symm]; exact derivative_C
  have d135 : (d⁄dX ℚ) (135 : ℚ⟦X⟧) = 0 := by
    rw [show (135 : ℚ⟦X⟧) = C (135 : ℚ) from (map_ofNat C 135).symm]; exact derivative_C
  have d136 : (d⁄dX ℚ) (136 : ℚ⟦X⟧) = 0 := by
    rw [show (136 : ℚ⟦X⟧) = C (136 : ℚ) from (map_ofNat C 136).symm]; exact derivative_C
  have d154 : (d⁄dX ℚ) (154 : ℚ⟦X⟧) = 0 := by
    rw [show (154 : ℚ⟦X⟧) = C (154 : ℚ) from (map_ofNat C 154).symm]; exact derivative_C
  have d180 : (d⁄dX ℚ) (180 : ℚ⟦X⟧) = 0 := by
    rw [show (180 : ℚ⟦X⟧) = C (180 : ℚ) from (map_ofNat C 180).symm]; exact derivative_C
  have d272 : (d⁄dX ℚ) (272 : ℚ⟦X⟧) = 0 := by
    rw [show (272 : ℚ⟦X⟧) = C (272 : ℚ) from (map_ofNat C 272).symm]; exact derivative_C
  have d308 : (d⁄dX ℚ) (308 : ℚ⟦X⟧) = 0 := by
    rw [show (308 : ℚ⟦X⟧) = C (308 : ℚ) from (map_ofNat C 308).symm]; exact derivative_C
  have d318 : (d⁄dX ℚ) (318 : ℚ⟦X⟧) = 0 := by
    rw [show (318 : ℚ⟦X⟧) = C (318 : ℚ) from (map_ofNat C 318).symm]; exact derivative_C
  have d333 : (d⁄dX ℚ) (333 : ℚ⟦X⟧) = 0 := by
    rw [show (333 : ℚ⟦X⟧) = C (333 : ℚ) from (map_ofNat C 333).symm]; exact derivative_C
  have d342 : (d⁄dX ℚ) (342 : ℚ⟦X⟧) = 0 := by
    rw [show (342 : ℚ⟦X⟧) = C (342 : ℚ) from (map_ofNat C 342).symm]; exact derivative_C
  have d360 : (d⁄dX ℚ) (360 : ℚ⟦X⟧) = 0 := by
    rw [show (360 : ℚ⟦X⟧) = C (360 : ℚ) from (map_ofNat C 360).symm]; exact derivative_C
  have d462 : (d⁄dX ℚ) (462 : ℚ⟦X⟧) = 0 := by
    rw [show (462 : ℚ⟦X⟧) = C (462 : ℚ) from (map_ofNat C 462).symm]; exact derivative_C
  have d540 : (d⁄dX ℚ) (540 : ℚ⟦X⟧) = 0 := by
    rw [show (540 : ℚ⟦X⟧) = C (540 : ℚ) from (map_ofNat C 540).symm]; exact derivative_C
  have d666 : (d⁄dX ℚ) (666 : ℚ⟦X⟧) = 0 := by
    rw [show (666 : ℚ⟦X⟧) = C (666 : ℚ) from (map_ofNat C 666).symm]; exact derivative_C
  have d675 : (d⁄dX ℚ) (675 : ℚ⟦X⟧) = 0 := by
    rw [show (675 : ℚ⟦X⟧) = C (675 : ℚ) from (map_ofNat C 675).symm]; exact derivative_C
  have d954 : (d⁄dX ℚ) (954 : ℚ⟦X⟧) = 0 := by
    rw [show (954 : ℚ⟦X⟧) = C (954 : ℚ) from (map_ofNat C 954).symm]; exact derivative_C
  have d999 : (d⁄dX ℚ) (999 : ℚ⟦X⟧) = 0 := by
    rw [show (999 : ℚ⟦X⟧) = C (999 : ℚ) from (map_ofNat C 999).symm]; exact derivative_C
  have d1080 : (d⁄dX ℚ) (1080 : ℚ⟦X⟧) = 0 := by
    rw [show (1080 : ℚ⟦X⟧) = C (1080 : ℚ) from (map_ofNat C 1080).symm]; exact derivative_C
  have d1368 : (d⁄dX ℚ) (1368 : ℚ⟦X⟧) = 0 := by
    rw [show (1368 : ℚ⟦X⟧) = C (1368 : ℚ) from (map_ofNat C 1368).symm]; exact derivative_C
  have d1620 : (d⁄dX ℚ) (1620 : ℚ⟦X⟧) = 0 := by
    rw [show (1620 : ℚ⟦X⟧) = C (1620 : ℚ) from (map_ofNat C 1620).symm]; exact derivative_C
  have d1908 : (d⁄dX ℚ) (1908 : ℚ⟦X⟧) = 0 := by
    rw [show (1908 : ℚ⟦X⟧) = C (1908 : ℚ) from (map_ofNat C 1908).symm]; exact derivative_C
  have d1998 : (d⁄dX ℚ) (1998 : ℚ⟦X⟧) = 0 := by
    rw [show (1998 : ℚ⟦X⟧) = C (1998 : ℚ) from (map_ofNat C 1998).symm]; exact derivative_C
  have d2700 : (d⁄dX ℚ) (2700 : ℚ⟦X⟧) = 0 := by
    rw [show (2700 : ℚ⟦X⟧) = C (2700 : ℚ) from (map_ofNat C 2700).symm]; exact derivative_C
  have d4104 : (d⁄dX ℚ) (4104 : ℚ⟦X⟧) = 0 := by
    rw [show (4104 : ℚ⟦X⟧) = C (4104 : ℚ) from (map_ofNat C 4104).symm]; exact derivative_C
  have d8100 : (d⁄dX ℚ) (8100 : ℚ⟦X⟧) = 0 := by
    rw [show (8100 : ℚ⟦X⟧) = C (8100 : ℚ) from (map_ofNat C 8100).symm]; exact derivative_C
  have d8208 : (d⁄dX ℚ) (8208 : ℚ⟦X⟧) = 0 := by
    rw [show (8208 : ℚ⟦X⟧) = C (8208 : ℚ) from (map_ofNat C 8208).symm]; exact derivative_C
  have r_S_1 : 6 + 2 * S * ((d⁄dX ℚ) S) - 10 * X = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d5, d6] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : -27 + 2 * ((d⁄dX ℚ) G) - 12 * G - 2 * ((d⁄dX ℚ) S) + 21 * S + 272 * X - 12 * X * ((d⁄dX ℚ) G) + 20 * X * G + 21 * X * ((d⁄dX ℚ) S) - 154 * X * S - 954 * X ^ 2 + 10 * X ^ 2 * ((d⁄dX ℚ) G) - 77 * X ^ 2 * ((d⁄dX ℚ) S) + 333 * X ^ 2 * S + 1368 * X ^ 3 + 111 * X ^ 3 * ((d⁄dX ℚ) S) - 180 * X ^ 3 * S - 675 * X ^ 4 - 45 * X ^ 4 * ((d⁄dX ℚ) S) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, d2, d10, d12, d21, d27, d45, d77, d111, d135, d136, d318, d342] at h'
    push_cast at h'
    linear_combination h'
  have r_S_2 : -10 + 2 * ((d⁄dX ℚ) S) ^ 2 + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_1
    simp only [map_sub, map_add, map_zero, Derivation.leibniz, derivative_X,
      smul_eq_mul, d2, d6, d10] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : 272 + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 24 * ((d⁄dX ℚ) G) + 20 * G - 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 42 * ((d⁄dX ℚ) S) - 154 * S - 1908 * X - 12 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 40 * X * ((d⁄dX ℚ) G) + 21 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 308 * X * ((d⁄dX ℚ) S) + 666 * X * S + 4104 * X ^ 2 + 10 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 77 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 666 * X ^ 2 * ((d⁄dX ℚ) S) - 540 * X ^ 2 * S - 2700 * X ^ 3 + 111 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 360 * X ^ 3 * ((d⁄dX ℚ) S) - 45 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, d2, d10, d12, d20, d21, d27, d45, d77, d111, d154, d180, d272, d333, d675, d954, d1368] at h'
    push_cast at h'
    linear_combination h'
  have r_S_3 : 6 * ((d⁄dX ℚ) S) * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 2 * S * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_S_2
    simp only [map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, 
      smul_eq_mul, nsmul_eq_mul, d2, d10] at h'
    push_cast at h'
    linear_combination h'
  have r_G_3 : -1908 + 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) - 36 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 60 * ((d⁄dX ℚ) G) - 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) + 63 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 462 * ((d⁄dX ℚ) S) + 666 * S + 8208 * X - 12 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 60 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 21 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) - 462 * X * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) + 1998 * X * ((d⁄dX ℚ) S) - 1080 * X * S - 8100 * X ^ 2 + 10 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) - 77 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) + 999 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 1620 * X ^ 2 * ((d⁄dX ℚ) S) + 111 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) - 540 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) S)) - 45 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) S))) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_2
    simp only [map_sub, map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, d2, d10, d12, d20, d21, d24, d40, d42, d45, d77, d111, d154, d272, d308, d360, d540, d666, d1908, d2700, d4104] at h'
    push_cast at h'
    linear_combination h'
  have key : (512 * S ^ 5 - 12288 * X * S ^ 5 + 120832 * X ^ 2 * S ^ 5 - 626688 * X ^ 3 * S ^ 5 + 1846272 * X ^ 4 * S ^ 5 - 3133440 * X ^ 5 * S ^ 5 + 3020800 * X ^ 6 * S ^ 5 - 1536000 * X ^ 7 * S ^ 5 + 320000 * X ^ 8 * S ^ 5) * (2443974 * X * ((d⁄dX ℚ) G) + 18329805 * X * G - 348959 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 22024545 * X ^ 2 * ((d⁄dX ℚ) G) - 103131090 * X ^ 2 * G - 15693336 * X ^ 3 - 1176 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 3331731 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 59204484 * X ^ 3 * ((d⁄dX ℚ) G) + 68481945 * X ^ 3 * G + 72161172 * X ^ 4 - 1176 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) - 8972737 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 34536765 * X ^ 4 * ((d⁄dX ℚ) G) - 80641332 * X ^ 5 + 43512 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 5895885 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 41160 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G)))) = 0 := by
    linear_combination (-301056 * X ^ 3 * S ^ 5 + 5117952 * X ^ 4 * S ^ 5 - 20471808 * X ^ 5 * S ^ 5 - 128851968 * X ^ 6 * S ^ 5 + 1493839872 * X ^ 7 * S ^ 5 - 5756792832 * X ^ 8 * S ^ 5 + 11121008640 * X ^ 9 * S ^ 5 - 11530444800 * X ^ 10 * S ^ 5 + 6134016000 * X ^ 11 * S ^ 5 - 1317120000 * X ^ 12 * S ^ 5) * r_G_3 + (-301056 * X ^ 3 * S ^ 4 + 8279040 * X ^ 4 * S ^ 4 - 85800960 * X ^ 5 * S ^ 4 + 299851776 * X ^ 6 * S ^ 4 + 1767800832 * X ^ 7 * S ^ 4 - 25151572992 * X ^ 8 * S ^ 4 + 135770836992 * X ^ 9 * S ^ 4 - 435744841728 * X ^ 10 * S ^ 4 + 908475918336 * X ^ 11 * S ^ 4 - 1256390231040 * X ^ 12 * S ^ 4 + 1140151756800 * X ^ 13 * S ^ 4 - 650582016000 * X ^ 14 * S ^ 4 + 211115520000 * X ^ 15 * S ^ 4 - 29635200000 * X ^ 16 * S ^ 4) * r_S_3 + (-89333504 * X ^ 2 * S ^ 5 + 2455507200 * X ^ 3 * S ^ 5 - 28569017344 * X ^ 4 * S ^ 5 + 183058240512 * X ^ 5 * S ^ 5 - 704946381312 * X ^ 6 * S ^ 5 + 1675906149888 * X ^ 7 * S ^ 5 - 2445722659840 * X ^ 8 * S ^ 5 + 2119732454400 * X ^ 9 * S ^ 5 - 998396000000 * X ^ 10 * S ^ 5 + 196571040000 * X ^ 11 * S ^ 5) * r_G_2 + (-89333504 * X ^ 2 * S ^ 4 + 903168 * X ^ 3 * S ^ 3 * ((d⁄dX ℚ) S) + 3402992256 * X ^ 3 * S ^ 4 - 24837120 * X ^ 4 * S ^ 3 * ((d⁄dX ℚ) S) - 58021942272 * X ^ 4 * S ^ 4 + 257402880 * X ^ 5 * S ^ 3 * ((d⁄dX ℚ) S) + 584505445632 * X ^ 5 * S ^ 4 - 899555328 * X ^ 6 * S ^ 3 * ((d⁄dX ℚ) S) - 3868563580672 * X ^ 6 * S ^ 4 - 5303402496 * X ^ 7 * S ^ 3 * ((d⁄dX ℚ) S) + 17701201542528 * X ^ 7 * S ^ 4 + 75454718976 * X ^ 8 * S ^ 3 * ((d⁄dX ℚ) S) - 57400457998336 * X ^ 8 * S ^ 4 - 407312510976 * X ^ 9 * S ^ 3 * ((d⁄dX ℚ) S) + 133104447763968 * X ^ 9 * S ^ 4 + 1307234525184 * X ^ 10 * S ^ 3 * ((d⁄dX ℚ) S) - 220078977281280 * X ^ 10 * S ^ 4 - 2725427755008 * X ^ 11 * S ^ 3 * ((d⁄dX ℚ) S) + 255768892394880 * X ^ 11 * S ^ 4 + 3769170693120 * X ^ 12 * S ^ 3 * ((d⁄dX ℚ) S) - 202955576499200 * X ^ 12 * S ^ 4 - 3420455270400 * X ^ 13 * S ^ 3 * ((d⁄dX ℚ) S) + 104191527456000 * X ^ 13 * S ^ 4 + 1951746048000 * X ^ 14 * S ^ 3 * ((d⁄dX ℚ) S) - 31059516960000 * X ^ 14 * S ^ 4 - 633346560000 * X ^ 15 * S ^ 3 * ((d⁄dX ℚ) S) + 4067226000000 * X ^ 15 * S ^ 4 + 88905600000 * X ^ 16 * S ^ 3 * ((d⁄dX ℚ) S)) * r_S_2 + (625657344 * X * S ^ 5 - 17972117760 * X ^ 2 * S ^ 5 + 218431080448 * X ^ 3 * S ^ 5 - 1460678080512 * X ^ 4 * S ^ 5 + 5858940902400 * X ^ 5 * S ^ 5 - 14458236357120 * X ^ 6 * S ^ 5 + 21794215680000 * X ^ 7 * S ^ 5 - 19419440332800 * X ^ 8 * S ^ 5 + 9367671488000 * X ^ 9 * S ^ 5 - 1883557920000 * X ^ 10 * S ^ 5) * r_G_1 + (625657344 * X * S ^ 4 - 268000512 * X ^ 2 * S ^ 2 + 89333504 * X ^ 2 * S ^ 3 * ((d⁄dX ℚ) S) - 22665516288 * X ^ 2 * S ^ 4 - 8128512 * X ^ 3 + 2709504 * X ^ 3 * S * ((d⁄dX ℚ) S) + 10660160128 * X ^ 3 * S ^ 2 - 903168 * X ^ 3 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 3402992256 * X ^ 3 * S ^ 3 * ((d⁄dX ℚ) S) + 365833569920 * X ^ 3 * S ^ 4 + 250629120 * X ^ 4 - 79027200 * X ^ 4 * S * ((d⁄dX ℚ) S) - 191204973696 * X ^ 4 * S ^ 2 + 24837120 * X ^ 4 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 58021942272 * X ^ 4 * S ^ 3 * ((d⁄dX ℚ) S) - 3471526409856 * X ^ 4 * S ^ 4 - 3084318720 * X ^ 5 + 896394240 * X ^ 5 * S * ((d⁄dX ℚ) S) + 2044913062656 * X ^ 5 * S ^ 2 - 257402880 * X ^ 5 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 584505445632 * X ^ 5 * S ^ 3 * ((d⁄dX ℚ) S) + 21529485843840 * X ^ 5 * S ^ 4 + 16439012352 * X ^ 6 - 3985680384 * X ^ 6 * S * ((d⁄dX ℚ) S) - 14532715746816 * X ^ 6 * S ^ 2 + 899555328 * X ^ 6 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 3868563580672 * X ^ 6 * S ^ 3 * ((d⁄dX ℚ) S) - 91795370355840 * X ^ 6 * S ^ 4 + 14308890624 * X ^ 7 - 11412430848 * X ^ 7 * S * ((d⁄dX ℚ) S) + 72419905518464 * X ^ 7 * S ^ 2 + 5303402496 * X ^ 7 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 17701201542528 * X ^ 7 * S ^ 3 * ((d⁄dX ℚ) S) + 275757883830528 * X ^ 7 * S ^ 4 - 815705662464 * X ^ 8 + 252881169408 * X ^ 8 * S * ((d⁄dX ℚ) S) - 260330108112768 * X ^ 8 * S ^ 2 - 75454718976 * X ^ 8 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 57400457998336 * X ^ 8 * S ^ 3 * ((d⁄dX ℚ) S) - 588716465678592 * X ^ 8 * S ^ 4 + 6062039230464 * X ^ 9 - 1599211127808 * X ^ 9 * S * ((d⁄dX ℚ) S) + 684279070728704 * X ^ 9 * S ^ 2 + 407312510976 * X ^ 9 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 133104447763968 * X ^ 9 * S ^ 3 * ((d⁄dX ℚ) S) + 890014618411264 * X ^ 9 * S ^ 4 - 25870854030336 * X ^ 10 + 5958266130432 * X ^ 10 * S * ((d⁄dX ℚ) S) - 1319222998037760 * X ^ 10 * S ^ 2 - 1307234525184 * X ^ 10 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 220078977281280 * X ^ 10 * S ^ 3 * ((d⁄dX ℚ) S) - 937724405521920 * X ^ 10 * S ^ 4 + 73928698324992 * X ^ 11 - 14712455890944 * X ^ 11 * S * ((d⁄dX ℚ) S) + 1854074424816000 * X ^ 11 * S ^ 2 + 2725427755008 * X ^ 11 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 255768892394880 * X ^ 11 * S ^ 3 * ((d⁄dX ℚ) S) + 666543428841600 * X ^ 11 * S ^ 4 - 148366232017920 * X ^ 12 + 24934650854400 * X ^ 12 * S * ((d⁄dX ℚ) S) - 1868865338006400 * X ^ 12 * S ^ 2 - 3769170693120 * X ^ 12 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 202955576499200 * X ^ 12 * S ^ 3 * ((d⁄dX ℚ) S) - 300842302032000 * X ^ 12 * S ^ 4 + 211994912102400 * X ^ 13 - 29107219276800 * X ^ 13 * S * ((d⁄dX ℚ) S) + 1310250188512000 * X ^ 13 * S ^ 2 + 3420455270400 * X ^ 13 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 104191527456000 * X ^ 13 * S ^ 3 * ((d⁄dX ℚ) S) + 76424992560000 * X ^ 13 * S ^ 4 - 214408639872000 * X ^ 14 + 22957514496000 * X ^ 14 * S * ((d⁄dX ℚ) S) - 604377457920000 * X ^ 14 * S ^ 2 - 1951746048000 * X ^ 14 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 31059516960000 * X ^ 14 * S ^ 3 * ((d⁄dX ℚ) S) - 8064133200000 * X ^ 14 * S ^ 4 + 149763882240000 * X ^ 15 - 11658769920000 * X ^ 15 * S * ((d⁄dX ℚ) S) + 164332530000000 * X ^ 15 * S ^ 2 + 633346560000 * X ^ 15 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 - 4067226000000 * X ^ 15 * S ^ 3 * ((d⁄dX ℚ) S) - 68594198400000 * X ^ 16 + 3433449600000 * X ^ 16 * S * ((d⁄dX ℚ) S) - 19891602000000 * X ^ 16 * S ^ 2 - 88905600000 * X ^ 16 * S ^ 2 * ((d⁄dX ℚ) S) ^ 2 + 18500832000000 * X ^ 17 - 444528000000 * X ^ 17 * S * ((d⁄dX ℚ) S) - 2222640000000 * X ^ 18) * r_S_1 + (8446374144 * X * S ^ 5 - 201537581056 * X ^ 2 * S ^ 5 + 1972877524992 * X ^ 3 * S ^ 5 - 10212791480320 * X ^ 4 * S ^ 5 + 30162523630080 * X ^ 5 * S ^ 5 - 51630364733440 * X ^ 6 * S ^ 5 + 50474817177600 * X ^ 7 * S ^ 5 - 26139366912000 * X ^ 8 * S ^ 5 + 5565396000000 * X ^ 9 * S ^ 5) * r_G_0 + (3753944064 * X * S ^ 4 - 1608003072 * X ^ 2 * S ^ 2 - 120440674816 * X ^ 2 * S ^ 4 - 48771072 * X ^ 3 + 56944176384 * X ^ 3 * S ^ 2 + 1703157067008 * X ^ 3 * S ^ 4 + 1292433408 * X ^ 4 - 902833936384 * X ^ 4 * S ^ 2 - 13988962895872 * X ^ 4 * S ^ 4 - 13013747712 * X ^ 5 + 8466789864960 * X ^ 5 * S ^ 2 + 74064351859968 * X ^ 5 * S ^ 4 + 44932608000 * X ^ 6 - 52285583627776 * X ^ 6 * S ^ 2 - 265336102755328 * X ^ 6 * S ^ 4 + 256127606784 * X ^ 7 + 224055267094272 * X ^ 7 * S ^ 2 + 657205882378752 * X ^ 7 * S ^ 4 - 3725220280320 * X ^ 8 - 684145403437056 * X ^ 8 * S ^ 2 - 1130102647781376 * X ^ 8 * S ^ 4 + 20897332291584 * X ^ 9 + 1504724081697792 * X ^ 9 * S ^ 2 + 1334286672729600 * X ^ 9 * S ^ 4 - 71835421335552 * X ^ 10 - 2380892609477120 * X ^ 10 * S ^ 2 - 1050362178624000 * X ^ 10 * S ^ 4 + 166781540782080 * X ^ 11 + 2674482004704000 * X ^ 11 * S ^ 2 + 519691273632000 * X ^ 11 * S ^ 4 - 269618023987200 * X ^ 12 - 2072199224576000 * X ^ 12 * S ^ 2 - 143173025280000 * X ^ 12 * S ^ 4 + 304015944960000 * X ^ 13 + 1048565085120000 * X ^ 13 * S ^ 2 + 16128266400000 * X ^ 13 * S ^ 4 - 234215170560000 * X ^ 14 - 310595169600000 * X ^ 14 * S ^ 2 + 117298944000000 * X ^ 15 + 40672260000000 * X ^ 15 * S ^ 2 - 34334496000000 * X ^ 16 + 4445280000000 * X ^ 17) * r_S_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a126323_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a126323_crec (G : ℚ⟦X⟧)
    (ode : 2443974 * X * ((d⁄dX ℚ) G) + 18329805 * X * G - 348959 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 22024545 * X ^ 2 * ((d⁄dX ℚ) G) - 103131090 * X ^ 2 * G - 15693336 * X ^ 3 - 1176 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 3331731 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 59204484 * X ^ 3 * ((d⁄dX ℚ) G) + 68481945 * X ^ 3 * G + 72161172 * X ^ 4 - 1176 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) - 8972737 * X ^ 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 34536765 * X ^ 4 * ((d⁄dX ℚ) G) - 80641332 * X ^ 5 + 43512 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) + 5895885 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 41160 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0) (k : ℕ) :
    (-1176*(k : ℚ) ^ 3 - 366599*(k : ℚ) ^ 2 - 1481599*(k : ℚ) + 4053954) * coeff (k + 6) G + (-1176*(k : ℚ) ^ 3 + 3317619*(k : ℚ) ^ 2 + 7905762*(k : ℚ) - 25228860) * coeff (k + 5) G + (43512*(k : ℚ) ^ 3 - 8581129*(k : ℚ) ^ 2 - 2473363*(k : ℚ) + 27058290) * coeff (k + 4) G + (-41160*(k : ℚ) ^ 3 + 5648925*(k : ℚ) ^ 2 - 5510100*(k : ℚ)) * coeff (k + 3) G = 0 := by
  have k1176 : (1176 : ℚ⟦X⟧) = C (1176 : ℚ) := (map_ofNat C 1176).symm
  have k41160 : (41160 : ℚ⟦X⟧) = C (41160 : ℚ) := (map_ofNat C 41160).symm
  have k43512 : (43512 : ℚ⟦X⟧) = C (43512 : ℚ) := (map_ofNat C 43512).symm
  have k345431 : (345431 : ℚ⟦X⟧) = C (345431 : ℚ) := (map_ofNat C 345431).symm
  have k2790581 : (2790581 : ℚ⟦X⟧) = C (2790581 : ℚ) := (map_ofNat C 2790581).symm
  have k3335259 : (3335259 : ℚ⟦X⟧) = C (3335259 : ℚ) := (map_ofNat C 3335259).symm
  have k6019365 : (6019365 : ℚ⟦X⟧) = C (6019365 : ℚ) := (map_ofNat C 6019365).symm
  have k9103273 : (9103273 : ℚ⟦X⟧) = C (9103273 : ℚ) := (map_ofNat C 9103273).symm
  have k15693336 : (15693336 : ℚ⟦X⟧) = C (15693336 : ℚ) := (map_ofNat C 15693336).symm
  have k18329805 : (18329805 : ℚ⟦X⟧) = C (18329805 : ℚ) := (map_ofNat C 18329805).symm
  have k25358628 : (25358628 : ℚ⟦X⟧) = C (25358628 : ℚ) := (map_ofNat C 25358628).symm
  have k40514970 : (40514970 : ℚ⟦X⟧) = C (40514970 : ℚ) := (map_ofNat C 40514970).symm
  have k68264245 : (68264245 : ℚ⟦X⟧) = C (68264245 : ℚ) := (map_ofNat C 68264245).symm
  have k68481945 : (68481945 : ℚ⟦X⟧) = C (68481945 : ℚ) := (map_ofNat C 68481945).symm
  have k72161172 : (72161172 : ℚ⟦X⟧) = C (72161172 : ℚ) := (map_ofNat C 72161172).symm
  have k80641332 : (80641332 : ℚ⟦X⟧) = C (80641332 : ℚ) := (map_ofNat C 80641332).symm
  have k103131090 : (103131090 : ℚ⟦X⟧) = C (103131090 : ℚ) := (map_ofNat C 103131090).symm
  have e : -((1176 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G))) * X ^ 0)) - (345431 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0) + (2790581 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) - (1176 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G))) * X ^ 1) + (3335259 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) - (25358628 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) + (18329805 : ℚ⟦X⟧) * (G * X ^ 1) + (43512 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G))) * X ^ 2) - (9103273 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 2) + (68264245 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) - (103131090 : ℚ⟦X⟧) * (G * X ^ 2) - (41160 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G))) * X ^ 3) + (6019365 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 3) - (40514970 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 3) + (68481945 : ℚ⟦X⟧) * (G * X ^ 3) - (80641332 : ℚ⟦X⟧) * (1 * X ^ 5) + (72161172 : ℚ⟦X⟧) * (1 * X ^ 4) - (15693336 : ℚ⟦X⟧) * (1 * X ^ 3) = 0 := by
    have h := ode
    try simp only [map_add, Derivation.leibniz, derivative_X, smul_eq_mul,
      mul_one]
    linear_combination h
  rw [k1176, k41160, k43512, k345431, k2790581, k3335259, k6019365, k9103273, k15693336, k18329805, k25358628, k40514970, k68264245, k68481945, k72161172, k80641332, k103131090] at e
  have hc := congrArg (coeff (k + 6)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a126323_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 6 := by omega
  have s1 : k + 6 - 1 = k + 5 := by omega
  have c2 : (2 : ℕ) ≤ k + 6 := by omega
  have s2 : k + 6 - 2 = k + 4 := by omega
  have c3 : (3 : ℕ) ≤ k + 6 := by omega
  have s3 : k + 6 - 3 = k + 3 := by omega
  have c4 : (4 : ℕ) ≤ k + 6 := by omega
  have s4 : k + 6 - 4 = k + 2 := by omega
  have c5 : (5 : ℕ) ≤ k + 6 := by omega
  have s5 : k + 6 - 5 = k + 1 := by omega
  have t0 : ¬ (k + 6 = 0) := by omega
  have t1 : ¬ (k + 5 = 0) := by omega
  have t2 : ¬ (k + 4 = 0) := by omega
  have t3 : ¬ (k + 3 = 0) := by omega
  have t4 : ¬ (k + 2 = 0) := by omega
  have t5 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, c5, s5, t3, t4, t5, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a126323_virt : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 6 * X + 5 * X ^ 2 →
    coeff 0 S = 1 →
    G * (2 - 12 * X + 10 * X ^ 2) = -2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S →
    ∀ n : ℕ, 4 ≤ n →
      (-1176 * (n : ℚ) ^ 3 - 352487 * (n : ℚ) ^ 2 + 1394745 * (n : ℚ) + 4190030) * coeff (n + 2) G + (-1176 * (n : ℚ) ^ 3 + 3331731 * (n : ℚ) ^ 2 - 18691638 * (n : ℚ) - 3694740) * coeff (n + 1) G + (43512 * (n : ℚ) ^ 3 - 9103273 * (n : ℚ) ^ 2 + 68264245 * (n : ℚ) - 103131090) * coeff n G + (-41160 * (n : ℚ) ^ 3 + 6142845 * (n : ℚ) ^ 2 - 52677180 * (n : ℚ) + 115057440) * coeff (n - 1) G = 0 := by
  intro S G h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have r_S_0 : -1 + S ^ 2 + 6 * X - 5 * X ^ 2 = 0 := by linear_combination h1
  have r_G_0 : 2 + 2 * G - 2 * S - 27 * X - 12 * X * G + 21 * X * S + 136 * X ^ 2 + 10 * X ^ 2 * G - 77 * X ^ 2 * S - 318 * X ^ 3 + 111 * X ^ 3 * S + 342 * X ^ 4 - 45 * X ^ 4 * S - 135 * X ^ 5 = 0 := by linear_combination h3
  have hcS : constantCoeff S = 1 := by
    simpa using h2
  have hF0 : (-1 + X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_add, map_neg, constantCoeff_X, map_one,
      map_zero] at h2
    norm_num at h2
  have hF1 : (-1 + 5 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_neg, constantCoeff_X, map_ofNat, map_one,
      map_zero] at h2
    norm_num at h2
  have hF2 : (S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [
      map_zero, hcS] at h2
    norm_num at h2
  have hC : (512 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h2
    norm_num at h2
  have hM : (512 * S ^ 5 - 12288 * X * S ^ 5 + 120832 * X ^ 2 * S ^ 5 - 626688 * X ^ 3 * S ^ 5 + 1846272 * X ^ 4 * S ^ 5 - 3133440 * X ^ 5 * S ^ 5 + 3020800 * X ^ 6 * S ^ 5 - 1536000 * X ^ 7 * S ^ 5 + 320000 * X ^ 8 * S ^ 5 : ℚ⟦X⟧) ≠ 0 := by
    have e : (512 * S ^ 5 - 12288 * X * S ^ 5 + 120832 * X ^ 2 * S ^ 5 - 626688 * X ^ 3 * S ^ 5 + 1846272 * X ^ 4 * S ^ 5 - 3133440 * X ^ 5 * S ^ 5 + 3020800 * X ^ 6 * S ^ 5 - 1536000 * X ^ 7 * S ^ 5 + 320000 * X ^ 8 * S ^ 5 : ℚ⟦X⟧) = (512 : ℚ⟦X⟧) * ((-1 + X) ^ 4 * (-1 + 5 * X) ^ 4 * (S) ^ 5) := by ring
    rw [e]
    exact mul_ne_zero hC (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hF0) (pow_ne_zero _ hF1)) (pow_ne_zero _ hF2))
  have ode := OMA.a126323_ode S G r_S_0 r_G_0 hM
  have hc := OMA.a126323_crec G ode k
  have zm1 : k + 4 - 1 = k + 3 := by omega
  have zp1 : k + 4 + 1 = k + 5 := by omega
  have zp2 : k + 4 + 2 = k + 6 := by omega
  rw [zm1, zp1, zp2]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc

open OMA.S_oeis_a126323 in
theorem OMA.a126323_sq : S ^ 2 = (1 - 6 * X + 5 * X ^ 2 : ℚ⟦X⟧) := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : S ^ 2 = R := by
    unfold S
    rw [← subst_pow hs, pow_two, ← binomialSeries_add]
    have e : ((1 / 2 : ℚ) + 1 / 2) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, binomialSeries_nat, pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
    ring
  rw [h]; rfl

open OMA.S_oeis_a126323 in
theorem OMA.a126323_c0 : coeff 0 S = 1 := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [coeff_subst' hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : coeff 0 ((R - 1) ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow]
      have : constantCoeff (R - 1) = 0 := by simp [R]
      rw [this, zero_pow hd]
    rw [h0, smul_zero]

open OMA.S_oeis_a126323 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126323.main := by
  intro n hn
  have hD : (2 - 12 * X + 10 * X ^ 2 : ℚ⟦X⟧)⁻¹ * (2 - 12 * X + 10 * X ^ 2) = 1 := by
    apply PowerSeries.inv_mul_cancel
    have h2 : constantCoeff (2 - 12 * X + 10 * X ^ 2 : ℚ⟦X⟧) = 2 := by
      simp only [map_mul, map_add, map_sub, map_pow, constantCoeff_X, map_ofNat]
      norm_num
    rw [h2]; norm_num
  have hG : ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S)
      * (2 - 12 * X + 10 * X ^ 2 : ℚ⟦X⟧)⁻¹) * (2 - 12 * X + 10 * X ^ 2) =
      -2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
    linear_combination (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) * hD
  have h := OMA.a126323_virt S _ OMA.a126323_sq OMA.a126323_c0 hG n hn
  have e1 : n - 1 + 2 = n + 1 := by omega
  have e2 : n - 2 + 2 = n := by omega
  have e3 : n - 3 + 2 = n - 1 := by omega
  unfold a
  rw [e1, e2, e3]
  exact h
