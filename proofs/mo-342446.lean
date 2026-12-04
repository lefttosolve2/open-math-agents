import OMAStatements.S_mo_342446

namespace Sol342446
open OMA.S_mo_342446 MeasureTheory Set

set_option maxHeartbeats 4000000 in
noncomputable def cZ (x y : ℝ) : ℕ → ℝ
  | 0 => (1:ℝ) * x^2 * y^4 + (-8:ℝ) * x^2 * y^5 + (26:ℝ) * x^2 * y^6 + (-44:ℝ) * x^2 * y^7 + (41:ℝ) * x^2 * y^8 + (-20:ℝ) * x^2 * y^9 + (4:ℝ) * x^2 * y^10 + (-2:ℝ) * x^3 * y^3 + (8:ℝ) * x^3 * y^4 + (2:ℝ) * x^3 * y^5 + (-54:ℝ) * x^3 * y^6 + (100:ℝ) * x^3 * y^7 + (-74:ℝ) * x^3 * y^8 + (20:ℝ) * x^3 * y^9 + (1:ℝ) * x^4 * y^2 + (8:ℝ) * x^4 * y^3 + (-56:ℝ) * x^4 * y^4 + (98:ℝ) * x^4 * y^5 + (-40:ℝ) * x^4 * y^6 + (-36:ℝ) * x^4 * y^7 + (25:ℝ) * x^4 * y^8 + (-8:ℝ) * x^5 * y^2 + (2:ℝ) * x^5 * y^3 + (98:ℝ) * x^5 * y^4 + (-202:ℝ) * x^5 * y^5 + (130:ℝ) * x^5 * y^6 + (-20:ℝ) * x^5 * y^7 + (26:ℝ) * x^6 * y^2 + (-54:ℝ) * x^6 * y^3 + (-40:ℝ) * x^6 * y^4 + (130:ℝ) * x^6 * y^5 + (-58:ℝ) * x^6 * y^6 + (-44:ℝ) * x^7 * y^2 + (100:ℝ) * x^7 * y^3 + (-36:ℝ) * x^7 * y^4 + (-20:ℝ) * x^7 * y^5 + (41:ℝ) * x^8 * y^2 + (-74:ℝ) * x^8 * y^3 + (25:ℝ) * x^8 * y^4 + (-20:ℝ) * x^9 * y^2 + (20:ℝ) * x^9 * y^3 + (4:ℝ) * x^10 * y^2
  | 1 => (-2:ℝ) * x * y^4 + (16:ℝ) * x * y^5 + (-52:ℝ) * x * y^6 + (88:ℝ) * x * y^7 + (-82:ℝ) * x * y^8 + (40:ℝ) * x * y^9 + (-8:ℝ) * x * y^10 + (2:ℝ) * x^2 * y^3 + (-8:ℝ) * x^2 * y^4 + (-2:ℝ) * x^2 * y^5 + (54:ℝ) * x^2 * y^6 + (-100:ℝ) * x^2 * y^7 + (74:ℝ) * x^2 * y^8 + (-20:ℝ) * x^2 * y^9 + (2:ℝ) * x^3 * y^2 + (-16:ℝ) * x^3 * y^3 + (54:ℝ) * x^3 * y^4 + (-100:ℝ) * x^3 * y^5 + (108:ℝ) * x^3 * y^6 + (-64:ℝ) * x^3 * y^7 + (16:ℝ) * x^3 * y^8 + (-2:ℝ) * x^4 * y + (-8:ℝ) * x^4 * y^2 + (54:ℝ) * x^4 * y^3 + (-84:ℝ) * x^4 * y^4 + (74:ℝ) * x^4 * y^5 + (-78:ℝ) * x^4 * y^6 + (44:ℝ) * x^4 * y^7 + (16:ℝ) * x^5 * y + (-2:ℝ) * x^5 * y^2 + (-100:ℝ) * x^5 * y^3 + (74:ℝ) * x^5 * y^4 + (56:ℝ) * x^5 * y^5 + (-32:ℝ) * x^5 * y^6 + (-52:ℝ) * x^6 * y + (54:ℝ) * x^6 * y^2 + (108:ℝ) * x^6 * y^3 + (-78:ℝ) * x^6 * y^4 + (-32:ℝ) * x^6 * y^5 + (88:ℝ) * x^7 * y + (-100:ℝ) * x^7 * y^2 + (-64:ℝ) * x^7 * y^3 + (44:ℝ) * x^7 * y^4 + (-82:ℝ) * x^8 * y + (74:ℝ) * x^8 * y^2 + (16:ℝ) * x^8 * y^3 + (40:ℝ) * x^9 * y + (-20:ℝ) * x^9 * y^2 + (-8:ℝ) * x^10 * y
  | 2 => (1:ℝ) * y^4 + (-8:ℝ) * y^5 + (26:ℝ) * y^6 + (-44:ℝ) * y^7 + (41:ℝ) * y^8 + (-20:ℝ) * y^9 + (4:ℝ) * y^10 + (2:ℝ) * x * y^3 + (-8:ℝ) * x * y^4 + (-2:ℝ) * x * y^5 + (54:ℝ) * x * y^6 + (-100:ℝ) * x * y^7 + (74:ℝ) * x * y^8 + (-20:ℝ) * x * y^9 + (-6:ℝ) * x^2 * y^2 + (16:ℝ) * x^2 * y^3 + (4:ℝ) * x^2 * y^4 + (4:ℝ) * x^2 * y^5 + (-136:ℝ) * x^2 * y^6 + (200:ℝ) * x^2 * y^7 + (-82:ℝ) * x^2 * y^8 + (2:ℝ) * x^3 * y + (16:ℝ) * x^3 * y^2 + (-56:ℝ) * x^3 * y^3 + (-14:ℝ) * x^3 * y^4 + (128:ℝ) * x^3 * y^5 + (-52:ℝ) * x^3 * y^6 + (-24:ℝ) * x^3 * y^7 + (1:ℝ) * x^4 + (-8:ℝ) * x^4 * y + (4:ℝ) * x^4 * y^2 + (-14:ℝ) * x^4 * y^3 + (134:ℝ) * x^4 * y^4 + (-202:ℝ) * x^4 * y^5 + (82:ℝ) * x^4 * y^6 + (-8:ℝ) * x^5 + (-2:ℝ) * x^5 * y + (4:ℝ) * x^5 * y^2 + (128:ℝ) * x^5 * y^3 + (-202:ℝ) * x^5 * y^4 + (80:ℝ) * x^5 * y^5 + (26:ℝ) * x^6 + (54:ℝ) * x^6 * y + (-136:ℝ) * x^6 * y^2 + (-52:ℝ) * x^6 * y^3 + (82:ℝ) * x^6 * y^4 + (-44:ℝ) * x^7 + (-100:ℝ) * x^7 * y + (200:ℝ) * x^7 * y^2 + (-24:ℝ) * x^7 * y^3 + (41:ℝ) * x^8 + (74:ℝ) * x^8 * y + (-82:ℝ) * x^8 * y^2 + (-20:ℝ) * x^9 + (-20:ℝ) * x^9 * y + (4:ℝ) * x^10
  | 3 => (-2:ℝ) * y^3 + (8:ℝ) * y^4 + (2:ℝ) * y^5 + (-54:ℝ) * y^6 + (100:ℝ) * y^7 + (-74:ℝ) * y^8 + (20:ℝ) * y^9 + (2:ℝ) * x * y^2 + (-16:ℝ) * x * y^3 + (54:ℝ) * x * y^4 + (-100:ℝ) * x * y^5 + (108:ℝ) * x * y^6 + (-64:ℝ) * x * y^7 + (16:ℝ) * x * y^8 + (2:ℝ) * x^2 * y + (16:ℝ) * x^2 * y^2 + (-56:ℝ) * x^2 * y^3 + (-14:ℝ) * x^2 * y^4 + (128:ℝ) * x^2 * y^5 + (-52:ℝ) * x^2 * y^6 + (-24:ℝ) * x^2 * y^7 + (-2:ℝ) * x^3 + (-16:ℝ) * x^3 * y + (-56:ℝ) * x^3 * y^2 + (336:ℝ) * x^3 * y^3 + (-336:ℝ) * x^3 * y^4 + (32:ℝ) * x^3 * y^5 + (16:ℝ) * x^3 * y^6 + (8:ℝ) * x^4 + (54:ℝ) * x^4 * y + (-14:ℝ) * x^4 * y^2 + (-336:ℝ) * x^4 * y^3 + (316:ℝ) * x^4 * y^4 + (-28:ℝ) * x^4 * y^5 + (2:ℝ) * x^5 + (-100:ℝ) * x^5 * y + (128:ℝ) * x^5 * y^2 + (32:ℝ) * x^5 * y^3 + (-28:ℝ) * x^5 * y^4 + (-54:ℝ) * x^6 + (108:ℝ) * x^6 * y + (-52:ℝ) * x^6 * y^2 + (16:ℝ) * x^6 * y^3 + (100:ℝ) * x^7 + (-64:ℝ) * x^7 * y + (-24:ℝ) * x^7 * y^2 + (-74:ℝ) * x^8 + (16:ℝ) * x^8 * y + (20:ℝ) * x^9
  | 4 => (1:ℝ) * y^2 + (8:ℝ) * y^3 + (-56:ℝ) * y^4 + (98:ℝ) * y^5 + (-40:ℝ) * y^6 + (-36:ℝ) * y^7 + (25:ℝ) * y^8 + (-2:ℝ) * x * y + (-8:ℝ) * x * y^2 + (54:ℝ) * x * y^3 + (-84:ℝ) * x * y^4 + (74:ℝ) * x * y^5 + (-78:ℝ) * x * y^6 + (44:ℝ) * x * y^7 + (1:ℝ) * x^2 + (-8:ℝ) * x^2 * y + (4:ℝ) * x^2 * y^2 + (-14:ℝ) * x^2 * y^3 + (134:ℝ) * x^2 * y^4 + (-202:ℝ) * x^2 * y^5 + (82:ℝ) * x^2 * y^6 + (8:ℝ) * x^3 + (54:ℝ) * x^3 * y + (-14:ℝ) * x^3 * y^2 + (-336:ℝ) * x^3 * y^3 + (316:ℝ) * x^3 * y^4 + (-28:ℝ) * x^3 * y^5 + (-56:ℝ) * x^4 + (-84:ℝ) * x^4 * y + (134:ℝ) * x^4 * y^2 + (316:ℝ) * x^4 * y^3 + (-246:ℝ) * x^4 * y^4 + (98:ℝ) * x^5 + (74:ℝ) * x^5 * y + (-202:ℝ) * x^5 * y^2 + (-28:ℝ) * x^5 * y^3 + (-40:ℝ) * x^6 + (-78:ℝ) * x^6 * y + (82:ℝ) * x^6 * y^2 + (-36:ℝ) * x^7 + (44:ℝ) * x^7 * y + (25:ℝ) * x^8
  | 5 => (-8:ℝ) * y^2 + (2:ℝ) * y^3 + (98:ℝ) * y^4 + (-202:ℝ) * y^5 + (130:ℝ) * y^6 + (-20:ℝ) * y^7 + (16:ℝ) * x * y + (-2:ℝ) * x * y^2 + (-100:ℝ) * x * y^3 + (74:ℝ) * x * y^4 + (56:ℝ) * x * y^5 + (-32:ℝ) * x * y^6 + (-8:ℝ) * x^2 + (-2:ℝ) * x^2 * y + (4:ℝ) * x^2 * y^2 + (128:ℝ) * x^2 * y^3 + (-202:ℝ) * x^2 * y^4 + (80:ℝ) * x^2 * y^5 + (2:ℝ) * x^3 + (-100:ℝ) * x^3 * y + (128:ℝ) * x^3 * y^2 + (32:ℝ) * x^3 * y^3 + (-28:ℝ) * x^3 * y^4 + (98:ℝ) * x^4 + (74:ℝ) * x^4 * y + (-202:ℝ) * x^4 * y^2 + (-28:ℝ) * x^4 * y^3 + (-202:ℝ) * x^5 + (56:ℝ) * x^5 * y + (80:ℝ) * x^5 * y^2 + (130:ℝ) * x^6 + (-32:ℝ) * x^6 * y + (-20:ℝ) * x^7
  | 6 => (26:ℝ) * y^2 + (-54:ℝ) * y^3 + (-40:ℝ) * y^4 + (130:ℝ) * y^5 + (-58:ℝ) * y^6 + (-52:ℝ) * x * y + (54:ℝ) * x * y^2 + (108:ℝ) * x * y^3 + (-78:ℝ) * x * y^4 + (-32:ℝ) * x * y^5 + (26:ℝ) * x^2 + (54:ℝ) * x^2 * y + (-136:ℝ) * x^2 * y^2 + (-52:ℝ) * x^2 * y^3 + (82:ℝ) * x^2 * y^4 + (-54:ℝ) * x^3 + (108:ℝ) * x^3 * y + (-52:ℝ) * x^3 * y^2 + (16:ℝ) * x^3 * y^3 + (-40:ℝ) * x^4 + (-78:ℝ) * x^4 * y + (82:ℝ) * x^4 * y^2 + (130:ℝ) * x^5 + (-32:ℝ) * x^5 * y + (-58:ℝ) * x^6
  | 7 => (-44:ℝ) * y^2 + (100:ℝ) * y^3 + (-36:ℝ) * y^4 + (-20:ℝ) * y^5 + (88:ℝ) * x * y + (-100:ℝ) * x * y^2 + (-64:ℝ) * x * y^3 + (44:ℝ) * x * y^4 + (-44:ℝ) * x^2 + (-100:ℝ) * x^2 * y + (200:ℝ) * x^2 * y^2 + (-24:ℝ) * x^2 * y^3 + (100:ℝ) * x^3 + (-64:ℝ) * x^3 * y + (-24:ℝ) * x^3 * y^2 + (-36:ℝ) * x^4 + (44:ℝ) * x^4 * y + (-20:ℝ) * x^5
  | 8 => (41:ℝ) * y^2 + (-74:ℝ) * y^3 + (25:ℝ) * y^4 + (-82:ℝ) * x * y + (74:ℝ) * x * y^2 + (16:ℝ) * x * y^3 + (41:ℝ) * x^2 + (74:ℝ) * x^2 * y + (-82:ℝ) * x^2 * y^2 + (-74:ℝ) * x^3 + (16:ℝ) * x^3 * y + (25:ℝ) * x^4
  | 9 => (-20:ℝ) * y^2 + (20:ℝ) * y^3 + (40:ℝ) * x * y + (-20:ℝ) * x * y^2 + (-20:ℝ) * x^2 + (-20:ℝ) * x^2 * y + (20:ℝ) * x^3
  | 10 => (4:ℝ) * y^2 + (-8:ℝ) * x * y + (4:ℝ) * x^2
  | _ => 0

set_option maxHeartbeats 4000000 in
noncomputable def cY (x : ℝ) : ℕ → ℝ
  | 0 => ((1:ℝ)/13860) * x^2 + ((-1:ℝ)/630) * x^3 + ((19:ℝ)/1260) * x^4 + ((-17:ℝ)/210) * x^5 + ((23:ℝ)/84) * x^6 + ((-37:ℝ)/60) * x^7 + ((19:ℝ)/20) * x^8 + ((-141:ℝ)/140) * x^9 + ((76:ℝ)/105) * x^10 + ((-85:ℝ)/252) * x^11 + ((29:ℝ)/315) * x^12 + ((-31:ℝ)/2772) * x^13
  | 1 => ((-1:ℝ)/6930) * x + ((1:ℝ)/630) * x^2 + ((1:ℝ)/315) * x^3 + ((-29:ℝ)/210) * x^4 + ((199:ℝ)/210) * x^5 + ((-67:ℝ)/20) * x^6 + ((36:ℝ)/5) * x^7 + ((-1391:ℝ)/140) * x^8 + ((932:ℝ)/105) * x^9 + ((-6269:ℝ)/1260) * x^10 + ((502:ℝ)/315) * x^11 + ((-3089:ℝ)/13860) * x^12
  | 2 => ((1:ℝ)/13860) + ((1:ℝ)/630) * x + ((-23:ℝ)/630) * x^2 + ((23:ℝ)/105) * x^3 + ((-67:ℝ)/420) * x^4 + ((-193:ℝ)/60) * x^5 + (15:ℝ) * x^6 + ((-1129:ℝ)/35) * x^7 + ((1384:ℝ)/35) * x^8 + ((-35759:ℝ)/1260) * x^9 + ((3508:ℝ)/315) * x^10 + ((-12821:ℝ)/6930) * x^11
  | 3 => ((-1:ℝ)/630) + ((1:ℝ)/315) * x + ((23:ℝ)/105) * x^2 + ((-223:ℝ)/105) * x^3 + ((137:ℝ)/20) * x^4 + ((-64:ℝ)/15) * x^5 + ((-371:ℝ)/15) * x^6 + ((6992:ℝ)/105) * x^7 + ((-30673:ℝ)/420) * x^8 + ((12146:ℝ)/315) * x^9 + ((-5081:ℝ)/630) * x^10
  | 4 => ((19:ℝ)/1260) + ((-29:ℝ)/210) * x + ((-67:ℝ)/420) * x^2 + ((481:ℝ)/60) * x^3 + ((-1073:ℝ)/30) * x^4 + ((1753:ℝ)/30) * x^5 + ((-88:ℝ)/5) * x^6 + ((-11279:ℝ)/210) * x^7 + ((6227:ℝ)/105) * x^8 + ((-23179:ℝ)/1260) * x^9
  | 5 => ((-17:ℝ)/210) + ((199:ℝ)/210) * x + ((-47:ℝ)/12) * x^2 + ((-148:ℝ)/15) * x^3 + ((2539:ℝ)/30) * x^4 + ((-2488:ℝ)/15) * x^5 + ((3523:ℝ)/30) * x^6 + ((-188:ℝ)/21) * x^7 + ((-6019:ℝ)/420) * x^8
  | 6 => ((23:ℝ)/84) + ((-187:ℝ)/60) * x + ((103:ℝ)/5) * x^2 + ((-353:ℝ)/15) * x^3 + ((-1312:ℝ)/15) * x^4 + ((2143:ℝ)/10) * x^5 + ((-2192:ℝ)/15) * x^6 + ((2633:ℝ)/105) * x^7
  | 7 => ((-13:ℝ)/20) + ((24:ℝ)/5) * x + ((-1707:ℝ)/35) * x^2 + ((3632:ℝ)/35) * x^3 + ((-219:ℝ)/70) * x^4 + ((-4188:ℝ)/35) * x^5 + ((409:ℝ)/7) * x^6
  | 8 => ((27:ℝ)/20) + ((27:ℝ)/140) * x + ((2052:ℝ)/35) * x^2 + ((-21573:ℝ)/140) * x^3 + ((2727:ℝ)/35) * x^4 + ((2241:ℝ)/140) * x^5
  | 9 => ((-423:ℝ)/140) + ((-468:ℝ)/35) * x + ((-3753:ℝ)/140) * x^2 + ((3582:ℝ)/35) * x^3 + ((-6093:ℝ)/140) * x^4
  | 10 => ((216:ℝ)/35) + ((2997:ℝ)/140) * x + ((-324:ℝ)/35) * x^2 + ((-1647:ℝ)/70) * x^3
  | 11 => ((-243:ℝ)/28) + ((-486:ℝ)/35) * x + ((7533:ℝ)/770) * x^2
  | 12 => ((243:ℝ)/35) + ((4617:ℝ)/1540) * x
  | 13 => ((-729:ℝ)/308)
  | _ => 0

set_option maxHeartbeats 4000000 in
noncomputable def cX : ℕ → ℝ
  | 0 => ((1:ℝ)/151351200)
  | 1 => ((-1:ℝ)/2702700)
  | 2 => ((1:ℝ)/103950)
  | 3 => ((-8:ℝ)/51975)
  | 4 => ((8:ℝ)/4725)
  | 5 => ((-64:ℝ)/4725)
  | 6 => ((128:ℝ)/1575)
  | 7 => ((-4096:ℝ)/11025)
  | 8 => ((2048:ℝ)/1575)
  | 9 => ((-16384:ℝ)/4725)
  | 10 => ((32768:ℝ)/4725)
  | 11 => ((-524288:ℝ)/51975)
  | 12 => ((524288:ℝ)/51975)
  | 13 => ((-4194304:ℝ)/675675)
  | 14 => ((8388608:ℝ)/4729725)
  | _ => 0

noncomputable def f (p : ℝ × ℝ × ℝ) : ℝ := hsMeasure (1 - p.2.2 - p.2.1 - p.1) p.2.2 p.2.1 p.1

theorem int_poly (N : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    ∫ z in a..b, ∑ k ∈ Finset.range N, c k * z ^ k =
      ∑ k ∈ Finset.range N, c k * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun k z => c k * z ^ k)
    (fun k _ => (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]


set_option maxHeartbeats 4000000 in
theorem hZ (x y z : ℝ) : f (x, (y, z)) = ∑ k ∈ Finset.range 11, cZ x y k * z ^ k := by
  simp only [f, hsMeasure, Finset.sum_range_succ, Finset.sum_range_zero, cZ]
  ring

set_option maxHeartbeats 4000000 in
theorem g3_eq (x y : ℝ) :
    ∫ z in y..(1 - y - x) / 2, f (x, (y, z)) = ∑ j ∈ Finset.range 14, cY x j * y ^ j := by
  simp_rw [hZ]
  rw [int_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cZ, cY]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem g2_eq (x : ℝ) :
    ∫ y in x..(1 - x) / 3, ∑ j ∈ Finset.range 14, cY x j * y ^ j =
      ∑ i ∈ Finset.range 15, cX i * x ^ i := by
  rw [int_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cY, cX]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem g1_eq : ∫ x in (0:ℝ)..(1/4), ∑ i ∈ Finset.range 15, cX i * x ^ i = 1 / 9081072000 := by
  rw [int_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX]
  norm_num

theorem meas_S : MeasurableSet orderedRegion := by
  unfold orderedRegion
  simp only [Set.ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))))

theorem fubini (G : ℝ → ℝ → ℝ) (H : ℝ → ℝ)
    (hG : ∀ x y, ∫ z in y..(1 - y - x) / 2, f (x, (y, z)) = G x y)
    (hH : ∀ x, ∫ y in x..(1 - x) / 3, G x y = H x) :
    ∫ p in orderedRegion, f p = ∫ x in (0:ℝ)..(1/4), H x := by
  have hc : Continuous f := by unfold f hsMeasure; fun_prop
  have hsub : orderedRegion ⊆ Icc ((0:ℝ), (0:ℝ), (0:ℝ)) (1, 1, 1) := by
    rintro ⟨x, y, z⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only <;> linarith
  have hF : Integrable (orderedRegion.indicator f) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff meas_S).2 ((hc.integrableOn_Icc).mono_set hsub)
  rw [← integral_indicator meas_S, Measure.volume_eq_prod, integral_prod _ hF]
  have step : ∀ᵐ x ∂(volume : Measure ℝ), ∫ yz, orderedRegion.indicator f (x, yz) =
      (Icc (0:ℝ) (1/4)).indicator H x := by
    filter_upwards [hF.prod_right_ae] with x hx
    rw [Measure.volume_eq_prod, integral_prod _ hx]
    by_cases hx0 : x ∈ Icc (0:ℝ) (1/4)
    · rw [indicator_apply, if_pos hx0]
      have inner : ∀ y, ∫ z, orderedRegion.indicator f (x, (y, z)) =
          (Icc x ((1 - x) / 3)).indicator (G x) y := by
        intro y
        by_cases hy : y ∈ Icc x ((1 - x) / 3)
        · rw [indicator_apply, if_pos hy, ← hG]
          have e : (fun z => orderedRegion.indicator f (x, (y, z))) =
              (Icc y ((1 - y - x) / 2)).indicator (fun z => f (x, (y, z))) := by
            ext z
            simp only [indicator_apply, mem_Icc, orderedRegion, mem_ofPred_eq]
            obtain ⟨hx1, hx2⟩ := hx0
            obtain ⟨hy1, hy2⟩ := hy
            by_cases hz : y ≤ z ∧ z ≤ (1 - y - x) / 2
            · rw [if_pos hz, if_pos ⟨hx1, hy1, hz.1, by linarith [hz.2]⟩]
            · rw [if_neg hz, if_neg]
              rintro ⟨-, -, h3, h4⟩
              exact hz ⟨h3, by linarith⟩
          rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith [hy.1, hy.2])]
        · rw [indicator_apply, if_neg hy]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
          simp only [Pi.zero_apply, indicator_apply, orderedRegion, mem_ofPred_eq]
          rw [if_neg]
          rintro ⟨-, h2, h3, h4⟩
          exact hy ⟨h2, by linarith⟩
      simp_rw [inner]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hx0.1, hx0.2])]
      exact hH x
    · rw [indicator_apply, if_neg hx0]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.zero_apply]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.zero_apply, indicator_apply, orderedRegion, mem_ofPred_eq]
      rw [if_neg]
      rintro ⟨h1, h2, h3, h4⟩
      exact hx0 ⟨h1, by linarith⟩
  rw [integral_congr_ae step, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

theorem sol : ∫ p in orderedRegion, hsMeasure (1 - p.2.2 - p.2.1 - p.1) p.2.2 p.2.1 p.1 =
    1 / 9081072000 :=
  (fubini (fun x y => ∑ j ∈ Finset.range 14, cY x j * y ^ j)
    (fun x => ∑ i ∈ Finset.range 15, cX i * x ^ i) g3_eq g2_eq).trans g1_eq

end Sol342446

theorem OMA.solution : type_of% @OMA.S_mo_342446.main := Sol342446.sol
