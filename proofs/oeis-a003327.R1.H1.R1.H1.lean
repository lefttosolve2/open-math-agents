import OMAReductions.R_oeis_a003327_R1_H1_R1
import Mathlib

-- Step oeis-a003327.R1.H1.R1.H1: even targets in (7373170279914, 7373170280034], one witness each.
-- Credit: @joe-salamy-2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · omega
  · refine ⟨10150, 1281, 9307, 563, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10087, 835, 9374, 483, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11320, 3020, 8055, 746, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1370, 13739, 909, 5136, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9814, 1030, 9647, 286, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9795, 1041, 9662, 893, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨137, 10310, 41, 9152, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1009, 10387, 816, 9069, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9766, 1085, 9695, 147, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨983, 10331, 182, 9129, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1037, 10419, 136, 9040, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10301, 1603, 9152, 459, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨13142, 1178, 5991, 156, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9803, 432, 9660, 316, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10412, 352, 9049, 190, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10633, 1371, 8820, 285, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨14362, 1942, 4077, 342, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10103, 178, 9360, 38, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10320, 1054, 9137, 716, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2133, 9986, 738, 9454, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨589, 10973, 312, 8476, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11015, 1112, 8430, 354, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨676, 10462, 137, 8998, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10433, 940, 9026, 304, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10682, 1970, 8747, 1180, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨592, 10819, 513, 8634, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨494, 10354, 417, 9107, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9977, 473, 9486, 181, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨443, 10407, 130, 9054, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨983, 10750, 890, 8700, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2588, 10622, 2139, 8742, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1081, 10240, 194, 9220, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨538, 10352, 379, 9109, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1731, 10198, 618, 9252, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨244, 11251, 45, 8187, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1225, 10856, 544, 8592, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10422, 280, 9039, 62, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1815, 11045, 668, 8387, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2305, 11666, 345, 7720, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10337, 2939, 9060, 1125, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10670, 573, 8787, 233, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨883, 10316, 766, 9142, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨488, 10226, 349, 9236, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10381, 1531, 9072, 507, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9934, 830, 9527, 546, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1831, 10662, 274, 8784, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1548, 9812, 769, 9640, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3145, 11360, 1110, 7994, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10838, 3971, 8487, 867, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10071, 302, 9392, 174, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1004, 10489, 307, 8969, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨729, 10933, 266, 8517, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨13630, 2290, 5259, 1296, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1283, 9856, 492, 9602, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨892, 9990, 13, 9472, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1025, 9918, 514, 9542, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1858, 9938, 33, 9514, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨698, 11081, 171, 8364, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨93, 11021, 7, 8427, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨10545, 489, 8914, 367, ?_, ?_, ?_⟩ <;> norm_num
