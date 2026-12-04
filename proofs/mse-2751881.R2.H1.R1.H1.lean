import OMAReductions.R_mse_2751881_R2_H1_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mse_2751881_R2_H1_R1.H1 := by
  intro n h1 h2 hex hle
  interval_cases n
  · omega
  · omega
  · exact ⟨-700, 59, 78, 559, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 236, 58, 258, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-628, 155, 88, 315, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 458, 14, 144, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨26, 69, 96, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 83, 33, 417, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-583, 194, 3, 210, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨18, 62, 246, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-664, 29, 8, 653, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 191, 9, 269, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 635, 30, 67, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 14, 6, 928, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨19, 42, 378, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨12, 56, 307, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 71, 38, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-622, 224, 12, 212, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨33, 56, 277, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 272, 74, 252, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 593, 24, 105, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 29, 21, 687, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨51, 60, 87, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 416, 116, 220, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨32, 33, 386, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-628, 254, 118, 272, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨45, 64, 73, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 8, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨9, 36, 400, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 599, 119, 161, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-673, 62, 5, 454, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨21, 69, 116, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-568, 575, 46, 65, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨13, 61, 261, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 8, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-595, 395, 107, 187, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 41, 16, 539, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 17, 29, 927, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨25, 42, 372, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨36, 56, 267, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨33, 66, 143, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨15, 19, 423, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 11, 4, 1123, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 197, 113, 339, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 38, 25, 596, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-649, 569, 65, 115, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 71, 64, 465, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨11, 35, 402, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 77, 8, 391, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨40, 56, 250, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 530, 49, 134, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 686, 6, 38, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨3, 54, 323, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨26, 44, 363, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨10, 49, 352, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 53, 95, 619, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-646, 491, 36, 127, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-661, 5, 61, 1711, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 323, 74, 223, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-625, 11, 117, 1317, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-430, 395, 92, 121, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-640, 14, 82, 1052, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨35, 68, 59, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨29, 69, 76, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 134, 55, 346, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 8, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 320, 27, 204, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨8, 40, 389, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨27, 70, 31, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-667, 47, 27, 525, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 62, 99, 564, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 398, 118, 222, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 362, 85, 214, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 143, 117, 405, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 431, 0, 159, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 116, 102, 418, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 368, 91, 214, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 70, 105, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 389, 82, 205, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 26, 416, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 55, 316, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 46, 367, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨7, 32, 409, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 34, 405, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 70, 105, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 185, 35, 275, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-598, 569, 22, 71, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 55, 316, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨39, 66, 93, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 2, 34, 2588, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨38, 51, 298, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 56, 305, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 635, 100, 129, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 290, 80, 230, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 8, 39, 1328, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 41, 109, 731, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-655, 314, 85, 222, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 31, 411, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-646, 257, 48, 219, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-673, 395, 3, 163, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 143, 24, 311, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-607, 695, 67, 9, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨49, 58, 160, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 2, 38, 2666, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 101, 2, 353, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨36, 68, 40, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 206, 79, 296, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 281, 99, 267, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨15, 38, 393, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 254, 84, 262, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 212, 117, 328, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨15, 59, 280, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨50, 61, 77, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 26, 52, 778, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 41, 386, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 70, 105, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨17, 62, 247, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-631, 353, 33, 167, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 55, 316, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨51, 61, 46, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 20, 77, 934, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 65, 73, 517, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-649, 386, 25, 160, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-640, 92, 82, 410, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-643, 692, 41, 14, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-613, 107, 115, 411, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨42, 47, 306, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-634, 26, 36, 672, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 548, 11, 116, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨24, 50, 337, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 134, 21, 326, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 44, 118, 694, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨47, 54, 227, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨50, 58, 148, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 605, 48, 107, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 644, 10, 76, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨40, 59, 218, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨28, 54, 305, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨3, 8, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨10, 14, 427, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-628, 347, 60, 181, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-586, 272, 56, 192, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-673, 380, 19, 170, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨21, 25, 414, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 71, 60, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨49, 59, 143, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 69, 127, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨54, 56, 124, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 5, 46, 1751, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨38, 38, 358, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-631, 38, 9, 534, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 71, 60, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 20, 15, 842, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 275, 79, 253, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-604, 491, 16, 105, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 524, 96, 154, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-583, 566, 11, 62, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 278, 18, 216, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-640, 377, 76, 185, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨9, 65, 212, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-640, 635, 32, 61, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 440, 20, 158, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-625, 662, 25, 16, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-661, 197, 93, 299, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 43, 379, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨26, 36, 389, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 35, 42, 607, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 674, 10, 62, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-643, 590, 55, 98, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨37, 59, 233, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 57, 297, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 659, 107, 127, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨23, 70, 69, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-628, 14, 64, 972, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨41, 66, 62, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨33, 69, 6, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨34, 51, 311, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-631, 515, 79, 137, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨17, 70, 92, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 278, 14, 210, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 71, 59, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 32, 96, 752, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 71, 60, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨37, 67, 80, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 8, 55, 1420, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 54, 323, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨56, 57, 39, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-646, 2, 40, 2500, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨3, 70, 105, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 38, 90, 716, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 209, 98, 305, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨3, 55, 316, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 66, 197, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨23, 61, 251, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨17, 38, 392, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 89, 95, 473, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 602, 75, 128, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-652, 254, 116, 280, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨25, 58, 278, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-664, 560, 68, 126, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 37, 398, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 69, 135, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 95, 24, 361, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-589, 497, 25, 99, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-634, 275, 22, 195, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 17, 39, 911, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨49, 60, 123, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 37, 398, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 566, 33, 112, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨19, 27, 413, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 281, 16, 209, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 410, 80, 196, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-598, 479, 60, 125, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 620, 76, 116, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-601, 2, 63, 2440, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨31, 33, 388, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 152, 119, 392, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨20, 70, 83, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-604, 251, 22, 193, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 332, 32, 202, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-505, 590, 83, 60, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-673, 617, 115, 145, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨42, 59, 206, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨19, 71, 10, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨8, 17, 426, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 74, 100, 530, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-655, 398, 83, 188, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨42, 52, 274, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 59, 283, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 197, 5, 255, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 248, 75, 262, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 212, 48, 264, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 89, 22, 381, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 58, 292, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨8, 27, 417, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 428, 100, 198, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 7, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 203, 73, 293, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 37, 398, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨42, 64, 118, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 203, 46, 269, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-682, 290, 42, 216, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 674, 49, 74, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-697, 329, 35, 203, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨19, 62, 245, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-643, 29, 47, 663, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-676, 569, 16, 105, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 17, 59, 953, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 13, 428, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨15, 71, 43, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 63, 240, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨22, 48, 350, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨9, 68, 158, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-502, 614, 90, 52, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-643, 20, 27, 768, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 13, 428, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-286, 11, 86, 637, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨17, 47, 359, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-685, 596, 41, 106, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨14, 64, 224, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-547, 662, 107, 68, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 14, 102, 1216, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-658, 221, 92, 279, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨33, 43, 354, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨32, 69, 40, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨33, 69, 7, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 488, 49, 146, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-601, 251, 105, 249, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-670, 251, 2, 219, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 11, 5, 1091, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨10, 67, 178, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 8, 429, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 257, 116, 299, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨29, 51, 323, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-694, 5, 82, 1925, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨36, 58, 248, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-679, 86, 91, 466, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-655, 407, 37, 159, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨11, 68, 157, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 476, 110, 198, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 335, 26, 199, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 2, 38, 2696, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 65, 213, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨40, 62, 176, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-643, 110, 33, 330, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨6, 62, 252, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 13, 428, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨8, 44, 375, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-625, 698, 69, 36, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 65, 213, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-688, 353, 80, 215, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-565, 71, 57, 375, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 46, 367, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨0, 52, 336, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-691, 62, 89, 556, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨21, 63, 230, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-598, 191, 96, 277, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨7, 67, 179, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨22, 35, 396, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-700, 662, 38, 82, by decide, by decide, by decide, by decide, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 52, 336, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨14, 70, 98, by norm_num⟩ hex
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
